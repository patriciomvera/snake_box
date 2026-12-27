import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2475271 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 548871) (lf 286725) (lf 286725)) (lf 6778298403) (lf 1925339) (lf 128108608659657)) (node (node (lf 7379382255801213173892) (lf 123156577386536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745468587) (lf 14564368595) (lf 8855513644349823500462)) (node (node (lf 5704425477) (lf 116561655005256) (lf 5704425477) (lf 5704425477)) (lf 12282388643) (lf 14698569883) (lf 16577781943)) (node (lf 14698127515) (lf 55530236715013) (lf 59930162520133) (lf 3277089))) (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (lf 25841275035683) (lf 647239) (lf 7315742819)) (node (node (lf 647199) (lf 15436447846) (lf 647199) (lf 647199)) (lf 792728653582860428) (lf 135804116066455) (lf 141303419347177)) (node (node (lf 47832446984211) (lf 16107823216) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 69825498701911) (lf 572022031244836926)) (node (lf 6375612447) (lf 7822338331541218279556) (lf 9003074085041039229092) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 117657945423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 5435957257) (lf 1572931) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 5973401625) (lf 811091)) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1458330) (lf 9371954918371161129118) (lf 3187075)) (node (lf 53328528744465) (lf 44535120437257) (lf 131407143526567) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 14362574934) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289447) (lf 6107586579) (lf 62129856897071)) (node (node (lf 5570224147) (lf 1597519) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 119311441666201) (lf 16443539668)) (node (lf 119307817394327) (lf 1153027619828400288) (lf 17248821457) (lf 3244303)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 62129454243913) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778298373) (lf 7315529805) (lf 128108608430249)) (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (lf 11745452195) (lf 1761367) (lf 1974385)) (node (node (lf 117108525670547) (lf 126457259802696) (lf 117108525670547) (lf 117108525670547)) (lf 417813) (lf 15101239501) (lf 1007707)) (node (lf 981871590655615122) (lf 97926681115943859833552900) (lf 57731139018789) (lf 3326247))) (node (node (node (lf 4630683653) (lf 17046757502) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1695943) (lf 15906726059)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 1062946280693858444) (lf 9076770979996205891734) (lf 9445818464107210014896)) (node (node (lf 84023517546408279781031942) (lf 123159530176596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107986675685179542) (lf 69825364418591) (lf 140754603131102)) (node (lf 6375596055) (lf 56630687899719) (lf 9003074085041038983332) (lf 3342661))) (node (node (node (lf 319495) (lf 131951596797976) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 123709085524113) (lf 132507057823917)) (node (node (lf 2951695242168969035784) (lf 1695936) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62125695688745) (lf 5973385289) (lf 2023669)) (node (node (lf 13745439023113) (lf 139653278580836) (lf 13745439023113) (lf 13745439023113)) (lf 69823216672815) (lf 53332622901280) (lf 3252619)) (node (lf 88521357631641) (lf 3837319128084159971336) (lf 9076870068535266394310) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 16107405424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521160357) (lf 14295916691) (lf 110621361574202983892762670)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 123709622395033) (lf 974935)) (node (lf 119309428007049) (lf 581699) (lf 7181475939) (lf 3178773)) (node (lf 6644097059) (lf 876623) (lf 57731273269289) (lf 10200743943)))) (node (node (node (node (lf 1597573) (lf 1105999) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 1679557) (lf 132506789159081)) (node (node (lf 112711552868493) (lf 1597612) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292645) (lf 52232641372183) (lf 62129722499121)) (node (node (lf 117108525670533) (lf 14228774996) (lf 117108525670533) (lf 117108525670533)) (lf 34638307680279) (lf 123159933780172) (lf 999532)) (node (lf 10537361549) (lf 125908377215173) (lf 468429893160960036) (lf 3260721))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 53332287348821) (lf 9445818463007429755056)) (node (node (lf 100615985504407) (lf 139652204838996) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 140202833862875) (lf 141304358904033)) (node (lf 10805829783) (lf 127008023060679) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 1368199) (lf 12215091254) (lf 1368199) (lf 1368199)) (lf 468400752277372964) (lf 8855378520966094717072) (lf 1080994218402152620)) (node (node (lf 10805715081) (lf 15302393956) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 53332287234073) (lf 2023651)) (node (lf 396334361072549908) (lf 106115288670369) (lf 15101321433) (lf 3350935)) (node (lf 88521223381137) (lf 128106595147913) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 92919001325701) (lf 12886278184) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 1744981) (lf 140203907735783)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 8855234388183685070992) (lf 1008925627771322520) (lf 8523800631)) (node (lf 7969822186296669536392) (lf 1630403) (lf 106993846205060452603936802) (lf 3227927)) (node (lf 12013838499) (lf 1695949) (lf 7047258185) (lf 11274616839)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 774711505958748292) (lf 1679501) (lf 1080992019110232232)) (node (node (lf 918828891648401540) (lf 14228488276) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125925) (lf 4353854988144777674774) (lf 508967238012370992)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 531458844581576726) (lf 123159531061404) (lf 572024230805094494)) (node (lf 720662262378037388) (lf 117111747289221) (lf 130307766132933) (lf 3244351))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 53331750363153) (lf 62129722662989)) (node (node (lf 927837191354318982) (lf 125356540198966) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 6510288983) (lf 974899)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 101717040758936) (lf 140202699612375) (lf 141304291786976)) (node (lf 14966579351) (lf 1646665) (lf 4353927054535982366758) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 13423050824) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 6107603027) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 119311441764553) (lf 1859763)) (node (lf 84122774184073) (lf 106115221553312) (lf 141302345490641) (lf 3326217)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 7047274597) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 48384216547396) (lf 131407411994799)) (node (node (lf 46730922074131) (lf 17046683715) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 1827035) (lf 17114783975)) (node (lf 155037179559963) (lf 46734412161093) (lf 15772475619) (lf 3244315)) (node (lf 8338730055520019054755) (lf 1794255) (lf 7584161833) (lf 12214255623))))) (node (node (node (node (node (lf 548869) (lf 1597447) (lf 548869) (lf 548869)) (lf 2751766533) (lf 1053962173398220994) (lf 128108608659625)) (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234467) (lf 14564368581) (lf 9372026984762365821102)) (node (node (lf 10182981044251920580612) (lf 117661166649416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12282388627) (lf 15101288661) (lf 16577650871)) (node (lf 10671579283) (lf 55531042086981) (lf 59930162520101) (lf 3326241))) (node (node (node (lf 2483101701) (lf 16107044871) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 778319) (lf 7449960547)) (node (node (lf 647215) (lf 16107536496) (lf 647215) (lf 647215)) (lf 1062946280693907620) (lf 9076798002144061571270) (lf 141303419314353)) (node (node (lf 47832447049751) (lf 17046683727) (lf 47832447049751) (lf 47832447049751)) (lf 1107986675685277862) (lf 53332690001951) (lf 141304358887647)) (node (lf 2080595991) (lf 8412634141899923931268) (lf 8707908163813707907236) (lf 3178821))) (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 114912724066449) (lf 132507057873069)) (node (node (lf 3288604689) (lf 1597632) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 53332287332425) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 139653010145376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1392794) (lf 1843297) (lf 3195139)) (node (lf 1297054836638023696) (lf 3837319128084159971396) (lf 135805726941383) (lf 3227987))) (node (node (node (lf 40134926016521) (lf 15033663584) (lf 40134926016521) (lf 40134926016521)) (lf 128105521160359) (lf 102157552558725185994768402) (lf 69826572574767)) (node (node (lf 3025491222364862709779) (lf 1695939) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766673) (lf 123709622493385) (lf 2023543)) (node (lf 101715094462601) (lf 1153027619828400288) (lf 9445746397715736690848) (lf 3260687)) (node (lf 8264866511433774596240) (lf 647245) (lf 62129454243881) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (lf 95119098552483) (lf 7315497029) (lf 132506789388489)) (node (node (lf 147339658502148) (lf 12215222326) (lf 147339658502148) (lf 147339658502148)) (lf 15772016811) (lf 52232641470535) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 131954818023496) (lf 86321931657349) (lf 86321931657349)) (lf 303125) (lf 15101239453) (lf 8523833451)) (node (lf 88521223397517) (lf 117111747322053) (lf 59930162274341) (lf 3195179))) (node (node (node (lf 4630814725) (lf 10470227992) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 1827023) (lf 16040943787)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 9076798002144061472918) (lf 8892402629997261095088)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 1107986125593821334) (lf 105784551419033653416149022) (lf 140754603065566)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 1892455) (lf 3211591))) (node (node (node (lf 581639) (lf 139648178307096) (lf 581639) (lf 581639)) (lf 1384489) (lf 132505178546321) (lf 132507057627309)) (node (node (lf 10805715085) (lf 14228652116) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 48933972287513) (lf 2007267)) (node (node (lf 48929945346069) (lf 131956831289446) (lf 48929945346069) (lf 48929945346069)) (lf 69823216672799) (lf 53332622835744) (lf 3260675)) (node (lf 106113677910173) (lf 3837319128084159954952) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 17046929534) (lf 84122371432581) (lf 84122371432581)) (lf 128105521225897) (lf 14698602707) (lf 132507192090855)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 132504104607913) (lf 1008925627905638600) (lf 974903)) (node (lf 6789122479188201341064) (lf 680003) (lf 6778806307) (lf 3195157)) (node (lf 3615787041520735256611) (lf 745539) (lf 7584161893) (lf 10201653272)))) (node (node (node (node (lf 1204359) (lf 1695879) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 15906480325) (lf 1080992019110461640)) (node (node (lf 95118293049477) (lf 13423181896) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292621) (lf 4353854988144777773126) (lf 508967238281003088)) (node (node (lf 702645114753925252) (lf 14362001487) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 123159933780124) (lf 2089087)) (node (lf 10805813397) (lf 117111478853765) (lf 486445941139210276) (lf 3309873))) (node (node (node (lf 13221568645) (lf 12886147096) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 62128917192781) (lf 7584194667)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5973401685) (lf 1007735)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 106115288604825) (lf 140202833862871) (lf 141304358904001)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 4353927054535982596166) (lf 3195211))) (node (node (node (lf 1630343) (lf 1573020) (lf 1630343) (lf 1630343)) (lf 468396903785332744) (lf 8855446076609906966672) (lf 1080994218401956012)) (node (node (lf 11879456905) (lf 15436611686) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 6510288921) (lf 2023635)) (node (lf 396330512580509704) (lf 141300197695665) (lf 15101321425) (lf 3178761)) (node (lf 106113677893785) (lf 128106595131529) (lf 9076870067985174806694) (lf 3342691))) (node (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 48933972369429) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 1794139) (lf 7986798679)) (node (lf 7969822190145161576584) (lf 1728707) (lf 15504023779) (lf 3277079)) (node (lf 15235063971) (lf 1679555) (lf 7047258153) (lf 11275395112)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 1026913085091496068) (lf 15906480269) (lf 1080992018976014504)) (node (node (lf 253969) (lf 14362706006) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 122610110881991) (lf 508966138500743216)) (node (node (lf 30238247673875) (lf 15302516836) (lf 30238247673875) (lf 30238247673875)) (lf 531454995955236886) (lf 1826911) (lf 572024230805094462)) (node (lf 1302559) (lf 125907840311429) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 11074183301) (lf 10201194520) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 62127843385361) (lf 7584194637)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 53332287348761) (lf 1007715)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (lf 105565532782744) (lf 140202699612319) (lf 141304291655872)) (node (lf 999887088878043286) (lf 44535120453701) (lf 4353927053985891008550) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 1278031) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 5704933395) (lf 62129856929895)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 119311441764505) (lf 1728691)) (node (lf 101715094462613) (lf 140750441873584) (lf 123710025113761) (lf 3244301)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 57731273498697) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 48384216547348) (lf 140203773485231)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (lf 3691405347) (lf 1794259) (lf 17114783959)) (node (lf 10671595675) (lf 55530505183301) (lf 15504007331) (lf 3178785)) (node (lf 1351717) (lf 1925327) (lf 62129453998121) (lf 12214919222))))) (node (node (node (node (node (lf 286739) (lf 1105987) (lf 286739) (lf 286739)) (lf 6778331173) (lf 1679437) (lf 132506789404873)) (node (node (lf 7379454317793297612932) (lf 126455112319016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129204227498147) (lf 14564368533) (lf 9372026984762097385646)) (node (node (lf 86321931657363) (lf 123158724870216) (lf 86321931657363) (lf 86321931657363)) (lf 1466531) (lf 15101288605) (lf 1040507)) (node (lf 14698143899) (lf 97926090784102505085681668) (lf 59930430971973) (lf 3227943))) (node (node (node (lf 4630585349) (lf 16107233392) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 909391) (lf 16040960235)) (node (node (lf 9961593105864873607174) (lf 17047060606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 8191327264458147414166) (lf 132506789224625)) (node (node (lf 84022336846697872777953286) (lf 17047347326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107986675685277846) (lf 69825498701855) (lf 1153061708850118878)) (node (lf 6375596059) (lf 8412670172895966150788) (lf 9003056068993060733092) (lf 3195205))) (node (node (node (lf 73735) (lf 125354526933016) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 132505178579089) (lf 130307900350637)) (node (node (lf 5436088337) (lf 13423345736) (lf 5436088337) (lf 5436088337)) (lf 1071953480082866342) (lf 6510288981) (lf 679987)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 11946770586) (lf 53332689952801) (lf 3219847)) (node (lf 1297089471455674392) (lf 3837283095438648967176) (lf 135805726941351) (lf 3277139))) (node (node (node (lf 40134926082057) (lf 15302099044) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 14430150867) (lf 69826438291503)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 123709622493337) (lf 1040503)) (node (lf 101715094446217) (lf 1597507) (lf 1859683) (lf 3293455)) (node (lf 1335331) (lf 630851) (lf 7047274569) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 647175) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 14027432133) (lf 132506789388457)) (node (node (lf 95117487743109) (lf 1573036) (lf 95117487743109) (lf 95117487743109)) (lf 15771984035) (lf 52232641470487) (lf 62129856946225)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 3355738132) (lf 15101173917) (lf 8523833435)) (node (lf 10805813403) (lf 125907840344261) (lf 486445941139456068) (lf 3178801))) (node (node (node (lf 2508919334607006007301) (lf 92369177608216) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628540137507) (lf 1958095) (lf 1071986469458690218)) (node (node (lf 1695889) (lf 109963377180726) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 9076798001593970114710) (lf 9445818464107209818288)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719529) (lf 105785658223678075989245982) (lf 1153061708850118878)) (node (lf 3468267126628559306774) (lf 98531217785703672605851654) (lf 61029942616135) (lf 3227975))) (node (node (node (lf 1122439) (lf 11275567144) (lf 1122439) (lf 1122439)) (lf 22542605918217) (lf 8855446076609906966728) (lf 130307497500845)) (node (node (lf 11879456909) (lf 14362869846) (lf 11879456909) (lf 11879456909)) (lf 1369121227842846736) (lf 5973385241) (lf 2007251)) (node (node (lf 18143619768329) (lf 139653412798566) (lf 18143619768329) (lf 18143619768329)) (lf 1432179319744348190) (lf 436900846807679008) (lf 3285391)) (node (lf 106113677910169) (lf 110514274869385) (lf 8781695141208057757862) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 11544100904) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289417) (lf 14430134419) (lf 140203907735787)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (lf 132503030800529) (lf 1008925627905638552) (lf 8523800679)) (node (lf 7969714099905612644488) (lf 811075) (lf 7181492323) (lf 3227925)) (node (lf 11208532131) (lf 876635) (lf 62129454227529) (lf 1277959)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 13758931085) (lf 1080992019110461608)) (node (node (lf 112711552966797) (lf 1409103) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577771) (lf 4353854988144777773078) (lf 508967238281003056)) (node (node (lf 954846693886673028) (lf 14362992726) (lf 954846693886673028) (lf 954846693886673028)) (lf 279253416822489110) (lf 123159933714588) (lf 69827243663423)) (node (lf 10805813389) (lf 125907571875973) (lf 128108474425509) (lf 3326257))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 96218610196643) (lf 53331750395921) (lf 7315742821)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 48934106603545) (lf 974947)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 105565532897448) (lf 123710025162911) (lf 141304358772929)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 4353927054535982596134) (lf 3244363))) (node (node (node (lf 1122313) (lf 1278019) (lf 1122313) (lf 1122313)) (lf 468400752277372936) (lf 1728595) (lf 1067481769849749676)) (node (node (lf 14026940553) (lf 16107700336) (lf 14026940553) (lf 14026940553)) (lf 132503030849709) (lf 5973286937) (lf 2023603)) (node (lf 396334361072549896) (lf 141300197695649) (lf 17248821471) (lf 3211529)) (node (lf 123705863938201) (lf 128107668906121) (lf 1908841) (lf 3244397))) (node (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 450611) (lf 6376087635) (lf 7986798647)) (node (lf 7969822190145161560200) (lf 1859779) (lf 15772459235) (lf 3326231)) (node (lf 11476983971) (lf 1794253) (lf 57731139051561) (lf 1409031)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284114751620) (lf 1695823) (lf 1925227)) (node (node (lf 385041) (lf 15033794656) (lf 385041) (lf 385041)) (lf 130304007577765) (lf 135804653084887) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 15436734566) (lf 30238650343447) (lf 30238650343447)) (lf 531458844581478422) (lf 53332690034775) (lf 572024230804963390)) (node (lf 2214846487) (lf 125908377182341) (lf 130307497435301) (lf 3309887))) (node (node (node (lf 13221666949) (lf 13892780056) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 62128917192721) (lf 7315693645)) (node (node (lf 2214731785) (lf 131953610063926) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 5973401673) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12013887643) (lf 140202699579551) (lf 141303352131776)) (node (lf 1318945) (lf 40136939708425) (lf 131407277777095) (lf 3178833))) (node (node (node (lf 40134925950981) (lf 1695900) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 6107619411) (lf 69826572574827)) (node (node (lf 1543675923) (lf 647235) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 123709622509769) (lf 1108019663920054450)) (node (lf 88520954929289) (lf 140750441873568) (lf 17248821465) (lf 3162383)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 57731273498665) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 396363501956268052) (lf 140203773452463)) (node (node (lf 1677893637) (lf 13422420040) (lf 1677893637) (lf 1677893637)) (lf 3691405331) (lf 1794203) (lf 17114783927)) (node (lf 10537361555) (lf 55531042054213) (lf 15772442787) (lf 3211553)) (node (lf 2751766563) (lf 1794243) (lf 7047028777) (lf 1572871))))) (node (node (node (node (node (lf 548883) (lf 1597575) (lf 548883) (lf 548883)) (lf 55528088969221) (lf 5436448837) (lf 132506789404841)) (node (node (lf 7379454317793767399558) (lf 131952670539816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15772000427) (lf 9002984002601856041108) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 125357748158536) (lf 117108257235091) (lf 117108257235091)) (lf 1466515) (lf 14698586269) (lf 1007723)) (node (lf 14698111123) (lf 97926681079912863791333380) (lf 59930430971941) (lf 3309863))) (node (node (node (lf 2483200005) (lf 17046683655) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 1712335) (lf 15906726115)) (node (node (lf 1187975) (lf 12886392886) (lf 1187975) (lf 1187975)) (lf 1062944631225090188) (lf 9076798002144061571222) (lf 9445818464107210014928)) (node (node (lf 84023517438318590189256710) (lf 117661971955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9076626847213796245654) (lf 69825364451415) (lf 140754603131118)) (node (lf 4228112407) (lf 1630279) (lf 9003074083391570215076) (lf 3227973))) (node (node (node (lf 188423) (lf 126454038577176) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 132506252353737) (lf 132507057823949)) (node (node (lf 5436219409) (lf 1572943) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 53332287332377) (lf 549504032302579762)) (node (node (lf 18143619768341) (lf 131956697071716) (lf 18143619768341) (lf 18143619768341)) (lf 11946770586) (lf 53332622901328) (lf 3227907)) (node (lf 1297089471455674384) (lf 3837319124235667931144) (lf 131407143297191) (lf 3342675))) (node (node (node (lf 79791760533807327459983364) (lf 15436316774) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 14698586323) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 119311307448473) (lf 974951)) (node (lf 119309428007061) (lf 565315) (lf 6913040483) (lf 3326223)) (node (lf 2617548835) (lf 745551) (lf 7047274537) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 1695751) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 1712333) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 1409091) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 47834326425623) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 14227767375) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 14295867549) (lf 1007725)) (node (lf 10537361557) (lf 112713432342661) (lf 486445941139456036) (lf 3244337))) (node (node (node (lf 9463472261) (lf 11543969816) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 1712209) (lf 1941613)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 1777753) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719513) (lf 123710025195735) (lf 140204243271902)) (node (lf 10805829787) (lf 98531217821735768159698950) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 1237127) (lf 1409180) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 8265082710607389065360) (lf 1080994218402152652)) (node (node (lf 14026940557) (lf 15033958496) (lf 14026940557) (lf 14026940557)) (lf 1369155862660497424) (lf 6510288969) (lf 2007219)) (node (node (lf 18143619751945) (lf 139654083887216) (lf 18143619751945) (lf 18143619751945)) (lf 1432213954964602910) (lf 53332220182560) (lf 3326211)) (node (lf 123708011454623) (lf 119310502125705) (lf 9076843046387410583718) (lf 3195235))) (node (node (node (lf 110510650499205) (lf 100066832859176) (lf 110510650499205) (lf 110510650499205)) (lf 128105521160329) (lf 14698569875) (lf 132507192090799)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 1008925627905540248) (lf 8523800663)) (node (lf 7969822190145161576596) (lf 1614019) (lf 6913024035) (lf 3211543)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 62129454227497) (lf 1278087)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 1941709) (lf 1049465172316979368)) (node (node (lf 918820095555379332) (lf 1695916) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119232770189) (lf 4353827965996922093590) (lf 508967238280806448)) (node (node (lf 954848892909928580) (lf 15034081376) (lf 954848892909928580) (lf 954848892909928580)) (lf 531458844581576742) (lf 119860996178076) (lf 69826438225983)) (node (lf 10537312397) (lf 125908377247941) (lf 130307497681093) (lf 3211583))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 62128917192777) (lf 7584194661)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 53332287348809) (lf 974931)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 105565532897432) (lf 140202833862815) (lf 141303419248833)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 4353900032388126785574) (lf 3260747))) (node (node (node (lf 22541129293829) (lf 1597596) (lf 22541129293829) (lf 22541129293829)) (lf 468400752277356552) (lf 5839167571) (lf 1080994217999302828)) (node (node (lf 14027071633) (lf 17047224446) (lf 14027071633) (lf 14027071633)) (lf 106114751783081) (lf 123709622509781) (lf 1859795)) (node (lf 396334361072533512) (lf 141300197630113) (lf 15101321377) (lf 3227913)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 62129454243941) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 48933972254741) (lf 140203773485287)) (node (node (lf 1677893651) (lf 16107724912) (lf 1677893651) (lf 1677893651)) (lf 417827) (lf 549490837693284378) (lf 7986667575)) (node (lf 155033153003538) (lf 1613893) (lf 15369789603) (lf 3195163)) (node (lf 12013854883) (lf 1925325) (lf 7584161865) (lf 1409159)))) (node (node (node (node (lf 1089541) (lf 15301927012) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 663631) (lf 7449976939)) (node (node (lf 647185) (lf 15302230116) (lf 647185) (lf 647185)) (lf 130303739076749) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 47832447000599) (lf 16107044943) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 69825498701915) (lf 572024230268092478)) (node (lf 4228128799) (lf 8412670172896167502018) (lf 9003074085041039229124) (lf 3326271))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 101553310987325458780586000) (lf 13429734148749317144652)) (node (node (lf 3288473609) (lf 139650191573046) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 48934106505241) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1458346) (lf 8265145767599913156766) (lf 3162371)) (node (lf 53328528793625) (lf 44535120453641) (lf 131407143526599) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 14228357204) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 5839151123) (lf 69826572574823)) (node (node (lf 5570207763) (lf 1695811) (lf 5570207763) (lf 5570207763)) (lf 97318390276241) (lf 123709622509721) (lf 16443547861)) (node (lf 101715631349911) (lf 140750441808032) (lf 15101272225) (lf 3211535)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 7584161895) (lf 3309935))) (node (node (node (lf 6198790635083801870468) (lf 117659019165736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 163834346455083) (lf 48384216432660) (lf 9372026984762366017742)) (node (node (lf 5704458261) (lf 13893173320) (lf 5704458261) (lf 5704458261)) (lf 1499315) (lf 14967070875) (lf 16577781975)) (node (lf 120407060603027) (lf 46734143692805) (lf 1876069) (lf 3244321)) (node (lf 55528088969251) (lf 1925315) (lf 132506789404901) (lf 1572999))))))
set_option maxRecDepth 524288 in
private def p2475271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c16980b88f1b0b343c680a4955b134454f47458e8a2aae3af80a49553159c2d94aa7825e03ca552c23f06452a8e22b847a954317fc2d04a9f886e153a54ec139064d22fe37588be95371ed41f74a99876a13c425445ed86fa17b42c94a9780aa095a54ac5910d8211f2549c4c306fa11fa548c13506492a3e1bb847e951b01940ab4a8b8dce2532544c13506620c92543c1fb06192a1630185a0950703fc23e4a8186fa163253fc0ff061929f6163835894f705741384a798c221ac23dbc3970b4d1d361f7874d0f6d29de10f85b694eb02541544a73845616da538c06509aa054a537c649148e168a536c3950b4929ae35d858e94d31a641e18659074e174a533c9c9042a09dc2d085a5082600cc1d04a658bf6298e21b83c894c304d41934a5f8ae61bfc1d886010b9d25c637a897094bb011c024831a94b71774115825094b306d40c44a57845617a41294a5585fe0d02529c4170c52100a528c4fd0311293e1998360949b1b5437c833f06820a1c0db86810e55292e3b187dd0f35292610a82768ed30024081873f0fca1da2523c217041e0072521c573072218042d249c98dbe08541ce85a48e5b14d409984a683bb19c437c86af146614dc396415f90c6175442e8857095e057c0ee886107621bfc4e48869088e0f5c1ef852f1486100c522c66b0af21722521c38b071a217c43284cd0be620ac03e884c8a5f14bc51fc46b0945272637f83b1095e175442e88570fde17ac2fc8865109a15cc2e78239047a272442f84cd105601f41ef83dd08920e5405c801d0a6a11b425149c9930e0e442a983d683bb057c2ea88570fde1304259882b10be077443485eb0bf2219442685730dbe0e444e482150b4907760af85d503b925b609880b883bb218c223885d0966217c42b81dd12d928f617a831893bb18bc38841dd8cd627740ee86a693bb190c427415f895e218c2ea885d10ae1fbc43385df0bb221a4432844702be21841db84b307ae0e4442f415f90c6177c43484470bb221942f3884d095e175442e88570fde28f442f84cd105601f41f0838d072a057c36686d708d611b4201801d0c8208342d0415f8baa218c223807d07c20e541c6885710ba28f43f78a43147e1b240af852f0a2d057e22387ef094e04cc0af856303bb1cdc429415f80fa07740af89dc94871b442bb8575003a100c097852f094d28fe2ea8a3e85b30b6405c4a3f947e19244274a418e0a1c4251fc5a10426213a51ec6df072225b451dc6410aea167a51cc23f0b9d28de0878486946b01cc1c983dc93530ddc4d44a3385de0b6c05c4a318e221af4384870708f611e41f781010f630e1c3d887e50f451d063a087b107dd28be09a83b1095128b62b3858e94571f9c3a14a29876e18241d94a27868213fc3974a258c4a1a0c160833e94470dbc1ba85a69443187c311858c8e43115c24a471f8e421acc38f4a1f8d721afc38e4a1d8d9e023c4ff4a1b83a6075446749f989d227e24ffc9ff14330a0419f4a17850227f250ac3910b3d284e32f869294230ec42564a0f850202e2506c7b307dd282e37f85ce941314dc3944a078dfa0c92502c17b0375280e1478342940314cc37d872893230c044c849f193ce27c44ffc34113fb05ec05c49fb85060d124fcc1d502d927de17f89808ea30fbc3a887ba93eb148438e49f3835e0d024f8c105003a0c14144c289067d27be273810d02d9272630789c893db08ec05c49eb85c2084c13d49e98682279e18383050039279623286fb0951278e2b9859e93c31be439449dd888e0f7c21480b905b209e413d82c313b9277e1d886ff0951272627383910dbe2724106801d020e11a424349c98dbe27224eec4470d5616741f049db8dbe0e442d2423584160b4411a827493b31bf439349d7803a0dbc1b883dc93ab1bac4e9c2f5062d274611d832986421b5419449cf803a08dc1808320939b0b5c11d82789397109c21483de93930e444d685a4938f0b5c05c49c583be05b24d6c6df0dae15dc4d684869387192417289c1888e1cdc35849bf8df6129a4dec3b10b9d1dde3f38776937726ec16e82e111a926ee44682eb114526e616e89b78426183c13a49b589ce041c0b8478b8fce1e2a473c8e7003926ce22383de9363159c2ec8590935f205c48880b8935b041c00e49a988ae26a24d5c46901e526a6259847c934f23440ef893c934b13a40ef8172934706dc0c449a18cc2196c4cfc0a507de26763af899b8fce1eca4ccc4650951265e0da80eb0279265629085489327146c38c4991860600724c7c22b0b69263632482e70552033c358498b8a1a141420149898982240a4c3c465094526162f3890893070294034875d0fca1d4a4c0c17b068125fe37a85b50d860c6a4bec08f055125ee3d78767814a1d443b34979811e0362095c12b01e525de0fa824892eb0b941af4973839e078405c497184560c5a4b7c37708f9256e37a895a92db140c284840288df11bc36e496b801202943a187e70ebd1d2600487490e8d25a617a830c92cf00244b2c3ef0e8e1f8c3da49638802145a4b0c0090ea21d3a3c6c75d0fca1e324afc1d906bd25761ff801c824b1d7c3b087450e921d0c3b88009044604924adc22b0b6a1b0c18b49598dee047c25d849692af08bc33085b492ab1254362831892a712e4269884092a325444a285df128d25462f585d91295) (ReplayFast.packedGroup 6 0x14142748a308e7f162407f883310a603d444688c911861cfc286850509d20754518c40302ea01cc3ff88c3050e279c19f473f8b12214c07a888d0ffe231c46088c3077211c446784c50e7e28c438884050d7a144423c84fd080e153c0de81990f4f024c4f4473f898a23442c480ff106603ec08080f505ea1bac46087fd07720c2c387847508f2115c46684e10e7e087c1158a5f11a51cfe18d8253023201540b8447588ea102c36383870c421e943d187a70fce1f943f187550e7e1f54004863f0446094412982cb00cd162646087fd0772162446784c515be25a40fe820308fe11ec35e845b0e222cee004840b0e9e0e1c3d087a88b1322342c48b3b1572234259dc4171192230c32284030a0a214a2c4cb3f111914be453888d0a5e162459d86110c12183c46a88d311a22b7c31b88cf145a0c2c59f4b3b914e14bc4298589111a1ffc46184711676233c56f88d1042616a420883950a222d0e4f38b4189fa0d0259dc7ff1192230c286850508062cec14389e7012608441534b3f8ffe2324461896903f6214c286850508060a1c1538b3d812606444f383449677232446188530a0a100c59cc287067d2cde07f847e95bf131437582f515be25a423f847b0b162cce35e871095bf0c2c5818adf08f21c3c2c086c696071b0423a859095c304bc2534589911a232446388c111860ee431784170b122344324864511aa100c27c87110d7a1c1442988d70a0a233c39e84c5146211e420386930cb21caa2c4c4170c5e11c42bf85890c22182432788d3080218942888711145a1af4382830b11ae11ec25988cd0df614cc3974589882e18bc46488c30e221aec35e870510a6163c2c688d706160ddc23d84af098a12cc26688cf119a20cc28286fb0a6601f420183e10c4a1584392452f914e2c0c2ea852f106603fc4b4847b08fe07ec2c486bd06ee234438885858c5e16a2297c8a716060bd4446807d0b0a235c29788d30bbe176446a88d10c922cca297c07d0baa22343ff88c9118611c429788cd08ae11e41bb88531672105c59b86890bd6234410985730c8a1694201850515c12cde20b86f9111a232446188d50ce2190c59b840296731be42ea888d166a23442f588d5137619c43558447081e144459bc4f90e5d2cd610985730b45161603e88a70dd6175444687ff1192230c23887050e2218bc599852f119a115c23c86c706ee16142b288d10426168a297c52f15812cce44687ff11a6177c2ec89bb11a2084c4db82a3050225da581c5d5111a1ffc46488c3098a12cc26688cf119a20cc03e852f11a6177c2ec88d51376234422382130c921ac4355873116052cc620884170b4527b61928323026227b2597c23b06452cb635786b1082e18942014b2b83a6077c2894b198076045a560c4e10dfe0ec45948511151713ec27c84a28cf31b94545452f89d21bfc1d8852f16520f7c56084030aa6112433c8b1909552ca6208840f07ad2c9e32c899295bb16a449a46a78e6a280232ac5330e51077637c86710c0a2c9c32a81dd0ae610a456e46558ce21be439a8b2703ba0fc421383fb0caa1a9a593c05100a617420eec6710e6a07742a9872a964b21d44c5884c930b26142fe85e511092c8e1b7837107ad26164c28876964328cc29b872a963f1fcc2fe880a963b10b4215872a938f0ba44e34b1b826a05ca58cc133017127864f08680962f12bc2598563085614cc29b881b0171258e1fb8962962b10b421386ae8b5316a436585a29627115c24b4b1180e61862587c3f307fa1442586c4170ca610042884b0b886e1a6a584c23d0cfa172a583c0b90cea1aa4356860b081e113a28cc60b0b3d144e28c83f50a25292603a8a48960b15cc56e4b039192223432482a305020a1c3434b018232146c2534aff8ae615d43434afd8c560a3a57dc20b05060a8257cc28303f128e636486cb14712bd622e851d09252ba6382871c95cf1c2438383ee95c3233c25c88c711822354574863715ce10dc21985eb15c22bd43884af78fca1cfc0044af58d761c24383858f0b1a0fbc10487b5070a2bce3f187a695c32b845744af1855a1a52573c8d515d218dc467873d0bd61a4c32c8ae70a8d2bbe07f81c295d7047c0a94ae9919e235439e8ae915d52bb603e827895d712e436485470a36148439488d695d3234436f88cb0972231c4608437086628c43488ae910e22344462860f0dbe232c22b84b9118e23042198a310dbe232c365862f111a084c2d1837708f12ba646886df1196115c37484b9118e23042fc8aa301fe040423c8ae5081618cc574851d15ce0fbc32c87b50d321f8c21b87a7070d2ba639085470a92067421b843d070e070c3d287e70ef92b9e364851b0a421c9446b4ae58d3610dc2038a3095c70f6451483e095c315fc23886e08eaf1f8c3ab4adf88f629ae388830b14d52b7637c86710b912b6e20c851093a30cb44e84ad98832025a4cec99d01492b5e3dd83ee95ab0a3c1a34ad385ea0c6a568c43907910f3e36486cd094e0f3c2564acf8dae174a566c0ff02ad2b2e4e8811902a12b26085810500392b1e03e83dc958b17841bf8ac30b6e16cc116865b12cd2b0e2b6856f12cd2b061d8852f0b9215e42014abf956e2af635e847a9577047408d896a957308144b44ab788fe1c441bb862f0b4d2ad618686c508f52ace08f86f706312ac61d485b6955f)) (q (ReplayFast.packedGroup 6 0x1345af4b63903a2d7a598c2c708e2270c598814507722d8c027804310222014029881d104a1fec3f98b5d103613840b683d901ea2a3a5b1c47116c3270c587851316bf2b2405c4b5d8bf22a8c5ae830b04ad2d762fc8adf05ea28c45518ae5004a03ec185870f08e92b260bd834305060a4c564819896b314bc0a08471138605945988513165605141dc835f06b21ce4199871316b2013c021804d00a6207441287fb0fe6131437582f50bf2065c56f816d103e138440d8a3115460ddc080830b07b61804410822b12e20c6c1298251024602fc1648b5b869e019c3ab879896b314bc2388b2b028205944fd4b5785920b2c5a4c34f1497292c05247638fba1d8a598c40f08a52cb621e82cb0d310596238851316560b8c03c808f01b20d7c1ac840f0e72144427d84fd09f206640b3815b137e2cb40cb414188e20504289816516920b94598804d16aa0b945014b5583ae01ec5a5c33906b12d262c4888b105e03fc4b481fb08f611fc35e83770e2218bc2c5889f0c1616a2598c14102ca11c428982e50dc22cc419c835b06b21ccc0ca819316921fec3f5882901fe1c144b4871103f618bc1544b4985ca11c44fe4b3188e2144c37082e50b12184450180510fd609d4560c0ff03f62ad2501c4710a2616240cb89fd8a26270c50b818d039602e445fc2810685065e07a8197156a11ec0fd86bd13ba0aa2421c1fb12d11b8617281d70dc1170e37288be8b131314266884282cb11c40a089c3161e144c2c4804d00e6279c0b2898114650a26102889e82cb11c42898073161e01344f38b410a22106403c8b2b13860d640b2819902f605f405c8289003916262388b2b0282270c28983b90b8627f43fb888b113a21b437582f5098a2b0444d84570b1211ec1778a3305b603d40bd819908320264288800f0802280a560c89d0dd60bd43fb8471161e144c2708ac11142179c1158adf0636227c08c860b02da03d4082810b12d200744f381fb0aee2d0459885108b131314447868908ae0d7c39988a50e0a16224fec4710282170c595851305ca27f45a4804f0ff61fcc0b680f5032e25a40fd82050552192440f4b4988e22cac17285130dc227ee5878513142e04140c7810b003a279c4fd4a17961e144c5908a17082e1442560c60515812d1e17a8970965b1314259893293fb11c40a08b2b05ca1a241dc84af09c225e41af83590e66059c4fe880510521fec40d870505ea115c2c4c7110d8e18842c449fd88e2144c37089fd0d42285e4e18b0f0a262c8428884190332285c15249fd88e2270c58785131642144420784110dc227f41db83da964313f45a081990126279a4fec64b08321aac0cc867313f92b7655a847b08fe07ec35e845706ee1c44317858b15b9270e1f883f90a2125e637486eb11691b8622589788b872cac239c2eb03bb0ccc1ac414188e2077423981410b7e0b9439b85c186720d6a2dfc2e50e6e2cac1af455f96462cb214fc0d90832023c28b41418e6e2d2417286110282013422387370d5e0a7c5918b2d09fa13e42b1897305820d0a14fc55f06bd05062388737088e0b945a486110d621abc4e186e10c860a7c2df800d001600441088b2d04ea09ec27e84f905860ccc4b980b90ac613740a081ba8b7f111c30886b1082e11c437085c109ba0e942df83da874b0dbc1d245bf8d5e0dc40298b2d076e13ec2df85c31641170659183a507c10a7e20b80a70156078403d868701b2023c14f808d0a2e09d41fe84fb0b8a1704590c9e70db911ce0ee84470e6e11c445288910fee225c44587050dca0bd459084af0966133444d882f1656158c27c853514662cb430886050c1621b4450889f040a159c4b484730d8d2c863728705112e1fdc448888f088e1cdc34483b9109e07644c587110c3a162444d84dd0ac614d4519835e8b13115c51886c708f6102c2c081010c7e0e1c57987d483bb1cdc2c481dd11422c844274589888e1cdc5a48589095e12cc5a58b468b131cdc17284710a861c4c2c48b55156a11ec23f86bd0e22162c4af886496ab1cdc17280f501fe2d4c2ab835e96a7013c02687ef13f21faa5a8c6050ce21aba590c447112e1fdc4488505131619b4590889711222cb435685d50c22182c317886d113e2d3e1028a2c969b06f41af4b47888e155c5a385630a6623aa5a5c4cd08e2029c05887eb16562c5a5a3c2e5088e2d1c4c586a710c12d2622382e508562c5442e861103b20d8c2b184e906712d1e33686430d59155e2ab8973168b19d43954b07850e257c537c34305a60b8c4fe4a1b81720b4c1af473f81fe2a8a2c4c2e50c92182c3588b151386112c289881d12862c1c0e5835e8a5f22342978871114e0cd42c485f311a217e446a86490bce234c2ea82f50ffe2324461847114361cfc27d84fd09f229bc10b8b3f8ffe230c4f44a6f8ae61bac2d485a106ee1b2451888cd14be0ec410f84ad02320c6a518c457096611e250dc52f10e2229c19a85890be623442f388d30ae622342fc88d50c92175437587ff0822103c598859f041e1b2450d86710ce6235c1228a5f0b9e23341d384570966214c28684930a42233a50dc6ab0b960b54122473f8ae619242888403088e19ac35582d50e7e005c12285cb0d921684148862c8e7f19245378395003a0a143164589911a2324461858901ea03fc42988330e7e2b7c4678a1b0a1a) (ReplayFast.packedGroup 6 0x109c2148921107a133407f847b08fe1af422b83770e22245431b84dd1236183c1eb426f83b20f3c4af83590ac212ac1b78371164609bc1ec44ab93160a1c1a1833f0322279c10882a0879f07642ae835e82bf050423a815f1116228c42782f5112e1fdc44884e908e22cac0a2898b079e0b1c4d2886d0bf2272c11588a109561c1445287350df219dc39344ab8bf2223c3fa83b90e2218dc44f8b5b0955272e18d82550232015459849a5912e1fdc44884e905ae0ba4199807d017226941ae81330ac2226c4e58ae2879f11c459583cf0e0a22942a9c73506bd0f3e2388b2b05ea077443685f9111e1fd40a283b90e2218bc31b889f079e12ae5ae889a879f225c448898b0aea1fdc2748b5b063604641af89e90aaa0f3c0b6415f82be11d64bc86a70b85057e25582e313e211c44b18141028a2cac27482dd16c60b4c23a855302be21422a9c735162e154c4f0872a82bf12cc434886b02be1fbc05c415f90c213a42a18535109a057c430813316a511d64f88141028a11c459584e909560b745b182e305a60ee443487ef10a21fb442a884d017217e4504886b0e0a1c4431b847510c204cc29a8b5396a612924f8c141028a11c459584e909560b744f88b638772203c46f8921116221ec5aa82f50bf21cd449287050e2218dc48d8a4d122a2d762598474949b10a421584a502320c6c10f822b14be24724f8c14109560b7416982e309d211c45958145077227c405c8ac906e222ac5048b5d096623ac09985350949282639a8a4d141127c640389f096bb0bd452e814501722b240bd837306ca0dc447d88f710ea0d0c38285f905220a54388863711de11d451188eb0d9214d42514b558856109c2b144ab895611c4595814106b20d7c19987350ac215545ae8851096611c4501896310d221ac38282f509d2150c388863702be2c944308b5510c92d762388a0312c613a40a283b910d221443f68855164a21ac17a85f90e0a1c4431b886508ea21845aacb53094a04640b1831b07be08ac300886696a70e9c1d8886713f308ac32f85b8895705142558807102627c65a9898b031e0a1c1a143cf894a0f3c1e883cd0b3d11d617a847493970ddc51844ab88e22cac282895f0ac22d541ac83330aaa1cd4274814113f212cc5b189f108522484458887b124a245417a87050e2218dc48d84a502c6056c4e544a5894a1b4c25549f196ba042c4f84b6386de0dcc1b888eb07b2058c25249f9832e27e445588b116b927e60cb84e905ea2d8c214892110f624942fc87050e2218dc48d89cb00aa058c4fc837707ae180448e822b0cbe094c2da830b0d8211ea4fcc429146211e448a84550949272e27489f913960464300831b045624725b1c2f514ba065c274814507722d645ae836f06e60d941b888fb164621d41ec87050baa058c38884a50c6e23ac23aca311546040407d830b08e92d76274898b050e0d0c19f819102f605f44f382a10062291c01f89f907b20f840a183b10c292d6647b894f13161c141438711068618bc0c882a496ab01e414f4b3b855218a41504b0d8dfe0ec42554a0387e20fe428b41658a5e05041dc81650b12280c44788951116228c41780ff12d211ec23f86bd08b200ac388858b0c661ec631d87b107dd280e2c48a030d6e1bac4188ae581fe11ea501c4711386144c1dc8b0d1676072c50182c705ba0b4c57280b894072cec0de8b0d0b120ee450187eb16aa1fcc07f8acd15ca093c55a4b3b961a1624238851313862c3c1dc8b59058e0b74169838715cb16244088805103a20943f587f301fe17e455a847b08fe00ac0fe845b0ff60bd452e8adf16762b921c3c0b902f60d0c1a08291052a0a4c36c86cf13ce066400f803d01ea169c55a847b08fe1af41b584590e22162c205894712320e1c31987410f452d6658683590672280c5aac04d00a2207441287fb136e207c2f58ade961b11c4289858903ae0b8c0478b55032e066406c84fd081e14420b2c47113862c3c289852f02820ee40a28b2b02ca1fd444788950fee222c44e88a30dd60bd42628b0d058e2d645b1886d05e217e45ae82b915be226c1a1889f09c22d6c0c7831b04aa2d9e08c8b6580aa05b25b1c2d7066601f405c835d02f61ce41a1834113d21b54182816b15fa06e43974b59858e227437582f5098a11c428987f7112a223c3fa8b2b028a2c3c1dc807905d221b42fc8b5d15be226c44f84e116b60c6c08c8b3193d205b2586c89d11461bac17a84710a262c343fb88950fea2cac0a28b0f06be0d6439c83330e2621b42fc8adf113e27a45ac8b3109c22d6c18b831b0232069c0b6805516ae0952598c89d0bf22b7c44f8713098a1bac17a87f7112a223c3fa84711386144c1dc889b14622a8c5ae837702020c2c16482cb1662228437c85730c02167c3678b41068205ec05c853f0cfa1cba5acc4710a262c3c3fb889d0dd627a42fc8adf113e0bd40a2807916b213840b6811906362d6e10f822b14be22824f4c18f021627a25acc0a9015602ec44e85f915be227c38984c50dd60bd444a888f0fea11c44e183b9113628c45518b5d06ee040418582c91662228437c85730c02167c2d486cf16820cfc29f81ef15fa1cba598c22b12e20c6c129812316b50596238852f1656270c5878513028205945ac82dd05a62cc437587fb16bd2cc623889c3161e144c5b184c51662))) (q (q (ReplayFast.packedGroup 6 0x180c05283c900c621b23c8c4711656144c44e87f713860bac519886d02f604cc0af81bb01ea13e456d819888eb2294238888d1656077443684750e720d7a23ac8930bfa13ec44e86eb03261c14388862f08e222345958145032a227c17a868902be03d407d830b08ea1e4445085730bfe16a42cf86cf16820cfc28881ef07ee103c14782c10d551e463c8897088eb2c3c2898411074200e428884fd0331064e22b8a310a4211d20afc5fd0c5e065444f86eb112a223c3fa896908f611fc0fd820303fa1b0422d845906ee0de400485a90e9e17fc3d088a10f7608ac2da861f07dd04de0eb819313f904ae0af86eb028222b435b813709f611ec07f88310ff611c428989c3161e2cac4f48b210a22105c20c819902f605f423c837d1172291c557812a8a5f14bc052452d956a11ec10181fd08b61164004852d0e9e1e843e6479186960d243c847b181f61c44319830b07de1ed43d987e30fce1d1c3be800915de088c031825288eb151c1dd8492832b17c456f415f828213ec09b847113862c3c289815f05ca0b740ca84f1067211d40278053103a202c3f5882501fe10dc55185470c37206c28d84a488eb11c427882e305a60b7417284fb0172072c0bd835d06860e1c39c829105260d040cc86d90d9e1b5436d80f5157e11fc30d837d15ba2114441853d094e0464538419585ba0b9416384fb08e22cac23a805100a6207440587fb104a2c7c0ca8437103e151c34c851b0cb21ec44ce88210cbe20a437d872e933b15cc37f85d28f63013402784fb08e2206c2758aa30ea303d40b6447588e22cac17182d316c1057e0a084fb026e11c44e1815f09e211d40278053015e1fac07f847b08aa115c40d84a5095213e437d854088eb11c42898197161e27f40eb808f06b22c840cc83390a2205f457d841714ea084400e415f826e050427d847502be1fea27dc4c9098a24120afc2f508e22cac289819714ba057c1998475009e2044402804d00a6202c3f9816d09d61d4435d86bd08f611e408080fb06f22b9c27d87b50a221f8c20b841914ea1d1c15281fb001209f411181ea8ea311d40af8333103a065440f84711656144c0cb804f009a05b427587f3163e202c029881105ea2974388862f0ea2209421b8a9f0a8e068428d835f09f61ce428886fb14ea1cbc0fd8659156a1a6416482cb014a14bc577477b8cb2174a3a8c4891016014c02782f508e22cac0a28513161e1a241af873310521d442ff882112e20d2c1a484fb0a2229d40fd8ab501f61e4227dc4fb09f22d0436a84ac8ea31224405805300a2002c17a84710ea20d2c1a4877b03f62ad407d8791104215cc505479194ba08ac18d8a5704a2018c09382cf0ee61f743c8477b94ea0e842d4475180a601444b8871b104219642b985cc88eb11c4289819716562c3c4fd8b21011e14440cc840f02fa0a7c0358417003a0a0c152419595be17cc2f8887682bf11c45958358826f05043fe88c1118e1ffc45388c5119e13240af883301fe2a4c4b4847b08fe23440fd84550d7a1b0422b845906ee0de41bf8711119a18bc2d485d5026e0b1c0ca887100ca29c40fe8acd04aa07041138aba832b175437588c711821ff44dd8603153e18cc46981bf03820fbc4ab899c826f11c428989c3161e065c15482a3011e064404982810506279c00e80b9026e03ca0afc8cf09921bac17a88c711821ff4238851313862c3c0af88d50e7a17dc21b8a9f15be151c0de88d10a360654163869b0d3218cc31d865908ea21c439588d70a3e148432f871707de233446983170f6a1bfc2b9821f04461f8c53487470fa20dfc004857108b61c143634685814a070c297c75d0fca1dea23ac7ff05a20b7c5af419588e2144c3ff8b0f032e06540958217148e05f459f41958a261ffc587841716421442095c51313862c3c53a82a905461444047819101260a0414184fb13ce007409580b882bf11c428987ff13862c3c0af82e705aa02e40e48ac882bf11c428988cf09921ffc4e1819702be21c42fe8adf11a219240ca86490a261ffc5878a17011e05960cc82a902fa291a0afc8cf08e2144c264819702be059435e847906ee0df4468826f8c92084c2d441658a261ffc4e187110c5e05940cac19503a2072450782a482cb144c3ff8b0f142e2c8403b8511081e0a7a0afc5d50c1a2b7c4684141877214bc0a0816502be11d4137888f112a224444b88a3105e133407f86851316187455a847b08fe1af422c802b0e2218dc3d8426f84de2694342c685105621a43f6885510b6213407f8ab508f6080c0fe86bd08b6116400487110e9e18cc31d8750934b13344154685905621a407f8ab508f611fc0fd86bd06ee1c443178637134a2192137c47104de22ac3fd88b1106212ae4c584cd01fe2ad44f889ca84df09bc16e82d309562c5c027880700a2014c3f587f31316133407f8aa312d2206c10284dd103e0a1c25285750c8a297c31685330d092c5e16e84ab15c711c44f84a4d8e0a2ad423d847f0e2200ac0fe845b08b218ec4b344ab907a12ac26680ff09ba2a8c48a49f185c60b4c0ec80b902f60d0c14382931316066400c8011022909be137880710261fac4c584cd13c303fc55a89cb850e11ec0fd82a30d7a2772137c1d904de2d2a255c2f5107a21ec26680ff0e7e25a448a8205149a246a137c4ab04dd269630785a88957) (ReplayFast.packedGroup 6 0x11ec23f81fb0d7a0ddc1be871110ca18bc2d4837910d20b9425582a3050225ca1bcc0ff156a07ec23f837706fa219431785a90baa0de423d845908b61b04015885b10aa1fb42388a0312c60bd437586330b7e0fbc59287b50f66180c3f187e710ce1d1c3cb8957158a00241de822d159a054c18b85b5033a197c1a744ab8e6e183423bc33906c50e1e238838711fe20e440588db09550e1e17a86eb099229741c3842b085220f407f8ab508f611fc0fd84550d7a115c22d845906ee0df43888915123618bc2d48477023212b436886c9157d11de1be891b06f2237c20e84c90dd629c40a9887b077a18343018921158a24721c3c6eb05ea132452e8471070e0b744f887f3100e204440287eb131603fc30e847f06f216fa1c3c4c9070e201c3f589e113150e1e2648387106e03fc4b4847b08fe07ec35e837d0e2223bc3178a2305521b3c0c88340870f262c29684fb0e6a2c1a0cbc1930256050446188c90ffe231441984c901fe214c4c58ab5050e11ec0fd8b3d0d7a27741534193825605040c98197115a11c4595885111621fec455838703ab22c4455898b0ff60a1c59e852d054218bc321864503f622f42f688b8832f064c0958141032e13242388b2b10b2132446d880b11fe07541c3c2d305c62d7a0eac4c911fe236c4c5880b050e2cf429682a10c5e190c32281fb1216241c2f5896908ee164a0cbc47103262cac0958141032e23fc40588db10b20754485855105a60b8c1c3455191fe236c4c5880b050e2cf429682a10c5e19140fd8711120e1aec2f5858e832f064c0958141032d0f3e0b684a500aa0e9c12b869107910a5e18c871b02321a343d3419788e22cac0ea8297009e201c409804d0fde20944c5861d050e065c16382dd0fe60f3c414873506860cfc0c786d502da154439443cf8bee01344028811009e1bac17a8a5d028a1c1438881250c76206c2df84df0ea1065e3f7804d009e11c45958197079e05b214bc1d508e22cac14b8a0310d21e44435873506be0b4c17183fe8f2317dc375885b10aa11c450182f514ba2cac0a287050e2218cc31d8791058e0b7416982e3109a02e429485bf10c203d418584df02661e9e5b282568f23051437584711406215442d87050e2218cc31d863710ca18bc42b82f514ba2cac1af83590ac215742aa8333109a14a443085bf06161e443d3841915b2145c10b803916821b6436785a68f4f0a941548281148e02e40c1812f03751e4642b8791083202345a185168f23215c15480d9148e01540b1846d14ae129c37f88668b7f2ad423d820303fa116c22c89668a5317dc37582f514ba049416482cb0d1a1c641bfc5290a4e267a14bc1d508e22cac14b82d305c60dfc39a8b1d07ff1cd45048a1a86ff0a5c16e82c703aa1bac17a814507fe10b4215841d0852237c490892510f617dc38287110c6e246c092891509be129408c831b043e08ac4ce891c824b1bac17a8a5d08ae28c4551837f01f60c2c12b825100c60ef411384970246049405243ff85c60b4c16e8471165613ec05c817b15920d0c1b783ff00360dc447b88fb05220a4c34182450e0a066438880f50c6e2a8c47788eb0b52267430c429788e22cac2a9819703aa11c4595829711c6248449287050e2218bc31b891b02ca06443d342978dd6065c28281d505ea29742388b2b09f6257c1ac8b590ac215742aa83330bee14b41ba836f07fe006c1b8887511f61c14388863711de16fc0c8834305020a5c34182450b52288c30c86c90ba516fe31d86330e0a23841b8836508e2066415282a902f60a040fd80b9156a0a7c08080fb00aa058c1298257094a088c34688eb00121c6429389648a5b262c1438b3d054913ee31787110d7a1c1423c88fb06fa262c322894883ab11c42df41958e6e0d7a0c9c12b0282230c46487ff118a214c4c581d5050e2cf40c982a70c5e190c322871111aa234435d85f71501064e26487ff118607ec55a80f5033205f452388d10be20df40afcb0308f104ae0a08471161e270c27d812b111a222c44e8893032a227c0c984f1105e03fc4b4847b08fe07ec22a86bd08ae0ddc388889b0c5e16a429686fb0f2221b40328a7102be046445184a9074e29923c8c8930fee183430188a3076a10dc251875f8a36151a296c4fb113a222c41780ff08fe0ddc375896903f6224c0ca889f08f61af4388862f0b52116422d86c1114a11d4436833900ca057c5668739037a0d7223ac5d506f2225444787f50c1a180c45188a1158a197c2da83bd0e360c4c0a9419388e2144c446889d09f6224c3fb8895111e1fd44e1814503261c4c3af82c70f2221b42fe87b1114610dc54f85470d32068428d84750cb21cbc37d852d11351ec616d8733146605ec1a183410daa0c1457e87268f230b1c16b82e9137602e42fb843702f6151c34c83410a36196436a872e8ebf223438984711656051444a888f0fea0d7c1ac87330666228c43685f7086e2a7c2a381a10a3611d4296889b0df61cbc32c869905920b2c342452d8202068421b85f7146214741bc87b10e1e2b9c34d87b305961f9c3be81c288eb2a8c296419389f622744498195113e0bd43758895111e1fd444688a50e0a1c440c9889b08ea0b1c3c888a30bee10dc54f863b0c66151c34c81a10a3e196432f87170cc60fbc45083170f6615cc37f821f0fce174c2e5875f074e)) (q (ReplayFast.packedGroup 6 0x1ccc1af47b58dfa1cba3d9c71b0d2a0b2438c869503560b2c3d8ca4b06991e9e08f831a8f231b4436485a68ea314ac1f7899b0f911d0e3a180088e9f031c3c647478cbe1c6a3a2c22b04a51cfe1b686c68e5b17cc2fc89468bdb03d44b445bf850a0a8a2d1c1a10a8d14a628d872e8a2f0df41e14513898a2ad20fcc57703f112ae2c786c306190ffe599847a879f05f41a042d585ce0b5405c43518232087c18d429f85060cfa0cac28503f104961f786670f661f9c3ec40fb81f60494446884f112e1fdc448829f032a20bc26680ff032607ec17f851707fd06561a8829f06a60d5c16388970fee224444a888f0fea065443683ff13161cd439b855d0c3a229445185f9148218ec1e78a550b7e063c259816f026a226a1ffc29f06a20d4c23883ff0e721bf417f8b4106460cfc28882bb03ea0fdc14743ff8fee225c4fb8a32832b0ba416b8195017204140858131139d0a7e1a888970fee224444a888f0fea0a7c41784cd01fe0bfc5a083ff10da12ac4c587350e6e18744528a4d114512ae4178193040a227c0fd80ff099a225c3fb8891112a223c3fa84710a22101420884170b522a8c44d87030b7e11ec38384550d6e1c44319861f11461ccc30585ff114a13c41da87190a36128a1ffc32d06b206f40eb81cb159602e21a8c89707fe0d44436832d05d20b5c1ae81cb09550d461ff8351105e133407f88970fee22440c981fb05fe2d042898517931629540c7819102f605f419f82b9051a02e400e80d3151e0102289c82f0326081444f81fb01fe133444b87f71122225444787f508e214442028411082e16a4551889b0e0616fc23d870708aa1c4431988a31466182c2ff813b15310ffe1af818d14a90d462388b2b04d70cbc1ae4195865e0ba416b80b9026205ac038825f13220c82092c0fb024a09ac29484710a260b4c1718a03032a073c1a884aa85371c0c09d8324832b11c42898a030a520b4c171829b05ca0b7417f8b410a2e10140ca838707fe21aa0cac4711406258c28987ed10aa216c4348b251056133407f819514810a6e23885130a520b741698b2b05c6280c197829b017204c4197829b05fe0d741a08325064215740c18701048e05bc00781168aa313e4394452d882e10641524529853e11c417f8b410a2e105c20c82a903f620ac0c9c4cd03250e1e027805110521bf4195429f88e22cac19783588537004c027800b009a045c0b5426b90a6049607d8125070e076414d82e505ba0b1c14f842d124221ec294826b0e6a2762294c5f911be203c214841d08560cbc1ae87350aba2494520863b0c660f3c2df84b3122a13ee09a84a4879f03d41858a9702e90a7e1e78807053d0f3e14d83cf065e2b8a1e7c1d905360b4c171847106ba15742aa84ab015e0f3c4f844ab817211d617f804f00a20c821e7c1310376063c0b7429b83b2257c1ac87350e6e0cb4197829b04d7107440788df1242249441e887b099a03fc1358a40853714141e784cd01fe2ad40fd8475052e0a6c403898a853706440fd8297143a0d0c4c58b250536081451188ee88eb0aa4150862f14a6290447d43cf906e0a7a1c3c0fb024a2324461829f93160a5e17f8b38828319b4393412581f605040928297009e014440e84c505fe0c84195832f0e061fac39f881a852f0b8c23889c302cb0bfc4ff412582ca1a240a080fb024a014402782ff06561bf452a8739031a0d7a092c141024a03ea135c63b032b18cc2df4165828203ec23882ff1682144420b8165009e014440e882506421314172832f14ea2b043f5419381fe2ad20b2c47105fe270c09282e313fd04de1028946824b11c417f8b410a22105c53a81fb026e0d64196832f0b12049407a8ab4824b04dc2888419082e0a9453a81ef081e2c3c4fe8165024a086a0a0c47101f61ffc17f89c3161e0cfc1a089ff16820a0c529818d031e06440be8511003a104420781250522034c0204125824a0aa2095c6490b510496018829e81f7064c42781410326224c44588971122223409584710a1a07644c5861d032a17dc09287350aba155445287050e2218bc31b863b113e15d407d8359058e09ac07a80ff061620bc0ba805504ae21b4136826500e20e842d1426b9126132444b87f71122225444787f5156a11ec23f8aa30b7e07ec22a8377113621b455b85a30d92180c1da84a281f7227c31786eb099217dc17a8895111e1fd413580f5020203ec07f830b105e0ccc436852911360f3c08c831b044608ac004874f0f421eec3e983ef0ae21164363426b912a223c3fa8ab508f611fc2df81fb0d82116c22c837710da168c1998475105d049637584c90bee187417a8895111e1fd41c388a50e0a1c4431786370c76227c2ba835f06ba0b1c13580f5020203ec07f830b105e0ccc436812504a2095c44d8223044e018c26f8009052e1d0c1a5874484d7225444787f5156a11fc2df81fb06ee21b413585a2870f132444a888f06be0d741638a0111362a8c07f882f0666049443643798c4a18a40cb8726832b064c446812b11461cdc44b81d90282224c264888b0fee22544478195058e28cc4dd817b10da0d741a085fd06721b5436d8145024a226c26f872c83ab1ec41af41978daa0cfa0c9c12b028211c40c9819706f222b43fd88b110a227c40ea4379832605040958197070e11c450189a5105621643f780ff156a) (ReplayFast.packedGroup 6 0x2e0e02c820704ad2e0612b81e704a9238648888e096ff248400d801100320072390c6e90e412df6163835e96f708141864b7986960d2455544ab840a12aa5bbc1ff0b1d2dd60df8b73834e05425b8c251004609525b7c14f04ad2db6032825296d7107c212869896d3101c23f4b6586e60dd436e4b63883e108c2a64b618592019421b8255056a1a625afc0590056095a23ec36b06ce11f23e4c7c902512d76555845b0e8514be0cf81a10e39071e29781c696b7109421187188e7f0dac39f4b5990f62d6231cc63915352d66008801b00321f3a5a9c51b1687197c3768718967f18c42b4858e8a330e3428c4b3d871a18042cf48e18022238259ac1bf02a12cce10f8b3182320caa56cc8c915b12b160088ac4964b011c0228152962b2c542544b238d7e0c32590c5670bba163a58bc8b10036004400c8816962b04ec2a084a2961f17242e782c30d052c2615e8680960f0df42c84b038cb21a5257fc3a7078527d637789f48e8f1bb43a34afd8e961eb41d64afb8dea08ac2ee8ae78ace16da54ac37d15292b8e28f8525133d2b7e02f81c102ad2b7603285fb04ad2b3e56784ac95b701641294ac980222b2222dc45b08f52b6600d80190022200a566c997094d2b2e219899e9593006400d87ca958f01945324ac5803600643f14ac380ca134453248e18036238255dc22715752b0628d85489577088c5054ab7884225ec1d744138b4a168420983a0956b02a41784aa78df219dc2e44a9f927a17cc4404143836a03ac0a14a998cee15e43164a9786ca1f0c4b54a81865e07741ac82d3155e04c419041dd85ba0772534c39d007e193c154432185fe0c841928701067e0a0c1234a67860e2ce400c4a53922e134c41e43cf860e0f3a51aca35122d293647f84cf122d292e0738340948f20dc26087e69487212c2698942946b12e448a4989946a262441c4a35897a13544204a2d89a6133c41c4a2b894a129c37f83b494531b7c2ba86dc944b0c1c18283fc944701e422580d8943b041c5534a1b8302295217bc2f705f21d2250bc18514a9283e368832a810f0e7436f85a913c2010436b808707aa121a506c6d506811d3628f852115ae1d343b089610ad61b1a4f0c6df0b4d25de18389aa91f7220c31b888691ef02e4479c17b0685174627e85d111df0c141a248ed82ea05ac26d814291d7213410288648ba30ff44738307068917362e686d10ba1239e0c383fc91c7244414182870022238600c87ee91b70a0414187c50171025e01c809691870a9415086430c92006c008821a91572324143801111920a0c14380191005075639981d490eb133c54f401d904a007242bc81d10e920de3f58836902f1fec42b48038ffe200a3f7c81711cd1f9e40d87e68fcb20843f247e38fde1f8a3eec81f0fb91f4641487d08f9f1fcc3e747cb8fee1f2a3e3c80b0f8d224621489e08807204c20147c390221f0a3d0c0430f410dc6029837086cb20141b2480780a225da1dbc429076d0ece21483b2876b10a41da47c590261f121d7c421075d0eb621083ac875710841d543af86d20eba1d6c36907590eae1b483aa8807201c201401b8036100a008c0110805006600c8402803b23dc00e487591da007241bc8370039215e455801c9007230c00e47e791d600723f2c8f300391f8e42b801c8fbb23bc00e47d191f600723e7c87500391f2e448801c8f8f236c00e47c591c600723e1c8e100391e86401801c87fb0ff400e437186e200721b2c36500390dce1b9801c87e70fcc00e436f86de00721bac37500391e7e3d0879e8f2b1e843ca47898f421e223c1c7a10f051dd63d087748eb31e843ac43ef8f960fba052c7cb014900263ee80088ae31f8c2b844638fc6118a3c2c7e30f091dc63f187708edb1f8c3b647ad8fc61eb23dcc7e70f711eee3f38a0c8e871f9c3a147a58fce1e923b5c7e70ed51d763f2875c8ae31f442b847b98f9e15c2231c7c308c51d963e384628ec31f1423143ef8f720fba052c76501491d763ae80a48e971d8405240098e9600220eac7bb03a927b619889ec8abf2c542af4a0b808e2aea504c2ff067d280e0088a668aaf1cdc2ab4125884a04924ffc36d158527f62598aa293f710b451249ad86ea26b24c1c045130527de2668acc92af1bd44ab47bb85ca1eea4f8c6f9161127ae3018b3493d3139c51a49e78bb228b24f0c3711451273e17f8a18939b18344f549cb865a2732118c049046108ce024823288c70dac231457186da15c2220c41f0881199e21286668cd31094334452b884614aa1c4c36707110e161b3838480d301140344067808a019a1d7c04b075d0eb602583ac8757012c1d5443f883e10fa094c0470251049e0238126934b10b457f499d8dbe290a1d0c36f0741020e026808280ff013403f4081809a0202043c04d010d11462138450889f109c2274453884e114a226c427089904fe027813e8287013c0a1413d809e04f24bbc2bf12ed091e02882468d0310b4340424580a20912124c051049115062158540873f0dbc1cf43a386de0e8a33fc42d0cfd1a0e21686828a7f10ac29f43b786e20eda1d9c37107651a1e2168686876b0dc41da4085809a02124cdc2c115f9265e0278996932310bc34c498b8e660d824b9c65f12cb159c2da4963895a24523ecc6ff076217223e9c3b1158d1d8e3b180a48f930024515876e8f77)))) (q (q (q (ReplayFast.packedGroup 6 0x26825b1cb63189d12c62588bb294d300e45344b07808a2c1a64bc4d115a1321e1b38c969597107c56549558dee25524b5c04912d52fce37b8bf286ff108c1bf4b618bf62d825bac4d316e92a5e3d08a9695c7108c5714bfb8de62fea4dec32d13792f4e2118bd2987f0cb46434b4f8bc62d3a5e6c5ff187d1e8e1b387a297030dac5e64b1590b62e02524c7031629280e5248a02945f13845174c638c06318a632c32d18c930461648c10988b192c6224c418c0231022dfc6450b7d32263078c8899871ccc63d4cc18dfa2cba392c6fb0e492a862b98aa0967b15cc59e45198c8e1462390c4b30e412ade0258ab6943b11b450e4a9d8e062a7264dc7031935311e3028c46954f15e45534ac9912e2b2204bc415012d22460298890876f014c1db43b580a60ed22dfc20f0b7d32fe36486d1007200dc2d34cb1924a00446584c2783ea091a583c05f00b2309a2edc5670bb62c1a209c6c90da2104a65ec0d1010532ee14383449973035403f4cb78722121a65ac4370bc20f0a659c3a912190e061c082090b2132c6492801b00321f42657c08d001a00c4148834101b206340c44cad8bc20ea45fdcbfb092d32ae36886c90b4132a611f870117c1329e17f8322994b1c0c63749bd8e0208fc3048ca513792f4e290851f17a529263078a48994b1b643688aa49947183c2cf4be18c062f824b7c5650d8225bc2d24c65939608ec16b8c65006209ca1d9c05307653196055808113950a6e14d80b884ef3194040827699430bfc5974c9f98de0c9264ec35b06ba0b5c62146ef8bc2197c3774ae78bb62b9a64dc46d027212b2558c5db0ace2ac264cc4390795325e1bd838112cd3256382871899270c0c09f4c91939215d428785070021323e243841107450c9e0278051064d3236139803104f1322e16f806d042209ea644c075072a0f6a637c0eb18dd321e17f8325064608ec63f82e9017206d452a4c858cbe2ef2641c21504f53206382874698ff310c1ac4c7d87620f7263dc6750e4d31d631b8c7498f31bc45bc8aab18ef149438e4c758ace175c2c749738dda25ca639c07d04f531c603d827a98df06d409f4c6d81fa016c0ab4c6b860209041934c6980660e92633c30106e1319613980d304ed2a761818a9c98c715cc10a820d06e2173a562c85d15891bbe1d486ef0a4216cc35d871898c30194268815698bf00640088112849b093418d4c5d8e660d6a62dc20505f203dc186476195361d8438586c6974f10dc2a345698ad22e9a62cc65f0b69315e09689b498ab04d438184db13312bde37c8c5492db1c044b647a395ee1e8c1c24c558cfa1c9a5e1c3b11785314e198813102e531462c8858f08160e12627c2af0a9e152406381ab0e95313615882ad0b69312e1e583c5097a0eba624c2010e91310e0eb8c42988f19ac2bc87d8988b0b8453a4c43839602e2620c57314be2eec3ec4c3f8ae6192410989eb0b420aa461ec0390dbe10541d04c3b817e030434d4a4f83a6293a582c5ff16092f2e1d88bca8e4b14cc3988724942b1b7c50a4c398ce21be43934c37818202f42a64ba99752124a61ac2e10d5130ce07e80f70e8530c617a8ab2985f047c0aa819f156530b60e0815492d7089c111896a849b09340a94c2b837204f2614c1fb0b492ec607f8bb0984b1bd408f84bf07523092613cbc71555309618d86c5092d308e27c854098432f1c18d4c1f83a604340b74c1d8da6121a60dc1bd06b12d3e31b8b4e9833302c2c64c17840a164a608c5e31821305621b85e11425304e22a847a9823198434c4c0f8bc20ea41e44c0d8bae1bb432f8aa892e7175c4b94c0b8d761c42604c06505ea1bd41158a570636080c0fe8a0a980f0ddc2c64c05886e1532601c51b0a9930061d485b897df2fbc2cf4bff8e162ffa31cc457092518c6318863897ff1c344cf4bfd823212925fdc6c10b652fe60878487006605c25fbc70d0e312fd61c98a36959710f45654bf3823e12ec55986c509292c861028b2097e30e9c24c4bef807e0e825f6c3a90b652fae4b087a897d310dc2fd869886c70ba41b14be784561e9a5f2c39d007616a25f1c20f042e25725f0c5730b9d2f7e273848697bb0c6c18b8009034e1dcc0934bdb8e862f663d583aa851f0afc1474bd784120c32176c305053d0a3e0fa828e85b30bb416c4bd585fe0c925e9c3ab0f5a2a6a4bdc5b50b6608a44bd83aa97a3111c1f041f783ee09125e7c6bf0e3525b61978323064a090c4b64bcd88ba117c4b34bcb8e0604d44cc4bc986020c0c1b74bc785f60bf43a14bc58dbe0e445e085a4978714cc4c34bc18d961b5c2434bbf8cf61c9a5dec6ef0a421c625ddc2c304892ee609c846d13bd12d625a8aa2976f10f45dac1c10a9d188e31186c693431a6c34a843d086626825d9c4570dde148423d8495028e15225d8c4c708f52ebe366859e92fb0b8c4be4bad833a06a42a44bab856a0ac41284ba98d8216da5d3ca9b0ad61d225c0c7ed10aa267a3c9caab014a1d0c3c982cf17012e960528ba38f260b3a3ebc63f07de1f5a5d0c0c302ad2e7e0df811d02a92e7626a89009737197438d4b9986b20a6c5574b9780ca0f225cac63b0e212e4e20f8b918846151a0a4c14904a52e3e52e87f8971b107c212869296ef15ac5bb4b8b8c5e2a3c2d34b898ae618042d04a118dfe28425c3c31715760c625c2c5770b4d) (ReplayFast.packedGroup 6 0x203c20e85b30d8e2f3427a8b810ea12a460ff8637123618bc12586890da21b243c88cab0c320e4448884cd01fe2e2a4c4c1ff112e18dc48d862f107a17e449286e50496237c20e8b0f0d921c043c886ff171222c41bb8915131223fc08f806502a605541e580fd01ee031417a8a91069625ac18d4b0f83fe18dc48d85730b5618cc31d85f9124a1c14372868911be203c21483fb085a174c587821f0c0223fc26a806504aa0b2c164868d0d221c6c38c83c903560dfc55b4c79907a33dc5f3c42b085a1ed445886eb05ea1cbc37d86f9122a2f9c48e4b89816e2e24300820f048a195a60dc323194a0ca251ac32f03a60d62490ca350df624820f5c56b03d52e9621480b7085a1b6418282450ba52b3e0fa824495232b3c559891494a7046424c4a4d840a095a0ffc1ff112d248648b8429085629320ffc92103fe33d4213842d0d560b944644a4d895e28d4262898712210d160c8834493a71aec2da47578e062a42351c217041e1f1227dc2a90126236a22dc0670eae1d2a184c4fb14a507fe2ea8cf51242109c21688c903fe21ec30686070c220bac48d891d11fe1ab43998737124a245c526856710f623241fc83fb07e2116c1848381112e2b144e986a3160f084466d49d38dce237c40780db13a60c3410087430e0a203c20e8a410c7a18d43a68ae919b215242a3819f018a2aaa4e9c42908560bd4458832d1936306a351c813016a02b43e288db04160a8a184c7050ace1b9c46f880f083a290431e863507020c2418586c71362037c3a68ae919b215242a3819f018a0eec68c8b790b6e08b43a1445b86fa2a4c18589b083ff232467a8921084e10b40ff8d0f122d07fe22d86a311621bac4e98d11107a1a8c45885d511921bac4908cf9124a1c142a18a53160e0474407841d069207fc129825100be2e920ffc5d51242232467c89250e0a2c1c1a4811d18f207fc1858ade83ff046c08e85d51242237c407841d141607fc3c9891b00ca182c47f4c79901e10740138b7115be2e92583c8df101e107418d831514d20d241a58c79160e2f1c129802702a5344649086a31162344448a86eb085210ac17a831b0232129426d8d149a23232467c89250e0a175437589f506920bd418d8d11123a1bdc47f860b1236159c363848f891e16da688c1450baa1bac2ff8605123623fc07d8705101e107417a8ab91a0a0c6c02e806301ba31e43b5810288b7248446486a31162150c2ea8cf9124a1c1437588df101e088c115891d0bfe181448d88ff149a2ae422d883d01f62444688891513ea148418984950d82117c1c087689a2310a421586ff198b136c4c3445b9572089c115822311be203c20e806518b603f45cf896112d6116c3d78cc515a12b3e214842b085a25c418b8319123a087c08c8ace8d472324490830f0d4620f467f8d11122e344c48a86e919f224942908d0319c6336468b80f70a42175446f880f1a3a026c02f81c1069a15343cc80c71992095a68ec5211a32346e0df85489a33203c20e87b09a2f203c20e8adf16ea1ec2689c5d511921a8c41e8d11122e344c68ac0fb1221344e3818cff11be203c214841d085611944c384ad09b2046447f806514e229a40aa81bf01ee03f43c9830b04ae0ab41294cff885210ac25784c1099a33fa688c921084e33d42168d0e8d4733d44908427085a1a8c687c7371a1d1a8e67a8921084e10b43518d0f8d5a0b9444b46a389f6245c19786a30e6624946868c1b98362452686c32f0e06342e09a8bd49837148460d854889f710a421584af09f5342650089149a0f18bc5204b55895e130451a8b55107913ee27d8a3496ab077c5aa4d05840a094a67cc733163933d63178cf519f1340e215842d0e0a1ed44924d0191920cb41ad4cff922a2444381898699eb18bc67a892099fb1ed44584cfb894a245267ccb1d19ed0bf617e811b063533d667a8cf79482249267ac73311912b3e37f8ace99e710dc349431d8e5a221a18ac31d0d720c52678c0fb119533be43e85f3125533b607f83fe99d71b0c35a831696032c0438e4ce98c6e290257cc23915f1339e15282a10c5e07ec2c74137826e221a672c7110d761c142c789488f6f083c32687b699c71c144fa48838c8a220a461c2a50c96230a441c64d0035175e2eb8883128a178c4a348838bba17bc4a545d79106221c2eb888499c3063c24345f58bea17bc2fd89068beb251c2fa890a99bf18dc2c94c33872604442434ad180c62b4237bc5e904560ea437b84bd12e216dc2dc86c10e2e124a22dca6902a630cc55540f981f2116a66ec2cb05922b8a345c70d0a3e1c64345854691df0a344774cdb81260aa266cc71d056e1c62145c28b067d335e03288ac99ab1fec45880fb1166334466a888b05ca190c14382a5011e23da66ac0fb11663344337888b05160cfc32186d90c59334e32085a099a3143c2838b16999f0a041504ccd83020d02665c629067d2b862368ae082531d8c3b981289993080c0fe8748998f1be42e685c90af6276457b8244998b047c1d74af9860a15ec1058af8992f0bd437a822b0635313e14386430cd618b25d7c6d7175d1d3639f874c94d3017c6164399873229a25e9c061192d2f361b48bd297670b845e64a2f8e0628ba5aec05100a6173232bc429085a1732328c65107ee195a3a6c4230e991ece5ad87b288fb11f45ae49a196d6)) (q (ReplayFast.packedGroup 6 0x8142f9858f0c6e194c46a4a4f8dbe1bac37486e70dc6234c46688a7147315cc4e34a3388ca1b7c1c8860109b20ec41ee83d7186632e24f6c01b0f8d271e23289c385fe1b724c4c5fd0bf2242a4b6c6e511ad258e027805309510fee35b892907f624f2492c1a702a924862b982130b49132e10f832887f7132c1fd4289851221b248ec39d0fc5246e1838856922f30ac25140ad815a327248ac0ad138d220e0568882918702b44614911815a31fa47fc0ad18bd23de0568c3e853702b414d48df815a324246dc0ad18852326056896c85b302b416c48b1815a2e62008c0ad002100660568018912f02b4533487b815a2aba42ec0ad14dd20f605688f6803702b400d4813815a2a022abc0ad0aad075605681d4901f02b44f642d5815a0b523e2c0ad146505960568164817302b405c479d8ae6192450a438f80ea0e3c63e4793840a1d3e31b858e8887119467043e18c9a1d3a037c06f071e110c1f0474f842e0e6c2d44741815a2d0400c801108062d92351c609076228e213bc6030ae6318c50182768caf29a40aa81bf0f25194e429888d0a0e143c2148ad889f71ae45bd445982322f52216c2050d7229fa215c5ef0b1d01fe068807e885315e462744278d6a314220ec6b70d7203fc541830d06ee30a21fdc37d15050fe61d48cb487e31c0c17f8a8884db030434c41ff92c21eba07cc1d303b902de09e84ac816b0cb465340ad9312217407d8911016e249446481ff0d120fe405a83fb08560fc421687410f6a1b541e7833f0cae03e4199810d03a623b4056835903ba09b43298caa81f3195c05b8925085a10ac3da88b110ba0bd43a086d5067e0f3c07c874f122e1164407841d107a28f418d82b3015a109c07a815302a22dd405e8b48815b23240ff868907f2204c05a80ad07f60fc4327889705ba13ea213c813016a02b421388db112d109e05b89250df61b4c364874f01f624441fc8429084e32241ce84ef090d195e05b89250e821be448e81ff03f61a8c63a891a81f3195c41e80b7124a10ac21687410f6a1bec07c88b08ea303dc07e89608caf04643a7891708b203ec48880b7124a07fc46483f9066621740868c1f03a6136c273816b122a23fc02a8437181e195a3a7c0b7124a232439a80b7163a249222cc0b7124a2324490873508b2342232bc91d0df21d0205bcd1503fe1a2438980b70e72142c42e44b581fe12d205bc0fb0e0a07fc46483f9016e237c407841d12221d4448a874f12361e74199832d107a22c43e284af09ae136448b88ff086e17dc32b891d0cbe284c5a187470d3218ec31985250a3e0d243c68a9b00c2070457983cb18da0e223e2c465085210ac25284a30f7b265c506479d91920fe43ce835a8e9f23241fc874f116234043cec2dd112d1d3e0ff85eb0c6e1d4448a84650e0a23241fc80b7101e107444b885d05ba293c3ce891d0cbe159c3a386930d2a255c1a5874e8f3b0c3c21480b508561bfc2568997027a03b41a0475191920fe422c889710ba0b741af895f037a265448b465787f215cc30189c90cae08e43e283cf10b91a8e1fc8213112d11662448b5511910fe605b887a87df020413843098752124a07cc11f122902de07c88b105ea07fc07c88b10dd602dc2fc824b085210ac1a08a0d0db62e943a0891d124a08ac32f870506361c642dc81190922258a07cc3f907f60fc456288c9085a10ac3da8459016e07fc2fc8813016a02b41a1889711b6024c18481d901f207ec3518ce50c6e246a184c0b70332044468a40f99192225c40980ad016a116405b834311b6024c216842b0f6a24940ff824b01f206644e181d3148218bc31b8087123503e61848813015a02d422c80b70686225c46d81ff085a10ac3da89251a06042c088883d12222e5407c80ff07dd116618380b706810fbe26681ff11be203c20e8a41032611ec3198cc908b22a6a05bc0b707dd1d06215842d0e5d0fbe1fc83f107f62b1205bc8c9112e02dc45882f5131207fc0be87510bf2203c20e842b085a0fbc389872b0e5e0bb439a86f90f8a2474049810b169e2d1c115891b0636270c35181a7073a2d5c020805504a90fbe49287050e2207fc0be87510c5e18dc48d86a307de0bb43e243ef849607fc3448093021603ec488839d0b5227840208573162102de464842d08561ed449282ff1a060c3c4c481ff02fa1d442fc824b0d12237c407841d016e02b40e9832f06ba0d6439c82c705e2150c1908135122a2a4448e865f0e8e2d0c3d986990356149c31d863307de1d043ce87bd069a02741598c01087d2a460ff85f90e020c8c10f824104aa1f1402a810b0aba05d24c4c42b085a1b943758cfd12491d4663c883d13121d445f38924931307fc44b863712360fe41fd83f10d4605f456247518e26225c548898905da1d42548c83d085210ac2578cff0982265c67d4751849618bc0ff86371236225c587883d152202dc1238705123a1d1c5a181ab0cbe1b9434483f907f60fc45c487510c3216a4562837702fa11fc3e2839d12212e2641e81ff0bf20bcc36182f50b6a22c4159832b0232054c02f8d18961f20f41fc80ad07f60fc407a80ff158a24440be87c50126021a3a8c3b903fe1c143a38b43035618dc48d86330c7618bc1fc83fb07e20c340fe8203158a05f43e283950ea2159436089e108f624423a8c1ff0cbe1c1437285f911be) (ReplayFast.packedGroup 6 0x226c0e98812945f1bac05a8831105620bc50d8297129603ec287883e807b00f42d2494b8022006c4a54387946e0e1c05a88331097136c678438790961bac37486e5119a229c09a88a710a6223417f82ed070e0f3c544880281ab0354355406f826a0ec45178bb90c02297c5868aa708d6014412182410a7a0dcc05c806f00212a260b2810b00d607440b64a378dd223324b6c6df146d212e05a88328b8725b437280b510961ba449d85c3026a1b8c1978bd4946f0e7451b4a7f88962d42537c53d0171299e24f872e949314e43974a39873a085c4f04a0383b6073405c44c3917222b426188b2940301e40ba49c78c0e30d24a5c019106d24ce0e880b8920b004400c801b0fb9203e12085ce864f0c9c4074891945228ca35bc6590a361caa32ac0790171130e35b837d098611e2216c603140509de0828802826f14e439440b58dc602d413b842d0e6a04dc32a8936826f09dc05a842d026e051435387350dc625e411f832d0e520ca4191853719251cb62668b9c8d47174c44885ca87f719dc2bc85d284ef02d4429850b19e102d609b86e30dce1bac396894b0e5a1bac37486a3026e051437180b5126622dc11f832d06462a7436789bd120a09dc1fd40b58e5a1bac35181370d6e1b8c05a8bb111651cb639688ce92c719642fb8cf28e5b29fc351c1370dc61a8c39686e70dd6252e45d886711ef0cb447b8051194d24de37386e9126d1cb637586a3026e1cb4413c851104e222c16e821101260a841438cd0904f222c57c83cf102d1cb609b86e301690cee36c823f0b9e323419d40b5847e02d2351c42d026e1b8c37386e90dd6234c46688a708ca1a8c4628aaf11a2194c46785f10dc6235439e8637086e1a4c32c87268d4708fc23284d90d462ee41d8860912c6128c2e78aa70a721b642bd8b65071e004235ac18103ed19e617f832a8caf08fc19d8be0885b04dc37185c30cf208fc05a896c86770c0c63341378dca0cec09b88890dd221fc3538137109a10b443e86eb10de21b414b8a1b0a1e2d62216c13714de220209bc33b026e1ad409b86e5085a142c435442d8dca195c4a4842d12611ae647f84868caf0cec09b86570d6b1ba439a86e50dc62804394897910c214dc0ec82ff06be0e1c43d889a8caf1b9432b86b381f624c232bc6e50dd224ec33c85730b861b8c36f89c68beb13742b144278022006400d87e683ef0064008801b10ad04de09b84cd14cd04de41381371252217c19d86e7125a1bac4598b11125e17e40fb8793125507de19d86e7125a1bac4598b11125e134c2fc86e9124e1acc2bf81f71202019452441f78ae6180452f83b10fb2090455383cf143628243f788e107c2266a09bc6e70bea219c0fb85f50cae209c375833b026e22dc5888940826f0cec51c86eb084e04dc42846578bf21e4c43245f583ee209c37586e7067617d449f88b7127a2a7c5888793128117d60fb88270dd61b9c19d86e50dc617d445d89450be622843c9894b0e66330c17f8975070e236a2fac1f7104e1bac19d86b91472109c09b84fb99aa22f209bc4d306761b8c58885f5128e04dc411891f11ea242c27d806501fa03dc32b442788ca134c19d86b50dc60ee426c83b108b2277c4c3872d128e04dc08c851b09f603f453484270b1e1e9431e87bf148711042a34a398dd225e458889388d73134c0fb88270bf21e4c35c8b05120d1ae637585f909a61e4c45c86e9126a1acc37184d907622ee44c3851b0a721ae438885490a8e0c2c3488b6e8d731ae4186828905da0a5c3ee88f98a1e00420fbc1f70dbe1bac37486e70dc621844338a3910a107de36f86eb0dd21b9c37181f7127e24cc51c88b683ef209c37586e90dce0cec37188f903ee22ec49b894b0e662764394866d0a72143c5874a33873a0e5c201841d8032006c1b741f78dbe1bac37486e7067605143718573083a2a2423281f70dba0bfc45e48f989a61b7c2bf86eb0dd21b9c47c88bb126e11945828909072213646708a5491f3134c2bf86eb028a15cc20e88f9160a22b247cc4d30bf21b7c2bf86e90dce1b8c47c80fd138e1acc4818065086e2b1c1e583af0f561e9452148f991f2271c48148f996c223e4563441d8ae61ba4519899d0c0225e450a841d11352c46399867113b12c3e00c801b00221f92413c6e5104e24c2582c0650bfa1ba437386b3149310dc5b08ac707960ebc3d587a511f203f4521c38908161c4247ccadf18c206fc55b48278dca1ba449d8465028a290c4a186790b86248c47c88270d6a1b8c5828a49121a17f40328aaf129208141c08c5b0caf095c129821f055a195c17f8b3094931b9443586e91276119433c85c309b20ec42838a48960b1b94374893b08ca19e42e186e30bf21e4c4a48aaf8dbe2aba3c9c6b50f252abe2b989c2952315dc36e41f799861ccc2b986710bfe1b742e589d903ed293e1cb864d0b51116639983b10ce21814663441d8532282219dc8710dd21b9c527896d0dc60cec25784cd09aa234c46688cb1786231219dca4f12da051419d8a91119603fc20e88c50dd6229c371845914e1107637488cd09ba1b8c29986e711a60ec425186cd0dae2a4446580ff09f62344300841c9523142c42947258ce21c92544c3b3126e2c1449c4a818a16219a527c8cf149e29fe35b8bb1119529be2698a678d6e2b92527c8710d6a1b9c52788d111a6))) (q (q (ReplayFast.packedGroup 6 0x141c5bf48d986d20d9c46c8cb511e107de287850703ed31261048c489a07008c0344d01840625a267fc6cd0d92014c256881a9303260405c4cfd8a7a1cba67dcc0b0b1d31ee0368211008129e663d80b88897112c53c45f58e62111c29985f482cb20840b288a0851f0cfc665828e99f319642944cf78c560b043404cf5880600645b04cb7836e13fc29f42e7888a0b9c65b4cf3884618e25b9c19f16e5336e4898cda8c73108431c891299cb1ba431c49a389fe268a66dc8e91032267a66ac62b051d09fe13f81ea99a71c145ad45918ad216422c0c6c70b021c425fcc093054d105620a8bf897df2fbc2d0439b87362b12668c2ed1115333e009800b106d331e18b8319045e08b45054995897626525f9c52117e532e645082ed16f61f92323c6470b3d17862f085e310ed32de32586b0995f117424a4cad88ba124a652c57519a532761c8860f1773276c5dc8bc486c715cc2ff8aa10b3e0d8c649c03f06dd2ec602e8bb0992304240888836991b143c644c50716f531fe02580490b6d31f631e858c98f31c0411f832a96c3004400d8b648d7f067429786bf06310696331822716c1068e0d281a3143e0c62635c3f518d52dbe37a8b6e92cb1bd44b24c718dfa0c9a3e9c6090fa51ede36f87b6898f2e4c2634c278dd2309a23ec04508f923e605a88f898d702a46574abf898a2afa092c42502492e663798b98916311d44584afd8dda2bf22b4c36d0ad1195e232865698cf1bcc65649f1801627c20e4c00b039125962ee8964864f0cc4193433b8daa0cea3e9c4e10fa50e3e304838e95a702d456945c38096170a5fac4e717e92ac63798ab0979713645e5442d8daa10b262fc6fd1385248630189208f3b17fc3ce47b78aee1eda51ec0b51479290e3818a428b13150c2c44a498df6292233cc6fd0cf12b3e37e8bd487f71be41fd43638e020d8a1d1c41507450afe15f8ace98a317e412a4c4f8d2a1a64204843e9887013c09d80b8987f2f1c18c4b3396660552530c70314c127b600c801113d930de0bd82d4986b0d9c1b6858c9857019412a42d98c220b64615823b04e530ae30882d918e202e2614c07702e9309e2e983a7092d11e631789e687070e0c23c49b38c2226ca53bc3a714ed307e1b4836d0b652ff626585e507521c5c2dc4aa58e022a925fcc039074104a6023812893e3085c4f84b698c921ac2521c46d0272129a3e0c0650bfa095a263c76715c61f045214441856616d21e0c4c708fe153c0ab80c116d20f04220806917cf1d643e04bcf986e05525e1c2050fad2eee2ba85a088fb008c07f805f03fa11f23aac7430eaa01a238ec70d0a3e1c722c4c4d30b1220fa425c84b11ad2ee608789ac9763018c4b54a218be228823b2c9610ec92ea62b286c695531764554415f898a057a080c10117ad2e96108827482bf17c40af4b9d85a2333a425c84b119d2e6625b85e907522ea2580c521096e2e9a47ccb01147922ee18388029097214c3fe88c719e2212c0a2870511761c145cc86cf111a0cfc1a08b9d050e060447c4b9988ca0434243850f0a0e223438888ab173a18bc5cc4b9d94de0bb44014b99812600fc1534b8b85da1b6c233846906e60cfc2878287002110d6382873e824b2b2c33381250fc210d43b34b89872a16a257ec65f15f911be183846e8873088c21c4b7b860e05f465d801896eb2b2c34c4b6f8456179c2dc897f074e2ff24b2c22b12c92d865e7831696ab2dc40334b51850206341a14a6f820a29ba18ac04700920c521d1c039074509de085827694df0c1c0978a6e83ff07fc1d64b31860e29ba58ec5cf0b9207b60f68bba9527030c5494b118d8e1c542da4b058b621c7a537c46d14dd28c6647803f090d0f461e883b48bb7176c4a4437d86fa28c257ec5b50d762d0a563c07d07bb0e4430783dc899717941d48a5309952abe22583de9547069c24a424782f6091a54fc3910c160f5a54ec521092922ee4668521097222ea549c0c70a992a2636f8cb6947f0e4c02041f585fe07d2265c4930d82132c2db41c980e2042c51f816b039202e251fc07703a205aa499c1c9126528de55187e693e3192416a82a892f30bfc19f8323126f0afc613484b919e1c143fe88c7095e051442588cd0a4222ee66c85490a8e14bc0628684916f30dc12b482786d20dac47485210925091e0e4819883eb07d4123480f8752216232ac04d0ca907d619581f5067d091e195833f057e091a3c9c5210e411c963808ca6887303743b441798872153a071c17901c5170e2108afc88a3043422844c38e0231aa0afc37d02be2a4a228c10502161fba1c3c2c705410d8e2bd880e816b0d8c49b86e70dd622ec05a88470dc628fc1c3440d84021d0a1b1c6eb016a1b8c2e18793098628dc4bc883110de14cc26f840d0e4a0e1c199873503be158c207836308a1130e3758a370dc6170c4bc80b510621e4c437840d13e20e1c45b8827098527c637585c3146e02d4418879310de0e1c3fd86030ae627c450181dd111529be0be80f2947f0cbc6854a2f94de1ca2206c4e1076201f430487d3154e0f7c2068b170a7228fa32bc13509b631545fc8370885b1b3c36c823f085a195a037c4e100dd1e4e5178a3712f20e1c375885111160bb466a83cf117a205c2fc80fb1166136c232896d0f2622e251bca2f0dd20e1c1978475146e1b8c6854a3790c2) (ReplayFast.packedGroup 6 0x201402185211a460d2c4ca8547092a070435e845d177a19642d88821024a170c5ae865d0776288441285ff103d12d600a814b096a333a3fdcc3108e9186e399872882b7047459a414b8016052c009804d009e1fec0b680f502e6045c23a80150fde051442b86eb00a62044021861b13fa11ec55e881b08aa12940ad851b0df6151c41480c50a5e336434247fb802a004c00587e303a6200a30dc11700a6013c4fe861b0a91052e00a800b00261f8c026804f021a05b40e987fe822f02bc02980150016013c00984af022e052c42b84b91036266425287eb8df6308a0a5c117095e11d43758053009a0054005804f00261fac6678a4709aa11944cc84a51016277c37d851b015a20a43828b43104a26cc5c287f3103e0bd41158ab902960c6a3f5c7ff022e11c4257804d002a002c027801303be05b422887e2822f12bc05880af014e013400a800b009e004c3f784c5099a20743f587ff03be05b446981168f2f02b42ef88248963312440f44758ff611d425846e3984612b2258c2ff009e01441954475815e004c23a8a51141911d605780a70162234c3fd84750dc6013c028867909621fac197884a89631fec381881b009e014405780a7016219e441480150016004c42b82ff096226bc3f187cb052e33343bbc50f0805038e0278051002a002c00987d10cf21fec4028043069e1e643cb87490eee03dc08d80e291a703ec28589ae80db01b45d240ad815a24fc5408cea91430bac1af4867898205420afc07d026a057c4e88a028dc312e454e45d79026273c50140ad91a602b4410886711422b1c370862f082e03ec4968507161e32e4314864510ba251415081fb0422175c67d46e191a6228443386e119d52e6610b85a69717282419c4b1b887a0b2c34d4ac785da34ea4c0c1d3066601f42708174929b18dc53589098c6e0ffa206c74b081a267a0b0ca0302c22742442c4e7158d211e03e833304f51f9638188f6881b312459f42db92d210345bc416598922a6a0afc4e1163502b64698d13015a221410288a110ce0594484815f125a0b6c31786e185da2084646850f0a0e1f9458780931a390b6e46982db0e6629044a6416591a60b6c399894d0e0a277468980ad11a6219c45082ed05ca15fc4108c890dc205944c08359108e0ce2370c97d043600c437049818d9e28644c048479142208443380fb125a0bb41e78b8b17ea1f9216dc2db11a625d445042db9042234c43382db03a6075c42342db86ba0b6c46d484790ce02b40b28338815b219c41088d31a820bac676884709a602b45cc835e99db0ccc1ad4b9991a60ccc42385431a8a2e6441088d305d622846a18c89125a18bc6764d459042234c46d8866945f1bec5174d4385da350c64687e49a871a24583864b0c86141c5874d4191a61ccc4a687050d12219c45082ed1a821f944ee8b069a830f3c433498b865a0bac4c586fd1986280a689cd131289320e0388c829a27219c45082ed1a2634ee04983cf0fc9344e41088d30c920b9464482ed0552085c3f2817d03320424675c0fb1259322646d88bf0502062c1524c37973e0bd405a8a6902a60c6c07e80f712d51a9639982e50d492ee61c884e7177130863058a1497f31c2438841a5869206925a6c03101b11a961af88db0cea1aa4356872b0a3610bc3528b4d0a992e6605580b303c52e1622384e3153d17d61d685c30f56089c61045578aae17d25a8c6fb0e4d0b6e16d835a967706a418c4abf8db21b3c55f488391062e1235cc5030d711ade37385e507521ada57ac1c100be153c0638256950b17f4374822b07522e6459d8af50b72148c361856f0ada33ac18d82b7024234ea13bc88d04ee33c446882ed150a085c6468802950b143c2838d2f15090e1e2598ce484ef08142f987ff111a0bb413b88330326232c68983870a1e141c64688ab100633ec049862f0c6e06641528c3711a90e1e44682050326232c0c6850f0a0e22ac1a14277911a1ffc13b8b51126509de17682770be6092c07d88cb0a1e141c64488ab100628240498335033205ec476805500620e1c5264a8585da2dec4558bf91005059e2b98a8482b7059c0ad84a89713183c5c4433b8c0e0cec5524d3f85920b2c3b14d3d88da04bc2544d3b95a2267c55584310e8601741e44c7d8d8e0e045c0c45f08ba2e046438c7c824f0c6c18b81a7024d107636d8cf487170e4c1c5841c9a7332743078ac7139208341b84d37913e26c44504d358cc208a42dc4d3380c634c616582549a5f19343228ad8985b01846164d2d83f626ec13d45298a521262615c5e918551c5638a86c694f329e43948bfb836e0d0235bc11f17f61adc24c4b0793762c1a695c2cb0592267a694c7070c6a1c42693c33f19ee1c9a692c2ed105d348e29084989a43306c5064a198d9e286268fcccd112d26464c883da9a3b0a1c42e82a4917f22fc46d4d198bd6337a68bc28d067d1c863268645003107fe259845703fe149c54d89670f5a04841d6849683ff12cc22b8721092604840ff4d158cbe178c115897e9a270444084880296d318345b44d11836204fa221c4db0885343e0d48a3c955f182c5574b3b8dd20ea42f285b6806f00ec01b8198924b067c4924a3f812628fa1ccc09300822cec1cc4d0b8db6119c67a4bbb8c8a2eea684c637125528fe03a8a3e996b184410983910255191e519864691e3)) (q (ReplayFast.packedGroup 6 0x94a021c7ff08ea1bac08b80e3009e136c40d84e710160054005801310ae0c3c057805300a20134402881100861f8c3e5810d03a623b419987f3150a20840a6814b07f615e41438829067e1c1438c86d50ef505360298051002a002c00985210fa20fec0a5c5070eed013e23a82f50296206c23a86eb022e005466780e30016004c42b814d068a1fbc27880ff13ee05444b480230776152428d80ff08ea014c02688051022013c2a78ae508fe10bc06084550d820ddc50883db015a17546638717062616d21ddc11701fe2b0440d80150016004c3e886fb00a6013c60984ac868b053400a8ccf0296206c07184d91016045c232800b0026215c029804f0fc61ffc3e585070a1e152455684030a3620943218287095a0b9436a834505490eb616387c083cf01943a2414d802a333c1d6814d028e002c00988570ffe06fc0e081bd08ea1bac0718051009a25a40fd81e70fde13c41dd89d508ba1fcc2768475100a2044304860f015a207c0808cc6877711d400a8ccf12d2046c0a5881b061e2044021800b00260c4c1dd847d0e960d243e8849d104a1ccc1af835d05d60ce224ec0510bd6177c40f8a5f104111f62ea81fb00a201344028043199231243f9881f04ea297c1758796877711d4375811712d2052c40d8051100a2044021849d08fa20a41dd834910421d2c52f84b0893b11d418787f3067229f412a447d88fa014402680150016004c39988251212207c4dc87ca88fb11f41af43bb877207ec23a80af100a2044021804f1052308c1a48cff0ece1d2c3d78cc918920eac3f9881f0b6e183c4b741e788ea1bac08b8015199e0eb40a3896903f60534005801310ae1f8c3ff81c1037a052c40d80e300a62014408804f08ca136440581e7095a1bfc37d80ad105217941dd8349181212d43f943bb838211d4402881113aa331c01583cb078e151458241e78296206c07184d9101611d43758117002a333c1d6814712d207ec0a6811b0016004c42b87e30ffe06fc0e081bd00a2013424e83bb13aa11743f981e709db09d423ec2dd0fed079e23a89d503ce201440880430baa11f440f8bd7198e258441087af0c0e0ebc531882488fb175423a805300a220144088be1015a331c01583cb0c1a10dc412445d88ea2014408820315750eee071814b1036127426c8475002a25a40fd87ff0016004c42b831307760abc1a487d10a721f2c22e833f0db211f440f84ed0fe62c7c12a44ed80a60144026880500860b745f0835f054609d405687330c5e17544128bf9134111f623a896903f6014c028804d0afe2ae43f982dd06be09d439187330ba6184a22ec2870eed0eee057845d18450eb60058013002a215c66787e30ffe06fc0e081bd0296206c23a86eb022e038c0578053009e0c6418d82b3075a202c278846507761fcc23e814f12d207ec22e86e3096b005400580130daa0cfc66687cb05ba0a1c1af8403188a1ce222ec8110086117223ec117002a002c0098857199e11d4375831906360eb40a582b301c613c440d8465037e070405780531022010c027815301fa03dc54b822d10421bfc2568c2308bb1c4c5a443bb88ea20144088065186d0eb600a800b0026215c66781c1037e0acc0a5881b022e038c1dc84d90fde2044021875d0ea61d8c3c0847515de054c4b4847d1a05052e00a800b002611d4375811710ae333c071848909de052c08f83bb092a0eb40aa81c10a4611d408f86eb0ff612d422e831a896b0bd423a43ad802a11d46678c31002a002c009885708ea1bac08b8ccf023e038c24484ef09da0eec24a851d0a46146c4ac814b0fa211c41dc8805008612d441083ad0df21eac3d6872f0f4a196433888250eaa1fcc53480590be91d561dc805300a22014408860917c2173c40f85650bd618c43aa858d0d26101c1c244b5802a333c23a86eb022e047c071848909de002c00988570776125429183b910221fac159822b0eaa260c0e084b48fd72b4c23a43bb88ea1bac08b80150016004c42b814b023e1b14559831b0776148c22e81c102aa12d6060854e88bb2044159804316910eee23a86eb022e1b14559811f06360acc22e845f0d820054005801310ae052c3e883b9091212641dd822b045a0f7425a8a970eaa03f40a9475588ea00840118968896b20140218b73124a00843aa43dd83822f3a1ddc2b30772045c00a800b0026215c0298051100a204441083ad0df21ebc3d68789103a19c441283bb0fe608cc5f081e7103e17ac318858e87771eb43d782b308ea2014408804314d2088c3a5896100b224920a5c3b908ea047c2908bf31a4612541a4834b0d8a1af418d8bbd0b62196441085c316ba29a430487f281c7045c00a814b199e02bc029804f01c6206c25287eb00a60054005804f0026266425487ef08aa2b92071c0a7016202bc25a89af002a052c6678475023e1bac08b800b0026215c17a8c3106360acc1dd884b015a08b4071845f07ba06ac68d43dd900a20440218b49069e07043cc815102aa00843a440e388ea047c17a831b04561fcc1168c310566014c0268959092a0ea4291851d1016038c1ee881f125b03f45eb484b802a002c00988570296333c1dd87d1014e02c405784b5135e014c02883fb1096100c28787e29097005400580130a0e1f8a40ec6f9015e1cbc27c853e877711d437581171862047c17a831b0566) (ReplayFast.packedGroup 6 0x153620f854d037a075442d49338c1a231c494c2eb1371233e30684e900fa2f4446382eb1382167442346b98a121b7c1c88b8509c628ec07184650a161ae244ec0b50bce1e02440c60b048a2852431c4d5172d0c2625e83088f03108421285b28aa310c42a741f796e631da0b2c1650fad00de44e8551128200dc494842903ee218a01bc8cf113a15444a082e514422204499893d1642218c31782ed0f0200dc10d49339266218a522c0c30f1e0b3a515ca2b136128be10289b0848b0e4427382449457295c1de8afa92871c0c07280e9065629dc25448578d9230722eec2050bba26c44b4802908b5154644e886305da233c4948a2103ee141c646828710ae28242a88093054a0a84312803f1456250c19f83430d9e1b540bd818d0e5e0d6419c84430a7d28ae43188cf126633a449e4933925222740fb8c8d050e191442e85510545014616580508d6b15441504037913a00ec48d8093126600dc40d86b492370a442a84295852a15423c0c89d055229d4049891b0f0124a607d89288f03227417680931a3e215a35ac89d0332248435a42d185be0b4405c447991b208ec53d89d08897112c23c8780927f330c49f4a25835e29524f9c1b313e61b543944a2190c6227417688cf05ba03ec4948c8d10ae084404982a1050e07da508c2130c92183415182c10d51280e17f86fd100927ae3088c7293c70a1c32282a693bf045c61049d78c16276a4e3c4a30e56010c1a249bd8c1e29b246dc1db1851185e0ed8616910b0e4436f807d11b62214106821501c6204c2328107090d0dd62bb837493730ccc57649b3822e1b724d7c35b039a098a4d6c3b11a79267626c85fe9213139c484499591b205ca4c5c3490cc62bc44ea498588321d024bcc33311a625be098832892370c1448d4961868205ec469495d850202e24a8c1310171116e11582f5016a0c6c5a381a714b6341415780bf08b525161ae835b039a207a478c4170c9d208600e819185da228a0afc15f032118a623285c90db90de61828307003906463178a41129d057e46a8821104a0de40c888690c52105c478400b8016057a2ebc00b0bad05860058160927f002c51749378016262a499c00b19111a9600586a4924b002c5dc45578016155a490c00b1a39245e0058a78917f002c45f438b80160e2a48ac00b126524460058c929213002c69c48e780162d8246dc00b19390d8e005836285b3002c16c48d98016280a469c00b12290a6e005829a9193002c46d487b80162f2242ec00b17c5185e00586169097002c5b2483d8016239a414c00b1449207e005887a86df002c1b7437580160dd21fec00b07f9204e00589d68f8b002c4ae437380160dca2e8c00b0ba11546005885c87e7002c1f9449b801620f21ccc00b14550b56005881283ab002c0ea42bb80160b52131c00b0f89091600589ac8173002c05c41918e6a0cfc1a186d503221cbc31288690302207a0c8c00b067e0c1c182801d0db61b3c1a1862f09fe06dc65b89a3082e2dfc1318ce103221364122890b0bca302c451887b0c8a339c4a34263801604441ce803f0066194443d8398848b002c18389a3036e0c1426d849b07f6182412282bb04c608f448842bb867206341ac42458016245415d824486f30de42a8833f06861b5441487288aa3154439587290e4a172a2a8c55106f220a627f881e8aa30de450684170aa22dfa412c0fb125d208617f8ccb10d2286c40fc41716fd2076684892e9037002c2078417012605ec43d852d05520a0419e8c6b01711f2602387c889f7229c27d88508a5f1494297854890231364251480b8cbe319c08c8328900f245c25445ab8b562c22392c5ab19ed02b639280ac82cf059c05648058b56349a19dc33b01591ffe2d58d368ff716ac46c47f7948a02b23f9cc7901590d8e1b180ac8fd7309c05647d9954a02b23e9cca901590f462d583d08f4b16ac4bc41f58b5607d23cecb1d01591e5e5e580ac8987130c056406f80de02b2216c42d01591e0653f80ac8ef7271c056477793c602b21fdc3fb0159116622c80ac8eab248405647458fa602b2351c6a301590e3e1c780ac8e4716ac49b4701961a02b237fc79d0159194e32980ac8df326f40564429885202b2371caf901591a1e5f080ac8d03318c056467f95ee02b233ecbb3015919de3ec80ac8ce731040564671988e02b2335caa10159186661c80ac8c2f23240564615967a02b2309ca990159182655380ac8c0f16ac4c2460593d602b2301c99d0159180652f80ac8bff277c0564243848602b211ec23d0159171e2e380ac847308e40564241848202b21d8c3b1015917d633980ac8ba719f405645cf8cee02b22e6c66b015915ee2bd80ac847f08fc05645bd8b7a02b22e5c6f90159172637f80ac8b8b181c05645798c0602b22b9c609015913c62d5861689db1c0405644b58c0202b2258c605015912762d5880688ff16ac34042498b56092223ec5d3015911d62e680ac88bb172c05644038b9e02b21ddc5c901590ede2d5867e876b16ac4a843458ce202b20a6c5c50159052e2bc80ac822f15cc05640e38b560eda058c5ab0d0d02be2d58614814f16ac30940438b560ed200ac5ff0159004e2d586188017005400580130fc6010c05380b1015e234a029c35f06ba0b7419c405188761a62021c013002a002c021804f81f61fba026c251017e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a603781288e9701bc5ff456980de15a23a2c06f0f611a1603786848df301bc3c646cb80de1d82353c06f190d18e6037896a8b7701bc5a4455780de25ea0e3c06f038d154e0378b868a9b01bc5bc451780de267a280c06f0fad132603787ba88b301bc56b442580de1d9a211c06f0ec510860378aaa814b01bc052441f80de1d721f4c06f15350f9e037874a87c701bc5ab43d780de27fa1cfc06f14150e3e0378982870f003400b821884d717dc43b41ed81662ad20bfc94104d5028e28086dc80df155c03740a1839e02e204fc44903c200da037c17f123220340bf806f121e0fa41f383e30146028404f81ed095e12cc26284c919b623f41d884b1088e0e1c1ef841118d107b60bf891900de243c210841f03da145c47e41ed83da2e4c22341ed873e07b42a9838f11f90e7e5c9839f096227021cfc17f00de243c211842108220e7c63489af00de243c211842107be0ec435341ed83da1b9430c8922870f12c4037890f07d20f9c1f180a30142027c25984c5070e336a1c7cb93088e12c4037890f084618e41c5c3b109ba0f5a1c3c3b109ba111c1eb417f93820e2c43c88c7096a0fa41f383e30146028404f838719b617241d886010df208e4457817f09ba109449186090a66128c235846d06e60e3c44a44258dd6334a1c5c38b127a248a1c5c3e9013e028c05083e307ce0e2c41d838719b60ec42e4824b00de243c46384cd096a109420f84590c12247c2fc8b930d261374299862f09462ebc235838d11290e2e1c58913070f01bc1c3890e871712d41d88601022e19dc161838b02fe138429a80b90caa11241ef438b89c20ec4037890f0846107c3808133017219541ef8781089107b605a817f118e1cd4467417f80de16ec487406f816a27040f68393148e153448984b900de1b6421184210aae15ec0a587c30716216c084817f14a626aa0f6c06f0dae1b2c2ab857b03da20ec2738bf5090e041c3e1454d80de1d142a6891f0d96136436b84870db21b442ab89c702960ec42ff84b109f22ca407288e68e8b136403786d10aae052c1d88a5680df01bc48c8745101b203448f474587d2027c05180a107c60f9c5238a510972336c267874511f9295e545838a8e8b155c258867719a60d14491454d80de203448c41ed80de2464406891f19a6248c52388c70846134c2a6406f884610940378c95124501be2a988fd0722155c30184b5022e291c1f483e707c6028c050809f14a212e42698cdb10761ae433b874500de07b2528cb93148d2036212841f0c6e2032523c3e907ce0f8c05180a1013e142c58a4a21896a045c50a49c788ca154c2ab88fd0b9220461d88810938b111c35849c18aa623f21c3c42308420e1a4d7c4dd0d4d26b63768bfc92bf1bd466344cb8dda132a35bc4bf0d6d1afe0cf86848bd3067c35f41e78bd2079a0d2c6f10349191e1fa864683471bc40d14479866611e2442c4e71109250619789ae9267178c69a49298bf634ca268c4d118592376308892891b70ccc46d489d89c226b2005c32f00151cf6196835c8e731ccc5a2426f8c1a09ba2a1c5430e711cee2a1873a89d7150c27541e38a86078a28ac5430a2914462a1851089df150c27745638a861cf2227c543089d114e2a18452889b150c22645418a86150229fc5430a7d00de2b1803683c3078401b41cf839e00da282c505006d140e281803683bf077c01b44d789ae00da26fc4df006d137626e803689d313a401b45618ac200da2adc55b006d11262248036888f111c01b45358a6a00da2acc559006d14de29b80368a6314c401b45338a6600da2aac555006d142628480368a1b143401b47318e6200da285c50b006d1cde39b80368abb157401b44e589ca00da39ac735006d07660ec803689c7138c01b41d583aa076439988c9168a330c36a83410cea2d4465b48958036006400887c2901b17ac34946b98b920ec420146a799ca244a2a9c553121e1324463889d006e108c05a863919a61a9c49145538aa618bc35c880c8aa720342fb855310f2155c5c6863712322254431c6df0426059a406c89d006e155c48f893d12461cc430c46b98bee2e3228bc5f10a2d154e1dc85fd016a107c2108863107624cc1e483c300aa01742a9890f19e61ae45c880368d7302d466989230d4e231a2a9c0b511ba0f8c4068423084211c449e8923172600dc272855309261264362845f0232250410281fd0d71250618680f5138a231a49ec0b519a524ce05a841f0842218c41d85fd077212bc26784bd099200dc4878553119f334c49145538aae244c23285c9119e247c5b582c7118e077c2a948cf8a661cc44e348638bfa218a35ccbeb071112ee25d811f0931155e211841f0d7200dc2ab88fd099e151a44ec4cf17251e0626285468aaf155c48786b9006e16ee2628b928aaf16ec49185570ace24642b284250842107c05a86df07221e0448f85df0b721a4c3178ca30b4e21e41158895115e085c10787c308d2317a3c0cc210c92225235cc5bb12461ae448f885b118e07640ea46b9918e177c2dd8923084a107c39a8699058e257c42d45bb816a155c35d8b5a8aaf02d42ab89190bb21e022abc0b50aae247c2ef87808aaf227443c8425084202d43c085bb0bca087c47e8cd30c1a02d44918933119e20ec35c890f099a33cc2ab88c6926700dc499883b09a6231c49180370846) (ReplayFast.packedGroup 6 0x2bf400e443182c207921e3c8c710d50ef649c893b12e624d2189c52115fa21a211ac1070fce1f1c26587d083ff13e429f41e98eae12bc50383290a86087c2728931120224bc4938705135a1d1a0f2c33106b1065e26b84650df624620b2c40b08120f0a080c46906e5037e2bd82390d71031635c8701043e04645694073821e01cc0b640c1824a142a028c1250fda0144415811f098228f4569885306960d2410f816501ee03f40808197109a03140aa805501821cdc175838310760d6c0e780b9109e0a041a182c50cde037c34e82690545037e1408275046a084441e852d15890306028882b023e13040628155024a214c51e834b0fda0d240b280f701fa04040cb884d01ea037c42f8ad3043e215424487130dd621a40ff80c1071e0f9c0f483b90e9221941d981e5045a15e434384750daa27ec19f88631335030605f80c100c21a6442c86590e2e197c2b9831283d30f9c3a481e90e9d031609280511056047c2608853147a0d2c3f6834902ca03dc07e8101032e213407a80df10be2b4c10f86eb037a071c06180c5070621a40ff869b0d32196438b865f062615e431b886487071cdc45041ff8bd6177c2fb886510b21b7c1c884e30c06121c42b84690d01065e4158ad310aa0c3c12586390672017c0aa81bd01860d7412b87370bf221a2080c051105604943f6811f098228f41a583490616059206fc2f50982047c3758457150603fc589896902a60544015824d077a02f41c74051824a0144426885303be0774427405181f6040417a8855024a1bac42f84e501be1b7c0cb8495022e216425e85fd0e0a1c6c028871906961b1c28d885308aa117c245848d03be2b4c3b0884f07920f1c2178377006e121c28485030e6e041c5208ac510d221744bd405183fe088c35d812510be037c08086df032e125442c857f04961fb4375871b00a221a400a85090b9a140c56240518bfa0e0c028854c87071ee41bec633148107fe35d812510be139406f8101032e125442c85fd097a0bd40a287ed10aa1bac18b8ad310a60d2c1a4812103be1c6428d8527092207fc39b8869125215341f3876b199225a4129805d020507fe2fe835f006e0b1c217825114821a641e1862108161d720cbc6eb0bce08ac2dc85b512fe1aec248871882030bd409284890dd6040407185e70cbe08ac4b888690e2e123c37b86c10b5e159c42c849310ca13a422384b3153e217a080c2f50fda215409286eb032e219406f885f0966115c080843106fa0e0c0ff437d844615ac38a831683ff1bac1be81fe88631c2c31140df90ca2ae407a885303be17cc12588eb05ea05143f688550dd611c4272892304461c14427843100521da406f85808863337c434839b8e6e25d20cbc19701f6217a1bfc2e3103e0b4c36a8a0d05da0cfc4a0818505220a1c3f1839b0f21065e24a885909120ecc08b865904960c3c1bf8869002a11d41dd82bf032d0dfe092884f06fe07ec2848503158a2224429437f834a17f425e8471028a1bac4b48a410cba1fb442a863b0d1a094412b822300c601741bf84310ed1125608b84b51a0e2852218c45f02421252188c9c10d89049625c8311024a1bac290830f05ea2e3c4e083490696148436243118dd612e42908c95061e0bd45c78435024a10c418843dd90563494648427784ee214a188c521023e0f7424c852106220d241a585c3104e16b42d8848e93eb0bac1ac4431824a0d241a5852109721bac52085491382151c30f86850862047c6578516938f0b5c46c49c59a5229044e086370c7a131a074c0e9149526f610a89bc938327042a44313843e0c4c5f88474933f187c33348b78a4212e44cf88b68d8b1a142a443118d8a0c4424a448f891e0c6a413c5210d82209c249448f891e2c42413c6bb0b5e2ef2386c07d09ce05d2092c521097212243758315104e25544fa871f143e048c35e870d0e160c5c24982b50b6204942a349c1818a151a4d7c73703be0d824cfc5211525260e19682eb0e6e0d6a0b2c15102ca054a4bdc62f0c6e169c432496b865a08fc0564967817a16ea359c8a50d6621aa4afc20301fa25a24a0c3070682060c05c492185c602341544889850e191436f857513c60a8c2d382e3012d1ace17686b307ee10041438b7b0fa2024c49086b50c8a190c0fd82111292253c4738888917f063445f4207840e2b6a49ec05f1a61248e17a8d0516ce0c6a359c9231962143c35949238a0e1aca48fc60f13b50286310861f01410a6e3818b2f0535231e08581050fa1137646388ca80af0b2c02b8256814317945f6409f89ba111c299809f0e72028401b455f8c220bac2af44cb897a148426549198a66128a489c3f50802193a487c2bb0d5923f60e781e10171239e31b87110d7610aa467c1d906bd231e0ea885e915f18444e248958df614cc394487980f609d22e6c1170b9a329451d86410c5a10a41c381ef1221216e27f854090770784177835e902317242328810870b0e1424bcaf307d1016e1d48437181e125c24c805b08be148c406c74907cd1f5e32c83ba82cb02f40e3406f80de05922eec06f0bb9116e037845a85b701bc16d440d80de10323e1c06f15091eee0378b8083ff01bc0ff47b180de34fa318c06f0c611e360378d2a8f0301bc63e46bf80de1afa3b3c06f12cd164603785908ec701bc4af476180de2ec23aec06f1785)) (q (ReplayFast.packedGroup 6 0x187c2da871b0e32087c11282290356146c19584a30232135c53884d101fa03dc40640a1911e12f41d480a102ca14042938cac868f223444787f51a1a1c0c41784d500ca1f04129821f044a08a4195811914e2055407e80f70e922912198c6df022e277c335838706c618a41d943298bfa17cc2f3889313be227a180c3131482229209fc313114a04fc11fcce9113d04fe18988a5016a1c1444c830f111e1fd411f82ff027e13b43818c810cbe2d0c44d81ab177a149c14d863b0c661164264879f0f7e0d3404e82b3055e16e41d48c4e85371ecc147c6950d260abc063c0c70df104fe11f86df016a2294344813f0cbe0a6c10f828f0b7216d42b286dd08ca226c1d488930722328c391833e85371b7c446832306560cbc427829b08ca0c04514850f0e810a6e6378a54827f1b7c452888d022e1b74314845508d2226c14d832d065e21b441784c106520cac08c8c6f027e1fac05986830c560d1a194c469022e087c120828f0f960e744f08baf03f612d4129806511250a6e36f81170c52226c36e846908aa223405a8323064a1f6410f8241023221b43e5839d0dc20a3c4f08baf03f600ec01884b504a60a6c4498065105d08fe44685f90bbe21b4276823f065a10b4191430186022a42189c3130dfa0c9e193888c86270c4c1948ac91436213a194c89905b20bfc37e888d065228a4144889f1146239c436432988020bfc37e8465141218ac4ec872f0e6a2fec29f432791ee213a189c8990a1e213a12cc63704b10b6644681d5109d08c61d585b30b6e0ad411842d7827e31bc0598ad4858b03ac1a04267842a1f2a06fc57301bd09962bb891e84b70ec42ff825b130d09862f189f884bf03dc31c425b8372150212ccc5b0bde08d4215859316ee1e8c361892c846f1c1464242358c6e17ec62d8b77182e2cfc5fc86a6841733e42a341e981c2047c23141e595261be20f0c35906b6150c47e41c98dbe183c2718a4f1776140c47f8bc483630bfc6908ca682e70cb419483611a2207840d8800d002e087413882d9010105860a5862c82bb114442f403f87e200fa053c107135500f617f833f0682268c01e403f8016233201ec7250f69002e01e800b04ca0cc411b815d06b1002e198803f001604d4194400b801600f40b0825b025a07242628173014e03d401d8a36814f05cc0b0825b025a0cc401e817503a6029c10a87e2814f0584198817503a6002c0e4825b023200fc4b5803d03f6029c46e893703ca2182053c16111b60cc40ba81d3007a096c0968173122207244b580e3007e25bc4698279014e0f6422983f5031229520b9c1c902c225ac071803f066225bc4698279001611c401e800f03de07c4106820b0c2205cc0f488db19820b141db83f7074a114c1ec4173807e0cc44b788d3007a002c0b0825b025a05ca105c03d041a07bc00581c9098a058412d8119007e0cc44b788d304f217544b586e703f6029c49b820b0d3e08d40ba80f504b22c4c3c98cb284b324d454a8902846b0b1446c420b807e0cc44b788d304f200f4106896b02fe029a0f2c1e50996176a0f2c79312190726198803f12de234c01e816103be05d412d812d001605ce2388a35163105860b0803f066225bc11a416b8dce072201fc331007a08ec46c825906b1002e005803d007e09644bc403f939623640f2400b92d600f4198826702d6002c30880e3007e097c273826107b205cc10581db03c905ce4b5800b01c6139c1ec81df0ac205ca12dc33104b509861988c57007a244443d81ef067d097e2eb8898807f038c01f803b04222264273829b11b60f64105c40f08a505ae01e825d04ce25ac198825f0416098418982150076029c0b58937026a24c416b8926862700f412e826712d60cc43f781f1041a29840538927126e24c416bc4cb135d0986198812d0651082e01e825d0662098416b831304161f4437e8ca6841725ac01e820b041a029c49b88a486270b5c130896b0086315412f803d06261f9c105889a862709844b5803d04ba099c19884bd06260c9c4d7880b00390c9e01e826712d60cc410689af014d0c4e4b582e98662132a16bc25f007a0cc401d829b12d600f410a80a7126e0844452896b007a08440218c550662132c44d429b83be13940ba425f807a2404130829b0f8e085412f429b807a083412f4261825a041c0b5425f807a099c198825f0d921b4c1308a3102c20d62130c03b020e1f1c105889284bf00f412e8331194d096e4e8899482d70cc44e888d902d508de01e833104b60ca20e4c5df0cbe274c3a3403d807a1cf44e3847882e70cc41b08c5311a504c61748358807b00f40e4823b11b20cc4098817304be0d62098c1c9047623641988131046b234c1ac41e991b20cc446d895102dd0726198897908f20d6201ec16106620d640e484e509d21cdc39a84df02c20bfc4b5833111a60ba44bc8131064e087c130825f02d607a436886c901ea08d401e8412846b25ac4fe83bc8393058417f896b0662072421888d305d225e40988c71053608dc12f816b09d6043c0218c550469072619881c905d627aa0e4c96b0016038c273807d02c212bc17f833108620b1c46982d705d225e40988c71064e087c11b826102d61b4436480f5039224e449d89270bbe197c5478990839303d4098896b066207242ef83b5125e26a42d241c9878e0c4c29081c9020a) (ReplayFast.packedGroup 6 0x30341a0862f113e32ac06980e71662213a178c0c5111a1cdc4518735114a0ae41d380a1111609842ef865f0fea32041a58349018e3034317889f142a0a2a130c6eb04c10ae6062827f130e0a2e07d889884ff223439b88a30e6a22943828b52818b223439a873704fe0ec42e488a50e0a228c050888b0dd603142b286d7022e128c44f85590c6e301c1c540c58cee2c9c062427f8762228c2fc85eb10da227c08b86010cee08f466a884f0936112403d83de819b06fc1a580cc84cf13fc131c1b70a7d08d61c884b50eed087634489bb0c221aa20f9c11f192d07c63a182b882eb177c4d0416585ea2b4c4ea81a708420f9c3c58743189209fa0b1cb5518a1033608e81a30a4a06b201bc447006d01ae01781fb01ea01ac44d84d908ca121c6198377072208743ff81f303e218a2035c0a1111620bc08f8ad3043e03044518507079e142c287812515922294035886d03f60334069889f0c6e33ea069c20d04cd03362f585df113e172c340407984960a2405080fb113200bc41783390f8208d416381d906b100be066833310da102408681d3028a0284445850b0a0e143c564802f02da0464035889b026601e419d8893192e0ec4449867110da028406983fb0c120afc25a86510c25034e44980a111161fd42a0898710ae17241c885dd113d01e608c806b113602844458a3d15a6087c113822b0b9201e44c383fb0a8101e62e480a11116187444787f5074e0ec424f88930bfa2b4403c88a514820d2c0b28ae3062101e62e7872e80d7028444586eb097204944528ad3043e08ac1fd85cf0b960e9c294402f8a1e141c564850b019a058c017889b097201e444983b307e100be2878507159204340e98a6f00d623bc0cc802f0f9501ae232850f0a0e2b24204810d01a601ac0a1c7cb060a345a069c17b01720a2c3678305090e00cc3e540cd819a074c086840902de04cc08c81750142222c28585070a1e2b24569835d043e0d64469826301a621b42a182f104561bec2e98a6707f503360e9810d081205bc0ba80a1028606641ac850f019a0f1a204c1d3095e139c27284db11260ecc283850f15920fc404cc0a11116226c09288a5013207541ac88a3058e258421b85f70d321b5410543f18666026644d886d0142222c44787f5024a1f0c45285cb07f6173c15f872f11e614fa03cc10d03a6139c287807313de01e404c850715920f3c12387cb0caa0c1414543c7805e02621decafd0a362dba189c1b710b50b6e446884f037e07042f880fb113215fc3fa8009046a229412581d5114618dc21b8b0b028f1a4c15886f880131fd444780a1111603ec44c857f046a092c16d82f5099e1bac49681250e0a34a4388852f0c6e18f4451874d1382151c2a48cd915d232542128421028e1f843a18009133e08b456942db85ea133c375800501ee0bf408d815b147a13441598425014a16ec3c387050466159c3638461029f34a4388863d08b1051e17a892d00c2053c16d40098142222c17a86eb125a17c419d8471111e1fd408d83bd028e0f1c3a48009073e0c4c16c88a519b2147c2b486ca878f028444582f50dd61fd4100856b0b1e0b6431a870f114a1d342a443bd8142222c08d82f5125a1bac44787f512d2055c16c820118921514452839f0626336211ac89f0142222c17a892d0be20cec44787f510da0a240328d0518b6079c11a8b9f04461d0c31c88a30f562f4c06083ae876f1e141f343b58aee0c1436e43a58142210c445438790521b721a6c62f0b32165c3eb8692868f172c1dd40c18142222c16c884f018222920edc1db05de036219dc4cf0663142c42743298e621862193c251034e0f8a189c7070e120fa2013c021004e094a063c695018e1a4a184c2c704a90c0637585e7131d0b5e17a86c6857315342a942198e321c6c1a5852a839f098c1af417f8bfa2db20b9c73706ba0d6c0e78262814303ec050413f86b60d7415c88c8814304fc4518313114a223405a830102fe002c4dd832d0676086444985e505ae226c1d480a109962b9c2bf8737043e05ca16bc703064d086644689bb1146002c417862f0c22096c42782190fca226a12dc737115d0866260862f0e0a2ef429086590d5610bc2a3417f860218bc18988a50e0a04fc45180b51132223c3fa886d0652086444f82890c7a18d44278a1b05ae13b40bf88930a16096c44d8bbd097222dc5d5852f098d096e23284d904b505fe31a863d0e0a223405a830f111e1fd40bf8309099e226c2978d0d105e01943e08af504a60ab4571874515d10c2638284bd177a338c45b8bab0a5e1d120bfc88d0e6e233c0bf82c70f8220ba16bc899016a0c4c09f88a3114a0c0410c828905fe1fd4436889f109e18d431783290e0a159c4d882d711260d1c1c0889b156208943c087bb05f20c2429386a685af159c44686350c7a2264451862f06520c4c4528705016a223c3fa83b90a160b5c44d8d0d105e134c57a852f098e19942ab42d789721c145de85210a5e19944e24219914618bc43686df05fe0cc41a6860b0722308451d8baf0b521b440f9838704322f945fa8bc109b20b5c0fa434d8dbe15fc451862f06521c1405a888f0fea224c02180a1113611943818c55105e1354032834d074a140431f84f30faa0d1c51481fb0406332451982f708c22ea42d343a5881610241e5434d8e06119438280b50c42))) (q (q (ReplayFast.packedGroup 6 0x4740a2817702420b945ca83e3016e1e32172cbe90d320eac21e87af0eb2058a0bbc203060215bc36086bb0d86179c4ad822b12fe069c02386eb0b72307c08e814519921d0c3bc876f024e2e5424883d702ee13da14ac05506110a26004822b0bce0134185819108f621a44978c8d02be28e400e40a78bce256c115897f034e011c344804d03f6029a026c251009a0abc10640a78012050c32483010aca08ac2f3897f0232047413b82e505460a24143828301f6217c51c89e10fc628cc1838187014d0a260a1864905ca0a8c2f3822b12fe046408e86eb03a625f435286b3192a146c14083a48287259446885e712b608ac4bf8119023a092c14a8143017601340fd828910ca03ec1768451079e1f74049824712ba1ad214ac8d105560d2415788d91292094412a805511a2092c144886501f60bb422881d5125605b44a384e717d2241a0a1c3010ada179c4ad822b12fe069c02386eb0b72307c08e8145084a108c3d7879b069e1a1409280b70756154428b411d852a047411585e7023e25fa08ec295028608ac2f386eb05fa25fc60f83010b72256c023856f023a13541d587ab12be1d0a08ec5e70456011c22082af023a112c1d587ab0f5e1d0c2128059004e2e82225c2af023a011c0f3820d0893030c1858a8c841b02945d141438456179c3758c1f060224f40a186bb09aa019461581e70592083401583cb0d221c420a1c5e7045624f437582fd183e0c042dc897f0ade012c22083ab023a0b240a1444198562dc45ed4295852a25944224295861e092c19c83010aca03ec41f8009105620cc1e788bf05da20dc1ac8295147110c61a0833f0e4a098e51382630e5d10b60508744859b159c32f86f1181a255c05b83ab0f5e1eb43ca86310d261a5421e82cc88570b2c34240b3815602cc0f144138c22112c0fd8878830b0d045138185107a11fc05c808d13e1102e32480088813263400443fb8d360ac434943f18dce2aa2109c60f0426211a16cc5e30cbe10dc21e8433016e06b457e871f0e3208a435d86bd0e161d2c2d984c905b22f620d6c5e30cbe10dc21e84330a4214942ab856d15c62f3449941a38a4a0d2c5d681a30bd206b21e4c6330f1a2dd2107c20f00110f1e00d801100320dc21dec21300110e9650280b88717016412b433b99ae21ba198c3f307fa144216dc33305b50bc637389d285cf17dc58542db83be1cd41b042d98a462a8a160c1a1033a255215dc48706ee306215cc2af01421a5425a8584851b1a2c5fc428b8e0a1b94331871b055e1a6213fc4370992145c3d583af079202f42a7426599b2270421042258ade089462c412b82560022130cb990011083611586f5131e25fc2b7839e80b70ea45e986f3184a047c116822f00b507b6172800882eb0aec461417185ce00220b7c9c119b2131a0a1c7ad07cd04fe36d846b08da0cfc176884b050e0f84008413793ba2852069cb730e8903161b384970711030626b8986816f147c5fb40a1856e110204cc16f197a05c203cc20d04c901ae49381251165018621d869a805f1bec09b400980d6224c07d889900121b7c050888b0dd604fc427888d005e20bc3fa850f0a0e0f3c56480c10aea0e7403088a30bee2ab40df81c100f221b406988df0b4e15e43178b0b1816313437c407980d6224c07d8899067604fc0508061114610dc2a3851b109e2234017882f155a06f4287850715920f3c1258ac306720e9c1ae83590132150c0f684650df602da030c00900d6224c07d8899109e143c2838ac901820e742ba86df0142222c446802f105e190451d85a70c1a00540fd81e710d9002609f884f111a01ac44980fb113200bc417889f00c2002445182d9114901860358893027e10dc2fb80fb11320cec050888b109e2234017882f0fea227c03c863705b62c2c3498a6b0562056c0ab80610df1030642783cf028501ae09f80c5113612e4050888b024a03ec44c888d0fea030442788a3005e20bc618811f15a60acc0ba806b113e18dc0f2ca6b02b605444b3815280d7028444580c5113603ec44c888d109e00bc417811f0dbe07944368c970c0601ac1d241e5909e0f3c07d889901a6183c13288df0f9505d6062889b109e0f3c07d88990182228c2fc85df0bd621b444f80d30c0504fe07d83311131031606284d905150316145884f0142223401780c508ca0984666827f067e0d04364813f02f6265c19c84a712c20d7c46788c90a820b045a840c5909e0314446828d114a03ec44c84650e66228c37d80a11116223c3fa802f105e134c13083cf04fe0d0440386df132e0e9c1d8889f137e177c2b38afb18ea18dc28d895706162fe40ad81e502e90a36062888d01421c4c07d889908ca213c017826104fe1b241a08313159909fe2328261199a30cc2878ac9079e0cfc14687ca84c31b3c182830718661f2a11fc5f90cbe09fa062c88d0e6a1cdc45288a3018a098425a823e84c31754050888b0cbe098413fc22b0779098632f85d50142222c3fa886d0c1e227c31b8c8106960d2406340c5911a1cdc4518735114a028444586eb018a197c2ef826105720bc41d385650b650986062888d0e6e228c39a88a50142222c130827f094a046468a81190daa177c32f888d0142222c436897f0682087c0da899711a626e2130c6d50bbe197c050888b0fea0e9c250826110da32041a58349018e) (ReplayFast.packedGroup 6 0xfa43b38b1505ee07aa2b5c71d0a3e156666c8744844307b40258733061e092c0a285c083d708840f54289841e0a222abc24f054500d601a81128a6b0bd427d452d934a1aaa294c2b516b1148e17f834118de07d2289c26d110d0a162be82850c59140e3068ca4810707042a6400981060022172c2e5001106160c280088427084c004417582ea002209fc13f001107260e480088a03243c00444f7911200221bfc37f001113ae51c800889d3248400444e593c6002226ec94500110a7e14f800889ab1ad400442d185a20022259c91b001112c65088008894b218c00444a18eaa002224fc605001101b6036800889372ce400444978dc6002224ac5d7001110a6214800889271bfc004448f8ef60022029c0530011123633e80088917206c004447f9432002223dcd2f001111e6390800881f303e40044195832a002223acb690011118e63d800888b72e74004445797760022137c26f0011115665a800888a732ec004444b949e00221f0c3e1001111064618008887f16fc004443d99ce0022176c2ed0011108e6358008883f1edc00443df991600221ebc85d00110f4e4ba800887a322c400443cf91c600221e0c8ab00110efe44b800883bb077400443ab903e0022190c32100110ea6296800885ab0b540044297852e00221d2c9cf00110e6e4e68008860326dc004408f811e0022046c08d00110a46148800885270a4c00442d385a60022143c28700110a161428008853b0a7400442e38c8a002214cc2990011024e049800885070a0c00442dd85ba0022153c2a700110a961528008812b0254004409181220022170c64d00110a8e151800885530aa400442df8c86002215ac64b001108461088008842f085c00442a185be002214ac2e100110a06171800884db09b443441958afa0652011c0ff0046144a136c26d1049008e4fb8023078109b6004815f191a0bb4583801c849f0a040044177856a0adc4ea41598356343a0a1c2f5016a29741158177157102be25c84d3099e13142578831116a22cc4568465049e02bc087896d11720564004886f042228fc42840af899e22b426288b3097222d42698831015e21bc4288143114d04de3078884815f02bc12784c5116612e445a8465099e22b42698831095e056445c82451512249409b80f503f62c8a0accb4f09f502be12584c5116612e445a84cf115a134c41884af015e334440b812f020e05b44da833503a62142057c4cf115a0f4c26288b309a620c425780af10ae043442840af899e22b412783d10496131445984b9116a11942698831095e26644c38a8b026605642a08655151202bc66188a6849f131445984b9116a119426788ad09a620c425783b100fa21bc127896d13d222e4258820511ce22f2127c4d3106212e445a84cf115a172444e823f99a2205a0e7c2a1001101f62e4889d076201f42b980df13d2204a0b1c8a7007e21c20a1c10d1301048632f8026823b1c2c5cd40bd8d0a02f4061825480cf019c00440dd9056047c4304067903e0d7a013c067023a029c01384df0dd60c045b786bb0a3614cc29a8719129e235c0ef8737039d019e08e80a7004e137c11f8b6f0a66012e35988d6804f0a54053811d028a08ac2f386eb02860c042dc897f0d86012c0d3812102c61ec43b980270752049c06e839a804f050c11585e70dd625fc0d3826d0b72012c08e8145014e058c164841f0ea6093c033802712d1058e13686950d3218ec1df843f17ce058a136c2cb04d90e6e1df8699049e25a2090c0a7024203ec493850b10c1048637585e704560a542dc804b04aa0b240a1897f034e0b2c1f38253183e0484664429581c60a540048939014e047446681df07350a560048295074a0eac1e74083810600cc5e08a38879f047405386eb0bce08ac60088c503be0e944ba873711890eae053811d09d2111c54f896511a21cdc053811d11a2269c4ba4295874a0c042b38294874b2094053850b10d1091636f86d717ea0912172c6450c9a2dfa14ac2e5052a0c2607d892a85cb029c11585e70dd61cdc3988c97060216e435d84910e32235a14ac6eb0bce08ac60080a7023a002432480fb120213a4223860b07be0a543584177840a009c22d40a7814e1314257822b0bce1bac18089650b7225fc35d83a7023205dc5b7851b0e320b9449589e512910b9605384af098a1bac2f3822b0b720e9c4bf811902ee0c0435d8b6f0a361c6417288cb13ca235a172c3010d761bac05384af02ee2dbc28d87190456179c4bf84b90d8604740a284cf0b720eac3d78775024e03740a181a702320e9c0258565098a0c24498896903f6002426e82e5125d0c264cc86fb0d650a26441800882ef08ac2f3897f014e12e418086c30dd604740a284cf0b720eac3d78775024e03740a181a7009615944b284c5126a249c481896903f6275c00482e51271050e2f3895a814f0c042b786c30bce256c115897f034e011c3758c1f023a051405381fb04a201343d887730286049c06e89688287069c02381210611029e053800902860c042b786c10aca179c4ad822b12fe069c02386eb0b72307c08e814505120b94090830902ee0942184c2af05960f9c3a480271a010b962f3824b05ca0b1c15782cb084a1ebc1d583b9086e004c349862f0552168461e85a882ef0c042b686bb0bce256c115897f034e011c37585b9183e)) (q (ReplayFast.packedGroup 6 0x87c07180e701ca010204dc85100ca17f426788550fda09541298203199207f43c781830252026c0df82cf180a06a40aa412982520f9a0c1c24b01f6217c36f82b105920abc43484ab030a0bc438d886a825329a454981ef15a103f603285fd099e03ec42f885512be2e7c07e81fd025209544ea8ad3055e11241cf4129845618e408b8c9906ee278207ec0fb10be1b7c42a87c102fe079c31c866b059621a2037c03b10b207ec1de884d041e085c3f18853060e17f407d885f020201bc0748851065e04b41d2832081d31fb417a832510d2034c1158c9712e2048419340d381f6217c36f8423136501be01d885903f60ef4426820f042e1f8c429806f01b617f4267857f01f6217c42a87ed10561f040bf8065058e087c06980fd01c6214419c8223173e0d643a88639037a1ea464c85510711038e1838297058a0c1c08086df12ee0cac41e8703146613bc24340d382fe087c3e082ad099e1fb44b48a7118c22b7c42880d302320674094867919c621aa037c30701f6217c07a810701ce03944b4882b10a205fc10f8041941a0caa01dc0fb10be010424280f50dbe038c11a839100fe15cc41584d30fda00ec43587050a5e01bc0fd83bd042e083c42687e30bce2b7c4b4830d02ca2144361894310c101be07d885f0dbe038c11a85731056134c1c887ed13c216a42b285d50c16183c434884d1902048432f8adf05721d1201dc8531056134c07d885f05da03a43f1803500de00ec27584e505521e4436c83ab0b5633f421840e381f6217c317840b05c20b8c56284f909fa038a03fc0fb10be1b7c36b846708d20a243f184eb05c20b8c562404181f6217c1c886df00820a2427e83050681010607d885f072215bc26c85730082145427c84fd00fe18bc20580e3948221ac50683430e5e0a64392860280ff03ec42f86df046a0e4452a885101c621341a086d91945010607d885f072215bc26c8861090215cc36f885305c2103c20c861500821f8c0c183bd109a0c1c03f851910d2038c4288c5f046e21aa071c0dd192d01fe1de80e30da216541a0833f07b631bc148807f03ea2d2a0c1c0fb10be0b841c889e10db2214c154834103060eaa020c21700820f541f0456f8dbe121c5e0856e8ae703ec42f83910dbe09142b68bdf0adf119c234851505120b8427583f28adb03ec42f83910dbe043c08387e305120a0c2e84559884a1f320c2c29705fe1bf41d282ed068207d40c280eb14b1152621b84cf0795061e183833f0682093c0c3818301720efc16880910551108e27684228957102c335449189b62182211c27d10a10f7e232899c84270b7410943a38e6a23f439483a306bd0f0e38386330e210e8e29b83aa86ab077c16a432581e2214a13ec5cb0b9221ac028886084432adc561868483df12443e441cd8a860d7a0b2c705024a14842ac8ce2829b0cb4192413d80d21c42037c1ed0e660d6c1af89f3037a078c2a480cb01ae146c15486b10c3609a437e833880d3134c31e86350e1e18dc3f68855016a14bc03682f901ee316c18685830b0e162c363845f08c203840a784c902a2054c3ac87ab04ca07042a28069162a0f0c1d7866501421c6a036c0b509a614bc036871d0a3e02dc15b8265138202943a187450fbe0594116866680db0fa417b80b509a614bc264826500de064c3a6402385be0ad456282ed00da008c41e80b390520d02036c40b10ca18bc13e4023839a0b7c15a8ac5004607bc47e4023839a03c4059868901e220ac0e681bd081621941108535125a13ec3178855029a01b40d981e301760f7c011406d941a18bc30d81da8047053450682df056a2b1434480f11056092c0e681bd0046217c233800d044213ec17681ed016a02a406b83a300da04f41aa821f04921abc56986190cb2171c06e804b095a1c144c9414d85be0ad4562868901e220ac12581cd037a008c42f8467081621941108535125a13ec176862f10aa07b40d7899709fe078c05d80d707460d541ef86af00da087c12485c715a6053425680dc87bf134c05a85d50b8a29ac4f385670ec6054410080a1073d0e8e0f683a284430b7c15a8ac505da102c432862f03da295450b83a5107a02e4110884d065a0e8e1ad86a107bd09f642682218be629ac25541cd83da08841af40f183da07341af80f104431ccc31781db9482012a078c0f10d12073416a84fb03da0d7c1a18733050603ec025885f00a2218423284db02d206d43f18307143906d6087896d17ea121c51883a3055105a6367834081e313f40b480f105be0ad456241698d12073416a84fb03da268c0c481b506be1ccc07d804b10be0144430846509b60e6403982ed0fc503c634481cd05aa13ec0f680eb01e2060c11082a5050e093c56280b906be0d642228a230e6e1ccc0ed8313009605a4028839910c1088620c83be839b23640e6824f068608840c48259860e0cfa110c8d903df093c27e834283d70b5417f8616809b092c2bf850908e2105c20c84050fda215405a820518b6214c12c886903da0ea42f984d304fa34a457a82a903de108c10d801f03d613ec29a82210aa6068c31c804c83d7214c1878c5d03d6012a12cc20504b1108e284820510a6316c0a2824b0afe103c20281ed06720ea42f984d3061e0bfc13e81ef1a522bd410d801f03d621ac37e87330846245a0f5c205016a1fb442a852f0ad6) (ReplayFast.packedGroup 6 0xee3f1853501d60532011c85303da00bc01b884d007621444c1896b065a002c14b89f50362289411d81e30162032c06b802305520974355403b864a20ac01d802f10d6003c43282f5125a010201dc0fb10be00bc435805110c2119401b884d10a607b4007873709ae0e0c47e8023049e22bc15181fb0bda28c201bc03b005e21ac01b8851001e21944298173064a20ac4af804180d2290201dc85301e200dc1258338806f092c42981ed007600dc1ac8a09074a1c8c46c81b08077003c432820510a617cc0f6802f10d6108c01b8173015a2f541ac821f048604640de88d904a620ac02c84d302a201a4535403790a60cbc415829705fe00bc4358705001e219407d885f16820134562402f801e219401d83450bb2196401788610dd2159c2da821f10a600dc42886fd194e0cbc1968522806f003c432803b068a176432c802f10c21ba42b385b5043e0fc44078675006e12e442987330e2621543f682f512ca08bc116884d05d6237441580dd156624b420980b9033616ec1a781c10f32054407b8748807700dc01788530e661c9c39586d504ce0d02017c00f10ca214c39986190df61c9c32c83f1074e05040178ac5127e1114177803b109a03ec42f88eb164226c431783770d6213c426c83d901a20f4a01dc85305d61bec3998141007614e449f8ac506b60ad40b8809104d20aa201dc61b10a500de429807f109a0bac02088510dd603ec42f82db105600dc28d85310a66218406e84c1093200ec407832880771ccc27184470abd00de4298733001e219407d885f0e721cac47e8659068a0fc401d8861101e138c01b407f90a607b4125804110a61ccc0b9835f03be0ce2020c8530dfa330c42980410e6601be47e835e808307b4429403b832e027c021401786ee2bfc1a6400f81f6217c36f8853016a005c00788690e6e07b4205803b077a12c4020403b801e21a405a801710a605cc39b83d303be23f41d28338805b1cd41af400f807602d400b885300fe18bc387802d001e01bc1de82dd19da0a8c043c24f11fa014a037c8510c5e177c34480fb10be1b7c426822b004e048432c868d10d61c9c12888950da207ec03780130b41003e016807f0c7618cc317803b0bbe1a2405a801710a603ec42f8a0306aa025c435882b052e21346408b43044a06ac043800f05520eac50b85091589021e28d80fb10be21543f68088805b01fc31d86330c5e00ec2ef8689016a005c42980fb10be21543f6873510d632045a1851b0356021c42883551056025c4268225005a02260fd8217041e1f8c06d809b10c2149c3c6838b0ecd00b6429873510d6146c043885105fe0a5c2ef800f05520a9c1a9837f0e460c8a007c84d10a60d54415851b01f6217c42a87ed0112003c06d809b10c2149c22c83e90f1a1d9c3a88cc916be0164016409b89ae290a007c0fb10be214c17687e3006a003a04bc3bd05ba0cb4151824f03c1021e42980fb10be0c3c0908051109a21841de82dd08ca135c151824f11fa07740e4804307321ef4060407f8076177c05a801710a61fb403f873510d61c14640865f16861a540d582af05360484063407f80fe2904435407f8076177c34480b5002e214c44a8a0310c221440378859101e1adc41581df03ba302c539884c80df214443080fb10be1b7c429839109c601fc24380f50ada014c41580dd037a219a01dc0fb10be00ec36d846900fe0a7c48e403b807621ac3828117084603ec42f86df076a1b7418387e313ba13aa01dc423016a005c42980258e6a19fc1d1401781f6217c36f857f10a600ec42c806f09ee005c42682dd012e102c1708ac508ce009404384230942045c1ce8386804b00ec42c8097081621a42fb862f086e1a4c32c82e700de03ec42f885309ee0b845628bf9002e2134267857f0fda292443083b3004a15e408b8346804b10dc34983fb0cb60fe460780251876031437c85a30aa1025e4298017109a0b74037803b10b203ec42f86df0afe0bb425282a90546093c0208725010e061c3f184190a2a13e465f872e810f21a421b85e5099e214c07d88550fda21ac2a1870514260a345a1865f051633b45ca86330d322b8c41583e9038202fc5798c6d07121522020c2dd055209bc30680970812168406787330a59005e00b803b10b217f4125806f01f6217c42984f7099e21543f6862f08160b844348ac5086e1a4c32c8041182a21ac0c28a4910a21f0c4304041881621a4317803b10b20b9c16585fd086e0fec03780fb10be214c27b82e1158a119c26786df10aa1fb421181170dba0bcc17f882910a2007c020882b00ca2b0c2a98b9f156e05941f1404181f6217c26787ed028a25b426d886110ea1afc1608684802f01bc01d885910a6005c176804110a20cbc16a84dd11b20d5c2ab4041828a17f426780fb10be21543f682f500821f8c08080db060e03a4069820303fa1f0c1158bdc8083133c07d885f10aa1fb4275839d021e045c5e087c30921005e037803b10b220ac00b804110a203f407b811b14e10106415806501f6217c42984f70bfa092c020821f04aa0b1c15482a3006a0a0c00787e280830bfc42980fb10be13dc1258041001e1f8c14181f8801f0bfc36f800f09d613a43688985010d010641580fb10be03d40898a7109d604645074017905601bc01d885901f6217c006801701b60c1c07e88510136)))) (q (q (q (ReplayFast.packedGroup 6 0x5ba052c52f08ca2664253851b0e3233644e080a5098e1f7c1dc8043133d0a460c48290827b019409e429b83120724067847c811b023420b840f169a0aa214cc21705c213a2148c19d032e076a145c1cd06c109f617f823b1a423282138c30702fa0d02134c6c30701099e2038128836b06d464742658306076a131c373090d09860c181e084bb0d6c1af88d9067108d61ef82351021096e1bd851684a700a4010813c848f04240888802848712fc5754237895208d60dc81e4844b19640ec42218506200a10cc17d08a5085616f8500833306a40ed400f8332003a105c50d001d07fe282800e8397072c007408f811e003a049c093001d063e0c7800e8217042c00741118222003a0ebc1d7001d07460e8800e83a7074c0074105820a003a084c109001d025604a800e83f3143c00741818302003a0c6c18d001d05ee0bd800e8317062c007417d82fa003a0f7c7130a85079e389873a83cb1c4c2a040b18e2602c20f1c7130d05012e397804a83c31ca402541db8e4e012a0ecc72b0095075629b804a839b1cd402541c98b9e012a0e3c53b009506c629c804a835f14f402541ad8ba6012a0d4c6750095068e336804a833b0d1402541978e66012a0c4c5cb0095061637d804a83071bf402541758442071a0b9c52f04c905c637881a282cb1bb416c41618dda06b20adc6f10431055e3728718827f1b3409f4099862a30fa006c00d013105360cf82c082931bb44134141898a253209ec5f70a9104a61b38384823f0bac12d407389ce01ca089c29508e9043e0468462821b002c63240d18aea034207ec40b05c903e610a8b8881e309b418e4039848a00e201fc03f0fa612241d94099820e0262075c287068503a6298804a81cf1b7c1fb8646808f011c0248ad30ff1039605482d1011a084415440e3849e0cfa06ec28702c1035e022804904a501f6273807c81a7003c285892a81a30b8c27540cf857e18b2060ca1b001d02b623389c2814f1c145de409f8a0e003a044c0f9001d0076044883901f62404007801d0936333428789ec8113134c01a872c809f0e541304031924e047c459401d860e0c14018801d0a16013a00ec30700620c1440180fb060a00c4183809f0f9e0bfc40b87a106ca0dbc36d86d50d9e1fbc2288bdf090e1f1c25784db0bfa1f9c092804b03aa007421b85470a36056428e872f0cb21a6434982c90111027e1838305006203e440140678346029c0338717168d019e5c7831119b2199435d80a10e3d00c6033810b0126091c04f80b901a600c4056819909fa0cf40658175060e0bfc36d86cf0a162fd428788ed089a0cd425980d880cf024c0858247015a066419e80cb013e02e406980310126030467884b300ce158406c40c189fa0304288409f8126042c056819909fa0cf412380cb013e0044060c48b017d027e056810b0126066419e809f0db20304316409f85fe042c0498247015a0664182830701a6244404f83f7006213f419e80cb02ea18bc14e80cf0daa0342067c511039a0cd4476409f87ee13f436a86cf013e033c0ff84430a21034e049810b015a066419e82470196135405f40d183b6033e04f8555177d032e1688211039d02b648a80ad03a602fa060c2bd054902b604980ac817f09dc43840ad8422116a04fc67b0e5d026609680988137119426c8a88812f067418c4091816a05642f48c04811318ec1e4407f90ee1bbc43f4071814206ac06340698a16214a02cc10d001d01460e08c3b02ad01360fe822312d20524569403d8fb60f9c3348b2c807704cc03340398dbe0e44484810708d22f7a01ac50b001d00be1e88c9e804b12dc1fc402383b2003e007802511d62134432802311ce21a2012c02310a60094415833305ba13740ee81df11b2150c127833f06860bb436a830713461f8c397807104220b0c1384025804a008c4348853001e21941a18a0d049e00bc1d18ce910d500be0118869001e29544288a0d049621942f588550fda134c694863717f200dc5208cfb10d60c2c0ad80c71596082a016c65d04fd00960a2802310a600944b582ff065a306c16e823b03c22b3c075803c804b05140118853001e03ec42f80250d9e1b6c1838305067a1f8c01682dd04220a8c0e78913006a00e40c48487035e15741af402d90a60c1418387e3067a0b7410882a3039e106c27e8514804b2144012827d067e093c01684d3004621a400788650bd609f42b3895705ea051412587ed0c6e00bc43586fb10c203740f28ab2805f008c434800f10ca17ac42a8051182a0b32016c02310d2214c00782dd10ca17ac2b3895704961fb447e802d0c6e21ac640865f0696031a012c145132e214401780fb10be0094435805110c2119426b84a709fe268c28483be804b008c4298735100a0092017c851004621a400788650bd6134c017886b0c6e00dc01d8a6b02b500ee0118869001e0cfc143824f10ca18dc5fc824b0bd621543f680c70cb2098c3978a270a7a268c56280b901b6101405d840c806f05dc34a82ad055e2752017c145132e21440118869001e092c43285eb01f6217c3f6871300a20334189886108ca12b425383a709b2216421b8bd30c6e262c37c869a8047003c4328853005e21ac382802308fe0104192882b027a00dc4268023064a20ac17681690d921b3c344800f10ca214c00f803b1259010639b88fd07a5) (ReplayFast.packedGroup 6 0x22cc049800e837302d4269803703272edc04cc39f013103a60a280e90496081419c8193031a06060a3835f032e24bc17f8b41052e07e45bf414785020bfc18940e98a26065c0ef81cb03ae02e40d4826503da05140a340738fe20cb4023400f8222003a010c02b0082032c0748021040a01cc04688e7109102360cb81ed06b501ce10288e709ba065c0e982d5020a13ec0af814303f201ca010c0e9049600ac010833905da0bfc52a8313030205f414081d7011a0fca071c24b032e07b4162825d03b61b540714021819603a410288e7019603a4015832f09f6050c010819701f624bc0fc815f00e7074404f8b7e8043032c07485f300560cbc05a84fb0286081429a804703a601cc67d80cb01d208142f9830d00561c3c39f835f058e0eac0f68251149a066c48580fb044e008403185bb036501ce0c481d3052207841af8271075620840dc80731049050e10285f3028503a60158041019603ec0ea81bf032e03a441682dd044b06341ac40e98a2618dc0e98513044a0224074835910ee0b1c173422583ba21f20eac02b01f6032c0ea8225107e20b416e832d07ba0bb40a385130c6e06340fc8181060e33ec41b81fb0126003c19e81ce83030d0419f8181050e252a0a3c197028e014c36a81d70625089601580cb0666074c43e81f9042a144c47d82ed044a0d4c04f8c0b16b20efc14387cf012610f2112c35f058e0a0434a83130cb21b540ed421583a6077e0cb83d283ab00ac06585d90522021a0dfc4dd06b60b74416414b8312052c0e4845c8367275421c8a3c828728ac0a141a385ba33b20cec1ed028d06660e582b08263060c1968130813316ec04c8420828f065c0cc835f03c206cc15840f180b21c32061c7c500f70c1c10c4075831211ac0d883b1095900ae05f8041019633c4078826d018600ac2ec8652805705144dd826d09a6051c462807504da184417689bb08e200ac317807b052e0bfc5a081f915b101ee19b827b04f20674108824910060c1c071402b9a52231403a826d0c2226ec5fc8c1919f600ac0fd8d2d025209d419b8405063e0a5c5a08ad880eb0bb403d807511760c4a0a3c3b905da051c31781a3052e0bfc5a0834106262b640be80e507e5068e176814509a60cdc0ce819f042209c4401419f85520a8c0478093093a0fba0cec1890b8a0674355842f0a8e146c025414799f607ec0fc809f15b20f0416f82a281e3010406580bf018633c423887fd0496067c31b8bf90bd6134c60c8cfb1a5200ac09480f1086607040df81470d35067e02080cb0c6e17ac46087fd086e0fec21b863717f217ac269854f183234a40e081bf04b5030e06180fb1196043e4dd826d03f2027c56c83c105be068c152862d011e1b6418940c381f6232c34485630c6e17ac06186cf062607e4150808f013e0f04605843c818718dc1258833061217ac3fe810f118a0b9c21b88750d26030c32c809704ca229a04bc2f5006e1a140cf8096821f0bb402c84e705761b6c08083130726043a0e8c1c901b906b60328b3302fd03c65fc854f1a52099c60c40e985da016427380e90d9e1b6c1838bf50f9d03a60748a01062503a60e88312810f032c2f580f080830bc4020806f810e234c0ea806e810f07341a3406f839a0b6c0f086d5058101060ef82f1039a01bc043851301d207640d4804081d30bc40438513039a0f4c07481d5039a23f42ad81a90a020854294408785e20734065828b04c218dc2f58145044a021a037c1df05e2073403781ad04c20a2c17841ad828a0bc40e6828b03b206b447e847703da0cac45e41ad8cb206a40d6802711790a2e0e681d507560d1a043c1cd06b6021c5c5406f819617cc17881cd0c6e0a2c11283a500dd08960e682248517077c0a282f106720a7a0efc32905e20a9c0e6886f105a0cbc0ef828a854f0ca415380cb05e207341a2834780460d7a1a2c5f3039a0b1c1d581ed03aa21240ec863716050a9e17881cd054e0cbc19ac035066303ec459432b83b21964013818903c10ca61788325806a0bbc192832781f621f2192c2f105b3008c0e680270cb20d7c16c81d885df008c0e6818906be0bbc1d54225858e0eac34a81d504490a2e1458323875607541304321839a014a18ec32f05690c5632c804a86270a7407180b886131ba43758162860b081447342f181f600d4465413185fe328415e81d702610bbe0ea81e085b7008c1c1429f804607341ae40eb801e0d0420c809310521442069c18102f6144405c824f0751032e07580cb01a607bc18488d103f2027c0f68905050e0b7c176829f0685032e468818d06120bb416d88d1061207e406982ed013e0efc48287dd050e0a5c0498343067e05ec36786d50db60eac0658359054a073c19c86251222012c24384db0a7d03ae46880eb031b075c0e580b9049e06341a140eb861223441af809f03f20eac482817b01d50a4e047800f030205f428883a9011a0bba082c1d306b20eac0bd834305060a4c007810b020a0cc2177c28306610b9616e832d06b10b6e08481110fb9034e07d80d285b307541d542cf8c4e189433b42cd8e0a147c0b742c58cb2009c0ce42c183b20cfc0f0872503110afe0be800e857b0d040bd80b885731bac3d342b586ba072c1d5835a8563075c05c42a786b60d7416988fc853f06040be89050fba0a1c04982a4853b05ec1a0416f8a5e)) (q (ReplayFast.packedGroup 6 0x233417f84970fe6310c09c80e51005001e0ef800304ee000c06586370c5e001c2ec8567001e1c1411a81e70dca03ec4658513004220cc02c8047114e02fc4dd812505ea2334363846509b600ac1dc84cf0702010c297802d01420c4428d8cc50d9206d2016c00f046a049437280fb13aa28f438e822d01c21d92015c0cb0c7a18d4317800f0dca08d4462821d0cb20fc45e68c94800f000c13b8003046a003c37280fb119600844198871000e1ff445388d5010e0494466807d118a133c0164007800603ec32988ca800700ac1b380cb0006001c5178872800f00bc0058040800700ac01780cb07d60f941b38007000620044b588730be608142c8402f8056003c38288a9001e1b941b6836b05ad00ae015823509a6003c37280cb005e0c3c07d8705008a2054041887d19de081462d8070810703340174045801e1c14015823509a61b94065802f061e01142f9820518b6035c038c1b90e2234a42978af5010618f42b5851717060ab41034045801e1c14015823509a61b94017830f019601142b385d918fe14bc06680710a3e27042b540718196003c11a802b0ace1b942ec8c7f0e0a1c4431e862f1a5201c428981ed09a6053c1f484c90f121eb40b9852101d2020c17b80db01ee0c340fd80f0819b033401540e98ace00041c08230808b00ac0178145008a01043f84045801e08d4015870509a61b94065802f03b61c4469485130c5e18f40f680cd008a17c4074808301b603dc07882f9150d03c615482a301260a0c3e740e984d224b2022c235001e01140b740cd828a0102022c877046a003c28d8521102221fa020c32d01d20b92017c02f00560086023802103b613ea010c02100e20bd4007870501961b9411a85670d8e03ec26981cf125a03345208d29010618f408d82fd08c21344117851680430084065800f046a0bd449680cd0dca011402080838196003c11a8705148234a431e806c808308d40078005023601041a48a3c808b032c007823505ea24b438284d30dca2904694863d00da0b3407b811b099205440418a3c8043032c007823505ea24b406681250e0a134c37285eb0c6e0a345ca802d03720c2c1008020805f003c01580cb046a17cc269820518b6011c0dc802f09f5008611a84d3001e011408d8151147a054c0e08020808b03ec06585690f461632017caf5005d00ee0e581d7075602e41278141054900ae01580fb0076011441f403b892a00ae015803b01e21fa4082882d00e2212406982dd05be0a1c17682a30422096441b40f1805600ec082804700e2144c0f6800f03a607e404f8a410c5e07740788b58820b00ac065820513ce050c31b84fa81e30a1c17682a30882024c10d403b81f6032c41f88b302860412015c02b007607ac022c29701a500ee01580fb03d620fa015c047016a00ec418800f046a049442080fb107e032c01588390be2133c094802d801e1c1411a80cb0c6e10dc1468037172a02440168692805708d4015800e8077003c0228235007613ec0f8886e8077003c11a8125020a096c43f80f10346240c0f784cf0d1200ea12dc1f9046a003c26d84650b92027c0df83c703b610a42894105820a08d20f8c1a30d1207ba052c111021220da022c0cb0be6011405280fb107e076c094c8490852034e0fc809f1295029612e80cb001e096c06981f9046a003c0ed80a5099e007401589390852027c21340a581a6076c01dc1d303f2003c38282350196027c5208d290c7a00ec21483c7084e136c23285c9037d00ee11a800f0dca24e40f784db0b9200ec05240d383a6032c11a800f0e0a17cc37280fb040a25a407a80d3125e20745ca81f117f2133c09440d383da08d414980d301d507c60078705046a032c31b81a5167e2e541468b1b15c607c212ec0cb046a003c092825b99d213ea093c7710e92088c17d8126846f1b3c23f82bc846b00d407d88cb001e082440e8a40846705f43f74209804601220c6c1ed0e6e11da024c73707a5011602280491a0904a606585f3001e069431b86e51a322cfc2c784c902521b0c02b84210a9a2cec0c641f1899206320f4c43b18950186165806083bf290400741db819633a400741d58212044440b40718196003c37285eb0c6e1c142b3865f190201c45a141cf85ea003c38280cb0dca159c3638a411a5218f4166816f07d22f340f483f10e2e0c62082c0fb10fa232c1998104837f2a2c0cdc2370945064e05c824f068503c619980f0831b1bc42a68ae8828f19dc16786b90586078a078c1d301e103a613e819880830bf408d823309a20eda017c6e505ea01344af81f08057027c11a402186920e3a007c021019600ac020800f011a021c017820518b6239c102808d11ea089416383ab028e09445268b83033613ec02f8638805f0514074818305fe295418981d7005d03a6269808d0a2618dc61a81b9041208041128047016a0b1c16e83ab0d2a21bc0cd81770325003e01080cb005603a4182802b031a003a0a0c18b0685003e02080cb0056008407485eb0282003c196887d00e70bfc5a0829703f22d62007c0cb004200ac0748073037207ec344814506720b74007808f0552073c14388f0837318dc2f58cfa801f032c020802b05da0b7431b85eb186a0504344831305e60c1c4968cfb03f6080400780b9049e116c151809501261f14327400f85da066c0bd81b9102e) (ReplayFast.packedGroup 6 0x42004c0070012062405f80a1022e09940b182bd0512125c054846f06dd002601a803f002e01640fc80090522003c01781890142045c176807700fa0a940e880450202027c0ee848680fb011c05a81450c5e053c58d809f162e27b404b8874808b003c00b84db076612bc1768047031205140508471022e0a940e88045020207ec36e809f05e60c1c58b89ed084e0c341b2843710ea094c2a3814d0366146c1f1808280ef02840af82a502020312022c1890142045c152804508de0ff201fc00903f200e40a781d08073027c5ac400f8312005c08b84e704ba096c067879d041e085c2338371020e0a2a004c189002e028408b833304ca058c15e82dd015209ec139846700ee08f411c86dd017223641fe80ef01da071c0dd4007800e005c004800f007e02fa007c017007202fa003c009002e0284003807d006a07bc18e4009801e0022006c00d1151005e00b80af0252053c00b84ed0142342c00b84ed0142045c4e140af822e0a9427680a105fe1b7404cc467020206e4120820f032a006a043c30308ca027c09c8c9b010e03ca00bc035002e22a441a836b06d2028408b895911d2172423286dd05060c1c1b281f9013e03440084051819a09b200bc0350012014400b820f042e09c440b401784b622b405788a71062062408b80a1058222f42fb8437002e0ce4437813d06ee05bc31782e7058e089200bc0a1054e005c14440518132041402840998012062402882bd0672026404f80cf028207e406e81d10031037610b820f057a07ec41b87cf0f8e0eb411240cf842e083c15e8189022e02843ce8371043a03c40ee81c9019e052a062c3790db9026615e8117018a0974094814f0f3a027c1e340518012096c5168189022e0284160809901ea0f74088810910420b7c017812501ba01440ee814306de07241424051814205bc118862f0f8e1f3c01b805114e2257c026839e81bb0bb41fe40998312045c06e82df024a027c04c81f9025e07740a181d0825f02840b78487029e107204cc11704b60284160802f016a28b402381f9090605bc317814f006e2d644f6894b00ca257c0268061173e0262092c0a1028e02a407b8467070d037605082c1022e057c07381d105ad002600480dd020b0af405f40dd822e027c0548265017d002601a82cd00120b8c0fc80dd042e08fc1838219013e006206ec8bd04b622b40fc82e101ba2c0445a40dd80b2027c06e4009801200d2017c98904d6144a004c2cd05c607bc09781d3024a083c10b81f9013e0024213807b0fcd002610b820f02020af402c80a109b61724017819b090e0dc40828008825f068c097401d899e0072097c25b00b2049438280b5022e07e404f80a90baa011c06e8939120621fc2138b95099e069430e828d012209fa06ec0a108ca136c2e4819b090e16f41e3814301b902a6050814704220772004c10709b617240978ae1013e05b40f280a900110b8e68382e3057a0b34178426b931209aa171c2cd05be0b84171814305e300d419c81ef05d300ec1ae42e38e0a045c4ee816e85c3045c050821105ae051a16fc0a10512099416dc21105af027c0ee42cf83de0d6a166c0a1002a045c06b80f1013e10a40ee400386ea000a14cc299000503460688002809f013c001403f807e000a00bc01700050b162818002858312ac00140398072000a04dc09b000500260048002842f085c00142bd877a000a109c21300050916122800285770f5c00142b1893e000a153c4a500050a9627580028537112c00140fd81fa000a107c20f00050a2e5448002851312840014283876a000a09fc13f000501e603c8002818b288400140218042031213cc9bd000509be6418002826f04dc00142699102000a133cc21000509962bc800282cf059c0014117822e000a130c6870005097625a800284b7180c00142598ce6000a127c6010005005600a8002846b2afc00142318512000a117c48d000508b65578002844311ec00140f981f2000a10ec4790005044e089800284372244001421188ae000a103c26f0005081622a800284032fbc00141df92da000a0eeca330005076e1f08002839f10fc00141b9883e000a0dbc9db000506d601087b882e700842b8412b8256000a0b7c9e10005058e4e4800282a70e6c00141518602000a0a7c2e30005051e2d280028287166400141418b36000a09ac60b000504b61ca800282530b84001411b872e000a082c59d000503de1ce800281e3167c00140e98b42000a073c5a7000503962d4800281c315dc00140db8aea000a06bc40b00050336306800281970e3400140ad8722000a051c60f0005028636f8002810f06dc0f24083862a2fa203ec00309da045c36f801501ce124c205859f076613ac1b1887b0fee041c09689ab01460062038c0030dbe02b2036c65d0c661a4a022c003022e1b7c2d3829b146501060d2863304fd00be0018117144212d42498146805b2ed455b402b844e0b2462840218afe000a007c8a90dca003617a8434800f002c19784db0f2e04d400684c30cad000e00188c103be032c003862f000618dc46a80210bb2159c11a80bf052a09dc31e8635001e1c140f3830f00560e04016883305d2058a016c0030ffa18bc11a800f019601b406d82f901ee0c340fd82a90546024c1104021800608d405f800f03ce123c32c85f5000608d405f800f014e))) (q (q (ReplayFast.packedGroup 6 0x13ec00f8269102a21f42f38b47192e08ac01382b7034e196435580e3085e02f438b854a80bb028c16e82bd065a09cc11d819905c90126098832d04fa066439e89f503dd008607d8021002a012202bcb7d0d310126459881511ca162441f804d10fa0064176851109fa012402b86d90681012600082bd05ba028c23f8049046d015e13c80b280330af405181290031013600086e70bce257c026822b004e2d1c64b82fd02ee0e7c3a4805f03822d8c12a4049849221e2015c6d10051008600b802b004202b405080c1046100ce0008165142500b62918000804300043738021061e028401680f5022204241ee8b2502020fcc3e783fd06e2179c56f80330e0a07dc02287e70e0613640cd404580021b9c0a4842d19c500b6050809b03f2027c016803383060bfc14b8cf4805b290431780010e0a0efc14b8011084e000c290826716862082015c02b09a6254c01080d30136063c477402b802e02b4050802b013e08c2015c02b03f2027c01680d280570004373802b01ea04440ea810905ea25a41b287cf040607f4126897115be009c15b839e8057026c0fc809f005600b606887c5020200b436a8218805b028401483070db900ae0008b17084e07cc5ac40298db2036c67a402189a6254c052809a802f028c05082bd036e0a6c10886d10db2027c67a400786ee2cda000c045000e07ac0004007800e0112007c1db0021001e000800f05de03ec003801585fe030414b831314aa23840eb8281053205f408a8292801f003c0008007000b0a5c002400f81f60114000896b001e1b940038589002e240441f887d0bfa0a5c4708405025200ec014801503de24bc5be828d027a0b9c5af8633004100a60948007022e076c17687ef02fa05a420880f0802f00040078016803f04b410b80e4802f03ec12e8007022e0a5c47080cb0252076c07280f1041e08cc0b4400f81820002004c0d7002d00060228001001e0bba002c1ff041600aa000c00719e203ec007802300ca002400380b5116621f44808049125e00f4016800106fa001c40a801f028a17f40d282f500520d2c019876d00ae00140fe810312d100a60038815003e05142fe81a505ea275451e82230246015c019401f897a17f402e820304ae25a401483cb0d222902000c1450bfa069438282f5000e20544728117124e137c2e4806d0002007c1a5803300ae001409340578f5a17f43828007102a23940b987490d8e118403580210a2e018c0f440338eb61dfc1f381c500c610ec1658061019218ec045401f828a06cc47c8a3d12d21b34038811903f6042c0b6803301cd00062e481a50bfa0bd400f800100ba080c12b896900ae00a403888f90696153455b8425036a0f143e686c70d1e1c6427a852a80e311b4176837280db1c141f686330cba0474030815b06961562035c63b148100b601183390059019600780fb000e045c01e81ff04160f3c17683bf067e1fbc367804e807b04a40a781ff11c100c639b844703da035c358402d86b20eac0bd81ff04160f3c1a14009808a003c00380090252053c0ff802b81f62382007c045000e003c198401981960392007c0fb0032001c00780b50312205443e8291125e01ac48084cf086e00ac01688750a8e053428d804b0cb22fa4164842a805b122426788e505ea257c0328031057230bc1218a6904bd00ae0038291125e10dc267881511ca17e401588750a8e06841e1803c805710dc267806515862e7c015802c80d7003c00380b5003201b425c806b124d01b612e800710fa0624035806d107e074c176807102ba03aa038c4fd02fa14440ed87ee80db001c49388e505ea045c4af8031057229a410f8403074e12ec4ac815908be18e2035c2ed04b100f603583af0f5e1eb43c1803d013a070a035ca6515a201740ba81c3044e0b243be8be9178e0adc18b400f800e0cc407d800e80ab069c2dd400f800e0bd405a801900d6249c25c82650312001c08b805512020ecc007822f077618bc4b1826c80ab0b740038927102a092c0c4811704260a4441f826d156600c418d821f0566054413086a300aa0e9c1e68659185e055425d82b10382151431786f90d2d01ae148826d05ea0624003806b0c5e04a40a788e1036201b448085f7086e0c54349406d849e0d4403a406b857a001c158800f01be04b40c387ee80330064022c00719e101060f7835c8033001c683806b008a12240208019001e1b94003870501f6239440a88b3120221f40e9801d0bfa01c4497828d172a024421b81a500da09fa038c2f5000e00540f6809703b6005c04a81fb041e25a41f980f5057d011668380410032003c19c803b008a0ba2007c007057a0b7400782b080330bb412c82bd05ba0ac407c82a301960dbc14380188083341c003804100d703ec035404180e210041fa8007091211ac0418077165613cc00383f501f61c144728815116621f4480801d05ea17f45208171012e01044124097800e045c00a81ed002e08040fd8237061a03d41494077800e099416e833300ed020e08b84e104ba19dc1d8824f0bfe0b0c09981e30caa08b405c4077856209bc1d04041972a0102038cd07007601c4004c2bd05ba0024154808f046d01c619c835d008b07bc0f68358807f075c0e58192802f04ac007c4150551002615e8166800f002400381890142045c17f80710dba026406882a50252) (ReplayFast.packedGroup 6 0x2fc00180a111aa014415e82db040d00160018cf1001600d40018833001a235400180010cbe029c46684650e0a177c0ab85250a36092c3fe800f114e1c0c0098043000a12b421b81190d32134400886f88027000c03c82470135003e00080030ffa1c142698b950dda197c2ef8c1f02ae14941468747069200c43198acb176a145a006c00319e200d400181e70012002e00180be8013000434480510142035c0898207057a0a54102811b058a1aa422780ab0161001646280038012002c0018089064a0012005c00b0006002402e400b8012008c0018320800b00d41aa83308007000400180090016048419a80350009002e004820901f600d449740038012017c01a80fb007a000a004c00b001a0054004832f003d002600080190012005434480130016003434480010306006417f80c103ea0e9414b82ed005a0a74189800f027206641d5808f010a0fcc22680d8802b0084005c00100121a240068019001602240098047002a006c00084371822011c2ef8019008603ec00e88b3014207e403e8027116a00941bb80f1013e00aa013c185027e136c0ef8d3d047d007600e800080370bb407d887d03f201042008038802b00042ef8019115a21dc013822b192e2d1c33081a70b760f8c05d8b1b04a20c4c11b862f03f61b64074400b80020024344800d003228b402387fb00160ce40098015086e006c0008831105a304400ec22b192e2d1c49480548037000402380190ff6002c00a8001086e011c00c801d10de0cec09e8c0f06ee22d400081850bbe00a43178129029e1a4c00d8b168053039401d81fb06b20b1c56e401d800210dc00c85df0ff6016c026887f030a089416383ab0d3206bc18a4015803220e4456804d10ed002e00a800a803706c418a4015808e005407d8003116604a40a7809f162d005600084370496177c001862f05ce00dc3498659174e146c0ac804b0df21b5405d831280070bb416e82bd0552061c047809300060dbc11b80e680170b7400c80fb1202002c094814f013e27b2005c2ed057a0aa40c380930f8d00260068009002a00040c1832f00161e9200ac009001a00040a2801909f6085413688230a26242c0178c97004e08ac2678b47056e069c05e81790b75002607d8001001a002400c8a2d0036092c00a892f12162124009815f0142060c00c8a2d007e007407b887b0202027c10d401d8142060c07280f103f61b640c081bd0359006e0c1819d0a2500560cb80d703da0d7c0de819903521ab40ec842f1805002600c8a2d001a13ec02380090a2623d402688488013023419c8051009e0022008c001055a0abc0b5400d81f60032004c019001209b2006c001001a00640088901002a0cbc2658d0d124d00560088015001900460068495003a004400680010dda197c00c85e1183e1c140538c95172a006c03f890310322fa466e86331829006e00086ed0cbe325428d868903de00645168705172a010c2328703095a046409d83ab06be06f40cc82ab10ea0004376865f192a149405b85e1183e20e44048877006629a431985168023003424a8001003a003400c801b002621242898607145a064401484ef002100a600080a10086119438181f9013e06fc07e8029090603c200dc001001a007400c8607145a07b4039804909de07e404f8045039e006a022c09f03f2004405280528023027c0fc8001061e1bb4382852f052e014c1df8427002203d43d08adf0089014e0508297077e07740088262809300043768019145a035c050804308ca1c0c17681f9013e06fc014848509060a94043816f0f8e20dc3d081fb0e0a2bd40bf87c10a5e08a4106403f81c2083c074401d803200fc136801d00130bac004403f801a0cb434481ef0569007600c800d00160cb4136805105d6043400e40218016012200ec00101420af4103815301ae0b1407b808101620352006c001007e051401086ed0032181c0068901116621f426782f500cd003600086ed0032181c006804703a61c1400e86890cbe2d0c0f78057000210dc0b08876803b14d400c814509f6007404f800103f2006430386ed05da019c020cb5901a201ec3e7403f80420ce401f82d303da0664020403f859e035c01d83588043008400c82dd007e002434481ef06bd002615e826d00a20022010c05303e2014c010826c80a7016434481ef00021bb432f80b70bbe307c0238019145a092c64a852500a606f40cc82ab018e18cc565854e807f0af40cc803f0316116a02cc26d00a2013e00082eb0032035c10382bd055203dc151808f093a020413a4031806e031a00fc04f0001006600f801900460b5400c80590662007c00c80610002016401882d900020484412406184260164193405d839a0c8c1a34019803e006407d8031006a24bc002800104960ce44598121053d006600f801900ba017e01a8326806304d4018401981f600d443e8001008e008c02f85130bbe1b9c03787050cbe320438c81ab003218bc147401980320af416e80a30546039405681ff079d017e0c680d7023d013e0c187a48043074c239401f804203ec0e982d50002084c02c887d0bce205400f88b3125e2d1c64b802702420adc0d382ed0b7602ec58d8237062618bc36c8307009e1fba02cc0a1015a139c02c82450516215c0fc809f0db611a467a82bb025d007e0008213028a1a2406b81ed026a)) (q (ReplayFast.packedGroup 3 0x2c43882bd0002000c00288cd004a0ddc0fc809f04422b6406d816e800b0014001846509b6077c04f81f915b20bb406140098012003600182768017000c002800110e204dc4624009800600244388003021d0026001851303ce000c0048870800b001401a8007800633c2002c003017e000c00288cb1066134c07f82bd07fe08d43178313011e0a841544005800602fc0018007002e231421b86890ac620cc26980050016060c3af800503c1002e0018001118a0af441984d3000e177c3fe88c1000a0cdc453805b119a06140f081b1035e0884168819e800f000c05f80031066002c46584cd11aa001c103400b8006) (ReplayFast.packedGroup 0 0x7000601a400680090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475271 : (runProg 6 (evenMask 217) (s2475271,get4 s2475271 0) p2475271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h58 h60 h62 h64 h90 h93 h95 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475271 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3911,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z873 26),(R u101 Z1901 101),Z2676⟩,⟨⟨Z189,Z3992,Z189,Z189⟩,(R u93 Z1051 93),(R u110 Z2144 110),Z2855⟩,⟨⟨(R u26 Z460 26),Z4105,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u121 Z1276 121),(R u101 Z2320 101),(R u121 Z3040 121)⟩,⟨(R u93 Z635 93),Z1728,Z2547,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z918,(R u37 (R u7 Z1971 7) 37),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),(R Z4012 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1123 u94 94),Z2216,Z2896⟩,⟨⟨Z509,Z4125,Z509,Z509⟩,(R Z1388 u95 95),Z2388,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1760,Z2589,Z3613⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,Z958,Z2034,Z2780⟩,⟨⟨(R u7 Z341 7),(R Z4065 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u60 Z2233 60),(R u57 Z2926 57)⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2432,Z3318⟩,⟨Z776,Z1831,Z2633,Z3696⟩⟩,⟨⟨⟨Z159,(R Z3972 u14 14),Z159,Z159⟩,Z1003,(R u57 Z2083 57),Z2813⟩,⟨⟨(R u1 Z402 1),Z4083,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1221,Z2258,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨Z579,(R Z1657 u95 95),(R u110 Z2475 110),Z3385⟩,⟨Z804,Z1870,Z2653,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z884 26),(R u37 Z1908 37),Z2683⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,(R u93 Z1060 93),Z2170,Z2859⟩,⟨⟨Z473,Z4109,Z473,Z473⟩,(R u30 (R u26 Z1294 26) 30),(R u110 Z2366 110),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z647 u69 69),Z1737,Z2557,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1128 u94 94),Z2220,Z2907⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,(R Z1392 u95 95),Z2401,(R (R Z3260 u95 95) u125 125)⟩,⟨(R u7 Z723 7),Z1773,Z2593,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,Z2055,Z2792⟩,⟨⟨(R Z360 u136 136),(R Z4069 u32 32),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1189,(R u60 Z2237 60),(R u121 Z2930 121)⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,Z1571,(R (R (R Z2458 u46 46) u64 64) u176 176),Z3322⟩,⟨Z785,(R Z1843 u164 164),Z2641,Z3752⟩⟩,⟨⟨⟨Z164,(R Z3976 u14 14),Z164,Z164⟩,Z1011,(R u121 Z2100 121),Z2832⟩,⟨⟨(R u65 Z421 65),Z4087,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1225,Z2267,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z592,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3412⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),Z2657,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,(R u110 (R u101 Z1936 101) 110),Z2692⟩,⟨⟨Z289,(R Z4004 u22 22),Z289,Z289⟩,Z1103,Z2188,Z2875⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,Z1353,(R (R u110 Z2376 110) u126 126),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u110 Z687 110),Z1752,(R (R Z2565 u58 58) u178 178),Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,Z2022,Z2754⟩,⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),Z2224,Z2911⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1428,Z2411,Z3298⟩,⟨(R u71 Z736 71),Z1799,Z2613,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3963 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z992 u28 28) u148 148),Z2060,(R Z2801 u126 126)⟩,⟨⟨(R u71 Z365 71),(R Z4073 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2241,(R u121 Z2936 121)⟩,⟨(R (R Z569 u28 28) u140 140),Z1649,(R u110 Z2462 110),Z3328⟩,⟨Z795,Z1854,Z2645,Z3769⟩⟩,⟨⟨⟨Z181,(R Z3984 u32 32),Z181,Z181⟩,Z1017,Z2117,Z2837⟩,⟨⟨(R u65 Z431 65),Z4093,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1231,(R Z2275 u124 124),(R u57 Z3012 57)⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),Z2511,Z3425⟩,⟨(R u65 Z845 65),(R u101 Z1889 101),(R u60 Z2661 60),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z911 u90 90),(R u110 (R u101 Z1940 101) 110),(R Z2698 u124 124)⟩,⟨⟨(R Z296 u69 69),(R Z4008 u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1109,(R Z2195 u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R (R Z1364 u28 28) u155 155),(R (R u110 Z2381 110) u126 126),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z699 u94 94),Z1756,Z2579,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z2029,Z2765⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4044,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),(R u60 Z2229 60),(R u57 Z2922 57)⟩,⟨⟨Z535,Z4143,Z535,Z535⟩,(R (R Z1444 u90 90) u124 124),Z2420,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u71 Z749 71),Z1818,(R Z2619 u179 179),Z3668⟩⟩,⟨⟨⟨Z155,(R Z3968 u14 14),Z155,Z155⟩,Z997,(R u57 Z2070 57),Z2806⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,Z1215,Z2251,(R u121 Z2943 121)⟩,⟨Z574,(R (R Z1653 u94 94) u95 95),Z2469,Z3359⟩,⟨Z800,Z1866,(R u60 Z2649 60),Z3820⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z1021,(R (R (R Z2138 u46 46) u58 58) u170 170),Z2845⟩,⟨⟨Z444,Z4101,Z444,Z444⟩,(R u57 (R u26 Z1245 26) 57),(R u110 (R u101 Z2304 101) 110),(R u121 Z3036 121)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1723,(R u121 Z2525 121),Z3445⟩,⟨Z859,(R u101 Z1895 101),(R u60 Z2665 60),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3912,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z878 26),(R u101 (R Z1904 u69 69) 101),Z2677⟩,⟨⟨Z190,Z3993,Z190,Z190⟩,(R u93 Z1054 93),(R u110 Z2154 110),Z2856⟩,⟨⟨(R Z462 u14 14),Z4106,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u121 Z1277 121),(R u110 Z2356 110),(R u121 Z3041 121)⟩,⟨(R u93 Z637 93),Z1729,Z2548,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R u37 (R u7 Z1973 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),(R Z4013 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1124 u94 94),Z2217,Z2903⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R Z1389 u95 95),Z2389,Z3245⟩,⟨(R u7 Z716 7),Z1761,Z2590,Z3632⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,Z961,Z2050,Z2783⟩,⟨⟨(R u7 Z342 7),(R Z4066 u32 32),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2234,(R u57 Z2927 57)⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2435,Z3319⟩,⟨(R (R Z779 u14 14) u32 32),(R Z1839 u164 164),Z2637,Z3701⟩⟩,⟨⟨⟨Z160,(R Z3973 u14 14),Z160,Z160⟩,Z1005,Z2086,Z2815⟩,⟨⟨(R Z410 u137 137),Z4084,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1222,Z2260,Z2999⟩,⟨Z580,(R Z1658 u94 94),Z2486,Z3386⟩,⟨Z806,(R u37 Z1873 37),Z2654,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,Z891,(R u37 Z1911 37),Z2685⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z4000 u22 22),(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u93 Z1064 93),Z2181,Z2862⟩,⟨⟨Z477,Z4110,Z477,Z477⟩,(R u30 (R u26 Z1305 26) 30),(R u110 Z2368 110),(R u57 Z3116 57)⟩,⟨Z680,Z1749,Z2560,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2221,Z2908⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R Z1393 u95 95),Z2404,(R (R Z3261 u95 95) u125 125)⟩,⟨(R u7 Z725 7),Z1787,Z2594,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,Z2056,Z2795⟩,⟨⟨(R u71 Z362 71),(R Z4070 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2238,(R u121 Z2932 121)⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,Z1572,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3323⟩,⟨Z787,(R Z1844 u164 164),Z2642,Z3756⟩⟩,⟨⟨⟨Z178,(R Z3979 u14 14),Z178,Z178⟩,Z1014,(R u121 Z2102 121),Z2833⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1226,(R Z2270 u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z593,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3413⟩,⟨(R Z833 u145 145),(R u37 Z1882 37),(R u60 Z2658 60),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u101 Z1937 101),(R Z2694 u124 124)⟩,⟨⟨Z290,(R Z4005 u22 22),Z290,Z290⟩,Z1105,(R Z2191 u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z487 u90 90),Z4116,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1358,(R (R u110 Z2378 110) u126 126),Z3211⟩,⟨(R u110 Z691 110),Z1753,(R (R Z2567 u58 58) u178 178),Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3945 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,Z2025,(R u62 Z2755 62)⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R u60 Z2226 60),(R u57 Z2919 57)⟩,⟨⟨Z526,Z4140,Z526,Z526⟩,Z1437,Z2414,Z3299⟩,⟨(R u71 Z740 71),Z1813,(R Z2615 u179 179),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3965 u14 14) u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z994 u28 28) u148 148),Z2061,(R Z2803 u126 126)⟩,⟨⟨(R u71 Z366 71),(R Z4074 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,(R u60 Z2242 60),(R u121 Z2937 121)⟩,⟨(R (R Z570 u28 28) u140 140),Z1650,(R u110 Z2463 110),Z3351⟩,⟨Z796,Z1860,Z2646,Z3774⟩⟩,⟨⟨⟨Z182,Z3985,Z182,Z182⟩,Z1018,Z2121,Z2839⟩,⟨⟨Z436,Z4094,Z436,Z436⟩,Z1235,Z2276,(R u57 Z3013 57)⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3427⟩,⟨(R u65 Z847 65),(R u101 Z1890 101),(R u60 Z2662 60),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3924,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z914 u90 90),(R u101 Z1941 101),(R Z2699 u124 124)⟩,⟨⟨(R u7 Z304 7),(R Z4009 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,Z2201,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,(R (R Z1365 u28 28) u155 155),Z2382,(R (R Z3233 u64 64) u191 191)⟩,⟨Z705,Z1757,Z2580,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,Z2030,(R u62 Z2767 62)⟩,⟨⟨Z334,Z4045,Z334,Z334⟩,(R u71 Z1161 71),Z2230,(R u57 Z2923 57)⟩,⟨⟨Z538,Z4146,Z538,Z538⟩,(R (R Z1446 u90 90) u124 124),Z2424,(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z754 u95 95),Z1819,(R Z2620 u179 179),Z3670⟩⟩,⟨⟨⟨Z156,(R Z3969 u14 14),Z156,Z156⟩,Z999,(R u57 Z2074 57),Z2807⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,Z1217,Z2253,(R u121 Z2944 121)⟩,⟨Z575,(R (R Z1654 u94 94) u95 95),Z2470,Z3375⟩,⟨Z801,Z1867,Z2650,Z3821⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,Z1022,(R (R (R Z2140 u46 46) u58 58) u170 170),Z2847⟩,⟨⟨(R u26 Z450 26),Z4102,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1250 57),(R u110 (R u101 Z2307 101) 110),(R u121 Z3037 121)⟩,⟨(R u93 Z628 93),Z1724,(R u121 Z2529 121),Z3469⟩,⟨Z864,(R u101 Z1896 101),Z2666,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z879 26),Z1905,Z2679⟩,⟨⟨Z191,Z3994,Z191,Z191⟩,Z1056,(R u110 Z2156 110),Z2857⟩,⟨⟨Z467,Z4107,Z467,Z467⟩,(R u121 (R u93 Z1279 93) 121),(R u110 Z2359 110),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u93 Z641 93),Z1734,Z2553,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4016 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1126 u94 94),Z2218,Z2904⟩,⟨⟨Z514,Z4131,Z514,Z514⟩,(R Z1390 u95 95),Z2392,(R Z3258 u125 125)⟩,⟨(R u7 Z720 7),Z1763,Z2591,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,Z2053,Z2786⟩,⟨⟨(R u7 Z343 7),(R Z4067 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1177 u95 95),(R u60 Z2235 60),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2444,Z3320⟩,⟨(R (R Z781 u14 14) u32 32),(R Z1841 u164 164),Z2638,Z3703⟩⟩,⟨⟨⟨Z161,(R Z3974 u14 14),Z161,Z161⟩,Z1008,(R u121 Z2093 121),Z2824⟩,⟨⟨(R u65 Z415 65),Z4085,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1223,Z2262,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z586,Z1659,Z2488,Z3388⟩,⟨Z811,(R u37 Z1874 37),(R u60 Z2655 60),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u101 Z1932 101),Z2686⟩,⟨⟨Z285,(R (R Z4002 u22 22) u32 32),Z285,Z285⟩,(R u93 Z1067 93),Z2183,Z2863⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u110 Z2370 110),(R u57 Z3117 57)⟩,⟨(R u110 Z682 110),Z1750,(R (R Z2562 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3940,(R Z61 u130 130),(R Z61 u130 130)⟩,Z932,(R u101 (R u71 Z2000 71) 101),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z322 71),Z4038,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),Z2222,Z2909⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1425,Z2408,(R Z3262 u95 95)⟩,⟨(R Z728 u143 143),Z1788,Z2600,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3960 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z973,Z2058,Z2798⟩,⟨⟨(R u71 Z363 71),(R Z4071 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1203 u22 22) u32 32),(R u60 Z2239 60),(R u121 Z2933 121)⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,(R (R Z1574 u29 29) u32 32),(R (R Z2460 u64 64) u176 176),Z3324⟩,⟨Z790,Z1848,Z2643,Z3757⟩⟩,⟨⟨⟨Z179,(R Z3980 u22 22),Z179,Z179⟩,Z1015,(R u121 Z2106 121),Z2834⟩,⟨⟨(R u65 Z427 65),Z4090,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1227,(R Z2272 u124 124),(R u57 Z3010 57)⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3415⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),Z2659,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u101 Z1938 101),(R Z2695 u124 124)⟩,⟨⟨Z293,(R Z4006 u22 22),Z293,Z293⟩,Z1106,(R Z2193 u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z490 u90 90),Z4117,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1362 u28 28) u155 155),(R (R u110 Z2379 110) u126 126),Z3226⟩,⟨(R u110 Z693 110),Z1754,Z2571,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z2026,(R u62 Z2758 62)⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2227,(R u57 Z2920 57)⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R (R Z1442 u90 90) u124 124),Z2415,Z3300⟩,⟨(R u71 Z742 71),Z1814,(R Z2616 u179 179),Z3665⟩⟩,⟨⟨⟨Z141,(R Z3966 u14 14),Z141,Z141⟩,(R (R Z995 u28 28) u148 148),Z2064,(R Z2804 u126 126)⟩,⟨⟨(R u71 Z367 71),(R Z4075 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1212,(R u60 Z2243 60),(R u121 Z2938 121)⟩,⟨(R (R Z571 u28 28) u140 140),Z1651,(R u110 Z2464 110),Z3352⟩,⟨Z797,Z1864,Z2647,Z3813⟩⟩,⟨⟨⟨Z183,Z3986,Z183,Z183⟩,Z1019,Z2126,Z2841⟩,⟨⟨Z440,Z4095,Z440,Z440⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2287 37),(R u57 Z3014 57)⟩,⟨Z598,(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3430⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z2663,(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z915 u90 90),Z1958,Z2700⟩,⟨⟨(R u7 Z305 7),(R Z4010 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1115,Z2202,Z2886⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,(R (R Z1366 u28 28) u155 155),Z2383,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1758,Z2586,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,Z2031,(R u62 Z2770 62)⟩,⟨⟨(R u7 Z339 7),Z4046,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R u60 Z2231 60),(R u57 Z2924 57)⟩,⟨⟨Z540,Z4147,Z540,Z540⟩,(R u93 Z1490 93),Z2427,(R (R Z3316 u124 124) u126 126)⟩,⟨Z758,Z1822,Z2626,Z3689⟩⟩,⟨⟨⟨Z157,(R Z3970 u14 14),Z157,Z157⟩,Z1000,(R u57 Z2076 57),Z2808⟩,⟨⟨(R u1 Z389 1),Z4081,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1219,Z2254,(R (R u121 Z2945 121) u125 125)⟩,⟨Z577,(R (R Z1655 u94 94) u95 95),(R u110 Z2473 110),Z3382⟩,⟨Z802,Z1868,Z2651,Z3823⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,Z1023,(R (R Z2141 u58 58) u170 170),Z2850⟩,⟨⟨(R u26 Z454 26),Z4103,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 Z1251 57),(R u110 (R u101 Z2311 101) 110),(R u121 Z3038 121)⟩,⟨(R u93 Z631 93),Z1726,(R u121 Z2532 121),Z3470⟩,⟨(R u26 Z866 26),(R u101 Z1898 101),(R u60 Z2667 60),(R Z3909 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,Z880,(R u37 Z1906 37),Z2680⟩,⟨⟨Z192,Z3995,Z192,Z192⟩,(R u93 Z1058 93),Z2167,Z2858⟩,⟨⟨Z470,Z4108,Z470,Z470⟩,(R u121 (R u93 Z1280 93) 121),(R u110 Z2362 110),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u93 Z644 93),Z1735,Z2554,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u101 (R u71 Z1988 71) 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z319 71),(R Z4035 u32 32),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1127 u94 94),Z2219,Z2906⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,Z1391,Z2394,(R (R Z3259 u95 95) u125 125)⟩,⟨(R u7 Z722 7),Z1765,Z2592,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z2054,Z2791⟩,⟨⟨(R u7 Z344 7),(R Z4068 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2236,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3321⟩,⟨(R (R Z782 u14 14) u32 32),(R Z1842 u164 164),Z2639,Z3706⟩⟩,⟨⟨⟨Z163,(R Z3975 u14 14),Z163,Z163⟩,Z1009,(R u121 Z2096 121),Z2829⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1224,Z2264,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z588,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3390⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),(R u60 Z2656 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R u110 (R u101 Z1933 101) 110),Z2689⟩,⟨⟨Z287,(R Z4003 u22 22),Z287,Z287⟩,(R Z1072 u69 69),Z2185,Z2869⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,Z1341,(R u110 Z2373 110),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u110 Z685 110),Z1751,(R (R Z2563 u58 58) u178 178),Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3941 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,Z935,Z2011,Z2753⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),Z2223,Z2910⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,Z1426,Z2409,(R (R Z3263 u95 95) u125 125)⟩,⟨(R u71 Z733 71),Z1791,Z2606,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3961 u14 14) u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,Z2059,(R Z2800 u126 126)⟩,⟨⟨(R u71 Z364 71),(R Z4072 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1206 u22 22) u32 32),(R u60 Z2240 60),(R u121 Z2934 121)⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,(R (R Z1577 u29 29) u32 32),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3327⟩,⟨Z794,Z1853,Z2644,Z3767⟩⟩,⟨⟨⟨Z180,Z3982,Z180,Z180⟩,Z1016,(R u121 Z2109 121),Z2836⟩,⟨⟨(R u65 Z430 65),Z4092,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1228,(R Z2274 u124 124),(R u57 Z3011 57)⟩,⟨Z595,(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3424⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2660,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u110 (R u101 Z1939 101) 110),(R Z2697 u124 124)⟩,⟨⟨(R Z295 u69 69),(R Z4007 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1108,(R Z2194 u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z491 u90 90),Z4119,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1363 u28 28) u155 155),(R (R u110 Z2380 110) u126 126),Z3231⟩,⟨(R u110 Z696 110),Z1755,Z2573,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z2028,(R u62 Z2764 62)⟩,⟨⟨(R u71 Z332 71),Z4043,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2228,(R u57 Z2921 57)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R (R Z1443 u90 90) u124 124),Z2418,Z3310⟩,⟨(R u71 Z746 71),Z1817,(R Z2618 u179 179),Z3666⟩⟩,⟨⟨⟨Z153,(R Z3967 u14 14),Z153,Z153⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2067 57),(R Z2805 u126 126)⟩,⟨⟨(R u71 Z369 71),(R Z4078 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1213,Z2250,(R u121 Z2942 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1652,(R u110 Z2465 110),Z3353⟩,⟨Z798,Z1865,Z2648,Z3816⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z1020,Z2132,Z2843⟩,⟨⟨(R u26 Z443 26),Z4096,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2299 u46 46) u173 173),(R u57 Z3015 57)⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1712,(R u121 Z2523 121),Z3443⟩,⟨(R u65 Z851 65),(R u101 Z1892 101),(R u60 Z2664 60),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3928,Z35,Z35⟩,Z917,(R u37 (R u7 Z1962 7) 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z306 7),(R Z4011 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1121,Z2214,Z2890⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,Z1369,Z2385,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1759,Z2588,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,Z2033,(R Z2776 u22 22)⟩,⟨⟨(R u7 Z340 7),Z4049,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2232,(R u57 Z2925 57)⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2430,Z3317⟩,⟨Z765,Z1825,Z2632,Z3690⟩⟩,⟨⟨⟨Z158,(R Z3971 u14 14),Z158,Z158⟩,Z1002,(R u57 Z2080 57),Z2811⟩,⟨⟨(R u1 Z396 1),Z4082,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1220,Z2256,(R u121 Z2980 121)⟩,⟨Z578,(R (R Z1656 u94 94) u95 95),(R u110 Z2474 110),Z3384⟩,⟨Z803,Z1869,(R u60 Z2652 60),Z3824⟩⟩,⟨⟨⟨Z188,Z3991,Z188,Z188⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R (R Z2143 u46 46) u58 58) u170 170),Z2853⟩,⟨⟨(R u26 Z456 26),Z4104,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u121 (R u93 Z1274 93) 121),(R u101 Z2317 101),(R u121 Z3039 121)⟩,⟨Z632,Z1727,Z2541,Z3471⟩,⟨Z868,(R u101 Z1899 101),Z2674,(R Z3910 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475271 ok2475271)
