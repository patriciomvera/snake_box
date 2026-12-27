import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1785048 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12886310976) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 663631) (lf 17248936169)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6376104027) (lf 17181941980)) (node (lf 7969822190145161576584) (lf 69823350956079) (lf 123709890961569) (lf 3244321)) (node (lf 123708011454609) (lf 1630279) (lf 7047258153) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 12080242740) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693907596) (lf 14027432081) (lf 974899)) (node (node (lf 99516339658901) (lf 17047347326) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680295) (lf 68725718556749) (lf 1153061708850118846)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 15772475619) (lf 3211569)) (node (lf 1315106070263537668) (lf 468414498119122952) (lf 7315742819) (lf 11543969816))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 51132995624981) (lf 974903)) (node (node (lf 100615985504407) (lf 126459138850916) (lf 100615985504407) (lf 100615985504407)) (lf 1107986675685179542) (lf 53332690034775) (lf 3162371)) (node (lf 10671579287) (lf 106115691389089) (lf 1062977070778040484) (lf 3195205)) (node (lf 1324087980348211239) (lf 876621) (lf 139104127639781) (lf 1409180))) (node (node (node (lf 113261375897744) (lf 13422362691) (lf 113261375897744) (lf 113261375897744)) (lf 12953460911) (lf 122610110881991) (lf 8389615707)) (node (lf 101715094462613) (lf 864792845361676440) (lf 140202699612319) (lf 3211535)) (node (lf 10625756967207516225552) (lf 1613893) (lf 135805726941351) (lf 3342673)) (node (lf 26940786663433) (lf 7315529805) (lf 69826438324271) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 1695916) (lf 2483101701) (lf 2483101701)) (lf 11745468587) (lf 1712335) (lf 17248886993)) (node (node (lf 5570224147) (lf 1695828) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 14832853147) (lf 69827243663455)) (node (lf 14698127515) (lf 11732417495893667069982) (lf 9445746397716005191840) (lf 3178789)) (node (lf 1859749) (lf 12027736550504854511682) (lf 128108608659657) (lf 3309933))) (node (node (node (lf 9740061028098951421956) (lf 123157382692916) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3288719399) (lf 15101206673) (lf 811091)) (node (node (lf 1237015) (lf 15435874388) (lf 1237015) (lf 1237015)) (lf 279253416822489110) (lf 123709890977949) (lf 1148553160883421374)) (node (lf 990879889489035404) (lf 17114325151) (lf 59930162520133) (lf 3277107)) (node (lf 12148121765) (lf 114912455614601) (lf 15906726115) (lf 10201096216))) (node (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 16040583343) (lf 50583239802900) (lf 7986798679)) (node (node (lf 100066162573463) (lf 139653412798566) (lf 100066162573463) (lf 100066162573463)) (lf 101717107974297) (lf 69825498701855) (lf 3227907)) (node (lf 14966841503) (lf 141300197695665) (lf 1062977070777794724) (lf 3227975)) (node (lf 12282306727) (lf 876635) (lf 15906676941) (lf 1278019))) (node (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 106114751766673) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 119307817394327) (lf 1556634) (lf 9371950412022486253726) (lf 3326223)) (node (lf 106113677910169) (lf 46734143692805) (lf 8781695141208057757862) (lf 3195229)) (node (lf 468400752277372964) (lf 14027432133) (lf 13503584176538449985582) (lf 109962437656616)))) (node (node (node (node (lf 4630814725) (lf 15302230116) (lf 4630814725) (lf 4630814725)) (lf 15772016811) (lf 1712209) (lf 1153052362330144944)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 32988905898004) (lf 999920078253867162) (lf 572024230805094494)) (node (lf 121506840682651) (lf 12953575599) (lf 1859683) (lf 3309861)) (node (lf 124256223805604) (lf 126458200178887) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 139650057355316) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 6107603027) (lf 2023651)) (node (node (lf 47830836387863) (lf 125358687682646) (lf 47830836387863) (lf 47830836387863)) (lf 531458844581478422) (lf 139103322218653) (lf 17249067233)) (node (lf 6375612447) (lf 1581121) (lf 59930162274341) (lf 3277117)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 1941613) (lf 10201235480))) (node (node (node (lf 647215) (lf 13893107776) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 1761367) (lf 17114783959)) (node (lf 18143619768341) (lf 106115288703145) (lf 105785658228184424664121374) (lf 3293443)) (node (lf 53328528793625) (lf 1153027620231119008) (lf 61029808365607) (lf 3162443)) (node (lf 127005875314855) (lf 1925325) (lf 15906480301) (lf 1278036))) (node (node (node (lf 9731940489) (lf 16912449603) (lf 9731940489) (lf 9731940489)) (lf 12953460905) (lf 123709622509769) (lf 68727664902236)) (node (lf 119309428007061) (lf 68723839311925) (lf 53332689952801) (lf 3277077)) (node (lf 106113677893785) (lf 55531042021381) (lf 1908841) (lf 3162463)) (node (lf 97318121824421) (lf 14832738501) (lf 17114718439) (lf 117659019165736)))) (node (node (node (node (lf 40133315338245) (lf 100067638165556) (lf 40133315338245) (lf 40133315338245)) (lf 130303739125901) (lf 12396576851988690042896) (lf 1153051262549885104)) (node (node (lf 46732801155093) (lf 15436734566) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 68725718605909) (lf 572022031244836926)) (node (lf 88521223348365) (lf 106115691372703) (lf 13060772241828668530754) (lf 3309863)) (node (lf 55528088969221) (lf 44535120453641) (lf 15638012073) (lf 3187075))) (node (node (node (lf 109962438246537) (lf 12214460470) (lf 109962438246537) (lf 109962438246537)) (lf 11879702695) (lf 102157552558725185994768402) (lf 2023543)) (node (node (lf 47832447049751) (lf 125359358771296) (lf 47832447049751) (lf 47832447049751)) (lf 135801968320663) (lf 1135030266232520860) (lf 17249050817)) (node (lf 10805829787) (lf 35738289143856) (lf 486444291670442020) (lf 3277119)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1639378441399517260) (lf 126454038577176))) (node (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 531476438915366934) (lf 16577650871)) (node (lf 13745371906056) (lf 864792845495992488) (lf 140202833862871) (lf 3211529)) (node (lf 53330676293657) (lf 565315) (lf 4353900032388126785574) (lf 3293515)) (node (lf 1035927981531660455) (lf 128657491869900) (lf 139104127393965) (lf 15436316774))) (node (node (node (lf 11879456905) (lf 13422461000) (lf 11879456905) (lf 11879456905)) (lf 3691421747) (lf 123159866687688) (lf 68726725247036)) (node (lf 6789122479188201341064) (lf 1564735) (lf 53332622835744) (lf 3277079)) (node (lf 123708011454621) (lf 125907840344261) (lf 7047274569) (lf 3318163)) (node (lf 97318121808009) (lf 14832738445) (lf 131407411994799) (lf 138549740404776))))) (node (node (node (node (node (lf 548883) (lf 1409091) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 647239) (lf 17248919785)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 4501428942933745877018) (lf 16980476124)) (node (lf 7969822190145161560200) (lf 69823350956063) (lf 141302345474257) (lf 3277089)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 57731139051561) (lf 3195245))) (node (node (node (lf 40133852274697) (lf 13893009460) (lf 40133852274697) (lf 40133852274697)) (lf 1062944631225090188) (lf 15101206729) (lf 1007715)) (node (node (lf 10470228117) (lf 14362001492) (lf 10470228117) (lf 10470228117)) (lf 34638307680279) (lf 12839492374438441861196) (lf 1153061708849987774)) (node (lf 990879889489084564) (lf 12819292319) (lf 1892579) (lf 3260721)) (node (lf 11611218085) (lf 468418346611163144) (lf 7449960547) (lf 98966247473176))) (node (node (node (lf 112160656195725) (lf 125356540198966) (lf 112160656195725) (lf 112160656195725)) (lf 16040452267) (lf 46734814781461) (lf 8523800679)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 1107989974220062870) (lf 69825498701915) (lf 3187075)) (node (lf 12819095707) (lf 141300197744825) (lf 8707908163813707907236) (lf 3227973)) (node (lf 1324114368627277863) (lf 745551) (lf 130307900350637) (lf 12080873524))) (node (node (node (lf 1187857) (lf 647235) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 122609976533143) (lf 8523833451)) (node (lf 119307280507029) (lf 12819194011) (lf 140202699579551) (lf 3244303)) (node (lf 88521357631641) (lf 46734412161093) (lf 131407143297191) (lf 3277139)) (node (lf 26940786647049) (lf 6241755205) (lf 69826438291503) (lf 100066832859176)))) (node (node (node (node (lf 4630585349) (lf 1409108) (lf 4630585349) (lf 4630585349)) (lf 1417387) (lf 1695943) (lf 17248886961)) (node (node (lf 3025491222364862709779) (lf 14362001487) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32988906012708) (lf 14967070931) (lf 69827243663423)) (node (lf 119857371906203) (lf 11732696719620923834398) (lf 9445746397716005126304) (lf 3195173)) (node (lf 1400999) (lf 127008023060679) (lf 128108608659625) (lf 3211631))) (node (node (node (lf 9740205143287027277828) (lf 125356405981236) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 4228259887) (lf 8265082710607389065360) (lf 811059)) (node (node (lf 30238247673875) (lf 16912449620) (lf 30238247673875) (lf 30238247673875)) (lf 531458844581576742) (lf 139103053766813) (lf 17249067261)) (node (lf 1302559) (lf 140200551833775) (lf 55531981545509) (lf 3178813)) (node (lf 15369347237) (lf 119310502125705) (lf 15906726059) (lf 109961363914776))) (node (node (node (lf 647185) (lf 12885450816) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 46734747664404) (lf 7986798647)) (node (node (lf 117658348617879) (lf 139654889193596) (lf 117658348617879) (lf 117658348617879)) (lf 106115288719529) (lf 69825364451415) (lf 3252619)) (node (lf 8191210140627843104918) (lf 141300197630113) (lf 1892455) (lf 3260743)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 15906676909) (lf 13423050824))) (node (node (node (lf 3288604689) (lf 15033172035) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 9076770979996205891734) (lf 68727732019261)) (node (lf 119307280507017) (lf 12752076954) (lf 1843297) (lf 3178773)) (node (lf 123705863954585) (lf 55530236715013) (lf 9076843046387410583718) (lf 3244381)) (node (lf 468396903785332744) (lf 14832771277) (lf 16040943847) (lf 11274936360)))) (node (node (node (node (lf 1122313) (lf 15436447846) (lf 1122313) (lf 1122313)) (lf 1925291) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 46732801122323) (lf 15301640271) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 1810525) (lf 572024230805094462)) (node (lf 86322065875085) (lf 12953575583) (lf 6913040483) (lf 3211559)) (node (lf 1351717) (lf 1646665) (lf 15638241481) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 5704933395) (lf 2023635)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 139103053652125) (lf 17249067201)) (node (lf 4228112407) (lf 35738356260913) (lf 486445941139456068) (lf 3309885)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 68726792478821) (lf 117657945423896))) (node (node (node (lf 1216014783430770704) (lf 12885590080) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1369121227842846736) (lf 47834326425623) (lf 17114783927)) (node (lf 13745439023113) (lf 106115288703129) (lf 105785658223678075989245982) (lf 3326211)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 61029808136231) (lf 3195211)) (node (lf 12282355879) (lf 1794255) (lf 139104127590605) (lf 14362574934))) (node (node (node (lf 10805715085) (lf 17046683715) (lf 10805715085) (lf 10805715085)) (lf 11879653521) (lf 123709622509721) (lf 68727664902204)) (node (lf 101715631349897) (lf 173727132655668) (lf 53332555735073) (lf 3162391)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 7047274597) (lf 3211615)) (node (lf 92919941079177) (lf 15906480325) (lf 16040911023) (lf 123156577386536)))) (node (node (node (node (lf 22541666164741) (lf 105565196386356) (lf 22541666164741) (lf 22541666164741)) (lf 130303739076749) (lf 12396644407632502292496) (lf 1007735)) (node (node (lf 46732801122309) (lf 16912449615) (lf 46732801122309) (lf 46732801122309)) (lf 12148048020) (lf 53332555767885) (lf 141304358953151)) (node (lf 121506840682637) (lf 140200686117047) (lf 15504023779) (lf 3326247)) (node (lf 55528894275589) (lf 57729259986953) (lf 1049465172316979368) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 13893025846) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14698602707) (lf 1040503)) (node (node (lf 10256632915856673923090) (lf 126458870415456) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552431766) (lf 1135028616763637916) (lf 141304224555201)) (node (lf 10805829783) (lf 35738289143840) (lf 486445941139210276) (lf 3326271)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 15906726117) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 531472590289027094) (lf 1144050110474928310)) (node (lf 17593863946248) (lf 864792845495992472) (lf 123710025162911) (lf 3227913)) (node (lf 53330676293649) (lf 581699) (lf 4353927054535982366758) (lf 3342667)) (node (lf 1384489) (lf 1679437) (lf 9298226494919463764140) (lf 16912711804))) (node (node (node (lf 11879587985) (lf 117661166649416) (lf 11879587985) (lf 11879587985)) (lf 3557187603) (lf 119311374549144) (lf 141304224653533)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 53332488618016) (lf 3326231)) (node (lf 106113677861009) (lf 13691846853) (lf 7047274537) (lf 3342687)) (node (lf 6789194545579406164104) (lf 15906480269) (lf 140203773452463) (lf 139649252048936))))) (node (node (node (node (node (lf 141841429315588) (lf 13423181896) (lf 141841429315588) (lf 141841429315588)) (lf 8560118009301034107016) (lf 778319) (lf 17248919761)) (node (node (lf 3422724115) (lf 139651399532616) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 14967087323) (lf 140754468831452)) (node (lf 1269787) (lf 69823216672815) (lf 9445746397716005191888) (lf 3293473)) (node (lf 1368229) (lf 12027664488512367419458) (lf 7047028777) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 12080283700) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693858444) (lf 123709085524113) (lf 1007699)) (node (node (lf 12080840853) (lf 15033172052) (lf 12080840853) (lf 12080840853)) (lf 30239992635415) (lf 12839492372788973043788) (lf 1153061708313116862)) (node (lf 990879889489084556) (lf 17114325175) (lf 1925347) (lf 3326257)) (node (lf 12148088997) (lf 468418346611146760) (lf 8255299691) (lf 100065759117336))) (node (node (node (lf 112161729937549) (lf 126456051843126) (lf 112161729937549) (lf 112161729937549)) (lf 12819226791) (lf 51132995510293) (lf 8523800663)) (node (node (lf 118209782161559) (lf 139653278580836) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719541) (lf 69825498701911) (lf 3195139)) (node (lf 14966579355) (lf 141300197744817) (lf 1044961022799544484) (lf 3342661)) (node (lf 1324114369164197927) (lf 876623) (lf 139104127639725) (lf 12215091254))) (node (node (node (lf 2214731785) (lf 1695811) (lf 2214731785) (lf 2214731785)) (lf 97318390276241) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 88520954929289) (lf 12752076954) (lf 8265145767599913156766) (lf 3260687)) (node (lf 106113677910173) (lf 55530505183301) (lf 9076870068535266394310) (lf 3342675)) (node (lf 57727649128457) (lf 7315497029) (lf 13503584176538450182222) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 14362706006) (lf 2483200005) (lf 2483200005)) (lf 15772000427) (lf 1827023) (lf 15638077617)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 32988906012692) (lf 14967070875) (lf 69827243532351)) (node (lf 88521223397525) (lf 11732696719070564040734) (lf 9445746397715736690848) (lf 3227941)) (node (lf 1859751) (lf 117661570236615) (lf 15638257865) (lf 3244399))) (node (node (node (lf 9740205152083120300036) (lf 126455917625396) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 7449485359) (lf 1728595) (lf 679987)) (node (node (lf 47830433718291) (lf 17046683732) (lf 47830433718291) (lf 47830433718291)) (lf 531458844581576726) (lf 139103322218701) (lf 141304359002337)) (node (lf 2214846487) (lf 140200551833759) (lf 59930430971973) (lf 3195197)) (node (lf 15369412773) (lf 128106595147913) (lf 16040943787) (lf 10201194520))) (node (node (node (lf 385055) (lf 109964048269376) (lf 385055) (lf 385055)) (lf 1450033) (lf 414377900465750036) (lf 7986667575)) (node (lf 117659959230615) (lf 106115288719513) (lf 69825364418591) (lf 3260675)) (node (lf 1318945) (lf 869299194036617376) (lf 61029942616135) (lf 3293511)) (node (lf 100617059377319) (lf 1695949) (lf 16980484301) (lf 1278031))) (node (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 9076798002144061472918) (lf 68727731888189)) (node (lf 101715094446217) (lf 1392794) (lf 53332690051153) (lf 3195157)) (node (lf 123708011454623) (lf 55531042086981) (lf 9076870068535266164902) (lf 3277149)) (node (lf 468400752277372936) (lf 15906513101) (lf 17114718443) (lf 13892911144)))) (node (node (node (node (lf 13745036271621) (lf 16912842876) (lf 13745036271621) (lf 13745036271621)) (lf 97318390292621) (lf 53331750395921) (lf 1153052362329948336)) (node (node (lf 29138736029701) (lf 15302516836) (lf 29138736029701) (lf 29138736029701)) (lf 12349513892) (lf 53332555817045) (lf 572024230804963390)) (node (lf 121506572230805) (lf 17114341567) (lf 7181475939) (lf 3227943)) (node (lf 29139809902597) (lf 44535120453701) (lf 15638241449) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 4058562945784431853606) (lf 6107619411) (lf 1859795)) (node (node (lf 30238650327059) (lf 138552827412566) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091735) (lf 1135030266232520908) (lf 141304358772929)) (node (lf 6375596055) (lf 35738356260897) (lf 486445941139456036) (lf 3326269)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 68726792429645) (lf 123155503644696))) (node (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 1369129474381430800) (lf 52232641372183) (lf 16577781975)) (node (lf 18143619768329) (lf 101716973658265) (lf 123710025195735) (lf 3350935)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 4353927054535982596166) (lf 3244363)) (node (lf 15503646887) (lf 1925327) (lf 139104127590573) (lf 15033663584))) (node (node (node (lf 14026940557) (lf 13422420040) (lf 14026940557) (lf 14026940557)) (lf 12953460881) (lf 119311441666201) (lf 68727664771132)) (node (lf 119309428072601) (lf 173731159212093) (lf 53332622934096) (lf 3211543)) (node (lf 106113677893777) (lf 97926681079912863791333380) (lf 57731273498697) (lf 3244383)) (node (lf 97318121824393) (lf 13758931085) (lf 17114718383) (lf 125355600674856)))) (node (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 792728653582860428) (lf 15101206733) (lf 974947)) (node (node (lf 10182836929063844724740) (lf 16913129596) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 101167217803412) (lf 68725987057749) (lf 140203773386943)) (node (lf 121506572181645) (lf 140200686117039) (lf 15772459235) (lf 3309867)) (node (lf 1315079681179164676) (lf 44535120437257) (lf 1925227) (lf 10470227992))) (node (node (node (lf 112710479126669) (lf 12214501430) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 14631485651) (lf 974951)) (node (node (lf 10256777031044749778962) (lf 138553498501216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1107989974287311014) (lf 1135030266232406172) (lf 17248821441)) (node (lf 12819112095) (lf 35738289045536) (lf 130307497435301) (lf 3350935)) (node (lf 56628540153895) (lf 647245) (lf 16980484331) (lf 139648178307096))) (node (node (node (lf 1695903) (lf 138551351017536) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 531476438915268630) (lf 8523849851)) (node (lf 17593863929864) (lf 833265998702641304) (lf 140202833862815) (lf 3326217)) (node (lf 10625612834976808763408) (lf 680003) (lf 4353927053985891008550) (lf 3178833)) (node (lf 26940786663461) (lf 5436448837) (lf 1957999) (lf 17046929534))) (node (node (node (lf 14027071633) (lf 123158724870216) (lf 14027071633) (lf 14027071633)) (lf 3691405331) (lf 123159866572952) (lf 140754468831452)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 123710025212113) (lf 3178785)) (node (lf 123705863905425) (lf 15302459589) (lf 57731273269289) (lf 3195235)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 9372022478413690945710) (lf 12081004596))))) (node (node (node (node (node (lf 1409359877) (lf 1409103) (lf 1409359877) (lf 1409359877)) (lf 19999309867) (lf 909391) (lf 17248919729)) (node (node (lf 3422740499) (lf 688207) (lf 3422740499) (lf 3422740499)) (lf 29140480991253) (lf 14832853203) (lf 2089087)) (node (lf 10671595675) (lf 69823216672799) (lf 8302034753247350751392) (lf 3326241)) (node (lf 1400997) (lf 12027736546106405347394) (lf 15638257893) (lf 3260781))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 14027399313) (lf 1007667)) (node (node (lf 12080873621) (lf 15301640276) (lf 12080873621) (lf 12080873621)) (lf 34638307581975) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 990878240020267148) (lf 17114325167) (lf 1876069) (lf 3195187)) (node (lf 15369314469) (lf 114912455614661) (lf 16040960235) (lf 105563317338136))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 16040452263) (lf 50583239802948) (lf 8523800631)) (node (node (lf 118209782210711) (lf 138553901154406) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 53332690001951) (lf 3219847)) (node (lf 12819095703) (lf 141300197744801) (lf 1062975421309026468) (lf 3211591)) (node (lf 11745435815) (lf 876611) (lf 16980484325) (lf 12886179904))) (node (node (node (lf 3288473609) (lf 688195) (lf 3288473609) (lf 3288473609)) (lf 11879686313) (lf 8191327264458147414166) (lf 2072701)) (node (lf 101715631349911) (lf 1556650) (lf 9371954918371161129118) (lf 3293455)) (node (lf 123705863954589) (lf 55531042054213) (lf 9076870068535266394278) (lf 3178845)) (node (lf 216195324652584968) (lf 7315628109) (lf 13503516619794991923246) (lf 11274838056)))) (node (node (node (node (lf 4630683653) (lf 15033794656) (lf 4630683653) (lf 4630683653)) (lf 1433771) (lf 1958095) (lf 1153052362330144976)) (node (node (lf 29138736029715) (lf 15033172047) (lf 29138736029715) (lf 29138736029715)) (lf 29140413874196) (lf 14698569883) (lf 69826438225983)) (node (lf 88521223397517) (lf 12953575607) (lf 9445746396616225063072) (lf 3260709)) (node (lf 1859755) (lf 126457663258823) (lf 15638257833) (lf 3260783))) (node (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 5839167571) (lf 549504032302579762)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 531454995955236886) (lf 123709890863261) (lf 141304359002305)) (node (lf 4228128799) (lf 9371810785588483047582) (lf 57731139018789) (lf 3244349)) (node (lf 99517413531813) (lf 128107668971721) (lf 1071986469458690218) (lf 13892780056))) (node (node (node (lf 647199) (lf 12885549120) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 50583239688212) (lf 17114783975)) (node (lf 1253401) (lf 101717107875993) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 35736342749209) (lf 1153027620231119024) (lf 61029808365639) (lf 3342663)) (node (lf 127005338443943) (lf 1794253) (lf 16980484269) (lf 1695900))) (node (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 106114751733905) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 119307280490633) (lf 12752076954) (lf 53332690051105) (lf 3227925)) (node (lf 88521223381137) (lf 46734412128261) (lf 9076870067985174806694) (lf 3342685)) (node (lf 468400752277356552) (lf 14027432077) (lf 16040943791) (lf 11274977320)))) (node (node (node (node (lf 22541129293829) (lf 17047060606) (lf 22541129293829) (lf 22541129293829)) (lf 95119232770189) (lf 53331750363153) (lf 1153052362061512880)) (node (node (lf 46730922074117) (lf 15435874383) (lf 46730922074117) (lf 46730922074117)) (lf 12349513876) (lf 68725987057755) (lf 572024230268092478)) (node (lf 121506572230797) (lf 106115691372719) (lf 7181492323) (lf 3260711)) (node (lf 55528894308389) (lf 40136939708425) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 109961364504713) (lf 109963377180726) (lf 109961364504713) (lf 109961364504713)) (lf 11879702699) (lf 5839151123) (lf 16510632146)) (node (node (lf 47832446984211) (lf 139652339056726) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 1008927827197264028) (lf 17249050849)) (node (lf 6375858207) (lf 35738221944865) (lf 468429893160960036) (lf 3211583)) (node (lf 1026919682631073957) (lf 8560262138234951729288) (lf 1639370194860933196) (lf 125354526933016))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 531476438915366982) (lf 16577781943)) (node (lf 17593863946260) (lf 106115288604825) (lf 140202833862875) (lf 3178761)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 4353927054535982596134) (lf 3260747)) (node (lf 127005875364007) (lf 1925339) (lf 130307497500845) (lf 15302099044))) (node (node (node (lf 10805715081) (lf 13893173320) (lf 10805715081) (lf 10805715081)) (lf 7084346957107568115856) (lf 123709622395033) (lf 563017030879117372)) (node (lf 119309428007049) (lf 173731159187508) (lf 53332622934048) (lf 3227927)) (node (lf 123705863938193) (lf 97926681115943859833552900) (lf 57731273498665) (lf 3277151)) (node (lf 101716168335497) (lf 15906611405) (lf 140203773485287) (lf 126455112319016)))) (node (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 1062946280693907620) (lf 123709085556881) (lf 974931)) (node (node (lf 10182981044251920580612) (lf 17046683727) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1499191) (lf 68725987057741) (lf 1153061708850118878)) (node (lf 720662262378037388) (lf 140200686117023) (lf 1876195) (lf 3178801)) (node (lf 1315106069458231300) (lf 468418346611163204) (lf 7449976939) (lf 92369177608216))) (node (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 51132995625029) (lf 974935)) (node (node (lf 10256777044239291965458) (lf 139653010145376) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1107989974287310998) (lf 1826911) (lf 1157564759124213952)) (node (lf 14966595743) (lf 35738154827808) (lf 1062977070778040516) (lf 3178821)) (node (lf 56628540203047) (lf 745549) (lf 15906726061) (lf 11275567144))) (node (node (node (lf 1695919) (lf 139650862661696) (lf 1695919) (lf 1695919)) (lf 11879702697) (lf 119311441748167) (lf 8389615723)) (node (lf 88520954929301) (lf 864792845495894168) (lf 140202699612375) (lf 3162383)) (node (lf 10625756950164884619280) (lf 811075) (lf 131407143526567) (lf 3211601)) (node (lf 22542605918217) (lf 6241787981) (lf 69826438324327) (lf 11544100904))) (node (node (node (lf 14027202705) (lf 125357748158536) (lf 14027202705) (lf 14027202705)) (lf 1378131176279400466) (lf 1794139) (lf 17181941996)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 123710025212065) (lf 3211553)) (node (lf 123708011454617) (lf 15302492357) (lf 7047258185) (lf 3228003)) (node (lf 8560081976655523119240) (lf 1695823) (lf 17248936173) (lf 12215222326))))))
set_option maxRecDepth 524288 in
private def p1785048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec2324a0985fe0ce212fc25f00c1281e28e853e940b09d413080609407109c030423d80f608f40304a018ce21894330865f0892111c1e5809b06ea1d443cc873e8d871b0c3a883ca93ff18bc21f853293fb03141c5846a93f7144c29a49f9855a0aac05b81bf11fd27de3cd86c493eb0ba424686a893e7197433949f180ce019419e49ef8b3e168c29949eb828a123427349e5885e11624eec3a100d20e7a4e4c0990d330a34316844a8d2f1a6430d8696935f1884313869493231adc45242578bea097c30b401982e205cc42b401788ee279200ac01704ae006400a879f0152019c0328013132202844e4829b067a0be44c9c18705cd264600b82570f7d25fe31386748033095c00b87e1002a1e7c00c87e90152018c00480070016004c4bf87bf135e1fb416c898f0fbd25fe3df87ed0fbe27744bf898f93c201844c6c2091319262e10489e884af002c004801504ae00643d580131316264c3d3898f0016002400a825700321eac4c9801504ae1e8c00980070012262c3d3899113d61e824f6c6af0cfd27ae13188e693bf0e2c23749db841201824c5c01504ae002400c87ab0016264c00a82570026018c03280670f3a1e844c5833c939f147c2a0498b8f5e0be44c589cd84160b924e3c7530795266e0d787a093330e2c32a856a931b0c84173498b820e26340304987843204924c2c653057d095e4b5825691eb06bc14a4257815200640318009000e004c4c2881f0f96095c16788f484af21dc402825713b603e212bc163136a018412b82091399261605480070016004c4c2899b130e255440d8171133204024c3c009000e261c003800900c602a44c588f3138d262e0058007139e11d44c58009000e002c0098967101a098c0d181fb0392277a470c32711c1273e05480630012001c00989cf130f0b3c16b8986939f04040b88851139e20024d2c4d90ca21a8a4cdc9850026002c003800900c6019403380a9133626924e6c10f1399269641189a513d5276e0d1820b05da041c08989db00c11bce37986c30e560bda4f5c9d505d227a60838060933311d44cc882493af1274227499b93360b3c4eb88f31075275e4f4806111e6275c3ff49e9820e23cc3ff89e784160bb24f2c17301f5278e08483d89337266c23a897f139627844a8806112ce22324f0c10706460ba24bfc47512fe277e4b388f3107d266e4ee896f0b2e266a4eec10101fe04344da49db84ae08724c2c0a900c60024003800b0026261236ac3cb0daa1d6a4bcc31112f127662628694930b261416787c311e61f124ebc209134a0b9a4c2c7cf0f82261423a87d112ce1f4a4c2c101136a04e40308257034626124dac2e905da04f44da49d5841e0b9a4e9c325057d2746104832705cd273e08080ff02c60464030820f04ae27360d1821c9397073419082ba939302843f2894f02e203e24e3c853111220f44b88061063225da4e2c4b102e6108c23b850e93870c7418f806093830c3c15f49bf839a01824dec2f10f7526ee105821e93730bc440a49b784ce06c410249b5848201824d9c1a7040126c628d853e935f0b3447987e2935b06a414d49ab83520a524d4c5c70a81269e2d884930cf9269617c833c934706bc133820493430fcc1f8867c933f12441ec499d8be21a823a5c6f90f221d2a4cdc3cd0812102c1bf83b29333259c41349978716195423549958ac61aa24c9c5910b2e1ee44c087b693230b2c47987a4931f0b443d08263035e08124c6c1a304ae071c0ff498b92ce21524c4c1c90581261e4798832930b071c0fd49838636194c35049818a2615cc29b497f91e620f24bec8f3108125ee10e821f07f6010a4bcc31300c125c60e6897092ef072415d4975847625ce09e806092e30c5c15d496f8812102c1dc496d84ba01824b5c2d5119925a62e7867e92cf10bc22549658b9609ac4b1c4230d7a18624b0c32905d1257e1c5856a92bb099c138880092b7175433f49598362165c0ff4957835e20424aac2d505ae206a4a9c423077125464448060929f0b4c16a87e4929b165c16a81b304011c5e3c8871692970514085494980a60f2c4a3c6e10f361d4a4a2c2bd0582051c0654943897e1a424a0c1bd0aad24fe25784a907b124f60d98294927715142a083f306f524e60be8060926f15ec4404935814224ce0d6829a926309c40b48354925f014c01686df0f321b5a496c10705d124ae0d2829a9253192c2ab862b055d249e105821c924b1d3c374c0530daa1ba2491c03b0101248610582e6923f082c0c8491d84d60d4a48dc16d0302018248cc1bd0555245e16b831f04e2018448ac02f11cd244e1b0844a9223172c0da854091a7192c469490f84e600bc101490d832e0a2a485c42f0c5d24260ac833a920f028414b49058852142a481c03b04491e0636187810b712406168834e91ff001402986c511fb1e6c37046cb800a1b2c36448fb8cfe173c40248f9887611ba47bc279051923d641b88f384f20a3a478c4a7095a0f62477c08d053523b61b688eb800a0f2c36487970ea923a61eb84ba91cf080c0c2820491cb10a4139861691c70b5c1ab48e18652018246fc05304a61b7c3cc871e91bb06bc0da859a91b70b8c110416782ee059c03048d982f20d4a46bc367088d235636386c50009234e0de85570c560aaa468c0b9098e0bf4467c4590c5a0ab2466c1a50529) (ReplayFast.packedGroup 6 0x204c4b687c095cb1af41408ac30d7a09ac27f8ae3862a0d4a567c58d0be2185a4b6c423101212a449f85ed159e09d44b64acf90122b6430a85710b32164c2d887df1022065c4fd4ac3884609ac2068acf0f9e16640bc83570a1a11dc16e4a018bda16fc30a44ff89fe060448d89c30bea1a924f4c2791219258618a820d11b20bac12c826913d114be04c8448802f200400b87e510660a0416c852f0b0221642e5857b10b615c40d5851b0a8114be4008851092614bc04680990f8e1e9c4b08a2b10ae006425784a908ee28024b0c52f01321e9c3e3808d100221444b084af095211dc0b98a0187b203f405482790c822b924e8c20d05cd258629787c7011a2004428884f10960e4c249866710ae2b0c500867107b6189432e84b5088e217c24483dd09f6053408f803b13a225840304ac390b214bc04c87a70136023413c864110960e4c2498ae3158619ac3a18447085e215423a8aeb037206f4513885a95d70abc0f580a9002603fa3a1c44307ca18bc1ba85a10e861e5c3c285b695c7024c04d828915c62b2a297c84b0726124c2978857145623cc0ca844f08921894219867115c700141f286d306ea1cf43a2452f84f22004571852f07ee21442e183d909521f1a571caeb100114be42c852d832e0a3a00bc599106614b429788010926005c5718aeb10ad2b8e47981931456113c42c83610a91005e4198641092614b43e3852f1002199c57180990f4e12bc01a801695d7214447981930f8e12bc25483d9041a088c574c11705d9005e13c8851011a1f1c254801707b202a4572c20d055a0be41734ae390ae28ac57188589457190413c8ae5145623cc22784490a622b9e312867095cb19e4565853105152b8e0d8854907e212d4570c48913cd28ae14485f91456111c3358adf8a5218ba2fcc629088614da297c8010a5e172c42c452f8b62124c33c86710c46189429a8289089114b64198571092614b43d3809911e6112422781930a5e18941b088590ce2150e2d885488a5b20cc13c8801006a14b442f854310b615cc42c85cb15bd150e33387c70a860fdc327880110a225742f885bf07b21214354869f064e0ca4302806102de00ec56845438c9e15c4428895d0be2184c21183eb084e12d424288e10d5114b601a88330c8215c440088510926199c32e86710b622b7c2fc8855085e111c31783610a5a144442c81b10a8517e62fc8a7895bf200442d857312ba21640d889590316087a56ec3f107ee150a4dfc2bf057a03044df4adb8b2a152256cc6170c320fdc2d383d895a705c40bf84b894f311d432a838b15b212d4243848508c928f631d8a3c941b02a422c45f988ee19541c58a0d15b20ee453c83d909fa10942fc8ad308d92b661f883eb0761250e32a838b0a36159423685dd12852b5618c831700c11a9e2c68ad50d4e146c2058aa095ab17c435a86a7079a10241ea85db0c1d1a9e2f886b50d4e10a427e8ad495af19044224937926e16142bc87f6926f24dc3f44ad593861a924b6ca0513861374352432d84de25b2195c32b065a0182569c0c300c12b46017808091d30f444744acf881e102430b4acd862a0d52565c675159318942234ac7885e116a562c1cf0bf6159a561c97f051512f600981e6897312f41e784b89583197433a4abf8a362a8255ec51b0a3a17f255dc03b1573068c4934ab784e600cc1014ab592fe0a32260c4350982115a559c65d0d292ac601d816f02512abe330865f07951b063cc86c100092ab63cb874295570be41554aa984520aaa4a3c3cb025e251a553c0b301b12a9601a820295470d8422346db8f2e1b6a515c49d14f619e4338828914552a8632785f10ac92a7e32785230c6d2866340867f090e286254ec3f9096925c61658970953711ac236843b09cd251e4a3805294db29b41464a998b9e089254bc2d105392a56178885e95271d6c1e54a9189262a3e2d88682951b09e41574a8b882e0e8a4b9c2c1057e09144b943ab88d20eac2374a898c6a15ba543c8ad150b026406e4a8381ba0a3c009819303f52a06516897094ff0d9c22543b7806a0eda53ec51711d529ee24e844894f30e2c50685650a420f62538ca7114ef18942244a75815e02ac47f4a73832e23ca527c367149d29c6227867106c216c42a34a6f851e29b63168448928b07244a24a6b816619341564a6984d209640304a6788aa0e8a532c5dd0c291b1e3638a638dc2014a530c1d10579297e217844894bb06cc52dc2d1052929660da829a94af161c2a04a558c8221223c0c75507951d461e587810ea1294e1c7847d08d529462178446949f144c2994a4d818a11aa525c15901ad292629b86290895291e1b38966948b0d9c2274a4385f20af2520c361089d28fe01380dc947b18f44644a3b818a0b3c15f4a398132112a51bc099051d28d60b8868507f604a2519c0e503f51d5e0e482bc8d9f0f2c3678756946301041124a2f804e0362478c51d11e219f2516c0a901ad28ae3118534927305ac49c4a29818a0b02513c51b0caa0e2c2c4856a9233192c48c4a258c8a288e32e89d8944315dc0de81e8943f06f42be81ea943b02641484a1b861e0ba250cc3f70b560f6250bc489021528560bd826f05ae0d52509c053061a284637287910e711bae002809f0d821e6437546a78be2193c30b8a05063e13743534a0f862a1a82506c4d51417)) (q (ReplayFast.packedGroup 6 0x654219843111d52c6e26684cb12912c66320842f14a2297c1b48093051207bc0f48025072e06ec22d80b911fd2c5e49f820d15d20882583c4930b6219c4312865d088e0d9c49f85c311892a763338ad304d61af41a9831505f219042498a9d160e1f74214865d0d2619c42ee8aef8b62185254ec66715a609ac35e8353062a124c57c8aef0b6219c454e865d11412bbe1358353161a00ec4bc840f0812185254ec26b0d7a0d4c4bc803b023e236c2df893e8dab030c00b849310a221343e3893f041a2ba424485bf044512260c98a6f035621642bf8367065317e422340c3802e124c19487ff0186203c3ff87a10132113c1b088f303262014244881114f6189433885b10a92165458b87de8187199c25c88011586030c36a8a1f862a2bba36ac801062a199c56986b306a5030e4078493100a190440088170cba19c458c880d0daa199c56984b9101e124c5618271140a1f7c189810701862c5c0a5808d090a2a7408f46d5901e124c40b866710022b4c4028489102209e43208ac3162a1f7c40285850926203c3208b190cba19c42d880cf0912204413c880710062c5c04986d51636287c4098b1d8a36161c29f4a1f943e246258dc3f106f52c662178a51098a2bea58bc5850b6212244088641100e200c4798a7b089e064c0ca8629086610c41b08363000a152436985870e7a204c3ad81bd0aae167c1e54b1585ae0d3417c89790b2a0aac01781b904052c4e35985f10c21140628080528dab024c04d8289000a19d456586d30cc2197c1b186d4962329bc2248195086610c400284d30da61cf43bd4a1f860e0c1450f4afb89ea0e5422b44898afe28aa194c32904d6122257bc6510d512ae628d86550add12261948af70cce12e457c828109122bec0ba803b069a2ae416e4af795ee0ca2587c5dd0add287e0de82af143e07a401280bd04aa1be43c8872295ef199c25c8ad309122bdc572803b096a0fdc575c20b044112263338ac3091225e2194c0170926212c4278833109a215c19487a7013229144798a7b089e21640c9862506c20da433885b10a9215c44dd824d12ba1f940138a2f150a07b40ab8aaf837629d24edc05302ba140636f87990df90ca633384b910ae124c3208279158614044ae826d04b61f940308585142228ac17c832910b22464155885f10b606e432e8ab3098a1a4c28d858710aa17743aac6550acd140633384b910ae124c3208279109e212c5618af90a021f942c28a2b10b2172c4ed8aeb0c4a29ec223809b01260d8c55786cb0ea92bae2e584b915862c3c575803b03560892587c5cb05f22c3c48c858710b5140642b86670972124c3208af916121404312844706c20d9c42c85cb03621522280c66709722b0c24986710b6214044edc11b02de058c4ed82208a0312e45618b0f15d62b9401784b507d61402587c2f916160ca4193806100762c3646d811e9617217c35f86930bba1842584c5710b2a121e5158858802f121c00b446d84d209640308979020e0bac106893e88cf119c319846c960f199c58089788e171e6c3854b058caa0e2c2364b01879a0f4c25d4afd82ae29d257ac5890a7d29560308a11820e2732185c30b1422014a372c7910dc9158622a8558890f124c3338281090e12e42b08b0104d6295457a8afd02ea00cc16e834c95eb121c3338ac312f2124c24385611602122633384b904d605d401d8af9023e122457a88da96031ffc3d0809911e6064c224844f0c4a0d8433885b10a6220442c9854894ab121c3338ac3097229544bc8b00960719c40c985b104492c0633384b914aa2bf61358afc95ff064c5374afd8cce12e457c8afb89722b0c575811102ca018410482ea95f3124c046811d14de11240c98625044a16c43384af3832623ca52ac26b02ea1a9a511c63b14a915863338487158612e42b0803115e6288c577c92d140929e60cb88109447199c25c8ae5096a0fe40188ad315860d34076811f020e275403045618cce2b4c2438ac309720e4c249856115f21ffc40787df0c8209e453c880d085e288c2248275140a02340838add823e0fe40224a798926203c32082790cce11d453c88130af606f448c8a2b055e0be440880a90b2603ec04688f30326147c5728add0969288e401842f14460d4c35988170cba2bba511c2f9062a288c40b4af9890e199c569826b09721a9c5798af789722bac08a89cc95d72b945758af587ee12d2579c667158625e253cc58d14f12bc613c891895df19c431785a112d92bae56184b915ca12d41fc811f1317262c1104ae589120ba2561c3cd07a612d2491c63f0c8220fa353c42712451586138859905ae239a2afc2790555121e33382810d7a1a9c572826b1586121c5758ad30ac200c42af4aeb84d61af414082dd15d625e41a74aed8ba21852575c18106ad158613584230d7a199c56984770a1a12142af850181020fe401d84ba890f0a0433386bd158609ac21185990c32185c2df848708461af430b850115b21224242850d1236092412182ea8a0314042afc97906a5121e1fb8057030200cc2fe80810076086c25d81ff090e15842af863695cb1a9c40b87ff04f218ec32e88091006108c35e839309261f040bc893f0ce216744b6880d08e2143425f84db0d2a281417c835292db10bc528862f08920f94294809b0b6e0dd455687848d4f1af43338ae50d4e) (ReplayFast.packedGroup 6 0x1f923a9c7a705f2026413c864110a2213c425801714d60aac15688f3015e02ac0c98b0d008200ec470885f0cba1a4c55984bf0ea6127436447538ce211242d8842d043e0b8c106899e8d9308c424c84a1099e1dd43b987970f361b2438a8753000a0f2c0ca85df0385006600c892093ff0854173498784da096c03046a78d4e261a4c5c0a903720aba4c3c9bb0eaa261c10b82e6930f262c092475580762baa2f7c5ef0b5d086610c82e68d4f17442df83d90212261c17545d780621a9a00cc0191066005c11d885101da018401d807b04ca2ac409287e5011a042417188f30326065c11188590b87175c2e183d881db04f40a18125042a0bb203ec03b156210a428780ef01010066419807d10a2199c00c817302de238435f4019803220cc03e8851002e27fc3aa82f901da20ca533c4bf0d2903b642f865d09d6033c13c8641109e212c00b82ab055a2acc3498671015212fc09a82310b3e121c07687e51232179c3c6878f0f2e1e4436486f70eee299c26780bd077e024c58f4a6794be02dc04d800493ff214400b86670d7e1d5653388e0803300644194609884a141a00cc49d0032215c250849900fa0be413c864110a2213c425801705560ab453381b90152238442f865d15661a4c25f85dd0462121c42680ed0fca24642c2885b0aa2167c2d189ff0c5e2164217851b0b0e1d5442a45518796179c3a9879b0f15121e23b84230a0d03b62ee81b910a203b423984670a0e0e3c304865508d218d42b340ed8bba06e44288855071a10bc31785110aa2216c2c7856880fb2aec07687e505f209e4428807d02e605bc4708919090e216a03ecabb01da1f9417c82790c822144427884b002e2bbc15582ad14ce238442f8ac1156612fc284847708e6213442a858500fa078458c4aef957603b43f282f904f2214400b891914ce216c470848790ae217c32e86710b6219043338b0b0ae2161c2434abb893a006442b80ed0fca0be413c864110a2005c15582ad14ce238442f8ab3097e1424285847708e6104442688550b0a115403e839f03be11144794a6780762ac45868111811a2bca076c017022203b42758a6681db2aec428885701da05340b7813d09f62384030841110be092432e8aef0ce103b655d8111002e068c586804100760be4320827910ae0aac0dc8851002e2c240ff80ed006a048c21581070c2e09240304b0d824a0b8c10e411195760be408882790c820aac0d181b9161207f2391c7230f221c0a55dc017093a0444533c01910ae0be432088510346299c25f81491566217c1938abb00c1299e28480f1024604a408482e30082087c49fc5bf07b1044600b801910ae0be413c864110a20aac15681a3037207ec0fe8013005e00d42b8884d00fa2acc470885e80fb12fc284850b08e610445338854802f005c03e88010f82044440489e114090446088830f10122c343d0809915ca24fc3ef86bd09261e8424481971022064c04c8809100e200c33384b507b60fc41fb854914be203432c8b1f0892197c216861f0ce2167c35985930b0e205c569c47d071e1a44540c4bf08c924fe165834d029a05d40b28a8100c104461878809022224fc3ef82cb04de09741a88a5382ca018249fc111061e2b4c4048ae514a624fc56cc21305cd294e24987a10912065c40881930132202433384b507e20fdc2a48a5f101a1964224842d140a164c2c380c714a5044618783530222286a569c30f0cce2b4c166835080fb005c03e8b1715b12c8632c80c7057d2c5e1358b0d061e199c2498ae509760fdc1fc8225032612243ce4b0d8cce2b4c580c2cd061e0d3256cc7c700fb005c03e8ad904d62c02583c0c508cd2c0618786bd11b12b6603e8851127e274456c823b04da214400b832300c1140e30885030c252b6603e8851127e2b644e84aff8bda1a8256cc07d002e124c56c85b115f20c9442f4af98cba19c256cc851162d2b0e3cf81970f6d0f4604c828c80fb01f41e8801687d70fac1fb8614953b026455a4a118132035a244c09914dd0f463338ac307a209a44c743d18cce0c3c57284b507f20fdc1108187146101f600b8a9d10be197433386bf1586124c33885b109122134508863b0cba199c5618af900fa2b9425a83d107d60fe456c86150442163412185fc8913005c3338ac309122846136825b00c20c8c508448989262a7442f865d0c7619c42d880170cce1afc5618af900fa2b9425a8489146101f617c832106461a4c03085dd0076185403e8b0c953b030c00b4a718b961522061c3251241005e00b80c30f8129962d582e6943f09d421486148187005c40080c30d7a20240bc87ff0c82124c36a88170cba19c42d88961140a0c4c49649618d7a0d4c17c89790d2610a453246d5943e2b8a236c09911ed096618a86a4802f124c12c801701861b54236866716020a043ce87cb013229bc224844f032618941b083670ce21f5c2d8854904d6258410f82091235258635e859505ba0d5a236c49312c221dc3d5809908da24fc1068ae915fe08724b0c49312c2103420587af013229bc224844f032610b4312842f06c20d9c338888d112a16c42a48a9d015211bc3188a70953b0d9c44a8a2f14ab16543f6496188da24fc58b8b070d6a258212cc0c30daa2a743e2883b04b220ec49f85bf162d096612c826912f2295254ec6d5153a030a58fca6f0892))) (q (q (ReplayFast.packedGroup 6 0x65c3eb478384f20ab22b4c5690c6215b23bfc6c10d961c243c085b5033d1df649f82208ef30c7448b46d58d661b5239ec64d0dc10e462058390871b102c1c6438f88160e3a1c4c40307110e1e2018386870b100c1c2438986b60e221c3c35b070d0e161ad83848da71cf4369473b8e7a1cea39ac73d0e691c9639e87248e371cf438d47078e7a1c1a37dc73d0df51b7639e86dc87971de41e540538ef2014a002c77900091c163bc87048e9b1de43a646cd8f221b323b8c7910f1d1da63c887868e1f1e4438745198f2e146238ac7970e291c363cb870c8def1e5c37b46ef8f2e1bba3a4c7970e911b8e3cd86e28e4f1e6c39347658f36271a3b1c79b0f051d663cd87688e831e6c3a0472d8f361cb2376c79b0dd91b7e3cc86de8e531e643b845198efe1462393c77d0a3110e63b284388dcf1d8c21c43cb8eb20f2a13fc72904fd1b8e393827e80a71b9c02946df8dbe014a368c6e300a5001636880048d9b1b3400246d38da600124fcc64913f1250e2c48942937f0b3c4df48d18c9a234227fc6bd09fd1546203855093f70d7c53e49eb896628d2498c2d71261278e2cc8ab6936f193c562498b8ae627ea4b6c595136d25962c98964929b00d44a6443986ba10e228cc35f0a3117a620385e88833100420c437586b20dd22f3c4070bcd179620385e489a7101426944cf880a133a268c40509a10dde1ac837686e70d641b9441b8802106a4b0c40f157923f61928b16847b103c11e442b881210aa273c40d09cd13a620684e889cb103427245fd881e17f23adc115142d1d0e20689ea8d8b0c6c35983548887144c2ab40a58c3619d203eca770ce9006603e87cf0d8a0064187834d05960d4c221807d0f7e02943ee863b0cba1e7404c87cd0f921af43ea849d14f60b94353844f085a10bc0c981970b620f941b087d315a61f5a362c07d16161f1403e801908861b12372c65507161592370c42f0d9302cc22c46c58f3a0264479819304f202943ee8abb12c21efc3628af9089e16c41b0853115b61f5a362c65d04f21f343e4849d0faa1af4364835288870064580807d0032110c4ff43b787160eda221cb0b0f8a09e455d87cd0f9228ac3df89610136024c58c835308861af43ea44438126026c13c8abb0f9a1f2432e80cf093a1a9c4f18ac10fae0a2458f84430ae215ec2c287d90f961b143e984c512da167c34846c588ea289c4c5894288870c143e684430d8a1a3c27b84f507c201b42db805311fa1e0a362c4430fae1f343e486910e86131426187d90fa6161c28d86550dca06e4513856b000a1f2c1c086d30d8a1cf43cd875b0dc20f2c02983e513b91b9615781e903d602f403386f90d8f1b9402944438fae1f343e4859f0b421a443a1862f098a1f6422187d30b0e146c32a8b250372289c2b580050f960e0436283a1004a1b1a592c2af164702f44fbc00513ee1bd258fc65d15661a4c15582ad123213142cf81bb017a179c37d873d0f292c6617c89790556018c58ac1bb11fd25863e687c90cba23cc0c981970fae172c4b087d5093a1a9c53d844f0c520d841f28549163e15c42c3859f12821f62515c27905ae0d5c1a686bd05f225e43ea8b15055600bc24e87d7037228ac2b88202961719043e249ff80fa27fc00c4743837a156c2ab81eb0c52111c1cb874293ff1f74052c6b315c501f603e80a50f5e02644ff8019061e0d4c58586bd11212c2e58582e4962f194c3544b1184f62c360ca86ca960710cc3174ad3963e152432c859f0b26161c56940a593fe01f400c801705020c3c05249ff80fa006400b89ff081a102441d87af013223cc5858b0311211b2617c8a6b05560ab4559869301561b22585c19314f6189435385b113752c26318854695df073c1254a838d7a0d4a4ffc07d0032005c14089ff069a0b7414081a3150527fe4ff897880fb006400b807d15de2c0441d4aef881210345778b038d7a142a579c36707412bbe4488aef0fda278c44a85cb035626ea577c641093a09e416b81a3069a0be415581b903fa15c42ca8a2b112901f600c8b0100f92b9e1af862e95770c1c15681351565278e24e858114551a9e24e867080fb01f400b86a692fb161c2b2497586ce0e7a493c3670a7501f600b801912f200ec5588b0d011a064c17289270d7a01f2493c19312f90b9624e8a6e827b01ec4ba40ed893a19d200cc92101da00644288323130d03b63e380ed0032214409e849d10ae05dc4c742198c5614d209ec9e30f4e04f4244819313760864493413d81da04f44f187a70f8e006442883250642217c03081670cba01cc42b849d16061222052c9d115060294020821707b204241724a839376086405249ff807602924cac9950585278e07680190f8e21440b7898e8eab14d416dc62b051d03b600c8851002e1f1c35383210646018401d8755024a17442df89e280331f1c419828100320b6c076499f89b2108c238850481db1e9c00b80ed133e27fc541814d0132190454280d711e602bc0598009029a026413c8851109e212c133825b0fca059c01081df10ae29d4155849d09ee0c145884a83850202924cfc7a70132214400b828111e6064c4dd85b104320874052820902ce215c3a9c49d15ce29ea076c851002e0a043a9823b01da018401d807b014b0294094475385f21e9c3a9814d013209e432082ab150a23cc0dc81df1506) (ReplayFast.packedGroup 6 0x2afe2c38abe99c71364358869e99c317c4327869f02921a8266fc06900ca13e260ccc1908ad33760de855a99b70e0c22b4cd986ce272266bc2790515335604a808f11a9334e13c8a6a99a30e0c22e4ccf8ee61342666c15701b5332e0ef80d89993064c2a24cc786c210b42234cc5893a13da661cc4714c53306316845a997f16cc4754cbd81b232ee048809711a9303660680da9973311c1574cb787ba252265ac2ff0c8e157a0eec27903ba0ce2659c6750ce60f9c24b878083bb0aac0ee828a99630be40a6834c995f09440ad833e995b0a441458cab812a1e6a654ca630da223543cd808f0519329e10c828a827f04fc3514ca5992614ca16dc36705b5328e0dc855c9943124c2244c9f85222c441464c9d885e326e04c8a7a993306e42ad4c9781ba036c04880be992b020c05d4c938c4619c2648c00f0dd5323e31a863114993236054814d0201322e32b81d50585322634086030d05321e0c9829a990b119c54d81491641320e1bd853e98f7198c63d4c81885e115a63fc9af055531f604380ba98f719944a44c799746298a63bc0a908cd31d6314855498e7078c06e4c7188b218944ec4c6f87021172636c62d0c3e2f525a0c49509362d02635c3830aa931a61ba86d30e89319e0ac833c98cb2e3c17a42db81320b6a4a2c2c71289318e2e3867e935316544d44c6185fa317e0a9833a98bb040407f816f014d316e46a8747070931660cd828e84e7191c62c425f84e6097a62cc27905fe0ab216dc19705b6314a62bc38518ab1d243c04c53832e14da492c9250709314609d80c8989f108c1dd4c4d85920b02625c4110c2531261098190816302c405688fe988f09f446a4aed84da10845764c458d620c943298afe98871974620c2ff0c8e1a5261fc645098a1a4261ec44f16b20d8c4a44c3b84d60d5a61cc1b514e130de28f8910986b126433a4c33811a29ea618c5a30c5d30be24e842f0c8a131453d845901a213da1d7c50b075e1422616c045025130ae43e838b115d30a628d8910984f10cc2254c2585be0a72611c12d026a13da610c2930449307e118822d03d130761168550983714542994c198c5215625e9c6c117a5305e2f6869e982b07a40dc82bc98271f244a44bdd89b22f72608c26b0031303e24e8ac0981b0a9c0f64c0b8d961cbc1794c09849e0c0419c4c078b1a301632b852303aa159a601c371033229223c4c5b707961e22600c25503d92ffe218844697fb17843494bfb84a2055419f4bf991721ac4462415182a202bc06d4985863626125fbc02707452fd61628bf3835a0a525f8c401080a13d25f7c35d06b2111a5f6c1b50ffd2fae51f80dd089e006c1ba4be98b6219bc520854697cf146c2c4854097cb2dfc4a44be3900e200c4a44be1912621b44a44bdf863626925eec4710a112f6e21d863693bf19544ef4b5f858a0d5c5af835097b31b7c5ebc71f04a92f561558aaf05592f4e38481a097a305543684bcf8b260dea5e6c01b033207ba5e5c23103d92f260e281ec978f01041fe4bc58ca60b1418d82bc978722741ec4bc1811a2caa5dfc88907b12ef62e3867c977710742854b1f8b9e2c7a5dac5cf17692ee631f89e4976f108c2854bb58b8e20425d9c5c70fad2ec60ac833e975f0be43504bad860e0c145314bab832e1d525d4c2c505292e9e09980d6974b0cfc5d1c72d05ed2e5e0108b969743064c0f444a38eda128a5cfc1e9001207b25cec22d0d252e6e01381ea9733125427b4b9782aa03725cac3df07ba113a5c9c15917192e4600d80dc971f00143994b8d8802101427c4b8b86ea259a5c4c3e5089d1db622483e30895128e367876d09451d9e5b686df0d8e1d9c3bb84cf085e259c22483e309452e1e008871391aa1c4a5c2c25503d12e0e5b684ce970322e40da880e96ff0d741ac844a96fb1adc4474b7b8d721aac42f4b79902e23145bbc5d50d052dd646a8b738ee6133a5b8c25102aa0cf25b7c14f026a035a5b6c431090211225b5c4c5017d120e21884950986120a5b4c42f086627de4fb80be96cf1b7c531873f11aa10cc224844b07c60dd25b2c12f02621a525b1c407080a1a42573c35d15cd2d863f683d8961f06e45874b5f863228125aec2f90d252d5e5ab841896b7104427c4b59886212542244af586f22bd25abc6fb0ec12d562e0868296a721441ec4b51883a18625a7c4c9017d2d3618083030da12d2e20c86c30eb92d2641183d8968f05643ea4b4590760f625a1c1b505292d06049809b11d52cfe1b38536967b125424d8a929677105c2098b2c93b319144ec4b398da21d241c34b378c9606f42bb8b358a261562599c58316630d9c5244b2f8b9e1a12596c4c309922522595c02102ae0372544ca8908dd2ca606e80d7004229d2593c01b03d52c9621980ab01152c7e40485cd07b12c662198448962f06ec1554b0b80a61e4c2f34b0188d210ec1ec4af38b062bca569c38108cd2b1631a8464957b100c49283889577193c2fb8564956f22e42c087f2950710a4358850e94fb10a43588618946b1974559833b067219d40988481099e01ac515c6e90ef5289e2fb85210b5d27fe10581a30392064431882c1057a03041908061005e09940fd49c7861e248249fc26305ae0d3248bc26b15051e6e13d86ca8f33041c19182ea8f2f0c9417347918a2a18ba3c7c97900c2041c17547878f7e)) (q (ReplayFast.packedGroup 6 0x186c3394a8b804a2a2a570cccd01b233545314ad98212279a50fc097180527360488b18811702b404549479926341c29a8917811a064c14e48db862a0b9a0b2c4b10d01046e41d811b02ea25e40b245bf98ae15520b2c11b107605945028a530b7e1ffa424c61707da18422dfc20905d6042408785bf0441046e08d833110761ffc1358d55108e1b54424865d11b6245c1a68841143e206441e86a70b62273456c81290082251a56cc1131841287e00c883c91b71ffc135811b107625e401d812511b604242dfc5d10b7e2d124a3c1090a072b645a244b584260bb2241c57f07f30d9c68043eb8b7a1a1208dcd85023605e435e8d7b107a360c40c8ae109260d5c1a982d305a20be43d287e307d62124511865d15f216c434985dd0a0618542b88411084620dc01383a50ffe0d9c52c884287d7046c35e817906a6360441d85ed1386361c50f411b9af6199c41d811b1092361418a86b306a6294c2fa86a5090a0fac25a411b9b062064570811b10860d0e5f6829a8237360c6bd8841068620f42498ac115f216c43338ae1066220ec41c88350b6a16cc3ff811b07f2363208dc26b09260534529811b09f6088420882430c290d26241829c8687360c40c8349108220f46bd8493107620e441a8af91b2a251c24187e3068605340b88a5309f613dc3d28227098613242628b2d0f0201a437b8c96890706bc3ff43439b062064570848306860a5a241cd7b1b0620641a4849315f2251c570833109061e941698d850699251e2da8d928907199c41e88410d0e288c1fc8c2f1032124c57c8d950cba20e441a8d8f0f021bdc24184c9165a055c0108c96890713dc34a8157128d0fe623f8483096a04141fc811e9b1f2064249884115f236543438a230cba36442618d8e9b2b16cc6c9cbed1085364634a82330d21363e2498ac1107220d46c6ca931b171cd417943499af6360c40c866715c2124c14e834306922be42d887ff14622b9425a4d8986ae0d4413a89c29b0f16fc3ff4d8584d61ffa6c1cd7b0662005c41e4d7b9af6211a6c0c4a9095e2d125e7c5470a820fc45e74ae195c21ffa6bfc5bb0a812bae0c9849309112b86135811d15d60fdc2df8ae1168935f608482e89af71ae4340867f19da12ac6bcc5bd168935de2de867e9aeb1b1c37c80be9ae7231417f88429ae30bc46564cab90ce221c0cb8cab032e0bc4313828a9adf197468189f30cea16d424b89489a6f009c06d4cab85e20a441458cab1a6d159632785230ac935b62e485bb178535ae262845719be0e1c01586dd0e9d1406280815e9ad302cc1c4491f935e24620d1c5230346247a6b3c2790c9606f41574d658bea18426b1c5d10b7e2f0a2f5c20d0b7e17ac2d74d61821212426afc6350a7d357616b802f01f133360108ccc98af0d6c62b4b6986ba2da24fec65913f92c960488b24989314946244c3d8816103c2b44b6796fe2d9a226c44d18791d9e20287669a670d646994d0b8c3e342a59dc405167534c63228d30919f19344674c6d86ba31b258dc4051635356e3228690965b10145964c758c9231d24afc2cb12bd315e2028c5682830b2c0a04a038b0e280a1b9c35906e5304e3e68c1293ff0b3c4ff49fd88ea27f2673c5d119cd35663308c349aaf1ae43404b2584fa2c92527c575149d347e3598d1e99c719446714a4d8cb2293252bc51b14ad120e332848295eb146c57a4b1d8b8e2c726aac6b9165d2aee2908aba9aa720241ec4d5185e22de44654d4f88ee313a6a6c0210036330a2d2c62f0aae16942f44b3f8a2615d459f4d4b882213ea6a4c38311090dae1b5819b0a6d351e374877b09a1351645083d8813f003404f4d43893a0bc454e448b8b8a1a120a4c1490916139a63acc7508b5350631885409a7f0c3c15e4d258cb2032a4afc65712be09bc12e8d3e92bf07442c88d2512bd315e26284c318ad349631881d10b223492503c597140d34fe56a8b2100c101e603c8037040134f60e6832105792cd62ba8b349a77105c0ad84fa9a73105c27c4d379a0632ca69ac417074934ce1b2836b11d534c626289d90c4a115a0a3c2c1028e0af2697c65d0d2134b619286a09a5710f431b4d25857a080c0198ad482830c3c15f82bd039a349413780610282286a321c6430602178c3494d2989261a02693c613076a0fce1f9837e9a4b294c1a64d238e4a2a4a690c30f069d347e18e8d1d8bea1a8268dc647175a298c68cc4c90d29345e207840d0d3d34561e6840908160dfc1d8444d86ba0d642264d1380660812688c159147d032e0a080ca9a1f135c3514d0d83aa0b0216dc58305b501e60fe807904011f3e3e783d88adb19542c8838b0ad9342e216862514ce1242684c241048a06425edc65117b5332e66582ae9a0f29dc3384d05832e09ec047828e9a07197c2d986729a03112c31485328dcf1e0437386630c5d339628a88ea884f1acc56785f1084e339267fc64f19fd0dce360873f06e533fe2fd831d0d4133f651682c299f7040c09d80fe99f308b4114855699ef074432b82cf057933d6355899d8c9e2672679c62b121933c6145862b0a6d33be35586809853161c6144ced896617343414a5382ea294a675c27105a207f2674c5eb0a42159a673c2671461339632786b313861a8256ecadd0245280e28d85cb0362150211ecacf19c2280a09fc31b0ca60d441a7813f0479) (ReplayFast.packedGroup 6 0xb14404826b1686185444a86b9143e227469086a70b6a16cc6da808d03520a726dac851081200dc207880904d6185435c889d093a273443283ff16b223aa6d8c8891012214401b8409081e09ac30a86b9113a00641a3892083ef1ae40fb4dab881200dc2078cb092f700dc204840f12f632c635e81f692f700dc204840f03ee2244166860b0d661ae4450889d12f62234555c65d13b20be46d5834c92f70b3432c83af818a270212cc4c513b232c427b41f795fa185201bc1f7101200dc12c8851112a25ec30181db1b6e16c41e985cf1ac636c40cc8db511322aac1d788a09b6b15c443283ff07a60f54204840d079a163443b8dad1142197433884930f9e22246d78367094212644488c1b1a021e0428586cb02e602443d74db38c7619044508dbb107536c62b8898b1132163443b89271111349e31c863b1a2e228212cc3d307aa2c7c4bd8603113a349c12c88a09a4f25ec2d886030cba19c4444849307a60f54204840d079a1a9c6da88909a2b1274444497b8b6225ec68a86b30d7a1ae445088911b62227268ac409081e185c57ec26b101125ee01b81f7112a36dc2d8840b07a620242e78d6312f6228455588990a462a82555c98b0326065c411863d15fa189c690883b05ce06f45554afd87a60f54204840d079a19c46d7849311221f3c35882ed0a16043414d497b87a600dc0fb88090b9e358c42888950b0216c4432840b07fe102432e867112f6144c4c586430a6606641b08daf11222224527844510ee345423883b508ee223400987af01b22e5c058497b8b620f4c40485cf1ac61974428867109261024206840f113225ec30b824d1b5e2244285814d067a0bfc602883a92f722642d883d3006e07dc40485cf1ac6197444a858110a218ec338867305e2208c1ea83cd0f9e1a1c43286070d7e25ec1278333066e1a54349848115fa14d429d851507c6307257ec3d30b9e358c01b81f7112a16042d8886503c62224250855118360d9c222887701ba345423b87ae92f730f40dc840b0812103c0f681e90026064c6938877004e1ebc361c0a1053507de2e58808811334443d7403790120f4c2e78d631b6e07dc04487ed006e20ec2e588951b7222642b985130b6221941ff898b0ce6198432f85330cf200441f186c30e12067447b844511110876359825881131fb440481f70b9622546dc889904ce16c4204840f131602246d98616811336dc3f6880904ce064c10e805912f6022441182ed02260a6a044c7ed0326202413381f70c0607fc00981fd0b9622546dc88990ae616c428983d30b9e358c29980111b6e00dc41d863d10ca0ffc1788289011221440df86bd05ae22443d780d915fa037201bcdb91132172c44a82670b6200dc3018d210ce6262c0c981fd05960b1c42882f110453486206840f0cba23f445044398326262a01bc2670812103c30b8dc30b3219cc02c8439104606bc163829d03f600dc050897a88730bc442882cb1a4107de40485cb112a1fb42d881f70871370e32e8dbb114110e6133840f0812185c2c78db3113107de3f688091b6e10e40fb882288731fb421c863d0c82370a0fbc6030b96099c0d78059043a25ec0d788950b62102c204888907e60bb4089829d039607dc44c83b5149e21da6c2c2c711e910e60dc88090b9622541e985cf1ac61fb41338db70b620f541e68dc7114227cc17888510f9e10e4044883a88730744165830f11320d3417585130ae6043c6c240898b620f4c40485cf1ac6172c44a8dc71142197433889f305e2214435e8891093a125c1e683d50f9e1fb41338db704f2157c15782f905d6373c28a862f011237340c98dcb043a10e408780b31b91373e1e683d307aa20242e78d630b9622542d889f30f9e36dc175865d0ce2127c24b82f110a21fb4133886507fe2a4c6e58dcd9316363444c4dcb90ca064c0cd821d0da6043c0558dc9927e1eba6e3c86507fe103420786b30d62214444882f10ce619e468186270cc2127c145828d1526066c47e86d31076371604182ae92df00d44b74dc39132074441d4dc185f21aa2675c595036633aa6dfc3b51b7b0d9c43b4d178d56345a6ddc6531a2d36e62c78c3c9b6f082c4044db58f9e05e42854259881a103c12c4c5784fa02ac15743af8fda19742b888950a26152c43283ff07a60f54204840d079a166c3e788890c86262c29986711b5e0664249844511220ebc2828471029a05cc44687af172e315a6d9c59910ee293c4444db18cba36be35388889b5b193c68b4a898caa2a226d5c3d307aa0f340b887ce9b5312cc25583d89b4f0b444664147828e34f40304add9b0201840838adc9b4b229c04c87b69b47026c3cd42b181420a7206ac2a901aa07b2154c2b10c420aa256cc4a11a0d1e6612683388efb0bc4607421b84161e644c3820b15b2086c3be4da18cae075464580e10579367e3f78581114d367600c88289b3702641724d998c5618741554d9797de365604988d49b27020c58a4d8f85e220ca10dc21b124136360e581a29b0f0be419c4d85844208742d881930a69360e17889f29b03082c17382ed0286086c56c89870ef9335666a833c9af70bc419c4cd582b20ce44de87a28437082c56c804100760f644bc88e10a4a0bb40a1898f065e3424124821b0b5d325e2ec85c507b11df611085d10ef9315e05880d6984319fc1fb868097db)))) (q (q (q (ReplayFast.packedGroup 6 0x144c3c4411f881e102401b81f70c250296428811f111a202405282670fd9047e44e88a1042a21dc10e8851049a0f4c02f805907aa0f340ed827704460bc441187cf01422964444889506ce047a111c409081a2b0419f8493029a141a10ac851081610241d8896f06c21fb4052888d1112047e1e983d5081210341e68a510926141c0b987ce814b102c2068467018a20ec6b78ac48113202402180370812103c309860f00ba022441d889d049a09ac13388510d7e1fb4052882304ce1fb412683d307aa0f343e780a114b222546438581144207a444c81b9187902961788d7b014a27a466b889503263502052c40d081e3702044c40d081e23f457e86be80bb010c01b8409081e184c30786b90d561adc4488851049a0f4c02f805d07aa0f3440482670fda1f3c04482f9065e0cf40a680a510461a0c126840b0812124c4448a55042a047c1718223032606ac53788950b0207bc2fc8013088e0d846df4215842a2ba252ac05d0eb6279a044c9211011010e044889d008600dc46ec6b70cfd182e258868488ab1aac33f40438112227401b867f0086022444e880908aa0cc402f805d0d560cbc4904455913a00dc205840d08aa208c305819311ba19640d588950d06124c52a87af018a22242378467085a11d46de844694ab124c244888891bb182c44888dd11420a7c44684c515c213dc0ac8a5495c300dc2498682955713144ec89af0c460a3c222853694ab224444684c50326349c27b815b02a62954316862505160cd434a4a5589ea064c6938459111229bc5288c9507ba2bec5ab460b806e26ec01b860b0cfd115622a889c91bb194c68b4455806e19fc3058a96814b0f4c1ea83cd02b21ebc54487ce81132024021808910460bc4052845517b2237452a82910136222252ac19b032a295444a48dd85e2124c555803711ba0a440c989ba91bb0bc446e88a11b060f9c249886507fe0f4c1ea8409081a0f344448093013212643e787af02e6141c239888d178223aa22ac0430112208c4488d15014b0bc4052857105e2361c448840d081e2ad433c8675158225fc31286610cbe3484450828b1076318457082f905f61aa432786511132223422a82a7037a116c3f683830b3221da570c00d05e221941ff878315c2020c3bf4d8791ba2b044504d6f881a103c17c82ff11421ac43524ac588161034207847308ce02a415481b9037a226432a8293958a15ba044c089112200dc1e983d5081210341e688090f9e26ac4d682930416087c111860b023a04642854cb185660b8c0c84bd98c7636cc35888a0978315c42d0859f0b6622542c9858710ee31ac44c4aab88121034126860b067e053428548dd806e1024206840f0d621854352824d1b0d16961648296811300dc021808911422374555445587fe19d44bf86230c4a0abc2ac85a508aa1e5427b8ba182b61ba2570cc6110ca102c1ff833b067224640ad824f1132252455f85b511292aae4048a97835226ea4bdc367159523762b8824d0c160874206840f0d4a0be41e983d5079a319c3d787cf11fa36b4050883b11320a6c0de8ba0811313ac0218667066200dc204840f0d0e1afc04486148dcf06f415440898ae20cc402f80590dce22542ca85930b0e1fb413b887711ba0f4c1ea83cd0f9e0a6c04680a101111b9e12683d307aa0f3440482670fda1b9c3e7897b02b60cf417f81a910762a243d788ef165525ee126865d10ca25ec19e83011b5e22242da85b3165a3312544c2c9120d25ee32e863b10ca0ffc19a81591566276434984c309de13c457c85b50b662cb43c08643183e08c43a486db0712066429881ed073e00aa373c86507fe0cfc604815b02a635ba10ec7ed03ef099c4044043806e1024207885100861fb42ca858f0b3209c444a889910ee185435986bd0d722284448889d0cba1fb44288889093a03b41b38a45130202341448193152e208a021c851006e1024207804319622242021c851006e1024207804303ee2272021c97b107619044288571043a228432e8aab00861ebc57080b30ae221444bd883b0c820874450865d00861ebc570888d0dce1a4c544855f10462f042f1822d113207b42c6802710ed2f06057857110ca0ffc6a681eb032636ac14d8bc11b611b9e02187af12f620ec2b888510c820874450865d15c202bc1ff83050dce07ac0f4802117b11b9e2b88851043a228432e8ae105460c1405580af10ca0ffc0c98dab1b622cac0ab8021011a303403784fb0536125c24f849d10462c3414486cd11d61b9c2d089f29b6321941ff8a749b570ffc0068b9f16562f62570c86507fe0abc1548ccd060a0c1c68d8d4d188e07ac00680d88087214457e803715c2208c1698059079a241c14a80431012061c1104ae190a20f4c1ea83cd15c222226b4c4530ab12b8640487cf02e20062555c85112f620ec1ea83d3079a15c457e81b9037a22642c3858d112a21dc555882310121f3c57087af02e200644444ae194e606ec0de886507fe009c682809502a21b4c58a8ae10e9e35a45454aab843a228455587af1b6219546d54db18f5e13ac10e88a10816103c2b786351b6236ae6d5888c9b63102c206847d08c92aae205840f05a62aac44686550a4615ba544c40b081a103c48c82ab055a22640dc80a9151136ae617888892f715c4428897b0f5e36ac44880370812103c4448db11046) (ReplayFast.packedGroup 6 0x1a124f6cae10c821b0c64b89ed15aa211a4f6c6af12b627b43408c21195717042558d52992f18f446386af12b6204a570c7af013218ec4658ae110122312570c63b0d860cc45bd895b15c132162c2858110fd1ebe3d786c30c7a22a43208ad5107930de20c84f495ab1acc2f889828cfb174c33e4a118bee260a3d7c63b115915961c585f10b1a1592361c6210d861f943f7809917821b0c3d78a110c7e1fc432087e30ff21d9e3568c4a8d871ebc50880cf05020b84361885301321d9c4268641106618e451780a913a51d9e31f885508e218e426c863d10b60e2c232863510a6026440488590b120ffa361c621186e1b0c17883d08d871ebc61b863f0c7a284431c86b115aa1d9c26c8c850d3e17c43614c858c7a18fc3b386b118c630f44634c4b864a26923b3cbed0ecd2b5650887af0d62190431e8c4b09b211c46428847118e16341c58b050be22b544ce4c858f5e11c450884d90c7a18e434f84230be2141425887d8989718fc31e8923116616342f88c04921b24344534c3d8be2338a61cc90d116130de3d78a110d6218f431c8c3909b230da61cc63f114530de34f85f111512fb61c68abf11652f662f8858d0c1d1ebe3d78ac497830bc41464b5f901222e2562c7d5145b27fc40747af8c3e1ebc42987e5013228b453d885c945b0264516880910b128b630f852f09262ddc40047af8c822844067828105c218e40ac87af0fde1f8c04c8a2d13a51ebe5af8bc1158a230c3d788aa97832d7c0ac863f0c7a28443108bd907a222a455f85f10b0e2f041c088790b0a009c19f880b049a172c62583a297b3190450889b9179b030c43b4b5f94222d7c5e6863d11521ebc4604bcd942219045e680991012210c0618810979b2c0441e4bc191460e2c55f4b5f8c82187c58884930a5e2d5e41e80c310152c462938408954316345504b01864a33d257ec6ab17792b5615b85689423033c14082e10c76188442f87fb142222b404c8ad510760a3256ac4eb0c7602643108809051a2b546a84a11819e284423e863b147a22b404c8809118a1624543c51b07fd284631d885f117e05645088885004e2a1a508c63b10be22fc0ac863f116e28f45118639071627a40548a1111590cae19586a30d42138c574c5f500c12b166a18ac4827f04fc4c14ae18c76205a56ec61f114a0f5445c4ad5917e12c43ee4ac58fde32ac45341218926048251dc19314752a6e0dc8a9585f20aea534c5f10acd2956534864b14a929a6422864d11652956324883e94a729e43ef4a3b8b621502510c5b117d900de01b8da8828f00dc0a34a19806e2b7210dc0370435257e01b895e865b00dc1964a09806e325a2e1c0370b85281601b8d8893ff00dc6c04427806e109a0a0c037028108f601b823c93d300dc64249e7806e294a12fc03704bd270e01b8b5e937f00dc53449b5806e27fa4c7c03716011e3e01b878e87b300dc1ec4987806e2b5209ec03702790cae01b832a91c300dc4704979806e270a27fc03709fd1b5601b86d492e700dc4df496f806e261a49cc03712e5246e01b8a9a922700dc50c48f1806e281246bc03711e1228601b8938913b00dc48d4899806e26d244ac037131d224601b89788ef300dc3bc4061806e01820b3c03702cd223646382f110b5222630f849d11ad21de6c7884690cb26e440048518fb60bc43e3483b952a232a411c099149501e62c581a700f12026310852c8fdb12a421d8d608f5f065c3108a368ecf21ec45182db11611b0e46082db110111be5da85cb1029103e29085ea881b202c5bb88a68817078406d43df89ee0f7c27c4409976a1a0a1ffc61f0c42026451c828f06c233221eac36714710f4e32c8a3a879b06e405482ba87631b4c3a742b5859634fa13fc2630031067600287110339088e163893c843b10b431b41f7857a349415d411f859a02960b8834c811313144f2405f99761d9a02ec093051901665868780808702a422e403780b201742078409006e010c307861300be202444887af113a0934206840f04d6099c42886bf17620bc441188fd0352021616f829480bf202401b8409081e010c30982670fda017444e860f0d62228432e86bd10a22f6427580590f5e093443283ff00be2b0419f8c09067227cc5fd83e716ca2d343748a630ef6222424c87650b42167c2d98691112a133c217862f186e208c5888a1c80bf00dc204840f0086184c133860f0d7a214402c87af00ba2274178882313560b7c444840f081200dc30786bd10a20bc441189ab0c26017c446808501120ad44904089881a102c0d4865908de0b0c31a8cb113cd0216159892080bf0a7c35e885105e2208c5ec82670fda1ac4450865d049a103c217805f10ee30dc44a821d081610242bd8bcd0a2618bc05281ed002602241da8085122502960448085010e273406c866f03be262a044c8650d9a09fa02fc0270b0a07b40dc8c3d11320e0c1d0836106ce30e444a405980ba22742078409006e010c3078613049a0f4c02f805907aa0f3404486bd0d62214445080a508e611dc444888d10ee047c13b81f71076282417887cf104608560d486c283ef103c20480370c1e1af442887ed00b2184c02f82770b0a1ac44508bd9049a08540fb821d980a22620fbcac1093210bc1c181f708ad08561788823059226aa0fbc65d10ca0ffc56086730672128434785550b42)) (q (ReplayFast.packedGroup 6 0x1d9c3e2880911421422245c6ad0c7e18e449187d3101a12c424583250c16343c2ec83d8863f19045808bd9063e210443b8aa2863f2f64580861f00fe118c0ed89c10c7e0c7c3618ab71172065c51d836710fa30ac5ab46c396f62b843614bd980fe2704320861d15ae210c2c081970f8a14d42d887ff17b220243414c33820e01825bdc9c107162d5e6478aa0960301fc580889d121b18844864b018c8220f456bcb011381187e31f85478fa609a64ff880c80ff186c5ab807f10ae09a42a380ed10b9151e03f854684d3118c32088330c3e151c42e885110ca005c61982688a8f18ec5bd8c6280ff2d5c4e0864100fe210456b854715472b8442345478a36190430f86210516064c3ff85d516ee151c2498aa295af21dc3e287ff0baa2ddc5ec880880ff2d5c56b851b1a4a01fc6a88cff11793546293862105162b846a8407f80fe27026a8c19308de295a692c9c11a4a0c7a693c16f01f534961788527138211bc22a4ad7938218fc49188af1a4a2b5c57088b495af27043558ad69a4b215417888b50fa620345bb832513a22b9425983d896af27043208b5699ff161c33e407f8be21aac2e3807e88c7076c03c846315872b0c03c86410f4a2704310828b16020ad2231c1db05020b842314a23804a0e8a231c0790c821e9431f87b3138218e42f88abf08c6274a0d5c5d50356151a4e0ccff0c7601e43de863f116e288c0628639059a270268ac51b0b0e075431b845f0ad533fe67f863b00f21ef431f88b71446031431c8d251a2a1fea692c63b118a065c03c87bd144622b43ee84e3110a348640b8d178bae225268ac2cf03a20b0267fc63b0b0e146c67f85c714ae06ac40b4cff8c7620ec33e88ca99fb0b3c0e882ba99932af41d14cb1961a0d8c3c04c9b82f605a40304c97832e138a5efc843106e2226444883c9343137c34f407f8a36161c58e86e50c1e18444d0807f08552f661068a2696bf203c2e283d895c3186c07645d784da05bc2eb4add8c1e01fc3084ad7957e171c58e838d074e2f6256ac2f10c420a2a543c1d50ad526ce0e489b2947b1884146828b001a365251dc61d0a6d257e018895e937b00c4030495f82de040a46cc6c30ff122ee2cf8c1c89c7187427146c38c3a22ac4618883032e138e1b385830a6d0ad64de87a684d32ac444a414189be1a8a03cc63900f2050431e8641056a1ad413486c3108a13642714269828201e415a864104d218e445d86b509b2138c3ff87c5062a098c46c48bb8c7222ec49142b5828209a431c8a23056a28f245dc1d106360b2c15e44e386361a8a0a0c6210282138c31e83d11151138e0a084e30be201e4671863f0c420f4445145218bee14842b744e38c76050431083d1115905060a084e30c7a2b5a271c141147a1b0c03c863d0ece22320a0c14109c6190443b44e38282288c03c86ad0c820ffe0b287c4828318ec0a0883b063f0c944908864828301e4134863b019e05043568c4b063d05066c6881680f309a431c863d0c820ffc03c814110890b6e357813e80f30ffc320863f04d2033c16d88af10820744165895f10fa01e456e42db87fe1904134861f0c720ad441e82db1936211a16dc63904d20b6c1ff82b5062a1abc67f8641124618e435184e3065a01841a981750f890ffe31e826907fe22ec6c6880e87ff18f41ff89ed8fb223f64ff8812913b214c17888aa87ff190413483ff1b1a1ffa404c4ab09662d121ffc2db019e09a418f8809113a09a430f83ff109a0f5447e885887ff026413481d105b618e40ac83fe91fb162c543489d84d2074431c85910716148c2b548099b1a202a0a0c1410fb11ebe2e085468d8718f431f88b28cfb186c310828b147619ca15ac1d10569118e23188fc863f18fc31e831e87ff0c9467e431f8c72248c45981d1064a0ba406582c285b709a431c8a23147a074415a863b10be22fc0ac82db118a22b404c82690c7628f451181d10c3e188440b87dd051e2a141ea88950326004c44282650b2207fa16dc63b04d228f42c5851b07fe22b2134c63b0d8609a43fd863f0c821fc43f1831b05b61ad44d242db84d21fbc13487f315aa09a4361863b0ff619043f1863d0fee1fe43578a110c7e1fc431c831b0d46137c6108b6084d31b0c13483150d861ebc134863f0d6a18e44d286a30fa613740bc8353137e2032134c7af05b61b0c31d8a23066222b43ee881702f20064134889485b71ebc361867d15c2190435a880909b2269418d831f063a210c41e82db113a018441b8425130711c428648098c7e18844588197146e228a33ec8090d6a190431f89ed0d6a19f44c183151349260e35a863f0c7a18e449188b30636260c68785f707b119f6256867c93db211c5ef88b4901318ec46586bb12b6205a3d7c61f0f5e20244f68c9b0fa927b64f688090f5e1b0c3ed861f0d5e1a04504c4930a5d27b6404863b0fb9202640487af0132325c5af48098d861ebc40489ed0132190419882811412210443e880f147e286c0a68cb093db1b0c3d7880913da0cc4320863f0c7a0a0464b88bb115e210428d85890dca17ec4f38a1b101e32c608389bf1b39325e3d7880915ab0264504c61f14f527b604c863b0c3e29ec45f480993da1ebc04c8a091012230a504c9ed15c21b0c35787af0132190431f861f0c4218e440488b110860c6c35184df051e14bc52984931412) (ReplayFast.packedGroup 6 0x212c42783930b0a14b20e2c31f038a214a184c76f0f2a12941e485e6838b0c7c42b885f0fca206c425884f0a960a7c0e2861f072611d442a84c5156e2ee41c387470e9e2b8439d866313b2364409983088c3f0c7c42b87e5109a161440d884b109e14b629088590c3e11e222fc8891001071642b885f0a960a7c06781c5072611d442a84c5085e2adc5dc8387025a1d1c3a787410df6325405d876d12ce0004043852d06e9071642b854b053e11e442684510b0a117c024806b004a2a2c0e281ec88bf215c426858510be212c427852110b2146c23c86570e0e132409786970bba18dc22f897c8e0f1614425884f08a2152c0ae87010dfe1c0c38387490e5a1b1c1c4874d10ba19743538d91098613c41d1839f003e0d8c3cd8a930bc21684349862f045608bc2198b0d03d11d3633382f4863f0c7c56246af81361b2a0e2c1c507121d3438c431f8a960a7c067831f072611d4510881d104220c43f08827104a13142178ab717720e1c3a3874f0e921bec56b8ae102a6056c3578c0915452b8627b83df092a1d9256bc663187e27642d1830318fa18ba510c31f08ea0e4c2a5829f019e288455d87dd0fa21d2e56a874b0fa52aee42887d10fba1efc3e487cd0fa61f042628ab717720e1c3a3874f0e921bec35784f707be124c24a876516ee198c3eb8787187e160428a859f0a69016604983e500b20a2a543cc091582360c4ca8d2e944f27fc2fb4a21863e28845438a2715aa11d41c9854b053e033c55d87f10e97131455b8bb9070e1d2c5614ad58606317a561cc950176021c1464abb981211d41c9854b15860cfc19d825106062aea561cc090726054c0ad8abb954609a455bc4c519012a8e2018b3894430c7c5108a8793fe205a51ec9ff0fbd28ee33189d894432884513c80b13c226342eb89509443033c14f854b072611d44ff89b894230d6c69888688bd717ac505c4ab07b1270626289d91a62294427a86630cca0e1c1ee8c54937320344018807098a10bc5dc8457070e1d1c3a787490df61abc27b83df092a1d943318c3f13b2168c181862f136f09ec05d46af885e054c19a8c9513b22d643b686630f010c7e18f86af13431f0c42887dd11b323643e84995892e127c486c59f0aa1236660787da8d5f0c7c32b86af0f8522261f88b7690fb1b445a6824f06790fc658e83f107d11abe35787d08ecf124c31046c3898a34ec27a84f708260cdc0a9833513b234c434b8c7b07322f2a357c4790f961efc3e487cd0b0a14843eb851b0c6e10ec3e08b1d16ee0fc425b431f863e19f64ff880a8c43173c341431f88f20c7c4188873113e1fec44285850a42231430fc6571a290c7e23c80c5063e03c41db431f863e18764ff85f7181e20522fbc9b90ff9162e3f082f10ff1122e2e78220863f122c07a8479018a195c29189ff063e18dc0db845f0b0e01fa290c19706ce14dc2718b330a2a2d02271c3670652291226fc15309ed122e23c8455818a0eda1f4c37b16390ede32b8d0c875f36442a88690823703a408d431f83aa06446458c4905c604fa0ebc65703ae050619082c2827f00dc091411b82de24e203fc523150d01e603c863d13d901e64e0807900fe30f4491407f938201e461e811a80f3190409f86391382248c03c87a500fe1f8c1db814110820fa45ef8846828319044e0813f00f21e9403f87e30282162c28d89b719360c5449f87fe8283190409f831f0282210a18fc641027e0fa442086391382248c03c87a500fe1f8c1db88371112211a0a0c641027e0fa443b807f0fc6211c28d858b0cf904fe08d83e9138201e41d781d1027e0c6c16582bb018a050209fc3af02360c7c062813f19f90c7e1f48079056a0fa403c831f0f750ebe08d83e900fe01e431c879f0ff21fcc22a87e5059a0eba22ac07f05e22b843f7411b93820c9403c863f02361eca1f4cad70c8218e44e0892300fe1f8c2f8858f0d56338412f8849134235e430843b788ea0e2c01a8591076e2aec1dc83e9168a137c505413f864a270208dc63f00fe1fc416786390ead01fe09f807f0c82046c3e2413f827e18fc03f82cd08aa18e41d7446394f6230a22ac9c7101904fe03c807f0c821e9409f814182821eea18fc7b50c3603b43d8414186621e743d08a1b131a041c4f389bf00321ec209fc13f138201fc35786410c3a18e40a082db063e210c2c08197107a1f142718535106e16c41c586851012289c0c58520863f256c3ff42db859a0b6a0a0c13f138201fc357864100f218e43d2831b1422050461083d8827f270403f86af0c7e01e449187b3059a04fa03fc9c10c8218fc31e80790c36188418f861f00fe13ac23984710f521e943d887ab0b0a1d9c15a86c30f7501fe30f831f03b6118c22a807f0bee122c23a88d915c22432361c28d147a19cc33a87470ebe0f9c2228389073e277420d45f780f21ed445c8475114a325c43e448b83b601e456144639382190422a8bcd10c9115630f831f08c611d422a864115ae210c41e8c97106d11564e08527176a1152231c641138201e43d280c30f410c7e4e086410c7e18e4231831f09162154361883289170c7c24589c1187a17da361c4d9018a119c19289948bef18fc31088b505e230e431f82f1138218f456a81930bee2fb22fdc4a9095e0f622fbca2117cd122e231831f13821ab432086390916136434f85f70bf6))) (q (q (ReplayFast.packedGroup 6 0x21524f1c0e313c602a40628853177221524f1c0e31af21f1a4cac4570c4a18a434a8a9b0ab1239e01a82cf0b322784473488d8bbe30fa04fc09f105a207c6688826813f2fb404f88c7111a19745608d2f13e603ae6c88994813f2fb4075845908ba18b4312843708060e0c34888830bbe0bc4659828b051a1bbc04f40eb911622d443d865d05e22b04697864315aa127c24b85df1292056c69c40e380b20b3c07180c5018203ac6c0847883471f4c5bd845c81c7068c02c80e30fa20b3c4e589e112a207244f143df87be1f4a071c05901c611e239dc02f02de03e20d1c1a31a4211d46ce84c50e7635ba6cec8270efa22d26cac7c30efa1f6a6b7c059059e272c0e48977064635ba6c6c7c311b3214446c41a380b234840d180c11b19363e4be88b29b1b0b3c01a8d818b32239e12f88e683470164690803508ea0b3c0ed81a3053e033c6bc87d30fb213142178d81060636240a6815b066a03e43e187cd011a2d3414686f704f602ec22c4d898fa6131427b8d878ece1f026c0c42f098a36040a9815b0f921f3422c86950d2e178c1594d81898a13e41ef8d7b80de0cf26bcc059059e34844e589e1039235be4f180609a4705bc0b189cb00c10f7e26287c90f9a1a5434b833d07be198c33285e31a46094a6a8cb110fad349634986430bbe2cb2690cd2100b1262606286591311348623c89ab818a038e32c82cf13110166071805915121f72071c0e300b22a243e340e381c6016416489ab101d038e071805915121efa68ac383156d038e02c80e318993436277833a989b0b244d5880a81c701640d180e3152b131455b8bb901522a24164829f019e0a543ec88f9030a2a52071c2c9052e0a540718cff0cb206146264cff9356203267ecc0f093a315251dc5cb147501c6463888d181d016603880591036217c42b885d19fa303c4294cfd90ca331e4ff87c6996301b44ed405980b22b1264bc0631129268619c833b04a2140202cc071134201c402c8c5f106131f624e80f498bf20bc4128a27181d315655987fb866a13da02cc07100b21fec624c58b0ff2303c3f74c399966221637b8ac280b301c44428059115a068c038888500b20a7c0678be69857337c0f74bed86b60d7443484c508ad2f9e45488ab1146221c433889d0cba2b04262852d15aa30fc24f849708b2177c465c765116f1bd4561405997be21cc44f883b119622dc076849d156a189c32f866114a2016433c4bdf8efa2f664ff8814910b19f423a807117b221cc44f883b11962214076849d156a189c32f86611596024c658828a97b31874038c0710f8e01c43024bcd90ae217c262829f17722324249862110012d5661f854f0c5d232652f84f709ea308c64a806d0dee1c040ae460593fe2002038c071018a181446487d48c0b18143ee8071018a18140548a0c8c0b01c40628b550c092de65dc882496ab01c406280a913fe202c4be880c80e301c456248c9901e22542eb847883570194280407180e21f7403881ab0c0b348423c41ab80e220c43fd81a3119215ec44f887308ea22b44428521118a196440b8b79092612ac2598d450a3a18dc66381aa80e318143df860500e2068c0678b54979734c45bdc7d916af0e0c3e54b5588f20e4c3e88b41853e1f043e98ab7167220b455d874a967313145dc829f11f21d9c07a48f988060d6c21784c513b21a5c33186650bc623e45214b0182120f62521c403067a0f7c08d824f0706154247cc15302b60aca302c07108f20e4c0d1829f019e27fc30382f90fbe1814405460785d20b9c084821319da0f62302ca11101a276469884c5085e198c33284030d2e2ee408d815302b60acc60485e3137220b2159cc7b0d8e1db437c8c94848b0c8415d823f05cd046e19e83df09f209445a540f597e20c0c2628a5f177213dc64a815b0dee2d32077c5c70b261502038c1a308ea0e3c1598a3d0cb203d416081a3031611d449b865902360b040c682bf048a06e423a89ff13c20bb4030807101de044c3ad86810d06181c302808080e303e4009807103d604a45218a790ff903d60d18475071e03d4159c659036e0c8c3e0820b11f20bb207ac0f501e211d432c89ff027e06de161818b05cd04fe4f0865905660c8403081b7189204fc01b8109160204a20dbc1b70312061c31b843b148604a45aa8b01807a0f62521c4b3006e1d361bd874c91f31d0c47c810a947725bc1124a218f861f243e687d10f9614843eb476f8956048a3a6c5c10cfe14fc30085ae8347068c3b7874c941b1f443e9897d898a2ee2044c8b5011222aa3a6c74d03451dbe07185a48e9b0b241db473b81522ee230fc855098a07160e886570e75068e0d1885710be071418f8855098a0b3c0e88657058202a45dc88528347187c0e281d10346203a30fc1c50c3e20c416781d10cae0c7c4138741898a1cee3838625141a0b0230fc1c50c3e164418f84788e0f074432b8a4313b1164616781d10cae00d42c88203049a290c19c461f838a074430f81a3102d187e0e2831f0c3e07440d1880a8c3f0b3c0e8854b053e033c23c8393006a16444dc826704050c7e16781d10cae28a20e2c31f038a214a296c62d086e0a3414581950dd507160e2831f10ae217c40d884b109e152c14f80cf0a5a213423a8855098a2adc5dc83870e8e1d3c37d8ac3025a04cc51d8ae08a5b0c7c42b87e51036) (ReplayFast.packedGroup 6 0x1f02075c0c50cb200e4046803100b227fc30382f91026170c075881f0476112c224836709262c4441540eb96fe09245b18695100a12fc2c2852108d220442168ca1162100e62d280ff0fce00c43f080390fe2131407d87f90b1619746c18ac101d634ba07dc0ff00721fc43f084c50fce1fac01887f700b20a7c06787ef0f7e2adc21789e5015227840eb852d0fd20e1c4de87470e9e03ec37d814d027d14b626289e50fce1fac27384930936125458887f506ce15fc4b380930136339429b828911aa2b5445b44e7885e2bec528403981fe1f8401c87f90efa1fba01cc05900721efa09fcad715c103fe2d280fe807300e427340ff80620a7c06780ff08a213145f6813f0f861f342968d9510a222343ed452d8f821f0c3ec8451053e1f440b1852d07261d2a296c7c30fb2058c1c98aba827f03fc0188743027e20bc6598824827f14b42288bed098a04fc56a8c0912362a1c455491b898a0a7c0678ab713ca100c56186f91193325c363452d853e033c2fb8ad508a22fb42628815100e19743be8d830a5a34ba446c65d1b0634bc56a852d8a5a167c61c84588e8700c44ff87fd098a0a7c067880b156e2794201874315aa302456186f9195e1b1a3a1cab7080611445f689b90b0a1b0c29084931622204207fc03100b203fc3ec87d30f821d0c442cd950fa11d0e0b185c3818a27f458281498e86052417441638f9616144448a2081ff016407f882709ce00e4417865d027e03b441240ff80b2058c07f84e704d1118e6ce88a282c7058c3be81d2848b33cc29b41d38436202a0b1c21b102904fe10d85f681ff00e410d880c8073278432c80c50072246c0eb838b00c205bc64589ff027d00c656283ab0b8603fc046803100b20a7c06781d302c62214067824501421f4c26289e283a7152c32c80c513d20b0415f8381071e06e40e9832300c226f40808c5d02de1f443df857b17e61564314851308c5170e09580590a9600c444685c315121efc2a58a9519fd170e02c854b0062223414f80cf0b86209c3f084c513ca2adc47c80e381c61f0a2e1c5c30751223632c80c513d20b0415f838f03a606141918061137a0a5462e4885989a2092122c827105e31f451241638a96058c5f387ee82c70a043be8d9d00e61fe207fc03100b203fc14b882509ce209c26289e501521f0c07e816300ed03fe09580590062221203bc0ff01fa091403b8060910b139c44287bf0fe227842628ab717720e0c05487e901fe09144de488589ce0a7c2e1c0cf00e6151a273c659018a03fc07e807712710dce1f28372891719742628ac1093e125c3218d2f15aa177c4a4815b067e0eee03784f8825719f43e84031825600c43e843ad84a20cfa095c0310cf900e601c812b0c0d00c601883ab8c0a1f1a018c031075328f43df4031859200c43e182c913fe1ff2159c82f0bee303a018c2c90062029c067829f00e61df401880e1011a01645ec82690cb22dfc30382f906460c8403089ff00c6092434a84bf1a4a11a4216876c8493189c312828f0892294c0c1c493162100c60188183015203144be8854830700c40678183053e092442a84c517722f34464849d10b9092632c81b68307060c3e3423b885a189453384688307152c02c812b0072213468a885482570c8c1908061137a349a018c0310592033c09584510a96365455b838316821efa095c0310592033c55b8cb302561f844178b390ff904ae55b8383053e033c03987e91a2e1f7a039cab7080613145dc845117da10bc47c8303060203d4039849b092a04ac66f82b3111a2522095c495093615ec1c18403098a07bc0f68197032a154c3488663167a1e0437d8aad192a2e2a090cd7b09f101ce1818251066622145a640318a8e0b2403987c300b20b2406280730fc215ec32c854b007200c402a812b02c603ec009818302420e041d48323058606e40f685590ab6093428985dd0c261ff42e5882a82430b2432c80c501f6004c1c98821149a323c23385c3085a10ec3a1814902420b0c41581b90a2607b42ac8251049e24920c1c0c50cb23482018c0590a9600e40628659123626d407d8031075a26f41d481d3058608ec12486170c261afc2e6867b0b9e30b20a0c4c3173101ce0628659075601cc19181b680e70eec06280590efa1f6c0a080fb030601ec0398a990f8105062a580c50cb2016448d8141071d0eee2a580c50cb2016448d838f028203ec0c1807b00e6061c3be87db09161f021d5ccfd07561df41dd43cf8a2615cc2ac43bb864627fc3038814875701642a58039077603cc6688659018a26f40e982c31a1218d41d5874309ce121409143bb99a201642a580390cb2031407d814d02c605bc03081d30586342431a851f08d212fc27383cf06fe2d6c1dd4cd180b2152c01c8659018a33440a0818506460b0a2e1c0c50cb229342338149030a0b0a0a0c0c50cb205044de41218a8a15041b083790b86111c022812099fb01642a580390cb2031467e8d21875a2934233874302920b0c0c582ee99fb0164668c659018a03ec0b189b582de01840a0c1d30281038e17c86068073031432c838f123601540b1803901f501660718059136a205a659c4c519f92a6e191806081c7038c02c89b5101d25de030832312ed26260d2829c81c7038c4c4805893c733f43ed4989859e2332071c059059e038c4f184c51312)) (q (ReplayFast.packedGroup 6 0x1ac1dd41d5898a27644d786970cc60aac0dd85e681eb03d42a5803103aa1f8c3f782ff05b211443ab839308f10b660ea87f108ea1fa401882d90fc603d407883430a961fac3f387ef05fe1fd42bf8c870df51c562238781001a10cc377809c8df70d9c29d84e30a6e0f9c24a86230a2a36643c0869304621c540e1434380620d0c16c41d581ea152c01880cf03aa114426284790726221417f8303060220d441c883d085e04fe4f28ab7070e2a8c3a3874f02b61bec09f488583aa114423c80f5006222122d2c5a5089122161c9854b0eae20f42628c410c4e189415584570d2e06e41c085dd0b1a15a23b8ca5910151d5e2288a11156e276420183870cc619944e0874709361d920eac03103aa0bfc3a5c9ff0ffd075601882d9068607523a1cc410d2e198c2038b0a83ab03c40ea8741853606a440646eb86e214da36dc581067a07a40f7815302b606ec36886db0056001c60141d583aa03c423a829b0dd606a440546eb853606a4375470785ee1cc43b885e68dd7064c303461f97de23546238433055a020c2244607990a20444038803100a170c2c585370c4631022e1c81106ce20122d2cbf1135e13dc15582ad02a6056c6c9434381e224ca0eac0f1107e20f423a88370686210c1b38585107220d40ea8c870b17132426183670a6e138c3118515093613bc3498765067a307c1288a6283ab1a543118c870a6d03d601881d508a2131423c839301ea21bc44b87f710b622a442282ff18822704296c6270cc6199424d86970556122e0dd855081eb0754262803105b203c407a88330fca214c0de857b085e247c4f282a31266216428980f78c5e1a2c2ab40f5806207541ef84c5019e122c07b852d05fe0c0c1808835107220f4657842f01ea2d343748b3d0dee2b5c4f240f788a20e4423c84c501ee00c4067852d05fe0cd441e80f518fa124c4238d2909f21a0c20883f30c060ed2245c03103aa0b6407880cf09150f7e26287e30fde0bfc1ef452d819e0c7a245c4c502de0c7c3f187ef07bf310431382ab156e0f3e2a98696863f13144ec8d31135e189448c845911f220f20eac03105b203c40ea88b3115211d44408937063e230414d8193124e138c2d88493093a1a0c463431f94b2204a0eac03103aa0afc426847510a90afe06782bf08ea20fc3f882c18af60bfc11d42bf906e1fa417f89370475075601882d901e2075215cc83d181e211a0eac2b910a624cc0ea8858857300c4067829b03260ae416082bf0fde2cfc3fa42c185fe35cc59f883c857f15f411d883d167e210a15cc16f14b2068c2be87ff047706f448c86e711a636642ac827d135e101c2f1835b099202f437a86f9188e075e3638251173d07561b38c871301068e52c87de82df0bfc1a1409f99e60a2c148836b04f61baa044c28b052209ec64840318062016640b89ff0fb900c601882cf119a016203bc0a11311016602c87d5145a016601882cf00ee01640188089063e0b3c231809f0152068a04fc2cf076d022602c8d8d00b205bc01882cf019e02240178035013e02a44e58976811301640b78463098a08ec0548b79098a01c45f68bb90112221c44e848a813f118c262809f1b1e123c40f81c591061df443c416f935600c202cc031059e016403bc077063e187a03bc03110b626ac42a87c7059e131424788e71099016603b816f00b1068e26284590c4a1c1a0b7c031063e1f4c2628031059e071203bc03100b20c7c0e88657059e1d04134405980ee1f440b7865900ee00c416781a3006a1f4c26280591b1232345dc41a383ae1f4a03bc16f034601dc0188035059e08ec4f082b90b32097c10140778cb200c4167805903aa22a4459888106ce363c4b380a913c2023403b41d580620afc26281d501520b0411d42bf8cb209a20d1c16f057e00c416780350cb2068c2628031059e00d411d80a9177214b445342bf82de196415f88a9118222cc44084c50306139a15fc031057e0b0601789e100c20c844ea42bf8cb200c416781a3098a0754054823b80620b3c02c8d23020107565dc845d070621e20d1c8b10b2a26ca0b7c0590062076c167816f006a068c0ea87d3098a1f643e88bb90152040449c82bf029a018c17c83de83ab00c416781a3018a016416081b9047607541c083cf0fb1068e01888e702df00c41678059071e07540d18031059e01641c781d5059e34f44f08061005e05bc08080a913fe1d5c17c880d098a31c211dc0310476162c2b787d68b1700c41678059071e07540d1c7d3059e13140d180a9057e0be45e5423b8062239c11d456f859e00d4296c597136508ee01882cf00b20e3c0ea823b1162230443f84c5091f15e41c1804288ab06c42ca8ce706f629c211dc0310b2a0b3c69e89e100c2097c48a421b8d023084655867e83af1f445bd8ab68087010c4ca41d5818a27a2018c0311589074e66f81ec81d72174607885113fe2192018c0310f8e00c410d88008073123c21e4031875200e401880eb059202843ec8455141a02a41db40eb81d603ee4428c5f17be19f2038c071115103ae0758039011a00c406781d30fa21f4c5f6842f08921f0c24980fb1aa1074e0e988fd04d2131432b8ab70702368429181d505f215bc2ee869681ff27fc40840fb956e100c2178449032e16042908c0315560a446b5833303dd03ae095803101d61f6402c85c302c6) (q (ReplayFast.packedGroup 6 0x122c25f829310f2075626484c3097e114417f836505560ab40dd81d5015234ec234842d057d0d96313862b04fa086434985370b3e34ca15fc4c905fe0aac0dd81d5057e0d945968c7b0f21122e43389af0d2a0ab431180a90a6a05242d888790d06124c24544f1858222a2226c5891112202a11dc1ed173e00aa0eec60501f601c449a823b03b90a4e1c58293160908ee17f80cf08a20b04050823b07160524149c0a9052508ee4d6881283bb028414d819305fe26b430341d589de13b419e825103c2332207dc60505fe00c40ea80fb0fce1fbc3f887e1098a0f7c3ab8c410cc619942af84e70d2e08c430e4183829a094419e40fb83aa181401880cf03ba060c07d41dd85fe28444518825098a234469889d9063e157c34b86630cca11320c1c60505fe07545088031019e07740c18c850db608ec413882b123613144ec831f0a5908ee17f8af10abe239c0dd88b1098a234449c823a83bb0bfc01880cf072613c43a682c11165060e17f8a1103ba209c40f84c50306122a0eec2ff03ba2bc42af81bb1182284449b88b3112e220426289d90d861a5c33186650c3b126c2a841d58ede31243b7860505fe187441281d511551dbe3b78a3c9013365c37a80bc8edf181422882ff00e2033c160876f11fa19541c5829301522c144cb84bf0c6a26bc34b8b0f05550a4e32a82a9055a06e431389af0d2612fc2ee829282932c140a489968edf19f4302876f190a0bfc0678451111a195447c86db85fe218443a881f10fe07742af819714e61b6c049809b04a20cdc58a84c9101123e664282ff019e23e23b7c451019e0b043b788a90b1223023b7c0cf08a20b043b7858911f91dbe22882c1124a1dbc2598b10924b2304440476f88a20bfc2c283e90edd1d2e3a587c48c0b00c430287c4916f264c14d484d92421ffa2c4c38b0caa162428d851101dd1d464c5898106da1d42302c0310e95046e34a86970c4a198c33285e30236054c45b423b898a0bfc62086250cc61994508845714861a5a038c23b00e21f521a1c6210926111c227842d011a0d0a11dc07104761f1a245c695123e26bc34b84f50cc619941558413091508ee038823b0f7d14860a98ba0847701c4018852111b2033c3e287c30f921f443ed82ff093a32cc3e987c108ea1f2c2c2823b12361f642f5cc290fad1486038852105fe00c406786050bd5202617f8c410cc6199408d45eb80e217ac3e946fb95921a4a2f5c4750a42033c3e687c90f9616140eb87d908ea17ac06787c10f9616143e887c90502222449287d68bd7148417f8031019e17ac302c45108f20e4c3a687d08bd714843e984750f86058e17f87c115e2058c3ec452180621f1222fc7e30fe21fe42628c42889b06ec3a1815b1485075617881dc80e301c451641c58afe0d9c09fc9810df501c651e80710c0903d6588885c80e713dc65884f480e303d4018807105fe01cc483881880e700c417f883d107220d41808303019e07141c98475107e13142178073027d071617f883d0efa211c41c883506020c0c41b85850a42210c5888493101234ec2ce8a63089a026c6cb407181ea241c01880cf00e220cc40d885315e207141c9847510aa2adc1c387490f1a07520e2c55f037606e4578885b0f06214c425884f08f221342c2852110b2071442e865d093a1a9c55986931846167c2ee8b3b157213ec1c08a8b13b50716425884f10a621342c2852110b22bc422f885a80e300c4038854b038a0e4c23a85eb107a209443388871146131462086630cca157c468811b037624e60ad87428bd711d427843b187620e1a278c3930a9600c40678757104e20fc445886908c607742af880d037613c449c88b089e3146c2ea8b1115ea17aa0e2c1c50cf90afe69d8c23157a0e841cf81e108260cf463d84f10d29071603882bf190a161440f88c1038924e60cb8a730db6024c04d8251066e235458a81411a361324331811a91cf065c1b38a7309c614dc049809b09361254311835f16c6339215fc03100e20afc47380cf12722074410881f105e197424e86a715661a4c48d85b10986167c41587890b0e0f6c1bd89b09273289c0ee48e7806201c415f80cf11ce207c43088750f06157c460880510fe065c53986210db6024c04d849304a2308c58a48e7806201c415f84790caa033c47388f991f2207441587fd124b1d9c48dc36709c6291422381990866245636686f1013923e62af81b911f224546768ce90b9e282c341491594a6181a47ccc8919da124c2558bf117de1484408840f07b1239e03888c199da0fa215fc819106a20e441b877d0b0a148442387ff1112210a038c031019e01c41c98475057e1d3418f88a8916f056c3748c7b167a13d4442c3dd088d1d3618f8756857f0afc45940718062033c23c84510e9a24dc038823b115101c649b80310e9a11e422880cf111a221411d80711059223611d886f112e20b4440852111812216067876f8476225c416888110261e0c2af8b770376124c000cd3b1846298c368861f0dee000405e474d903220d441c883d106e1df449b88470a42210c58887ff19da202428e820d0e9903d607a8a2c8ad70f9c29d456182121dba288c1850ad50eee0de857b123e1b9c6cc8560868718dc14d8511032614da0ebc2ff037a246448f86e711a609f409a85e3017a1bd437c81d711a903d607a860485b3) (ReplayFast.packedGroup 6 0x1f6a075c7c701d6255440d80a1053a06bc400447585aa11860d782b088bf27fc3e143e98f820acc1f480a1053a069415943e985aa0aca1a4c77d102901ce41988470f8a01cc3be881901420d22039c2d50efa2062000c12b00e200042ea80010c0a01cc1e7c2f9124220021b2c57f09c501ce425884f00e2076c067855f0f060d942628ab713b202e434b85530cc608c40398b3d0e36070a1b2c78300e2033c40082791096213c33387c708ea216410d85ff012610cc245860711e60a34295862f0cc60bd439a8b3c800300044b580708003181403880cf0002207409087fd0ece20741e7882b057e09f41b242bf85fe04fc0df82be82930cf40a484fa879f11843e1412185fe13140908c7e857f0aac15f82ac86cb18b4224844706e224520dfc4c909bd03ee19e84fb045a03ea0a4c22901f5000630282ff196a0004508854702430bfc30e84c50a5a1b344688ab70d2e056c1c182310e850006228860500e2033c00083cf02421d9c17f861d04e62fbc24585fe827f056c19e806f09f5048604d86c311e50006228860504e602a417f861d04f2000403881db019e04fc1c981bf1022200c0a488130ae6144c10d85ff012610cc05a876d08be18bc0ad83650241086e04d8c58837f114417f861d04e6200c3e0821b162219ec24984ab0966122c6a985ff140e026c520413f85fe187413981bf1022170c40188050c0e04fc0cd83e88bab2554466881a8003187c038800105aa23d2000c0010f8627fc30f44618baa06c434184ab096611845a446cd85fe13143ab8ab70d2e26bc2a982aa8c3f0004038896b0ff9139e16a893c857f187415f84490c4a139c34986f904621b1a15fc61d010602f437a86f90dda1b1c04e8231001e1bea000c001057e27fc3e842bf80020afc66346078126309a2ffc6d30d9a235437c80bd009a011c6118d1b0cc62cf223ac5d503621a0c25584b316a6118628e89a8857f01c423084790726181417f82790002033c508861d057e17fc47986c308e917fe17f861d14220e4c13c809b08eb11d4296875711a2056c4fc447593fe1f4a15fc3cf098a0afa230c47508a218140008071019e0f3c23086c30c0e09cc17f81db019e1b6c30f80930866112c1b385fe8db70d6c1ac886d17de2dfc2bf8289067613cc1cf46c3833617fa30fc2ff0c3a0fa2230c2ff0c3a09cc23a845104f20a3c04d809308c2181a30ec407080a1a5a303c9ff0f9511860ed80cf08c215fc2ffc9ff0fad11861f4835906be14dc43643e985fe2c8c02680470992054c6118c41067a198c129872516790f3e13982ff04f2076c29385d5079e0fa41468c610136024c05e819f0e1e1be21f4c2890d06124c2458c23089e02f4008861f0de90f3e1398279051e026c04986830926308c40440019016181403880cf10020bfc65a83cf08ea201440082ff196a0f3c22881b90f82201c13981bf102200043038813087612ac6b086830d0211842c785ff0ad106fe40288010f82201c4018cb504e60afc58884c9092612cc2458d3b017a1be436381bf07d2204a1e7c479101a0e4c2628ab7079e1d5a303c4510372201c400800110261954676858f19d2354a000c1bf149e2a44000413f8afe04fa2f5c96b1031075e17f857b0776075a038c071158916fe2be838318311696438865d15cd14b626282ff1882189c31286630cca0aac46884570d2e13e411885530a43179c2a88795082a1ba2278c65d05fe2b046868c4089cf10bc21980bc8917024c58c445f84f218bc65a81bf18f50f7e3408c210cfe12ac2de8bbe868716f458f431f837a15ec2ad8929070231da160c1bd088507560cb8a730126026c222816399ca14da038c071075503d6249849d01e903ee03788de80e301c4067860505fe03ec3df87c90fa2058c46c8d950fb612745128ab30fa60b0425f87c10fb20a4c3e58585123617aa0b1c0fb0fa21efc3e486050062033c0b187d3098a0afc290416380e2181407d87bf02c61f4417f80cf08a20b043ec865503aa1f5c2c0831f097e0a4c3e5836706861f0218fc5810f920bfc62086230c4a07746c385a483ab03ec06786050f7e114416087d90b1222243e041638fa20bfc01880cf0f862bc413987d90152058c1c981490e9a1f4a07dc60505fe00c40ea80fb0fde1fc426283df08be31043fb87570c4e0e4c273869705560e3424985dd03721a0434186030ad103ee0ea80fb0142181417f8031019e0c7c24588a3144a22aa245c52d05fe2844559891f135e22d458b84f0863f00c40ea80fb0142181417f80cf0916219c45184c513b21a5c3b886230cc619946cf88a705360c7c0c985350a6e307c1f285508917075407d860500620284067848b0a4214b626287408a430bfc5088695123e26bc34b86230c4a198c33282ab037613c4458858103ba18742d244f18d2e1a5433286630e9a1874273448b85fe284405082bf098a0a6c0da880c857f0bfc34b8407057d07560ea8a3c889b144c2b984c313020d9c1b683650d26177c3a843658cc61a242df42bf85fe1a544d786970c4a198c33282ab162208c424984f509ee111c1ee8521152507760cc86ea83ab114407d80a10c0a0bfc03880cf03ba219c44384f10a96195415f88ab0ee2367c4538ab3097e0a4c43c8c8703a90afe067845109e20284038844d1b3e229c32a854b110e219c17f829b0326)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb42938b1d0f723494321836306de2d9a1a4c001012a1e8c1ce834887d3124c341879d0b7a1734580439d85f222da1a4c1db00021ed43d487ad0cce0d243db8581073a0d9c2c585370c461a521cec7ab02361ee43ab858d0f660e2c1ce83cf85be0a5a1cec65500fd046e226811a8693000414d81b50f4102ae14d87a2812b000404a8853015621741a4819310ae1e9c429849d0cba0264425884f0d4e16c464e8b5914f6113c42a842d06c214c41f288590f121524584859f0b0e164c697847d071e2a021a4c00110ae1e9c6cd885c84931ba45968761186d02ae04a83cf015503d611785568157025400088570692214c3d3809910960e74055828d11ee189c316827b135e1a4c51c84c909de03d41b083e9049102ae04a885306920e7442b87c70326199c42580010f4e03d442c819b10020bd42e782b50e5e20cc36580ab0f050e7600087a7013229b422789cd07e100b622784fb01ba01a45ca839d083200b436e876087e30044333884b18c90fa6425884f032e2cac58688590da22c742f1885a8493035c06e824910b10d2604a885300021e9c42b80991096122414788f30c4e18b413d89af13b228e426484ef150a035c00589f68573337c06d42b5912a09b4481428387e22ef2110c68118420882106c5c5041a087a132c49314dd088657284b680070d6c0018ab7017d05261b6844e812b00040a482210f6222944338887113a22ac0ac84f1067e1f4415c824d15aa24246c180950b62064c405821f120608244f0895084430524000826504421ed4447886b117a0264146865d153a18b413d849909420a4451c8d83002214c43cd86c10f021c242cf819f0d262fec5a642218506350c04c88710442126c53642838efa1eea132c1490502000415a82f110a2219404c88bd10e2226c0ac8a4b01ba0d24141800904ca0bfc1558cd513e214aa132c15901320374178887111360d240048b591496211c1f483030602103424d852f04ca325c5a6870d033d14be0048099032e00840138b6687d30bc4423819301322d640ac80dd113621c41408cd503c60fa424d82651186278444a803b14750fa60ac852f037e0f5631285fe869302645ac815901ba292c4798489051e126c31383d504920fa4010801b0f362d341a4460591aa1b64016405d84f601722ffc0fb0d2505260a488a5101e1d9c00087b5013221ac4e684890a5e297c2278625086200442ff884104e602bc5ba8c408bff203c3ea886b111e00043da889500c61b2c3ba8b4d0d2a2dbc267409585fe05641458291195a09ec04a8b4d11aa019c16c86f516d6036a110c159150a24241e88a1d10460cfc17f81e304920f520eac9ff0f410526000835d03aa05243ce87d10f9a1f040ac8a8510460504110849309362ddc3eb826505fe09e465a833d13e2086c295c22914e908863e88823015202640ac8a850f9a06fc244852f09f613dc52f844f001210b43128069073a12fc3e987cb125e277c32187d882930754000835d0292124c11086211015088629582ff196a09cc30e822102b22a1404c833d13e223cc114800914e914ae2498b11092a126c11082650c4220421eac62d04f628e400588d50d821bd439f8375073a0e5c27c8ab7169d09960ac8b8d0132208c542824904360a3c1ea830316d228e4132852b19be1a3431743d581320a3c10d8159171a208c54289f104ca189468c8b6884cb0f5451c802d0a561b6431786630ec90926316827b07aa28e41b888d50db21bd4016804716d6337a110c493000218843d0414983aa00041ae822105fe32d4139814902b21ec42458121049209920a4c1bf17e20522132c27917e21edc10d85fe844300040df82210f4a181441e422183aa278430f87ef101626344a882650076188425984ab177e082c2e282208c3f06fc00089ff0f4218160ac8a8510461224206c52f00122da2124cb11096612ac4ff87a10fbe354c244851d032626a20eac00106ba07543ce87d10f9a1f040ac8a8500421d9c12443498d26167c3c0424982b206fc4e6861e83ab00041ae82490692124c30282ff196a09cc30e81bb09260d7458881d50f6210346338a7304a2025455741d586ba126c24a867b0b02075233dc7b71b4a0564542801b165118163d2883d1072056454280990042006c5888843032e1814147461f89122c3443e4349837e2fc41a482ff196a04fc0dd86d113fe0d743d0880b09bf2734586848884930a7c12484de8c0b1e6c43e8b4d099226ba124c4930c42201c124435d86ba0d644338a390f5115ae1f1856a8493124c588800103b61e84405880314a6204404c849b092a092414785811a0a2cac1f48a1f0da61e6c5498b4d0b3e1a4a296c66509861fec34a44df80020d264ff834888eb0be41998c1487d316040cb87550a7614d40078ce51a0a024c3d843498f42202c2448195104614bc0df8b6881d700343c1808301d501ce0398ac6857f009458a40eb86720cec2af806b045223fa000c00100b101ce3a383868003000456240718a3a1eba018c12d0a0100060388031000201cc41e885311561f4427882f1104a11d440540778142257c67d806080e70004038803101d601cc03b82ff142204843e9846305aa028414e81af101901de2288073019e0d241f4845f05aa06bc14e808d00ee29ec24e862d057d0fa64ff88d886930d241f4407780ee) (ReplayFast.packedGroup 6 0x1a0c3e285cd14ca2c02206c15905f2000c06e800907e2124c34187bf0b9a29940848b6087e3056401643dd908e0b1c3fc436f8d0e000c15982f905fe0cc41a48193012a0a6c0468159171a056418183011656037453181e317490d260c9833100021eec3d2836f05350ace1988687012a0d24333845f05650d2624e865d07aa05641a48163093a19740ac869515f21a4c633813f17de13ec2cf824f07c22cb21a4c3d50692000c0c982ff07ba0fa61d482c70e950f7614d808d06060c0417f849d0cba32cc5958a4b139a2d8c6ba43d58d0e0cc400081d486cb1c542274349800603fe0c9829480071a1c198800281f723341d440bf81fe1f5a034c1b500d1008e128824f004501a62e589110c26087c1048960802b025c5c840038002025400a800301f607540df849d0cba2d8c659815909f627345f7830305fe0f7403480dd01b602fc65d86f4837f20544ff87da81f7076c0ea815901f6197424e81638d2a10140df40fb82b2076c438889b01f60cec24d83490d2a0cf426480ab00ce037404b8091171e0bda001c001012a005435f816306ca000c0ea4087804e16140f740038752021c001439d8b6619c20b7c5b50ce1021e24e865d02b20bfc17c8c0f0d4e0ccc5b18c2f139a13ec1f080870042333459581e703de02a404681b90af616041ce816f10850e7616186570cb222ca043c30106060bfc5a686e90dee1d8405f8d370831000e0ac830106060bfc438889b102a1f6c1f48847093612541ce83d5195e0cfc5a689490dd21bdc3b0800309f213141f885810a2a14dc222843f149618bc04380be87e32054461846f036a0ad2001c49b000628fc20c43d585ee2324398439d86c632bc63d43658002025400a86bf03aa05641b287f90fd6197424e81be86cb319c1278251049a24240ac861d06921a4c34a85dd09921b1c39882f7093a1a9c2d88d4b0c290d2632e887101f6126c1b141d583aa1e720b1c7a3105e056432e849d181e1a9c15985b1185e13ec231841102c6099c30c85990b2a207c1b2882a837f06fc2ff41638f46056441784fb082214b462a85b10cba20743f082e102c60be417f88190cb22c8423a857112de18620b1c4fb07c204fc3498cd51a4a22ea090c4a314ed005600a8ac4804718745ea80230c4e346a055c61d07e101fe06e800b089d008e6238bd4802b02ac2068493092a126c03f815906020c0c3338095171a04840b1801500ce0e7406e4015812a199c03f815901560c0c180840d09262e34090816309360bfc19f82f706921cbc39a8aad0dee0f545bf80d701ba2cf40118cdf002a131405f8087086618bc225851506e90f562498b8d093612541cec09701221114588839c82c71b1c46f873105ee0cfa090c40d092601fc0908251004207bc2c08408824301fc0ac8095081a199c055830306022e34363873105ee0cfc3748121169a1bdc24a849b05fe058c06b80dd17ca28fc1ea81e5003613e45b384c50a2a292405f843f089b021c317416380fe056404a840d0cce02ac1818301171a1b1c39882f7067e2d3437b84950936124c17f80970122111400184f9098a02fc06d81e51622188440181631021000e5c68a6309360f5406d80031975103603f80ab0cce02541f4c15909ee131427d89cd06060bfc1f4806900de036c19f86f3017d0fa60ac84f7098a2e341eec9cd17de0c0418182ff169a298c37b80bf1976292a1eac6e90ec2237c013841881f7056427d81bf027e0cf430e833b01f61a4c1168c7881f72fbc312888506c502ae05580fb00fe056404a833b02b20cf430e84931622125424d81db06921a5434984c9045a237c4f880dd012e0244222839d8c42200c3108683102216c467285388693199c1b18621100503ee03f80ab01f6076c09f815909f606fc0a0861d17de0d241ee83d5088d03ee03f81590156025427d84131a7606fc30e81db0cce0cec19e8bef07e102ae03f8159015603ec1ce83e887e30d8c5ce88de87d31fa419e824d02821f9c3f581bf09f604fc208834907ba0f8422386250c521a4c29c85dd0fea171c2c9861281f701fc0ac80ab0676025407d839d892618843ef40fb8fce1fac33384fb082606fc07d869306c7198c33282f70e6a2a4a1a4c4190ebe1d743b286df0cc62ff2055c07f02b22e34333809512120cf412782510156126c1a48363099231e21b1c66709f210645d1875e8693025403f80ab02b224245c6834909da009c2c28d11088a0e921a4c66705ee1cd434a81218926198c3108803167902ae0ac833d04a2093c4848b8d0cce06fc63c407f800202543d187b500fe1e7c055812105fe1e940e2c2c7119904863cf87a90f5a0d8c2498b110f6e0d2446687b9058e163c0e585230f4a04840e287b313321eaa1b1c08d0f521eb4333813f08920d8c3168625085e1edc34a86930f660d9422685dd0f561ee42b681b903a20aac3d240ab800202aa1a4ca8f131502ae3cf87a3133602aa03fc001069201fc17c82ff0f4a0dbe17382e907d20234224842d085e1ecc32c811b831e18da03fc349011a076c00087b5012a1e8c3d487ad0cce0dbc2498b110f6e2ccc3d5811b0f721d5c2c685230f6619541c5807f05be144414a436f811a2d643d487ad0cce04fc22784490c4a18a434983630f6e1604271811b06da14d460f890c86c7023422486250d2a113c1b081bf0f52)) (q (ReplayFast.packedGroup 6 0x34021ffc6b709d61b7423087c907fd08362ec820d0d0a182c2ff46dd90060ffa2c8c67f18421a042de85fe8a070d0c30a43ff86720cec678806b03361b0437e871f02be013412940438112027c27580431126230c1ff85028a0308b4280404383aa022404f84eb0a060a0425b86dd0fb6289c3fc8339049a010c2b9857f118e164444140438ff205cc0218321064601842148ad100762052021c7f9059e0f4c23a8363116a010c44146dd8c76197417886c38d260ce419d822d00d62d94129872302bd12de0df858105e212dc56045038ec21fa21ffc2f10cba18ec27682b281771adc1ff4089817602221f5c6b7138902ee17c809f0dba1adc1f586850b9e2c7c6be87c08113027c04480bb05fe0be43e284a9095e140a05dc09f0112124c05d81bf1582123e2fb83d585e2117a05dc67b013e022417c879d095e1d7c3d0409f8c760f52044c0bf06621ebc05d87af013e075417f82f9091e219c41e88250d8611d43f7819701120912361c4751b3d123e17f82f9109a06fc17c84750fd2123c2c087df1a2e1efa247c2f908ea1974275863b0ce616d42d98b631582126424784b713fe1efa25bc197096e0912247c30106062f8c3ef8a5304a21d5a1b5c2ff050f19ec3a541c1806a268a04fc2f9013e1f5c3da8810813f0cc43d7809f017717dc3f489ff10a1027e17f82f9109a1ebc17c863b01761ec44338879104a1ecc04f87ef059e0f4c1b188a31152144c247409f832e027a05dc7af0f7202ec0df40438086231a05dc63b05f21ecc180830305fe197468189f315822d8c0b784990fd201741b5842f03820a1c43087650e8e1bd41c380bb08b50a1e2178367148e026c2bb862f050e14da0e0c63b00ba2d8c289876710c22a4c36d86d3013607740e0436b8c7619745b187b309d60dac3fa835f0d861f9c1ac8c528feb2d8c3b28b73075d09160cb824486d71ecc1b5887b0eff196406281b686d7144c59f836b032e1dfc3f383d310d11fa622f87fc8f730be43d0879d0f6b1d7c1be87708f6715cc2c0857f110233dc3f447af85fe1d2c3b0c67b03a9123e1c18761091d1ea626a898e8f4b12843c447a38a62307a3cac32312dd16ae2d582ec8f23023464f448193e62b041f384811175106e36f875d08351e0e2c5862e811f0bc404746eb81661e0a04ac0790129023e6b88b0d011e327a288cd7d0a221bac5184783998229aa3bec43508b11dc620e85d1178d1dbe28e8d7e8eaf0c041818757067d11d623b82cf006a0f4c1b184748edb0be41c18ac7081602a43478ca305751d9e1c1840b0ec31a3c2aa44618b9e182a021c38300f2010c23042bf803e0afa3afc9d11afa0f623abc1ab03dd1d462da85328e9b0b1c1b14743835e0a6a3a0c12d16ca189c156472597722032280c33b067201ac28040eb851203aa18fc64b063d1c6e2bf89268583192c16047178d72318a124cbf10491048632e81208527191c1494521880e14821ddc645077516fe32485be8e2b1adc47d46218d6e18822bbc35f19c90cae329832a858315dc160470f8c8a2ada384c07915191bee3598a048817192420546f982f63572379c0790f05157e03c855e8ddb194c4e9446f8a4e11ba158c2d305611bae2e78d628dc7171c6b646dd896212b425387c113a21f3a277c2c905ce061c14a40c7818e0182251c349053909ce139833b11ee13bc66b43f181420a740d7881487bb11dc25143cd87e20f341ee46db8d1e167c46589e48d9b05bc3388533093211143b28b6f16e50ace32e8693000613ac1598339045a28d2159c65d15661a4c19c833b099a0aca361c7a919ee21ba35fc7a107a620320e0c42f051a0a44315827b0aae07045c3844a8d1b2dbc5b68be4894700d425141218cc61994312812089db13b434a416f894205ba344c659145103f605080fc8cf70b240ea8a89052a06a43e040e3829e038a2e9c5d31aa5176625685d90d09188633f86811842187e2de84a707b117fe25387ce8b8b1ff433f8681184217142538b488b9b222c20384051ab5162e5fd8c090dc6298a280c1310a0115b60a78bd08a7320d43b2452f86b20d7c299452d82ce0492295c02703d914466be8bc289e300443cd44ef825a03aa276cc09067604c44d044b7888a0a420fec59904be12dc0e681fc896f166412f8d1300c1128e0b980a1020511d61c8840c88c3144c1c1829f08ea2cd432186f90e2e0702021c62308c2010a23ec41d06f511d6217829f008618bc56384cd136d0126024815e88c70db422344618d12155221fc7cb08c22012206c59912a5102e2178cda87e3123c2bc83830d1e31d21eec48f0af20e0c347855a86df00d42cc8d4e86c7195c5304349834a06a43ef42b380d6058e11688de81c7055453140ab835a273a011c40b0551000e56286870662025400080030566058c3d1881d0046038c0558091012e0672011c3310d0e000404a81630f46056440e82b3105e000c0c980150f86038c19e8023049a1ff440c85cf044a00ec44a40e38d0e0cc404a82b302c6038c417416382c6321c00141638d0e0cc404a82b306920f541b7808d0157056419d861d16fe056419e80dd13e2058c24d83630d2a1324055416394ee058a1b7c00306920f540c9829b011a05646398c6686931a1c00182b301fe0bfc17c8193069205641b783dd05d20a6c046840d058e037400483f10926) (ReplayFast.packedGroup 6 0x1f04163874b0b2a06cc620876f053612fc046851f01562fa42a285c90ce20d846a98493089610b46b040c78c76000c3ed87f9044616540d9884705360bfc046851f01561514371836109520424685844a810f031c31d81a3102a1f0432e80870b2606842d885c90b7619c46a984931afa0be434a84bf0a3e06b46b08545053610ec1b0808d12ce20320d0c0870b2602aa043c0c70346205432e87c10c76000c0678805010e1a540d084bf0b6217242dd86711aa6124c0848d7d1ac20bb41208635087611ec0d681671276180c284408786660cd40438a3f032623ba0d0c1ad018e068c40a865d0c761a54349880710060a6c52b808d13da2e5c5b78b6d0c86177c28f894917d22b62063c1db0c76000c3438331019e172c0da8a591686023416f81a10846164c0348d4114e209b412d836112ce151c0638795036d068631d8a59011a068c61489ed0af60a0429389ff0fb61f343e5865d004e28fc3218335066e038c349808703da1c2c2a981a106d20e820d1c63b0382000a0c2c4e70f7e02840d1410b96a2320a044c0430112070404f4089837e02240c281d502160dac3f4410b85fe0224085865d03aa2b042498499094227cc0d5874b05f21dfc2a341ab85fe06ac41b81b1035718ec5b183010606027c275858503560d6c1ac839f13ba106a0d5c5850c7601745b180430a4e027c27587890b421d9c0d58251169a1abc64f41ab80ba0c0418182ff067e1d5c0d581950e262f220d8c63b16c6075440288610f9622540318ab10f222d32044c0890751042e04f81d5021606c20c2c65d030a197431d809f09d613b20d8c63b1582124c559833b097e0534243410b82160bfc0ea82870fd1042e17f82f903aa027c02185930cba02245608493093212844f981b102160bfc17c84770cba151c3a5863b16c6149c062865912860b0c0dc81d70f120d6c1af886f0af615620ebc5b10b3a167c34884bf08d2263c1bc8d5e8217042c3f141b18c760c0c17f808903aa027c0eb820106b61f24640817303610806217863b16c60c0c17f81d50086149c04f87890db61684348862f097e121c0a6833f04a22d346d18c9e83af18ec5b187e70f7e1b6c0b98691036312fc24341858c762d8a085c59308ee1fc406286590586147c0c285410b9216ec3d48b60811307540218089102a042c22a87da8217099c01a856f009a2564423882f037232d2044c10b0cba076c044410b813e075417f82010cba0be402185950d0e075c13987ff036229c408587c519ce0dea085c2670b96165423b8423006a184c2068959048e158c45085fd0722062c4ff83d711d20bbc24384db021509ce17c847505f20b3c1b185270c762b0424c84a113e616c414482730d7d0a261678595036225b46a0802f12e509ce401880510261e242d0876c84030be431d8847059e0f4c23a8363116a220c1e688c683af20e41e985cc8383171c46e4089813e13ac31d86c28087010c095404d85aa16640e04049884616643094043817e027c02686b702ca027c02680430112075402480bb0d6e25ac0c187c10bb20a2438a837f06dd060e35b85c481771adc3ef84610f7d013605d8089008601240ea809f037e060c026857f0dfa0ea41788200809b060c178865d0c7613ac30e869303ae013437e83a904031fa401a859905aa0f744d187c083af197431d816f05e2144c2ef81d7075209cc23b8599006a10346a7838106c215644c081b9032608040ff82d504ce1ff2139c81f05aa10fa0ebc367149e2cfc36e866f17de0d920c1c1830ff218ec3ed8871113609cc41782d507e1060e275865d0c76187455986930a020ce205dc089008601240ea809f0fc61f1405d83eb106e0a242f540bb908e1f8c41c863b06620acc43b85ea8093075431d809f09d6160430e80490cce02ec2ff829303061a4c34b86270c46198c33282ad03ba075c17b819714e614dc04988ec83af04d4397872b0d961ca405b84ce830718ec04f858103aa012427580bb052618740eb85ff0cce060c31386230cc6199415581bb0aa2179c1b6878b0a6e1cb40cb82f685271f2440182158d6e11820c1c63b0b02187404f81d5009202ec0eb818304f2065c539821b183e024c2fc80050c5e1e4c28a85e6830718ec34a84bf0bba027c27581d5009202ec33381830c7616042ff82150c3a075c1b389ef0e0d08560dd824f05562e7c17b827d171d060e35b871508ee108c2868505029a129c19e824d0a0501263a584b7009220543ed8215105d012631d85810c3a075c27585ff156612fc02686fd08ee01241ac886f0a5e0a4c3378a5110d10126275863b0b0217fc30e81d7009a1bf423b865d0d262acc25f816f0e0627b414980490fa605cc20785fb090d0126275863b0b0217fc30e81d7009a1bf455984bf0cba1a4c0b7842f099a01242d985150bc219c40ee862f0926311c243818314c51c0e23b84bf09d61f0440981730526121c40684a9095e01242ce8d528dfb1f2c4ff8804809b18ec32e869302de2acc1b389ef0dba01345f7866f0a5d013631d86930092013236ec49917fd012630e84cb099a1b3c60e85510e06012419e41d78c76075c1ad8b368bff187431d8c0906761d044d043ff89263582026c7f5009a1542021c0430c42027a144c6b70afe0d9c30383ff0bfe16c43428493089e111c14485f88bff0d9c2bf871b0512))) (q (q (ReplayFast.packedGroup 6 0xf94034408b80c6021c04684a100d21d0c4014087811a0be4681865f0ce619d42d885a1088218bc15180c700d7204411187fe80d3025c04888ea808b1f743ea87d9187a1f4a001c63b010e02fc022800309d6022c19c833b00d6053c05880ad105e21c40668099049e048403440ad8162011431d808b0676053c19c806b010e02fc32e8ac113e61a4c24c84a1045a167c0568be48163021c0df80450c76022c19d814f067201ac126865d158227cc3498499094216c4116859f152e2f8a045c3030602022c05880cd8c76021c05f8045105e21c404c8a1d07a21a6400880cd195215b419f8067150902c6022863b13e62b0425084990cba022c1808303010e02fc00184eb016205540568b7f17ca15b436385a10b3e1ddc3488b83085e259c31787e9019b13c450e40b18c76022c04380bf016202b604c87e88117021c056830106060bfc022808b02aa06fc56089f3093212842d880cd04ce2a5a066c7ff17c6088c6818810811718ec04380bf015a076c180830305fe0be4022833f019a093446f808d00c6022c4f985b1018e1ffc16384a2818f06bc14e8225043e0b1c063820918661f1205fcb630cba226a056c0870c7606fc32e8b63010e0be405f814d037e011456084a10932124c4f9865d050202b40468091012e110402083010ada038c3b1810e80831efc3ef8d7d13a204a40208b60821f043c2db83c70d9502b631d8003010e02fc0df80451582128424c89f30cba04741808303050213ac5f286c71a0616842cf87770d222e0c21789670c5e0ea4180856d155a02b451780d900160dd2056c30305fe02b42c540bf8c76011417c811d010e0cfc126808b0cba2d8c05f411d97f60ea205fc045010e0be419f824d019a022c56084410942126432e809701220c0418188df017e298a08cc5770a6d02fe0468281021e02fc40188d4817f296405f410f86060bfc31d85770f050336022863b067e093417c8087011602c405dc65d16c502c60228ac1094218ec19f80dd00ce2dfc1808303000613ac09088df002a28fc61a8be51a062d9a045c7db102a27440d48510810f18ec310800280d318ec34981630d2900ce01980808093071c0c840458c76000c02280490d6e164202bc5bd0f9d0126022863b00061adc0b2404583461f040d180cd102a041c08280bb00d218ec001865d008a02343ad810d041a108c02b87df0692097c2cc80870ffe0bfc6208693097e1774283804907e6075a043c2c703f9015e31d800300d2083421183930cba20440b7880309d62e5c02b8ab30d26021c25f8b6f16da17744098507180e11c43ff880d02322a8c37540578c7619745b183350162035c21989cd0932022a022c63b0212000c022810f1aa612bc09480bb0c76000c02b8166822f111431785290ce1043e02280691022200c31d80030b3a18ec32e816f16c6084c29282e705f21a4c2ee85af0b622be4249849902521d940b3878b044e342421c85e6808b041c08480bb022e043c022803d1432015e10782e7064224ac05d8331019e0f3a022c0691022354c2ce863b0cba05bc4018b63000613ac3438331008a084c292806300ae0b9c19782f915661a4c25f85dd120a16bc30185b1180a204c28985730c862c6c36640cd8346033440a41198d26178c11885e1055202cc3fa40cd834601a406685b115f2124c2d585db07f6049431d800302ee2262066c1a30c7606c43ef865d00d2000c0668119011a083425a820105f21a4c2ee8049027a049425484af1aa5046609384a9095e12d46a940cd834618ec0d887df0cba02ec03480030d0e0cc406781c1011a046408e84b5019a0be45598693097e17740a5841d07ea141c10680490b32075c12f83230ffd075e238880d03ae004c553420d9022170c402844f0afe19bc1fc41d788e20ed440683810dd5052e02283d900ae0154248832f0c6610ec4a240cd896a0d243ef863b000635f417583d9041e107401e8061052a0fa416382ff188212fc283814b0152033415684710c5a07520e0c92b0fbd06c631d80030382023425a81b103ae080417c80871026148c68481670bf60492100c4b51afa0bac1ec820f095e14b20ebc1c1023a046425a863b011a2e5c03488110b02287c32e8b6300061a1c19880cf05d20be45598693010e12fc2ee88130a4634240eb8055085200f419785071aa6301c248843b08f5075e17c81db008a018413b841d0646184c3ff858d18da07562e1844a838302ec14d81b1830e0bb20b1cb6f02c5022e31d8581143e19740b7800309d60c0c058808b0899068e4ff81a283571b742bb8cbf0a6502c65cb8581143e0bfc1818301066a035c0588d74818f031c17541a38176033c05189ac8307019c46f408b96c618ac31485150a2615dc3fa8091011503ee2bf836707f219bc22740b196fe02c2063c217053502ee07d863b0006031c0c180bb0d6e068c0b287c083471adc2e782670d0a2bac10641838c76060c00141a188be17da07dc1db00d218ec00180c7030602640d086b701f506862d88bb50b022eaa07dc60b0d0a1e1c13240c7891e06fa043c63b0cba1a4c55986430bbe031a034c1a300d217dc1ea8086818f18ec32e8b63000613ac5cb8b6f0d8e1a343bb84a114be2e0a043c1a3037d01a60d180870c76000c34380c701f606d41d4859504ce29c4034842308f903ee07d865d0fbe) (ReplayFast.packedGroup 6 0x59c065406b864a0af202fc00506760ce40a7815511bd00ee002805f0076075c03580b11169032e0a584a9120902c6192813c80d700140eb86b1189500ee02f803b08a2194c0678325019500ee0d08005000602c4457886b111e038c01d833b06722fec0a7824d049e203c0358bf91702172c4dd403b8faa223c435800506760ce45fd814f049a093c407806b11722e042e5822500760caa071c1c50fe502c600280cf01621f243e6833b0672053c0aa87c11b0a1efc127806b0fae028c52c40b18d620c9432986a309b2194c045405f816206fc44d8871108e02cc0028bb905520cec19c8229029e05540ac805f01c507062cc88e4837f02c400280030c7e0cec19c8d59029e05540ac818d0e95068e5db847b0a11063605986eb0e7a0aa420184d1045228aa0c1c005067502c600280b1030616c40d181bf000a1ac40e0818c83470c9c00281a30fb622d40e381d7921222f20e3c65102ce136434f87ed0b4e0f641f683f70a15068e2d881a3031a00140e0c1250c82068443588e106760ce46ac86790ce6018c0a784a10c4e197c554894883471d2c2d880050c820cec19c8d590cf219cc0a6814f02aa124c25086270cbe0aac1148c13019a194426c869f0a161fb447085a7083e0f620c1c1a3030506fe19d81590d6222f20d1c0050d62068c0d8cb4706750636002818c834728b40d0c0051211063648488408307001419c824d03062a5c3e04183800a0cec0ac8a2d04d2058e002833b029a194426c87ed02971a7c2f683d9095e2eea058c921000a000c19d81590161031e40689a5101d0016002800305f2031a087c403080a046a065c2e705d2032c0c582c2800b001408782f90d561884110410f800a0be4355814a800b0be4002810e82971a0433f8a65006d04f632984510d621a8c68784bf177202a4161818d1a5504be2188448821f248440a40478bda0f6200ecc210cfe187c67740058006001417c801d1062000c6a188bf0132199c198883b10e6227c55a83d109261264250827b0fba287434c801106c223ac40b859d0ee235f46a24033828a12342724005800a011c01980879a860bc404c828d0c4e1f5450e8673032616c415a880e8067007400288291042011c14f86670342021a002c03305e20264023829f0006033c1468ab50c4e09ec2508a1d00de0d7434c8673002214c446a80050d821cdc388873f061a0dd4117822b021e067a090c405027901be0978ba6806700740198667034100ce00e80470ca60be419880cf0d62048468789a50d461a8402a8429104e12fc2f885ed02362ee44168b49015204cc1c1881f00de0cfc0a687c3007a00cc17086ec80df018c126822b02c61ff42e5859314f9011e00e8667091e0074023816505f60bf42368821103a01bc4144047803a0be40238819107220d404c828d156a189c13d8493093212843e28a1d0d3219cc0c9801106c214c42d888eb10861ffc2ce8b090d621dc46878b44808f13ac00e82f900060bf42368d5910421ac44d2882701662ee425f84d10f861a8c3528777029618cc2f6804707fe2d220bbc55d0aae0e6c1c241659032350c42040cd911603320b1c821103a01ac415414b883a12bc352850b0bea059a09ec403024f3204445408782b22ec41158087026e3312043c49d0006021a090c6b10d461a8426e8ae880df056424e84fb1762356433a8acb00de197c65b403384be00ca00ec01d05f20482092cb93111d04861e283c3077a0144027804b12422f8a08dc63f19010106246894a803b0be400180c705f2046c17c892105f201041738335003a1ffc3298187036e0a6c03fc0a9011a035a00ec2f900820ba40838105003a0cd417d82fd13aa200c24e806100c6298c65d8b2500fe235200ec2f90006031c17c801d0006033c490811d85d202c422880cb0241007600e82f9023724843e0401d85f20074067829f05d2043408d401d85f2010419a82fb05fa0074059829f019e035c046811b86620a5c14d81a505bd007617481071afa04141738b251242203c401880d0ca2136435482430b5a354c257806100c6107c3688a630a0e1b2c65d847101ba0074402404185f2000c06382f900820ba4067811d02361144065892102431ffc32981b6823b01040ac8155029e0be400182fb1ab2046c6a3873c8237056449080030161043e2c2852a819b21a44a440c79242205a045cd7d05ce10f408d4087861a011c39c4041808208ac19f406b9ab2340c063894880d312fc39e404180822e9c020800300d22e5c509806900820cfc12880d7002a2dfc53a406980820cfc0c180dc808f356433a867915962fbc32f83e50d9d010617c8069008e0bf40998137012e02440468003019e0cfc5dc80db198a01042508acb06da021a020c06b1ab2010433a8bef0cbe23aa020c08d0662124c222804103c6079408c80878162296445888c517f2269445c40418f7e021c3f98177008101ae046806b0116031e250836d1595022e0468d59018d01ae045806a818f076c1298721016206bc045829d1a060b1c29c40b1902e203c40680ad8d622692045ca591b0a210a034c069011a000c19880cf067e284c14f88df03b60f3a034c08d0662033c0318069075a021e3df87df112a0d246124069811a0be4034863d0c821d0c3ff874d102501a619f824d00ce036c6ac8063010e022c5658bef0cf2)) (q (ReplayFast.packedGroup 6 0x66e04d869900220a420c6c03505ae08120c4c0050f01053e0b2817513ce22440a7416586a205941ab418382e2175c448891c82ef0b5c0824167859609c436286531a3e326a098c30f023d02be1b0807080df02bc06b806f0262233a0aac0e309fe05520b2c31311e1056632886a0829f09841a7414b86e21b2a0a4c35706a20c64196412585922fca08ec32509dd045620b84f4821b05bc1b381aa8017161431f81bd070616fc00584c10ab6131c31585171b320abc11980b70219044e220862e81c303c4070846a821b2a2c4a48a630826235400f83a2820b0d5c1a7817b1121037e15782ab026602f206ec0df18a103562f88d2c818702cc217845b0e7a0abc53581bd037604dc5518387004232f43a340b18afa14aa043c8e1010e1a8c0a282e8815b06f437382c1055e08cc6a6408b812a217a040c65f073901fe32e863b15661a4c240833880d7131422e405f8ca601aa023c58f008b193c5344023885e008c265878111d61d2405b838708b5008e2178bb908ae02dc1d8401d88b2115c05c8aa280270d9c2bf8a490126026c04584e2801718fc1c185790ab100160cd86ca8007052c001800502ca1f02002c00319de1aac25583430cfd000e00e8331008e21443ed87c101861f043e1800503b606bc0018b470faa23bc02f40058f8a19043e687c9003a001419880cf05be1efc5a18b710fae160450f807f04fa002c0a78337162a0352005cb71067a093c53a802280071f043e181af11de00743e280ad029a001400187c30f8206bc0ed87c50c821f24133804505520ab406c81b90c5a09f40098449089607fc337800b0ae2165404087d6808b13ac3e280b30fa6011407187cb152e15e42d885cb07f21f5a056c7c30f8206bc4778005067a076c27586410006037406b89f1015e02cc3e687c9008a237c11682291b320aac0bb862d0e8e112c0058c468117126c24a8445023102060ce821880ff00145b88bd4808f00740238a2680bf127422780dd001600b2023c05f13fe0014407815900fe18e43288653101a1ffc0598047024a292c06d835b11a20aa4156833d012e27c41148cc280ff0cc4067808100fe0a6c14b82df030e1e5a03fc081101e056419880cf011a01fc19282df052a022c0c4821c80ff0cc406782e7030e0a5416f807f036d0206495880f02b20014001808d119a0b1c3ff8641024a0cf452580dd16b2093403380af0026022c216862d0c6e0aac0c7822905ce0bb437488e1022604343bd8081082213e405984d28117203c53d881480bf02c44ff8331019e017c31c86510ca6203416f874b052e0a5437084bf030e0b9c176869b022a052202fc003019e022c02f84af09520632045c4eb06620a5c16f829f064a047202fc331019e017c045832505be0a540c3818900720bb202fc08d0662033c26c818302ce02b419288e105be017c14a8bf3031218dc21681d4816302c44ff8105095e12a4495818d822a12d41ec41058ca61d2c0ed892b0ca220340598639000a033c04686e1097e052434d82e905ce0414083820f008e2c94030835b01b2259c031800b072e18120a4c651031a0c9c47081670291063632882e9021a068a058c6b10161060e19382e704861aa2058c0cf030606840c6847b0306022c47080b10d3a07020d0c4af09520f6460b85ed09ba13f40d0825f0c2906862d485ab007300e431b418d8306022c1938167150623820c1c4d901610596355896882c7324c29a401d803a052e00180588293142c284842508f504f61c38ac6810f01844708d1c80bf11c4304403b8936052200ec005003a06c400e803b0d560014340867f184212ac19d815916bd011e32686ea803b00ec356801c8077001401d804703ae017c3588325027a269445a405f905e11b442340478076011c02f808681a3138435140878342021c414405f808e00ec02f80d101320f443138a1d0d3219cc0c985310b62295c3eb82b510210346358800501a2108c3cc8ace81a3001419d881f0d62033c0a68c3d08f60e344138abf10560d9c528849312ce142406884bf1771017e02f814b0fd10556358899e82970264002833b029a038c0a5835912ce21a20a5c09907262a7425083d10c4e09ec50e86990ce600442988c6881c71ac421184d91305017e02f80cf01c6114423d86b1000a2a7419d8493029a142428784d7083a31141ec40e380f2001407188b3111621a443d83d1067215e4315833b1392053c0aa8cf906d232a2071c4d90d62001419d8a9d029a124c482832a80bf0014410881d103e20b431e85790672032c67c805e8197356431185130a2e19d43d2867280bf001419d8155029e20744108331019e017c53181db05c2032c65d8a2e819702a437640478076038c02380ca81c70684071404782c6001421186b106760ce40a6824d008e206404c8a9d0d32124c1b087ff176e1dc450084d71689011e002833b02aa053c0a68d5906721ac427580030c8211b40c68827008e12bc5ee40e3905211b40b240cb89d6001400186b101960e34071814b157e248c19d83391ab2053c0aa818d103220dc66c88428197032c0b1c7c308da1f120a5c005019e11ec52a80e3030605340a58163103e334c41b4163885e0e0c08d84bf0dd614245048818829720b4669884481c7209c236883e81971ac40b1404789b21fb40238ce281631a7c35185f511c2) (ReplayFast.packedGroup 6 0x1fac077863d07620eb41e283c3077a0144027804b080a101c20080950d2213d4289889f09262bf45f043b18af603ba1d6c6230c36025407743a9866e18621d1c32101990e7e14a8ba90592095e42780030f5903be1cf80ef10ea15fc201840104ad0e7e07783c5009601441de83c3009e0acc5f043018c761a42159c875021620841378806821f062c10640ef878a0f0c1de8051009e012c1cf884f110e000c08780cd01de0ae402140ef81de208444383c50096014402783bd0786043c066889f043e201c2e7808b060103be1598887073e213c001804303fa06b407742b3913e08ae443822b078a0f0c1de8051009e012c31a810f019a08a4159439f880a0e7c20086b90d02124c27a439f8d720e7c3408c2107430d8c1ec439f8d7235da1cec06111e2089c30b40ad8c9602b2197c647065d0076326801c87370cc460840138216004a13fc33104fd088e16b8222836f0c540db4169859a05a21c8c64919b501ae322806a831b16640c641498596052215ec6b30579022e35c808a871f13ac23c438b89d610aa1c1c4eb09710dfe2868ac486f7142c562436f8a122b121b5c50515890da62878ac482fb05f4562418183022b120b5c16b158905b60b68ac486cb13545624363894e2b120bfc17f15890d762398ac486b311c4562434988ee2b121a2c42915890cfe2128ac4866f108c562433589ba2b12199c4d715890c8626c8ac485db10745624289895a2b12134c6b1158905ce0b98ac4848712c456241cf8d7a2b120bcc6b7158905de3568ac482eb1ad4562415982f22b120aac6bb1589016e02d80550f1d00ce36a81790d66279c15e817505da17d40ac803281171aac35b808a82431ae413881768217055456281210fd60e4c000821d0216227c0ff86b111ca0a241c6820d039e090c030410b82421fac0aa8405080601e405f8b7d0216213c19b883916c6187431282f908ae222c1e98332821701e400081210fd6055456280bf043a100c200810b112615fc12bc39f06ce221a085c2710215055609087eb000205542bf889304d2201a0aac15506c2100c200839e82ab221c201840102aa224c10ac57f12e90556000821482430004201840100f216141cf8361110e0d9c090889302aa2b1410ac24703bf226c0d8c49d17e105560008247000201e405f8289113d038e2c28bf6813f100c200857512e900a6202840109ea12744434001910e00a456280010a26224c5f88493093a226c5bb880680530004289889301c6227c0148807013e25940d887ac80530004071889f02aa18ac431804b080e100c200807910ea15e4443828b0ab60a341e8805d0746003446a81df0db200a20aac8070f9a085444d82f1109e05e436a40e38002188c202840700f21a42000c0790002224c2b9809480030cd43f58595080e100c03c80950aba15e40dc887502aa1a1c05f825701c6063400042578f5a1c5c0d8c1b1109d055603c889f04ae038c3d68887000604840aa884e84af2b1412b87ad1726213c44f8ac5080a100427c814d0daa1f3212bc25704ce201a12bc03512b2201a0c6c2710641038e2ca8477006a108c62783b903ca038c44f8257109e09c44b1853d0319095e443808905e2226c1f587cc81c7108c35882571142038a19bc2ff0c390cd603c857b01290cce3d681b18006221a04fc6b10b96108c23b85930c3206c44b788a109ba143204ac403080e1552045c0790002022c04a809f0f7902560458003012a22b20c4c1890f110cbe3498691060a2c6a086c8e10d5100c619c833b049e00c200ac015147e0244086432b81020b0a0bdc26b05a61acc0bd42239936073451989708397098c48041af835e296a075c27900f2335c14680eb055906de3598d1f065606da023c2230396011a0bdc6fb069e05ec4bc423d9a3e090c478823c8657279c36a4323846617a2190c2d7154901160ea81fd00890bae0fe863682d30bac0b488f0863b171c12d431783fe1a7a068c97901a20182186cc9b02010c0e3298d2c8603084c177c1ff0d422b7447042ed91220ba2175c275069e0c5c64d4275859a0d441ab8275130d0b862498d5485bf0b5c1a2832d058f030415d41c5842e34fa075c1c501d501ee1a88239027601ec0304049841e0122161ca1f025e273447542c189922d9427b42bd8bea0c7435240d581aa27b2023c04713d9011602289ec85070a0c4f642b98b1227b215ac3b713d90ace55089ec852715944f64289987a27b2143c40f13d909ce21389ec84df30a44f64269940627b211ec23d13d9099637289ec84c326744f6425f936227b212dca5713d9094e67a89ec848f2c744f6424399c227b2120cb1313d908be57789ec84572a7c4f641cf839e27b20e5c1cb13d908a61c589ec844f17cc4f642238a4627b20e8c1d113d9088632789ec843f19544f6421d8b1e27b210cc54b0b35085e32b89ec842716344f641d98a960762106c56913d908062b389ec83ff17c44f641fd8a3627b20f2c54b0721075e2a5838e83ab161c4f641c78a96196a0acc31502b104be24c812e838b04b419d406783d2019c0f5415782ae0ae20e0c98b002214ca0dfc6b30d4502260018088820b0b5c082835104de22420dbc6a300820ba20d8c25b1ac9068e138835281f7026407d8cd88343160453789a70ea9042e2e388d712c6042a0cec30f05cd03a664d80e912e1)))) (q (q (q (ReplayFast.packedGroup 6 0x179c1e0837700da0caa1bbc4a509e908ee2628305060e0bfc0ef80e30e3e08ec1bb845908ae0a9c12a81ed073208ac27c437780a61e4c3ac84c50c4a10bc21a8c3f0bce0f041bb423b860e0c14071871f0dae0bfc551806b054e095411d4275816e0c1418382ff078a038c38f8b85016e0c1418384c50c820f142288bed00720a9c22c845d086e09d455143c5898a0ee46154275816e0c1418382ff04ea07bc1dc83bd81c62f5a1bbc22b0657129427b42a3807202dc182830705fe1314228864101662fb412b845908ba055c1578625086e0e0455180e3037230fc38f85dd041a15c41518027042a28bc006832a854713140598641016e095c1578039060a0c1c0ab80530e32070a12bc62d0546116207bc0f7055d071e2628629031e115a07bcd6901ed00e6343829f08a2071c05b82f90071063e311854f187d00e617482e7031e00e205cc1850bed02de26284510c822fb446789d90d2e26bc05c80b70c4a199433185dd0556115c0dc82310702154c10685210ae213d41bb8053003a095c38c83e3074a09d40e14377898a19044ec866508a22fb434b8663119e02e44d782ab0462189422b85530a4213d40dc85dd070208342b883bd19be0dda1e1c06d09e90ef626289d90d2e18943318457070e1d243c685e6803f131432087c90b0a002c00f89d9119e1a5c4d786650cc602e405b82ab046209d429084f506ef0e941f18550803f11441c9838d0f92002c2c284c50c820bfc1838305003e11645dc862d0c4a10dc21a82af187e06e413a85dd041a0ef420b83b9022a0e940f783e300220a6436586d30b3e1cbc3a2830906ee19cc0cb82f2877b1f2413a80e3042a1c7c12a81d503de06643eb401f85fe0c1418387c90b0a02dc15381d301c6033438f8c01003e1b2a0e9c4c503a60ee626282d881d70bfc07543b7811625a212cc65d066212744ae825883a30be44488ab30d260aac031859f04622cb20e2c2cb03a207121dac081076a16d414c43b5810219c4311853303ba0db414c411185ae00bc379855f015206e437c811103f50ec60cc8b2683ef0cdc0b9834906d1047e1878a1b023e07da1d6c1cf18750ea6008800f0521000602e8d590cea2b2c33c897f0cbe0f94000828a874f022c631433998c232bc066824f05f60ce21d1c57918d50e7e1a28616873b0b441a7835102da0cb2189c2f90626224434983450bba25bc30a437982da060403042c3932219fc3408c210b7a0b0a1b5c33707710cfe0ac8352865709540f7431f8b320ea218bc65106421a8a180c3e706010c2e0bc82828603167c0d942c386c62efa15fc1cf030205b41ce418984420c5a000c001031100c60008030802b000400a42b580020caa075c00101d5002e000800a8047000401140ad800202b2159c0011695032e00080ca835700040d54299800223aa08cc001023109d600082be84af000463d422b8002276a114c0011a3508560008b14840b000418541df80022eb20e5c001129106ce0008788836300041e5416980021b3a09dc0010ec9049e0008a928217000437440ef80021b1a073c00114c5014e000805281c7000436f40dd80021e02066c0010da1032600089fa818b000453a40bf800224ba05dc2ed06d1027e0b48274812b18ac152855880ef000424985811006112c68084330b620f9c34281ab1029014600080b300de02b406c404f8002160424e8a77010205bc161404b8f42000c40040298366255a000c887018a033431e8887080a100c09380cd0c7a03bc05d80cd005221d40eb8077109e00043f580e303621eb441c835d160d00061e2804b00a20ef41e1804f110e033431e809f17c215e40008821080e100c64c8cea80ef03340008821078a012c02883bd0786013c443802910ea027c5f081d7080e000c3d6835d160e20e418f84e70fd500a6066863d078a0f0c1de8051009e012c2038403012a20e406e8be1027602fc42780e7113e03340008821110e000c3d687eb05aa00d40648359005203bc0d98597129a081411c80770a3e2f6c2a28379074e12ec1b540e7910e000c3d680cd000220840c28042817f025441c8359019a18f401480ef01ce06c43f5810b12f202fa0d8c0cd0c7a101c201813b8af63372085c029019a000441081cb100d039e19f818106fd025606680011042221c04a839e81bb0eb406640c9819202560668001104218f40d281ad0fd6224c2c080948193039c1ac8467019a0004410802901920cdc1bf40c98276037406440e7819a0004410839f110d037607380dd053103360858893110e100c20080cd042a21d2085c2b3019b03bc1158300818b03bc0ef4029876200a443a80ef1136221c0d8863d078a012c028804f077a0f0c31f80cd0452190441c863b113e221c1ac83a302ea2c1c12b4029910e0f141e183bd00a2013c025810b104200a41d8863b0c7a18fc320889f019a20e40ba884f00061eb416480c505690ec601480ef04d202fa014c0ef0052226a04ac513012902ee44d83210176227a071c4030802038a1d1c3c507860ef4028804f009618ec31f83a3113d0c06180889e875b15cc289863d01290e861a28978817f02fc44f430191361014203865d060103be0778b7d075a35dc1d043ad81de2df45978806874303bc14483a081df03bc0008821075a0ec46d3884e87630eb4077800110422e4c4b587ac875b) (ReplayFast.packedGroup 6 0x424274837a8047073c0ac814f112203c419f81e70245004600f879d0166008c3e186f3060e0c1400887d080cb073c0d1401184f202cc320842f1472026456388f301b2035c0088ccb072e019405f4023803e1e7401180030fa1008e3e0801f0f3a1f1c01187db0cba0a043e4801d0c8201ac3398af905e61cbc39887330e0a01bc3eb806d035e1efa037c7c70166296452e808d0f7e036406b806f00420582036c0b30c821604036819303320a6c365808d04fa332a036c5350ad618a428a816909961162035c0b30f8e19743e485b1039e0c4c135839d06a61efc0a680d701b60234010802714b21f2c3eb83370b6a16cc30a85dd065d008e00e80230f8e0554610867f0d020d8c02b4023803e1e7400e80030585007e00f87c3019e008c3e382ff0f82014c16a87bf077609bc0214053819e2d0c0214023803a007c3e182d302fe008a01ccd8b024d008e0e78c3b0f81007e3e4801d003e1efc01180390f8e2144075403982fe1f04131893f05f204444484023803e1efc067801d0116008c0bf810480471f1c3e0808b12b6010a00fc05315e2007c3ed87d1019e022c011806b177a00e2035cd550f81008e21787c9003a1904249828906c6297c22387cf01360d842ce82470fae0d9c1b6802280a7007c3ed801d05f20bfc3e3817f02aa0d4c13587c0803f1f4400f801d0c82197434982ff0f821f1c0bf839a803f09e4320801f0af606f448c868f01ee18a42a78456803f076c13c87c9003a190400f87d70f0e160453980530fa210bc10d809300d61f6c0aa807f00da15ac231406d8c8201b4011407f8cc630c2036c3670e36269c528406b8b0219740b781170355014e067803980861f1a00fc5dd0f92007400f87db00721f1c42882ff00fd00e600e85dd039e00743e081fd03aa172c307833705da320a00fc5271766022c0ea830b066e183a00ec053003e09e4320806d016e0c1418382ff098a01ac42e88ab17721f6c15381710072007421780fd098a046c2d282f90936125405281cb01f21fe42c281d281fb198c6188c3e814b02941c38c3f0e8e198c09d40f985ae0922052c68b031d01ae0358115025501ae00f8641098a34bc13c806d0b4a060c24e812a80a7007c32080b7060a0c1c262806b1a5e02943d880b302ae0964384845d00a608542a9871903b6070a052c06b00da131410680fd022901ae03684c50f761cf4455401f898a007c39e80b702720bfc03682f902362ee40e380a9054e21743ed87bb056205c405280a105a606940c980f9049a12f43fc401f827201b4455801f04ae1ec405981c700d5095e48387d083cf041c478401f898a02dc17f806d0272007c45586411a5e09641d582d30f61071e32084c51a5e02dc12b845117da197409c801f05fe071c071849f092e079c229818f8c5e063c2d183870e9203720f3c2af0aa60e1c3a3872d03ce04ea12cc4c50166055c22e81c7898a095c18283071546071c2a6855301ed03f608d8a51072a13d200fc06d04ba09d407e87db003e09643e8420d8e7a12743dd40fd872611441c7827504ba01b4262820d11561cf45dc87bb015205c407e420d8c8211445f6820d0306127433e427584ba083403680b7060a131432082d305a2085439e840b0f76127400e401f803e1efa10ac641098a02dc12b845117da01b418388ab0fde1ec40c18585004e02cc06c80db02ae116415784f3086e0e94007821484bb02dc17f83aa849309c41a6420d816e0bfc03682f9098a190461f8d2f0c4a21743ed82e9020e23c405286c90f75029616980a4827301b4417881d0272207c32e8c3f0306127441241e78b3e0bcc3394183816e0c1418382ff098a190457c84f701c613d42cf822b082602cc3be81ca82cb097464d413980da20bc1c98115104904860408af901c616d412441158cba02dc1828307098a1904217849d04ae1c3c5aa811b01c62a8a036c0b705fe0be426282a300da045409087e50d7204e43f0818311e602343df89eb02e215846bb8b6082731f9435c8d57129e0ba44838a1702720592090c4c5016e0be417f82a300da045409085d5076e2002090c4c5016e0be417f82a300da048408a401d81c610bc2238afb003904563d381150f3d060e38b83b714a5045635c827106a605343d082e109ed038e1e184f680db00e405b8305060e131408a85810b0a01b40718053003a1d743c98625187e179c1e0841909ea124c204406d822a1614320845117da00e405b82ff098a0ee466f806d187e1894332866308b2115c153838703ce1d1c0c98183027501b632084c5022a16142c080b704ae0a8c01c868b041a10d4036420d88ae18bc1c385a30e4e1d1a036c4c519be0ee432080b7007215c42ee820d03ce064c17f806d0307105427a849304e901b62628cdf0772190405b80390ae2177410681e705fe060c03684f709260c22106c1b9054e31bc1064309832609d62c08571176a09d42c088591aaa20420c1c42f098a337c1dc85850b0215c401c8667016e0bfc1bb876b0e920e1c03582a703ce064c5da8275190a1edc42c87d710221ae40c1427583fa150208ac11504e908ee2cf85e6822b1314320845117da0a8c01c8667016e0c1411d81d319be0a9c5dc845908ba189421b8435187e0cac3a3878b070e179c08a8d3507820c2400886d28657337c3ac88d5002234d41c387490f1a)) (q (ReplayFast.packedGroup 6 0xa9c13085e9014d01b640b80130ffe190415682f905fa0c5c268872480a318b413e814b0895013e0bf82d30df5012613480130ffe09e45398bc10fbe20044ae82d702fe2b32014c029025e013a014c59d0cbe167c014836100a2205c4eb80cf00961acc4b3844f101a124c0244051819e012c00987ff0c821a44225844f13ae12fc2168493039e1f040ac8d6106f60bb46a9404f81b6033c02580030b62200c02787df0366257402881cf00be201407d87fd05a21f040ac835680a3036c40181b300261ffc036865d03621ccc00189d701da14c447982f2809f200c00987ff01b603743a486410366013c03b8a470166014409e4077901a16046018527019e012c0e780cb09261f040ac80770b860cdc1ac83688197160440182b480db205c067804b00661f0201bc6910d260c1c26740298b6620442cf85a100261ffc2d88641006e1ff403680290fbe25040ea825e805300a456d406d902215c42a4825f005215ec3ef40498ca20c8402482bd068a0bb401dc0d11aa500de2d988110b3e16842d880130ffe190447981930a9215c42ca81d512821f7a009c8030026202c03682cb058a0b343ef87fd0f42026401b803b102a04bc06585b101ae036c06e81cf05ca275c0c98a5306c203342b8854881b712845c440cd9006202c036801305961f7c16287fd059a1e8401d88150196035c2d8803700f2026432f85a10b3e073c3598b2b13ae127440b836105821a4c2a480cd01ea075206bc099193e19bc26f40cb9016004c03682c50ffa0b343d080990076205401b8d07093a073a063c079051e2c3428c8b028077004c35c8037901601b400982c50ffa00ec16687a101320b2c3ef8037102229e42c0875509120a442d8866f0d0a205201bc01300da202c16287fd059a1e8404c803b0d02205418787c10a4e0b2c3ef880313c2032c0638489139a113c0ca83e50d821cfc5f5814d006d031e40580130f82278418780c68197202c0368013058a1ff416687a101321f044f0830f1a0e031e24e88f1067d03062c28b9a814b073c1a880a5069d02be0ac87c080db004c187806c80f701ec1a7406d80da1f02052c16d11e101b6009819d13c201b405288f1069902960ce834b13ce08fc08f406d869e0d4411b89e680bf073c18f40498d660af41bc837a806f23c41a94013814a00dc009880b1002022c40a8865093a02241348816802700dc249880b00921e8400988111002029403c8803177a2054432849d01121f0440b865303ee2014192830301aa177406583a3018d00de405801310222004052802f900600bc1788000805f205423780e2802702940178581032e004c01b805f015d00de02480a5005e20042c081970a4e200c02187c1102e01b41228ca705160a441b8836d0b621e6c2228785000216e440a859d011600dc342406d8ca60294432806d01160d0c69686850bda00da009c049014a00bc4008581032e149c1c9880b0b862cfc009804319e2085c40b886502ee035202fc8650f82022c1ef40499002000c405402f805e012c405402f8fbe07243ef805f1022165402f88110fbe0b3c017863101ae036c0608061034e012206dc9cb15360aea06bc7df059e243a017c2cf028e00bc4d940af851633c4653827b07520dca02fc5270fbe0b3c05787970316017a057c801019e010c40b40a590161ff40258a890f8101c6134826080771ff44058331002e2054249807910061f0425584b30486354c2ce803b0f42029416d87df102e02bc04d80db01ae204452985810bf2111c1b6807081af1ff41988017102a1f0425580d701c7022c33f40db898619940a08d9101c60b04115407181ba049c3cd873505ea0a2a01dc48b0b3a200c04c848916b2113c0c9836100e2204401d800501b902be537844f032602bc52940d986c2150a06bc5c10ba502fe0e7837906a900d62cc8034816f04ec6674035806a0d241b540a78ae6110a032c08b00c9029605b80a503f20b3c06c80e501ad029616780a50d12029416780eb065a080c2cc80b7034e061c07480a7017e036c05480a5059e03ac19682030ae2071431e819302ce027c30080f10206023407b8ac712fa352207bc8b1166221ea078cc9b068e092a053c0bf014a0b3c075832d016e05fc08181a50262029a052c30f016e073464d81f1014903ae18c82c681b70b3c06d40e9938e202a06dc9710619036605b82cf03e600bc4c382ba816f02dc0a481650445035e01780d8816f02fc05b81cd19360b3c06b8101005e07d406cc9870699035e05b81cd19360b3c06082b7065a0d3205bc2cf05be07ec0178987016d02fe074830f01f102de111834c814b0b3c1a6407f82fa05ac030406f893a0002036c3251af901960018c630085016e1bd836f066e11ea011c01d039e0564011833706f612fc32e801d039e190434a82f9067e24b44784023803a073c0ac802310f2016c035881f0736201202dc87908a211ec03287aa8047016c011406b85a602841a883570246050c47840658e7a12fc1b7405b803a073c095815908a2053c169847b06de0da425f83450e7a224448e87a0804711441c6801d039e0564320829f029e008c0e782dd08f601941b48055868a2242011c1cf0cba0564228868700460dbc1b484bf068a1a4444885dd123a0cfc40588f10c1a102c087805a8047073c0a7815901e2008c0918055068a) (ReplayFast.packedGroup 6 0x92a012c06d0eea09e433386410926110424e84990c5e03742d085a30ce600dc0118864801b0034477801c801b00340d68810801b00c41988281003a200c01d8193001a0094222836d0a6201ac365806d005219da036c65f0cc20372012c01d007600340c980250fbe16040188803008a111c25081ab00d71f0404882b10f410116314843300d100ee01287df0b0200c400e85f900761b742238493094212743e080450f42025c0488118807700943ef8581003a11140b185270b860d9c1b6801d001e00943ef858100261ffc32085f9006216cc294806b0076024402487a10f82197416981710df6205a01dc0250fbe004c3ff81bb0076190440186cb0da60a643c6874f0cc208ec1c3862f05420a943498ac7102e0a4c406406b8076149c2e182130b6200740078445004a1f7c2c080130ffe190401883310502017c0f4824d0482205c0148ac080d31d440d5403b80261ffc320801d004a1f7c0de857b00be00ec003c007001a07aa02fc27d1b8900ee01d80130ffe190401287df037a00c41988281003a023414b82d30f42017c1578627005219d202fc57b00261ffc0de808d01a6321c0f5403b80261ffc32080250fbe15ec140801d011a200c222804f00762042027c4a100bd00c601287df0502007404688010006013c01d8811008600c202fc5130a6607743348049035500c62c08499093a128400e8445100600c4337853b1836003409d82990ee6017a018c803102e1604001801d1a0604ec3b9805f0356077400381990c56188c0f782690196094403682f90061017e00987ff102e007413e808304d201b2027c01d009e204402dc08d1265013e01287df1002200c2c0804f0dba111c314843303ba0ed2027c0250fbe013c00180130ffe19042c0801d050202344018051190e058a028c00f0a5219ac0248914809f000c2938043102e004c3ff86410102160400e88031ab219e44bf8acb07ca003c09383b501060ab415782f905f60bf40de8261021632bc1344025803a009402582d503b6023425140299006302a012c2d1003a023414b401d803a1d4c01281db0cce00a440b804f1002012c00180890172010a027c029102e009400e80af039e09c400987ff0c822be4249835305f22acc25f805506f500a600987ff0c8200a4406842f009e01441bc817f057a1e8425f86c880a300a4406826900261ffc02887a114be124c034805a80a30094027827104d2238a027c029101a09a401281db003a199c00987ff1002012c683849312ce1f040fb85c3017223dc027402984d20074190802900960d74683849306de05cc3e040298ca206da012c0130ffe00743338d07092612743e08029004a205c13481f7100a120c408804f11ee00ce0198864809f1f043fe80a1007724cc3fe4025803a341c24e87c10052033c24980250ffa0284022804f1001009600e80130ffe1f7c4f9865d1a0e1284401812f00760374556813b0f821274333827914e623cc43280c7032a2c340e781bd0af62bc430382f903be0dd419f8025049a07b201dc01d00261ffc683849d0f8200a40b984930cce167432f867300761ff443281cf0066205c011880d06ba0da41b782ed06ca354a01dc01d0b3a341c24e87c1005205cc0678493014204a409180451002041c0848d5307f600ec1348817009f24cc021403b9aa60bb40b981f706d20dec402835d097e120c40684e9102210bc1c8803a808b05cc0e7806a8053007400987ff0fbe190468387c1093a1284249812f10061e840258003039e00cc0a7881705ba19744f980230502203403b82f310221cc439581690e5200dc2ee85df03aa087c0fe820104ca06e4402893b0326030200ec01d0b6620442cf865f00521e842d880130ffe1904022859500a21ff413c8bc110020b5c02788170f8205c45ae824880a31654055404f8d661de41388a1512622ba43084045803a16cc408859f0b4216c400987ff0fbe017c0fe81d5008a013c4eb404580261ffc00e85a10b3e1f7c02f85b3102216742d8803b00a2205a01dc26903fe01140ea82210c222b74307823905da00ec13b405f8c8215ec4a04051803a16cc408859f0b42197c1e480290f4216c400987ff0c821a4434984bf05fe20040e7817f00a2201419b834906fd014600987ff0c821a4c17f880102fe073c18383050d2212fc2c2894103fa0754028842d085e203401b835d043e1ddc232837f01de0e042088a2280a3112c027c3610a7d012613e8b02803b00a43d080130ffe200c024865d025e036c0d985270086200400e87df0b02300c02781cf02fe014440285c314fe10cc0d5405181ba1d243208393066e0d241bf8369097e124c1d78a5f070a2cda027c581180604bc401849d14f610cc1da401d809200a400987ff0c8204bc40180db0366149c021880101ba014437b87a10b622574027805f031a007453d81b90866037a027c049005204bc40180db0366149c02188010f420b5c4ae85c313ae073c0bf835680930124401812f01b6275c53d80dd03660dc421986ca809301243348a768093200c00987ff102e04bc06d80dd036601440b4877703621e4c093826900521e8432080490ffa013c40087c100da02a405382ab0196238403180cd0fbe160460181bb053202d408540cd81420b5439d40cb84d2004c3ff8641062e098440685131215029e32082f905f6))) (q (q (ReplayFast.packedGroup 6 0x23428f8be8803715ec337866b0c7a144c0ee8049076a01a4028812e80031f2400d801d00021f0a00ec01b000e1f1c04487dd00061e7431e87c9050219d456586270cc2197c03e83e502d2023400780210de224cc04e87c50fae020c157897b037a1f2c02687be803700743e280070f8e02243ee83250ca6127424980030f3a09a457f80730d46006c0204021864a03d200ec6690932128400387c700061e743e4801d0f7e00844b587c2804318f40cd827900ba23dc0648112803b1264044863d0af6032c18084a10932167c09d878b009e1e8c2f440078c7a1f2419880b90fb600843e180070cba00b416882c505a61efc3e2879d0af6032c00885df0072008c33a8d590602030c00e40238f920cc405c87db0042001c01687c3058a1f14169879d05a21efc06585df0072004432e866f05e61cc439a876900460efc36e85b706ce0072011c7c9004605a43eb805b01b500e632e8af90ce6128424c8038805b016401680b90fb6001c32e86a702fe033202cc0210f86028c02c402d8b6200843e1803300590166074829c800f001c3ce87dd004203f43e1400780c61f7401087c3000e1f1418d8bc5130a1acc03d4007800e1efc0108da70f85001e05c87db0fba001c02c40638fba016405c87db00421f0c16882c505a61efc3e280070f3901660ba803311b62b8c06f837880830ccc3e740218082076c05c87db01c6053402c879d004200241bc40598172009c3ed404181ce02e43ed80410f7e016414087c501962bc434780f9029a009c16e8cc5014901063df805901721f6c19887dd00821f140658d6715e2177406c8133040a009c3ce80d101322caa020ca1b0ca601040df405985f20c3c57887c4804f009c07c87d0804f326c010c31101e9006e17680bb06f60d241ae84bf0f961f4c3e880890816029c3ee400780ea0164359800703fe088450740078066016435983310196006c0038066803717740de81db0726009c058821902a208b41de86171092018c1c540078c8215ec065803300b21acc04282810bba06f4198800712320abc17c813304660d4c3528205029a12fc0104007837a315c06b862b0ab2006c0a881ed045a001c1de83850166333200dc1bd0c5615643168c5701ae006c0f18bd3018e02cc22c86e7026e02b2033c57b037a190406b8c1f03d6019c0f4801b04aa031465c8720810b0a7c0ed80cf05ba038203ac29f03b60164067807700ea0b7404286b30066023c065857b037a177430a86110822164c075802701820e940c983611612283a075c14f0f95023e0ea8240810b016403a83ab0006209443382f1011e0ce203ac29f03b6033c07b804501961774042804500ee1acc01986150c2203ac1f780750b260e2a069c30f01a500762c0801d037a0ec2029c3b5037a017a006c053001903f60bd800c81f70a1c00640f98736003207bc26f00190136026800c81eb2484006401980320032078c26d001903be105800c807f00fc00640eb844a0032074c1a9001902a6133800c812b246437380a915a60252073c9c700190396072891713ad039624e832913ad030e01b8367009d010e05980c3158e09f41c380430e8e2a9c00d88d4805b2a5c006400981320b9424e8a85001200b2071c27f0019038618a834e81bf082400640d9846208cc2af40d786b60d7c2ac402180420b6460640d3923a0032068c00d02ea1a941908335137e0cfc3ce80b30fa503361d6800c819700342bd88d305f22482003c7470e9e235408580071655031e0588b9f18b502e635c80ae816b1aac057c969001902ae19b8213057d029e32980d481431744006409795da0032049c9ff00190146320805081230db4564816e80ff0edc00640778b960032039c14d00fe0cec2fa8bae80d707fc1cf88e080970884359823c808b06d40064043816632ec039403d94be2944007809c807718ec24e80230986364409040378b060d9c50f8045088d00ce135800c8063054c0ad80e6805f08841774029893a0b940c98d0701b2275a009c4bf06f500364058013001a2052009c01310021ae4014401d8c8206f459b8c5718b5004e00e8013102900764058003003a010c40b86ab00531a0433f834309561f0200ec66708de00742c983a701561ff200ec66708de00740718028803b202c333846f0d06124c198804b04b6075c01886310c6a00740468a5f101a038414a802f0ff90076405866708de1a0c249801c8063199c2378bcf0d0500a60d687fc803b00bc00e40258006010a011c0810ce216d4093401d85361ff2009c80b001b004c3ff800d0ffa190400e87c101321e84049809b011a199c40186cb0e021dd401283db077e1284000802910ca17dc40b8171002e197457c8123004605bc2d883e10212041c4088d530a3a00c416084fb02ba018c03082110bdd00c608388f1006e073c2ee833f05c616ba012c01d001a1ff4049880301361b2c00987ff0c821f0413c866700da009440b80290882126431780dd0b4200cc3394029801a1ff43e08667100600cc00040259006007400687fd0126026c365806d11aa1bd43c2877500261ffc32087c101321e8413c808d0cce0094560867110ca17dc0b88017024604a40118109020e037c01482990b6e10c456f86dc805306e4478817100261ffc32088030b3a0f242cf8d53006e00f40e880f900c21f7c10781bd044e) (ReplayFast.packedGroup 5 0xd643e9804301a61f12005c001001607f40ea800f032601dc2a0401b80ee00040ea80050fb61f24008801b0f8e022403787dd04d200ba00dc0050fb6004403b8001066200cc04787dd181e05fc00c400f800a1f6c0078a37051600443ce400f80020754316800f0f3a28e41b0807704bd003e00082790f8a085c31380050fb6004407680e70f8e02243ee826901a9002e0ed80050fb61f5c3c3800b0f3a0044145829119e211140074011804e2142007c0050fb6189c14286748017026450e8bab0cde29ba002c001000a1f1410b800b0f86003c3e381c5033a1efc35c809f12261e7417580990fae1e1c0d0400f800a1f14000800f0fba0c94129400f801601943e1400b800a1f140058bf50f8e000c092879c801700143e2800b01ce1f1a005c0050f8a000c012879d023a1f72002c00b0a4e00143ee802501721f1a002c0010009002e00087d700161f0c0d6831c80171f5c05a80010fba00443e982b901160a0a003cda70f7d0016355818919de19fc610848500ad000600280070f8e00043ed80030f3a25ac03f87c2800b001c3e380010fb6000c00287c50f3a01fc0064005800e1f1c3df800500021f6c3e4800f15e22464313800b049e094405a82f7015e1f74396822902f1002e0de857b173e07b448c8c470dfe1bd436c827d0dce000c19e89f1025a057c015800b0179003e00387c700021f6c17f80b50fb9001600387c701121f7400080b50fb5000600780070f8e0bc400086730c4e0a2c3e4805d0cf2128403680050e1a2c34146809b033d003e00080070f8e000c3ce863d0f921f0c00d849d001a1f1435386250cc2341c223808d001e24cc3eb8573128e0b5402987be801b00343e1401b8002001c3e380030f3a1f2400d87d303ca00843e2801f0046007433c86731ab21284313865f027600b401a87be805b1e2c06583231231008e00387c700061e7400d87d300421f1400f87dd0f86079401682d50f7e00e43eb80450a3e03bc01180f4807306f42bd80010c7a1f242898a4f0a6607043e5836106da00e4330865f0cda29dc02f82988073001c3e380030f3a0d240008671092609a419b836901e60eca016c0010f862fcc3eb80ff1315008e0c8832703b100863e180070f8e000c3ce800d8592003401087dc803b001c3e38089000218f43e487cb16ae102c56386790ce6356409a84a10cbe02da00dc7c3000e1f1c001879d003619ec3e2401b800e1f1c001879d06ba007400d896b0f7d007625f832118861f7200dc0cb0bba15ec31e809505f20bfc57b87dc8003001c3e380030f3a000417887c312d61efc3e4801d0fae009400d87dd00421f1200ec0451266)) (q (ReplayFast.packedGroup 4 0x2aca00ec033039e000400e87cb01560d4a00ec1cf0b0200143ed87c9003e02941a982d3029a00543ce4017801a006c0e7800b0f8600143ed80010f9200cc00e80a506a60b4c0558016803b0004006801b0b0200cc00e85b100421f7431d801f039e0be434985dd00aa1852010c033039e07fc03883a10c29007e00287db000219743ee831500e1007600287db000219c4652865d06ce1f7413987ca8037002c3e1800d003a00143ed849d06621f2400d87dd0cba18ec56082c11b1600ea00ec0050fb612742c087c906ce00dc07282d30f39006e00287db093a00043e480fd0096005e3ce80370f95003600587c3000a00043e3800f004a1f7411081ff01f6005c1c1800d0f9e006c470810d05d20b9c0a280df00c1006e05080f1084200fc30983fd04260df2006c00b0f861f1c00787d7000a1f6c00080250fba005c24e80810122000c3ce800d0f8a07fc11087c908fe27d406e81b102760be43a4871d0f2604fc2f2801b071200740188c13067a13ec61182b305520784579401d849e06ec10382348037037437786410006234452f803d039606ec02f401781f607fc11082690312021c19980970f9d003e00080f68017002c2b885810b0a1f5c007801b0f39003e3e58079000a1f6c00087c9000602643e380170052073c055833706d2) (q (ReplayFast.packedGroup 3 0xc3ce800b001a00243ee400d830a0092004c00b0f7e000402340078002001c3ee822103fe1acc507400780121e7400287db004e001a004c0050fb6002c3df82710662003400480078f86002c00340098012053400c400d800a1f6c00587bf04e2000400682d10f86038c1a08379044e037c117400d800a1f6c00587bf04e2000410e800d0c7619742ee82270d260be405f400d839e185c1a288910149002e00587c3001a003c3eb400d8b02003400587c3000a1f6c00087c90036005c249801d002605340bf818101561e744bc87cb0fba197400a4013800a1f6c0e7803305f2270c3e2864115c622443ee83450026) (ReplayFast.packedGroup 1 0x930fa200143ed80010f92002c3df821d000e1f1c001879d00121f0c008808900de1f7413480a900d601c2004c0070f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1785048 : (runProg 6 (evenMask 217) (s1785048,get4 s1785048 0) p1785048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h58 h60 h64 h81 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u89 := (R u121 (R u93 (R u81 Z1279 81) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1785048 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1020,(R u37 (R u7 Z1962 7) 37),(R u120 Z2890 120)⟩,⟨⟨Z386,Z4109,Z386,Z386⟩,Z1288,(R u37 Z2278 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z597,Z1562,Z2474,Z3471⟩,⟨Z804,Z1765,(R u60 Z2662 60),Z3810⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,(R Z1126 u94 94),(R u120 Z2053 120),(R u57 Z2922 57)⟩,⟨⟨Z478,Z4131,Z478,Z478⟩,Z1352,Z2346,(R Z3259 u125 125)⟩,⟨Z700,(R u93 Z1590 93),(R u121 Z2525 121),Z3546⟩,⟨(R (R Z889 u17 17) u22 22),(R (R Z1842 u44 44) u164 164),(R u37 Z2706 37),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z293,Z4043,Z293,Z293⟩,(R u71 Z1169 71),Z2124,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z525,Z4153,Z525,Z525⟩,(R Z1391 u89 89),Z2383,Z3317⟩,⟨(R u71 Z742 71),Z1638,(R Z2589 u122 122),Z3633⟩,⟨(R (R Z938 u3 3) u17 17),(R u37 Z1876 37),Z2784,(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4079,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u120 Z1217 120),Z2201,(R u57 Z3111 57)⟩,⟨Z575,(R Z1446 u124 124),Z2424,Z3384⟩,⟨(R Z782 u14 14),Z1712,Z2638,Z3696⟩,⟨Z976,(R u37 Z1908 37),Z2821,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4007 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1051 93),(R u101 (R u71 Z1988 71) 101),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z402 1),(R Z4115 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1305,(R u101 Z2311 101),Z3225⟩,⟨(R u93 Z635 93),(R Z1574 u29 29),Z2484,Z3488⟩,⟨(R u81 (R u65 Z847 65) 81),(R Z1791 u3 3),Z2676,Z3816⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4027,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u7 Z1135 7),(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨⟨Z493,(R Z4135 u106 106),Z493,Z493⟩,(R (R Z1362 u28 28) u155 155),Z2359,(R Z3263 u125 125)⟩,⟨(R Z704 u94 94),(R u93 Z1595 93),Z2547,Z3559⟩,⟨(R u81 Z895 81),Z1851,(R u101 Z2732 101),Z3946⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4049,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4161,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1423,Z2392,Z3321⟩,⟨(R u71 Z751 71),Z1650,(R Z2593 u122 122),Z3645⟩,⟨(R u81 Z945 81),(R u37 Z1885 37),(R u120 Z2791 120),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1222,Z2219,Z3166⟩,⟨Z579,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2434,Z3390⟩,⟨Z790,Z1727,Z2643,Z3743⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1932 101),(R Z2830 u56 56),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4011 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1064 93),Z2011,(R u120 Z2907 120)⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2325 u125 125),(R (R Z3232 u64 64) u191 191)⟩,⟨Z682,(R u93 Z1581 93),Z2488,Z3495⟩,⟨(R (R u81 Z859 81) u89 89),(R (R Z1817 u67 67) u97 97),Z2683,Z3823⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z500,Z4141,Z500,Z500⟩,(R (R Z1366 u28 28) u155 155),Z2371,(R u120 Z3298 120)⟩,⟨(R u7 Z714 7),Z1606,Z2560,Z3602⟩,⟨Z903,Z1865,Z2753,(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4069,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2170,(R u121 Z3037 121)⟩,⟨Z547,Z1431,Z2406,Z3325⟩,⟨Z765,(R Z1655 u94 94),Z2607,Z3661⟩,⟨Z952,(R u101 Z1892 101),(R u120 Z2795 120),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u120 Z1226 120),Z2254,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z588,Z1513,Z2444,Z3417⟩,⟨Z796,Z1732,Z2647,Z3750⟩,⟨Z997,(R u101 Z1936 101),(R u120 Z2837 120),Z3991⟩⟩⟩,⟨⟨⟨⟨Z154,Z4017,Z154,Z154⟩,Z1112,(R Z2034 u56 56),(R u120 Z2911 120)⟩,⟨⟨Z456,Z4123,Z456,Z456⟩,(R (R Z1338 u89 89) u122 122),Z2335,(R (R Z3236 u64 64) u191 191)⟩,⟨Z689,Z1585,(R Z2511 u17 17),Z3505⟩,⟨Z880,Z1825,(R u120 Z2692 120),Z3866⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4039,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1161 71),Z2086,Z2999⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,Z1387,(R Z2378 u106 106),(R u120 Z3305 120)⟩,⟨(R u71 Z733 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3610⟩,⟨Z917,Z1869,(R (R Z2777 u22 22) u56 56),Z3955⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1210,(R (R Z2193 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1442 u124 124),Z2414,Z3352⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2618 u179 179),Z3668⟩,⟨(R Z968 u67 67),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2799,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4105 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1239 57),(R (R Z2270 u106 106) u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z593,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨Z800,Z1750,(R u60 Z2655 60),Z3756⟩,⟨Z1008,(R u101 Z1940 101),Z2845,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4003 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1021,(R u37 (R u7 Z1971 7) 37),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z389 1),Z4112,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1293,(R Z2299 u173 173),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z598,Z1563,Z2475,Z3472⟩,⟨Z808,Z1773,Z2663,Z3811⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,(R Z1127 u94 94),(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u106 106),(R Z4132 u106 106),(R (R (R Z488 u66 66) u73 73) u106 106),(R (R (R Z488 u66 66) u73 73) u106 106)⟩,Z1353,(R Z2353 u14 14),(R Z3260 u125 125)⟩,⟨(R Z701 u94 94),(R u93 Z1591 93),(R u121 (R u81 Z2529 81) 121),Z3548⟩,⟨(R u81 Z891 81),(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),Z3942⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4044,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1171 71),Z2126,(R u57 Z3010 57)⟩,⟨⟨Z526,Z4156,Z526,Z526⟩,(R Z1393 u89 89),Z2385,Z3318⟩,⟨(R u71 Z745 71),Z1639,Z2590,Z3635⟩,⟨(R (R Z940 u3 3) u17 17),(R u37 Z1879 37),Z2786,(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z334,Z4081,Z334,Z334⟩,Z1219,Z2214,(R u57 Z3116 57)⟩,⟨Z576,(R u93 Z1487 93),Z2427,Z3385⟩,⟨Z785,Z1723,Z2639,Z3703⟩,⟨Z982,(R u37 Z1910 37),Z2824,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4008 u22 22) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 (R u81 Z1054 81) 93),(R u101 (R u71 Z1997 71) 101),(R u120 Z2903 120)⟩,⟨⟨(R Z410 u137 137),Z4116,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3226⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1577 u29 29),Z2485,Z3489⟩,⟨(R u81 (R u65 Z849 65) 81),Z1799,Z2677,Z3820⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4028,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u7 Z1137 7),Z2059,(R u57 Z2927 57)⟩,⟨⟨Z496,(R Z4138 u106 106),Z496,Z496⟩,(R (R Z1363 u28 28) u155 155),Z2365,(R u120 Z3292 120)⟩,⟨Z705,Z1597,Z2551,Z3598⟩,⟨(R u81 Z897 81),Z1853,(R u101 Z2736 101),Z3948⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4065,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1177,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4167,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1425,Z2394,Z3322⟩,⟨Z754,Z1652,Z2594,Z3647⟩,⟨(R u81 Z947 81),(R u37 (R Z1888 u5 5) 37),(R u120 Z2792 120),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4089,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1223 120),Z2220,Z3167⟩,⟨Z581,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2435,Z3412⟩,⟨Z791,Z1728,Z2644,Z3745⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1933 101),(R u120 Z2833 120),Z3988⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4012 u22 22),Z141,Z141⟩,(R u93 (R u81 Z1067 81) 93),Z2022,(R u120 Z2908 120)⟩,⟨⟨Z450,Z4120,Z450,Z450⟩,Z1328,Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨Z683,(R u93 Z1582 93),(R u57 Z2490 57),Z3500⟩,⟨Z864,Z1818,(R u120 Z2685 120),Z3824⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,Z1372,Z2375,(R u120 Z3299 120)⟩,⟨(R u7 Z722 7),Z1608,(R (R Z2562 u58 58) u178 178),Z3603⟩,⟨Z905,Z1866,Z2758,Z3952⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4070 u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1205 u22 22) u56 56),Z2185,(R u121 Z3038 121)⟩,⟨Z548,Z1432,Z2408,Z3327⟩,⟨Z768,(R Z1656 u94 94),Z2613,Z3663⟩,⟨(R u81 Z954 81),(R u101 Z1895 101),Z2796,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4101,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1227 120),Z2256,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z589,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2450,Z3422⟩,⟨Z797,Z1734,(R u60 Z2649 60),Z3752⟩,⟨Z999,(R u101 Z1937 101),(R u120 Z2839 120),Z3992⟩⟩⟩,⟨⟨⟨⟨Z155,Z4019,Z155,Z155⟩,Z1121,(R Z2035 u56 56),(R u57 Z2919 57)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2340,Z3244⟩,⟨Z693,Z1586,(R u121 Z2516 121),Z3506⟩,⟨Z884,Z1828,(R Z2697 u124 124),Z3868⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,(R u71 Z1163 71),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z514 u3 3),Z4148,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1388 u89 89),(R Z2380 u106 106),Z3306⟩,⟨(R u71 Z736 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3612⟩,⟨Z922,Z1870,(R u120 Z2780 120),Z3958⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1212 120),(R (R Z2194 u44 44) u171 171),(R Z3050 u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1443 u124 124),Z2415,Z3353⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R Z2619 u179 179),Z3670⟩,⟨Z970,Z1905,Z2804,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4106,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1245 57),(R (R Z2273 u106 106) u124 124),Z3198⟩,⟨Z594,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3430⟩,⟨Z801,(R (R (R Z1760 u66 66) u97 97) u106 106),(R u60 Z2656 60),Z3757⟩,⟨Z1017,(R u101 Z1941 101),Z2850,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),(R Z4005 u22 22),(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17)⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z395 1),Z4113,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1294,(R u101 Z2304 101),(R (R Z3210 u94 94) u122 122)⟩,⟨Z599,Z1571,Z2482,Z3473⟩,⟨(R u81 (R u65 Z840 65) 81),(R Z1787 u3 3),(R u60 Z2667 60),Z3813⟩⟩,⟨⟨⟨Z160,(R Z4025 u106 106),Z160,Z160⟩,(R Z1128 u94 94),Z2055,(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u106 106),(R Z4133 u106 106),(R (R (R Z490 u66 66) u73 73) u106 106),(R (R (R Z490 u66 66) u73 73) u106 106)⟩,Z1355,(R Z2354 u14 14),(R Z3261 u125 125)⟩,⟨(R Z702 u94 94),(R u93 Z1592 93),(R u121 (R u81 Z2532 81) 121),Z3551⟩,⟨(R u81 Z892 81),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z3943⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4045,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1172 71),Z2135,(R u57 Z3011 57)⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,Z1421,Z2388,Z3319⟩,⟨(R u71 Z746 71),Z1641,(R Z2591 u122 122),Z3641⟩,⟨(R (R Z943 u3 3) u17 17),(R u37 Z1880 37),Z2788,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4082,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1220,Z2217,(R u57 Z3117 57)⟩,⟨Z577,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2430,Z3386⟩,⟨Z787,Z1724,Z2641,Z3706⟩,⟨Z989,(R u37 Z1911 37),(R Z2827 u56 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4009 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1058 93),(R u101 (R u71 Z1999 71) 101),(R u120 Z2904 120)⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3227⟩,⟨Z679,(R Z1579 u29 29),Z2486,Z3491⟩,⟨(R u81 (R u65 Z853 65) 81),(R (R Z1813 u67 67) u97 97),(R u120 Z2679 120),Z3821⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4029,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1139 7),Z2064,(R u57 Z2928 57)⟩,⟨⟨Z497,(R Z4139 u106 106),Z497,Z497⟩,(R (R Z1364 u28 28) u155 155),Z2369,Z3293⟩,⟨(R u7 Z710 7),Z1598,Z2553,Z3599⟩,⟨(R u81 Z899 81),Z1854,(R u101 Z2742 101),Z3949⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4067,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,(R (R Z2142 u58 58) u170 170),(R u57 Z3015 57)⟩,⟨(R (R Z543 u67 67) u73 73),Z1426,Z2401,Z3323⟩,⟨Z758,(R Z1653 u94 94),Z2600,Z3649⟩,⟨Z948,(R u101 Z1889 101),(R u120 Z2793 120),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1224 120),Z2221,Z3168⟩,⟨Z586,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2437,Z3413⟩,⟨Z794,Z1729,Z2645,Z3746⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2834 120),Z3989⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z4015 u22 22),Z152,Z152⟩,Z1105,Z2026,(R u120 Z2909 120)⟩,⟨⟨Z454,Z4121,Z454,Z454⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2330,(R (R Z3234 u64 64) u191 191)⟩,⟨Z685,(R u93 Z1583 93),(R u57 Z2493 57),Z3501⟩,⟨Z878,Z1819,(R u120 Z2686 120),Z3825⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R Z1151 u151 151),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z505,Z4145,Z505,Z505⟩,Z1373,(R Z2376 u106 106),Z3300⟩,⟨(R u7 Z723 7),Z1609,(R (R Z2563 u58 58) u178 178),Z3604⟩,⟨Z908,Z1867,Z2770,Z3953⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1206 u22 22) u56 56),Z2188,(R u121 Z3039 121)⟩,⟨Z551,Z1434,Z2409,Z3328⟩,⟨Z775,Z1657,(R Z2615 u179 179),Z3665⟩,⟨(R u81 Z958 81),(R u101 Z1896 101),Z2797,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1228 120),Z2258,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z591,(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨Z798,Z1735,Z2650,Z3753⟩,⟨Z1002,(R u101 Z1938 101),(R u120 Z2841 120),Z3993⟩⟩⟩,⟨⟨⟨⟨Z156,Z4020,Z156,Z156⟩,(R Z1123 u94 94),(R u120 Z2051 120),(R u57 Z2920 57)⟩,⟨⟨(R Z461 u14 14),Z4129,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R Z1340 u94 94) u122 122),Z2341,Z3257⟩,⟨Z696,Z1588,(R u121 Z2519 121),Z3524⟩,⟨(R (R Z885 u17 17) u22 22),Z1831,Z2700,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z288,(R Z4041 u106 106),Z288,Z288⟩,(R u71 Z1165 71),(R (R (R Z2112 u73 73) u97 97) u106 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z515 u3 3),Z4151,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1389 u89 89),(R Z2381 u106 106),(R u120 Z3310 120)⟩,⟨(R u71 Z739 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z3613⟩,⟨Z926,(R u37 Z1873 37),(R u120 Z2781 120),Z3959⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4077,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1213,(R (R Z2195 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1444 u124 124),Z2418,Z3359⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1677 1) 37),(R Z2620 u179 179),Z3689⟩,⟨Z971,(R u37 Z1906 37),Z2806,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4107,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1251 57),(R (R Z2275 u106 106) u124 124),(R (R Z3205 u122 122) u125 125)⟩,⟨Z595,Z1559,Z2463,Z3469⟩,⟨Z802,(R (R (R Z1762 u66 66) u97 97) u106 106),Z2657,Z3767⟩,⟨Z1018,Z1957,Z2858,(R Z3999 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z4006 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R Z1048 u5 5) u17 17) u22 22) u29 29),(R u37 (R u7 Z1974 7) 37),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z401 1),(R Z4114 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1296,(R u101 Z2307 101),Z3211⟩,⟨(R u93 Z628 93),Z1572,Z2483,Z3475⟩,⟨(R u81 (R u65 Z843 65) 81),(R Z1788 u3 3),(R u120 Z2674 120),Z3814⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,Z1129,(R u120 Z2056 120),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u106 106),(R Z4134 u106 106),(R (R (R Z491 u66 66) u73 73) u106 106),(R (R (R Z491 u66 66) u73 73) u106 106)⟩,Z1358,Z2358,Z3262⟩,⟨(R Z703 u94 94),(R u93 Z1594 93),Z2541,Z3555⟩,⟨(R u81 Z894 81),Z1845,(R u101 Z2729 101),Z3945⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨⟨Z538,Z4160,Z538,Z538⟩,Z1422,Z2389,Z3320⟩,⟨(R u71 Z748 71),Z1642,(R Z2592 u122 122),Z3644⟩,⟨(R u81 Z944 81),(R u37 Z1883 37),(R u120 Z2790 120),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4085 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1221 120),Z2218,Z3158⟩,⟨Z578,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2432,Z3388⟩,⟨Z788,Z1726,Z2642,Z3742⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1913 37),(R Z2829 u56 56),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4010 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 (R u81 Z1060 81) 93),(R u101 (R u71 Z2000 71) 101),(R u120 Z2906 120)⟩,⟨⟨Z443,Z4118,Z443,Z443⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3231⟩,⟨Z680,(R u93 Z1580 93),Z2487,Z3493⟩,⟨(R u81 (R u65 Z856 65) 81),(R (R Z1814 u67 67) u97 97),(R u120 Z2680 120),Z3822⟩⟩,⟨⟨⟨Z184,Z4032,Z184,Z184⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,(R (R Z1365 u28 28) u155 155),Z2370,Z3294⟩,⟨(R u7 Z713 7),Z1604,Z2557,Z3601⟩,⟨Z901,Z1861,(R Z2748 u125 125),Z3950⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z546,Z1428,Z2404,Z3324⟩,⟨Z764,(R Z1654 u94 94),Z2606,Z3651⟩,⟨Z950,(R u101 Z1891 101),(R u120 Z2794 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1225,Z2222,Z3178⟩,⟨Z587,(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2439,Z3415⟩,⟨Z795,Z1730,Z2646,Z3749⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z1935 101),(R u120 Z2836 120),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z153,(R Z4016 u22 22),Z153,Z153⟩,Z1108,Z2029,(R u120 Z2910 120)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2332,(R (R Z3235 u64 64) u191 191)⟩,⟨Z687,Z1584,(R u57 Z2499 57),Z3503⟩,⟨Z879,Z1822,Z2689,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4038,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,Z1384,(R Z2377 u106 106),(R u120 Z3304 120)⟩,⟨(R u7 Z725 7),Z1620,(R (R Z2565 u58 58) u178 178),Z3608⟩,⟨(R Z916 u66 66),Z1868,(R (R Z2776 u22 22) u56 56),Z3954⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1209,(R (R Z2191 u44 44) u171 171),(R u121 Z3040 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1437,Z2411,Z3351⟩,⟨Z776,(R Z1658 u94 94),(R Z2616 u179 179),Z3666⟩,⟨Z961,(R u101 Z1901 101),Z2798,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4104,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1229,Z2267,(R (R Z3183 u58 58) u190 190)⟩,⟨Z592,(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨Z799,Z1737,Z2651,Z3754⟩,⟨Z1004,(R u101 Z1939 101),Z2843,Z3994⟩⟩⟩,⟨⟨⟨⟨Z157,Z4022,Z157,Z157⟩,(R Z1124 u94 94),Z2052,(R u57 Z2921 57)⟩,⟨⟨(R Z462 u14 14),Z4130,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1341,Z2343,(R Z3258 u125 125)⟩,⟨(R Z699 u94 94),Z1589,(R u121 (R u81 Z2523 81) 121),Z3545⟩,⟨(R (R Z887 u17 17) u22 22),(R (R Z1839 u44 44) u164 164),(R u37 Z2703 37),Z3940⟩⟩,⟨⟨⟨Z289,Z4042,Z289,Z289⟩,(R u71 Z1167 71),Z2122,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z519 u3 3),Z4152,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1390 u89 89),Z2382,(R Z3313 u124 124)⟩,⟨(R u71 Z740 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3632⟩,⟨Z935,(R u37 Z1875 37),(R u120 Z2783 120),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4078,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1215 120),Z2198,(R u57 Z3110 57)⟩,⟨Z573,(R Z1445 u124 124),Z2420,Z3382⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1678 1) 37),Z2633,Z3690⟩,⟨Z973,(R u37 Z1907 37),Z2817,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1256 u17 17) u29 29),Z2276,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z596,Z1560,Z2465,Z3470⟩,⟨Z803,(R (R (R Z1763 u66 66) u97 97) u106 106),(R u60 Z2661 60),Z3769⟩,⟨Z1019,Z1958,(R u120 Z2887 120),(R Z4000 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1785048 ok1785048)
