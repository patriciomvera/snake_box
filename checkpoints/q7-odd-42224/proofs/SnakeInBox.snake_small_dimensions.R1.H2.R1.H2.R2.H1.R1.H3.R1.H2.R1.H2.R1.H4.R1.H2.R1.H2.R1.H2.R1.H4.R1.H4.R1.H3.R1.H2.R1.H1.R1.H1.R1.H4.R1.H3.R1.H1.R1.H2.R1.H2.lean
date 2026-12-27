import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2425204 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1531963) (lf 811091) (lf 9518817198302440767492)) (node (lf 1946361877) (lf 1794243) (lf 3350935) (lf 1946361877)) (node (lf 6936696433977169445004) (lf 16846151899) (lf 3441023) (lf 6936696433977169445004)) (node (lf 101716168335497) (lf 130307497435301) (lf 139650191573046) (lf 101716168335497))) (node (node (lf 11074183301) (lf 4094009373) (lf 1859763) (lf 11074183301)) (node (lf 954848893111279748) (lf 1695943) (lf 3244315) (lf 954848893111279748)) (node (lf 18144022470681) (lf 139103322218709) (lf 15033491552) (lf 18144022470681)) (node (lf 1053937981860438178) (lf 9076870067985174806694) (lf 15436636262) (lf 1053937981860438178))) (node (node (lf 92918464454789) (lf 12685090977) (lf 16980599003) (lf 92918464454789)) (node (lf 1261021641035644936) (lf 1744981) (lf 3359035) (lf 1261021641035644936)) (node (lf 2886000675) (lf 105784551419033653416149022) (lf 102265050841116) (lf 2886000675)) (node (lf 16040452263) (lf 15906726117) (lf 15034081376) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 125908377182341) (lf 14093884496544365527102) (lf 927837191354318982)) (node (lf 120409073885339) (lf 9076798002144061571222) (lf 3514795) (lf 120409073885339)) (node (lf 56628540153895) (lf 123709622460577) (lf 102266124582956) (lf 56628540153895)) (node (lf 1499191) (lf 16040943847) (lf 125359358771296) (lf 1499191)))) (node (node (node (lf 1597573) (lf 102816351084699) (lf 2056437) (lf 1597573)) (node (lf 5704458261) (lf 14832771277) (lf 3178761) (lf 5704458261)) (node (lf 8117414157133615890572) (lf 9224371956933029675162) (lf 11543830572) (lf 8117414157133615890572)) (node (lf 92919873962120) (lf 1099004218327990436) (lf 123157785346106) (lf 92919873962120))) (node (node (lf 1105927) (lf 12685107357) (lf 16443547861) (lf 1105927)) (node (lf 47832447049751) (lf 15101206673) (lf 3457315) (lf 47832447049751)) (node (lf 10805829789) (lf 139103322218653) (lf 16912539772) (lf 10805829789)) (node (lf 1417261) (lf 827465) (lf 17047249022) (lf 1417261))) (node (node (lf 95117487743109) (lf 565315) (lf 17114816699) (lf 95117487743109)) (node (lf 101715631349911) (lf 119311307415701) (lf 3195211) (lf 101715631349911)) (node (lf 1351717) (lf 140202833862871) (lf 123155772080156) (lf 1351717)) (node (lf 483379) (lf 139104127639725) (lf 16913129596) (lf 483379))) (node (node (lf 9731940489) (lf 963883583311200390) (lf 140204511772910) (lf 9731940489)) (node (lf 837756402579759250) (lf 119311441764505) (lf 3285391) (lf 837756402579759250)) (node (lf 127004935774371) (lf 1013431976446263456) (lf 116559775957036) (lf 127004935774371)) (node (lf 1396146124410372118) (lf 16040911023) (lf 126459138850916) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 1126003273486450842) (lf 2056439) (lf 1597587)) (node (lf 117108525670547) (lf 13758931085) (lf 3244303) (lf 117108525670547)) (node (lf 4228112407) (lf 68725718556701) (lf 589831) (lf 4228112407)) (node (lf 25841543503907) (lf 7449927719) (lf 139650460008506) (lf 25841543503907))) (node (node (lf 581639) (lf 12684992669) (lf 16577781975) (lf 581639)) (node (lf 100615985488019) (lf 6107603027) (lf 3424565) (lf 100615985488019)) (node (lf 10805813401) (lf 139103053652125) (lf 10201137176) (lf 10805813401)) (node (lf 846771849111306380) (lf 109412288176133265261609002) (lf 15033172040) (lf 846771849111306380))) (node (node (lf 918828892453732493) (lf 1630403) (lf 14020088513050138345532) (lf 918828892453732493)) (node (lf 1269787) (lf 1761367) (lf 3391829) (lf 1269787)) (node (lf 125905424130211) (lf 9371950412022486253726) (lf 139648446742556) (lf 125905424130211)) (node (lf 12550856883) (lf 16980484301) (lf 126458065109076) (lf 12550856883))) (node (node (lf 1204243) (lf 876611) (lf 1040509) (lf 1204243)) (node (lf 85837127663781805736280084) (lf 1794139) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 127005338427555) (lf 15772459235) (lf 138550008840236) (lf 127005338427555)) (node (lf 9076626847213796245654) (lf 16040960209) (lf 139653412798566) (lf 9076626847213796245654)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 2056419) (lf 10000343173)) (node (lf 117108525670533) (lf 8707854109071898083468) (lf 3375385) (lf 117108525670533)) (node (lf 14966579355) (lf 139103053766869) (lf 14228185172) (lf 14966579355)) (node (lf 102815948431523) (lf 1108016365720846502) (lf 15033172035) (lf 102815948431523))) (node (node (lf 1630343) (lf 34638576148527) (lf 8523833403) (lf 1630343)) (node (lf 7895918115861830975622) (lf 14295916691) (lf 3359031) (lf 7895918115861830975622)) (node (lf 15100813465) (lf 9298154428528259072156) (lf 126454038577176) (lf 15100813465)) (node (lf 1062952877763625100) (lf 1941613) (lf 17046683720) (lf 1062952877763625100))) (node (node (lf 1302673) (lf 46734412161093) (lf 1139548160517701820) (lf 1302673)) (node (lf 102815008792731) (lf 1540282755446259734) (lf 3490135) (lf 102815008792731)) (node (lf 1026915284316102818) (lf 123710025212065) (lf 126455112319016) (lf 1026915284316102818)) (node (lf 12550824083) (lf 139104127590573) (lf 125358687682646) (lf 12550824083))) (node (node (lf 7748434236364146507923) (lf 1679555) (lf 3227907) (lf 7748434236364146507923)) (node (lf 121506840682651) (lf 14832853203) (lf 3416479) (lf 121506840682651)) (node (lf 8486322024707295297670) (lf 1876069) (lf 123157516910646) (lf 8486322024707295297670)) (node (lf 12416639129) (lf 1949904) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 1106053) (lf 94905178124558541550665770) (lf 679987) (lf 1106053)) (node (lf 46731190542357) (lf 1925339) (lf 3449251) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 14967070875) (lf 10201653272) (lf 8117288054694580748428)) (node (lf 101716168319113) (lf 1099008066820260036) (lf 13087752250) (lf 101716168319113))) (node (node (lf 13221666949) (lf 8389107757) (lf 9224480056518695862450) (lf 13221666949)) (node (lf 1237015) (lf 1827023) (lf 3490077) (lf 1237015)) (node (lf 18143888220177) (lf 123709890928797) (lf 15301927012) (lf 18143888220177)) (node (lf 1053944579064430763) (lf 843877) (lf 16912449603) (lf 1053944579064430763))) (node (node (lf 92919001391241) (lf 1540280) (lf 16980598971) (lf 92919001391241)) (node (lf 1261025489527685128) (lf 1531274456545771540) (lf 3391803) (lf 1261025489527685128)) (node (lf 87650737709102135901454371) (lf 123710025195735) (lf 13087506460) (lf 87650737709102135901454371)) (node (lf 130853629149350) (lf 16980484331) (lf 15301640271) (lf 130853629149350))) (node (node (lf 1187857) (lf 1026937276964839618) (lf 140204578824415) (lf 1187857)) (node (lf 120407194820755) (lf 9076798002144061472918) (lf 3228003) (lf 120407194820755)) (node (lf 30239724199971) (lf 1013431976714764496) (lf 13087637548) (lf 30239724199971)) (node (lf 34638307581975) (lf 17114718443) (lf 126458870415456) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 138001260044443) (lf 2007267) (lf 1204359)) (node (lf 5704491029) (lf 15906513101) (lf 3211529) (lf 5704491029)) (node (lf 2214846491) (lf 1810525) (lf 12214919222) (lf 2214846491)) (node (lf 101166412513416) (lf 9003074083391570215076) (lf 125356808634426) (lf 101166412513416))) (node (node (lf 73735) (lf 16980091067) (lf 17114783975) (lf 73735)) (node (lf 84023517546408279781031942) (lf 1008921229322190992) (lf 3309863) (lf 84023517546408279781031942)) (node (lf 123705863954589) (lf 139103053717709) (lf 17046683655) (lf 123705863954589)) (node (lf 103915460059301) (lf 827433) (lf 647240) (lf 103915460059301))) (node (node (lf 95118293049477) (lf 680003) (lf 16846250171) (lf 95118293049477)) (node (lf 7969714099905612644488) (lf 9003002018649834406084) (lf 3244363) (lf 7969714099905612644488)) (node (lf 3020202019) (lf 123710025162911) (lf 125354795368476) (lf 3020202019)) (node (lf 417827) (lf 16980484325) (lf 17046683727) (lf 417827))) (node (node (lf 14026940553) (lf 1035941177349128326) (lf 140204511772894) (lf 14026940553)) (node (lf 981871590655615122) (lf 123709622509721) (lf 3342703) (lf 981871590655615122)) (node (lf 100617059377319) (lf 1013430876934635680) (lf 123156845821996) (lf 100617059377319)) (node (lf 828762948696850582) (lf 17114718383) (lf 138553766936676) (lf 828762948696850582)))) (node (node (node (lf 1597603) (lf 1126003273486385306) (lf 2023651) (lf 1597603)) (node (lf 86321931657349) (lf 15906611405) (lf 3260687) (lf 86321931657349)) (node (lf 10805829783) (lf 123709890978005) (lf 1105992) (lf 10805829783)) (node (lf 32438747504683) (lf 6912794663) (lf 1597512) (lf 32438747504683))) (node (node (lf 1122439) (lf 16980091053) (lf 16577781943) (lf 1122439)) (node (lf 118208171532435) (lf 5704933395) (lf 3473717) (lf 118208171532435)) (node (lf 10805813393) (lf 9298167940976811344076) (lf 13892780056) (lf 10805813393)) (node (lf 1062952877763674276) (lf 16040960235) (lf 15301640264) (lf 1062952877763674276))) (node (node (lf 918828892453707908) (lf 1728707) (lf 1139548161054703836) (lf 918828892453707908)) (node (lf 10404368998033204142098) (lf 52232641470487) (lf 3424597) (lf 10404368998033204142098)) (node (lf 125905692598437) (lf 1843297) (lf 11274879016) (lf 125905692598437)) (node (lf 12282388643) (lf 16980484269) (lf 138552693194836) (lf 12282388643))) (node (node (lf 1812127763) (lf 876635) (lf 1040481) (lf 1812127763)) (node (lf 85837127663781805736230924) (lf 6376104027) (lf 3449251) (lf 85837127663781805736230924)) (node (lf 127005875298467) (lf 15369789603) (lf 139649520484396) (lf 127005875298467)) (node (lf 1107986675685179542) (lf 15973843152) (lf 139654889193596) (lf 1107986675685179542)))) (node (node (node (lf 11074084997) (lf 4094124077) (lf 2056403) (lf 11074084997)) (node (lf 702645114753925252) (lf 778319) (lf 3408153) (lf 702645114753925252)) (node (lf 14966579351) (lf 121510733455517) (lf 14362001415) (lf 14966579351)) (node (lf 129205167038635) (lf 1071983720075411622) (lf 15033983072) (lf 129205167038635))) (node (node (lf 1122313) (lf 34638576148511) (lf 8255266875) (lf 1122313)) (node (lf 7896026205551489900678) (lf 14698602707) (lf 3408183) (lf 7896026205551489900678)) (node (lf 15100813457) (lf 9298167940976408625308) (lf 138548666662936) (lf 15100813457)) (node (lf 3154468903) (lf 68726792478765) (lf 14228774996) (lf 3154468903))) (node (node (lf 1433745) (lf 55531042054213) (lf 1139544861982818492) (lf 1433745)) (node (lf 120407194837147) (lf 122610110881991) (lf 3277151) (lf 120407194837147)) (node (lf 1026915284114751620) (lf 123710025113761) (lf 138549740404776) (lf 1026915284114751620)) (node (lf 169328817618980) (lf 9298226494919463764140) (lf 126458199326806) (lf 169328817618980))) (node (node (lf 1220629) (lf 1794253) (lf 3252619) (lf 1220629)) (node (lf 121508719730843) (lf 16846135515) (lf 3441021) (lf 121508719730843)) (node (lf 1384489) (lf 6778806341) (lf 125356540198966) (lf 1384489)) (node (lf 101717107875993) (lf 1933520) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1204357) (lf 94905178124558541550665754) (lf 1666398938913718322) (lf 1204357)) (node (lf 1677893637) (lf 1053962173398220994) (lf 3514795) (lf 1677893637)) (node (lf 8117414157133615939732) (lf 14698569883) (lf 10470088732) (lf 8117414157133615939732)) (node (lf 828755251310133384) (lf 1099008066820260004) (lf 12482838586) (lf 828755251310133384))) (node (node (lf 13221798021) (lf 8389107741) (lf 16980549861) (lf 13221798021)) (node (lf 30238650343447) (lf 1958095) (lf 3178785) (lf 30238650343447)) (node (lf 53328528777241) (lf 139103322218701) (lf 15436144742) (lf 53328528777241)) (node (lf 1053944578930204834) (lf 843849) (lf 16913031292) (lf 1053944578930204834))) (node (node (lf 684626317392527492) (lf 1540256) (lf 17114816747) (lf 684626317392527492)) (node (lf 1261025489527668744) (lf 1531270608053633044) (lf 3277119) (lf 1261025489527668744)) (node (lf 11208532131) (lf 140202833862875) (lf 10469572636) (lf 11208532131)) (node (lf 1466419) (lf 15906726061) (lf 15302516836) (lf 1466419))) (node (node (lf 1140957193) (lf 954875284410613892) (lf 140204310388959) (lf 1140957193)) (node (lf 120409073901723) (lf 9076798001593970114710) (lf 3539307) (lf 120409073901723)) (node (lf 88859811084653856798556166) (lf 1013431976714764448) (lf 11543314476) (lf 88859811084653856798556166)) (node (lf 1396149973036711974) (lf 16040943791) (lf 138553498501216) (lf 1396149973036711974)))) (node (node (node (lf 1335431) (lf 846779546229620890) (lf 2007251) (lf 1335431)) (node (lf 86321931657363) (lf 14832738501) (lf 3162383) (lf 86321931657363)) (node (lf 2080595991) (lf 53332555767837) (lf 12483354682) (lf 2080595991)) (node (lf 101166412497032) (lf 1099008066820014244) (lf 126456320278586) (lf 101166412497032))) (node (node (lf 188423) (lf 103916399599773) (lf 17114783959) (lf 188423)) (node (lf 118207768879251) (lf 1728595) (lf 3375413) (lf 118207768879251)) (node (lf 10805829785) (lf 121510330736797) (lf 17046757502) (lf 10805829785)) (node (lf 95119232770189) (lf 598057) (lf 14227767368) (lf 95119232770189))) (node (node (lf 112711552966797) (lf 811075) (lf 16846119099) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 9003002018649834406036) (lf 3260747) (lf 7969822190145161576596)) (node (lf 3020234789) (lf 140202833862815) (lf 126454307012636) (lf 3020234789)) (node (lf 417811) (lf 15906676941) (lf 17047347326) (lf 417811))) (node (node (lf 14027071633) (lf 4899528713) (lf 140204511707358) (lf 14027071633)) (node (lf 981886983952621714) (lf 123709622493337) (lf 3482023) (lf 981886983952621714)) (node (lf 127005338443943) (lf 106993846205060452603936802) (lf 125355869110316) (lf 127005338443943)) (node (lf 1107986675685277862) (lf 140203773485287) (lf 139653278580836) (lf 1107986675685277862)))) (node (node (node (lf 873787397950718084) (lf 9224218816401005428890) (lf 2023635) (lf 873787397950718084)) (node (lf 117108525703317) (lf 14832738445) (lf 3326223) (lf 117108525703317)) (node (lf 14966595743) (lf 139103322218715) (lf 1105999) (lf 14966595743)) (node (lf 58827831877675) (lf 131407143297191) (lf 14228676692) (lf 58827831877675))) (node (node (lf 1237127) (lf 16980091037) (lf 16577650871) (lf 1237127)) (node (lf 118209782145171) (lf 14430150867) (lf 3506485) (lf 118209782145171)) (node (lf 15100813469) (lf 8265136760400524181660) (lf 123155503644696) (lf 15100813469)) (node (lf 1062944631225090188) (lf 16040943787) (lf 15435874376) (lf 1062944631225090188))) (node (node (lf 9961593105864873607174) (lf 1859779) (lf 1139548161054703804) (lf 9961593105864873607174)) (node (lf 10404369013426501148690) (lf 1540282755446358038) (lf 3490133) (lf 10404369013426501148690)) (node (lf 125905424130181) (lf 53332690051105) (lf 123156577386536) (lf 125905424130181)) (node (lf 12282388627) (lf 15906480301) (lf 139652204838996) (lf 12282388627))) (node (node (lf 10134659219) (lf 12175328519692063703106) (lf 1024097) (lf 10134659219)) (node (lf 88521223397525) (lf 6107586587) (lf 3187075) (lf 88521223397525)) (node (lf 127005875364007) (lf 15772475619) (lf 102266795671606) (lf 127005875364007)) (node (lf 1107986125593821334) (lf 1949932) (lf 1107986125593821334) (lf 1107986125593821334)))) (node (node (node (lf 13221568645) (lf 4094124061) (lf 2056371) (lf 13221568645)) (node (lf 954848893111279762) (lf 909391) (lf 3490073) (lf 954848893111279762)) (node (lf 999887088878043286) (lf 139103053766813) (lf 14362402902) (lf 999887088878043286)) (node (lf 102816082649251) (lf 1108012517094375590) (lf 15301640259) (lf 102816082649251))) (node (node (lf 40134926082057) (lf 69823216705591) (lf 17114833147) (lf 40134926082057)) (node (lf 1253401) (lf 14430134419) (lf 3424567) (lf 1253401)) (node (lf 8264866511433774596240) (lf 1826911) (lf 139648178307096) (lf 8264866511433774596240)) (node (lf 4228243495) (lf 68726792429613) (lf 14362992726) (lf 4228243495))) (node (node (lf 1302663) (lf 46734143692805) (lf 2089087) (lf 1302663)) (node (lf 102814874558611) (lf 9076798002144061571270) (lf 3293535) (lf 102814874558611)) (node (lf 1026915284316102788) (lf 123709890961617) (lf 139649252048936) (lf 1026915284316102788)) (node (lf 169328817618964) (lf 1957999) (lf 138552827412566) (lf 169328817618964))) (node (node (lf 1677893651) (lf 1925325) (lf 3285391) (lf 1677893651)) (node (lf 121506840682645) (lf 14832853147) (lf 3359103) (lf 121506840682645)) (node (lf 101716168335525) (lf 7315693637) (lf 126456051843126) (lf 101716168335525)) (node (lf 12416524441) (lf 1007699) (lf 12416524441) (lf 12416524441))))) (node (node (node (node (lf 1335429) (lf 94905178115550791936065562) (lf 2023669) (lf 1335429)) (node (lf 46730922074117) (lf 14027432133) (lf 3547567) (lf 46730922074117)) (node (lf 8117414157133615939724) (lf 16846119067) (lf 11275395112) (lf 8117414157133615939724)) (node (lf 101166412513444) (lf 1062975421309026468) (lf 13893058618) (lf 101166412513444))) (node (node (lf 7231862348606289805445) (lf 12685107373) (lf 16980549845) (lf 7231862348606289805445)) (node (lf 47832447000599) (lf 15101206733) (lf 3244321) (lf 47832447000599)) (node (lf 10625756950164884652048) (lf 123709890863261) (lf 16912449543) (lf 10625756950164884652048)) (node (lf 1053944579064422562) (lf 843817) (lf 17046683715) (lf 1053944579064422562))) (node (node (lf 756688309946753158) (lf 1507488) (lf 17114816731) (lf 756688309946753158)) (node (lf 88520954929289) (lf 1531274456545656852) (lf 3350935) (lf 88520954929289)) (node (lf 8338730055520019054755) (lf 123710025195679) (lf 13892812828) (lf 8338730055520019054755)) (node (lf 450611) (lf 139104127639781) (lf 16912449615) (lf 450611))) (node (node (lf 2214731785) (lf 1026932878448541828) (lf 1148555360443678942) (lf 2214731785)) (node (lf 120409073868947) (lf 123709622509781) (lf 3211631) (lf 120409073868947)) (node (lf 96218610196643) (lf 1013431976714698912) (lf 13892943916) (lf 96218610196643)) (node (lf 1396149973036711958) (lf 17114718439) (lf 139653010145376) (lf 1396149973036711958)))) (node (node (node (lf 1335443) (lf 1126003273486450858) (lf 2007219) (lf 1335443)) (node (lf 117108257235091) (lf 15906480325) (lf 3211535) (lf 117108257235091)) (node (lf 4228112411) (lf 51132995575837) (lf 1597575) (lf 4228112411)) (node (lf 1400875) (lf 1892455) (lf 138550948364346) (lf 1400875))) (node (node (lf 319495) (lf 139100906021021) (lf 17114783927) (lf 319495)) (node (lf 118208171548823) (lf 5839167571) (lf 3391797) (lf 118208171548823)) (node (lf 15100813471) (lf 139103053717661) (lf 13087473688) (lf 15100813471)) (node (lf 130303739125925) (lf 7181459499) (lf 14362001480) (lf 130303739125925))) (node (node (lf 918828891648401540) (lf 1614019) (lf 2072701) (lf 918828891648401540)) (node (lf 7969822190145161560200) (lf 9003002017000365523092) (lf 3342667) (lf 7969822190145161560200)) (node (lf 6778363941) (lf 140202699612375) (lf 138548935098396) (lf 6778363941)) (node (lf 3959873587) (lf 15906676909) (lf 125358553464916) (lf 3959873587))) (node (node (lf 936836693155217544) (lf 4899512329) (lf 140204243271902) (lf 936836693155217544)) (node (lf 1286173) (lf 119311374647448) (lf 3359091) (lf 1286173)) (node (lf 127005875314855) (lf 15504023779) (lf 126455380754476) (lf 127005875314855)) (node (lf 1107986675685277846) (lf 9372022478413690945710) (lf 138553901154406) (lf 1107986675685277846)))) (node (node (node (lf 4630585349) (lf 1126002723126591642) (lf 2023603) (lf 4630585349)) (node (lf 117108257235077) (lf 15906480269) (lf 3162391) (lf 117108257235077)) (node (lf 10671579287) (lf 123709890977949) (lf 1695879) (lf 10671579287)) (node (lf 102816082665643) (lf 1108016365720846534) (lf 14362894422) (lf 102816082665643))) (node (node (lf 1368199) (lf 1135011022429847708) (lf 8389615675) (lf 1368199)) (node (lf 6715326495144419672198) (lf 14698586323) (lf 3522869) (lf 6715326495144419672198)) (node (lf 10805780625) (lf 9298167940976811344028) (lf 125354526933016) (lf 10805780625)) (node (lf 1062952877763674252) (lf 9224444023324234498218) (lf 16912449608) (lf 1062952877763674252))) (node (node (lf 1187975) (lf 1613893) (lf 1139548161054572732) (lf 1187975)) (node (lf 87421711769747) (lf 1540278906820018198) (lf 3359063) (lf 87421711769747)) (node (lf 125905692565637) (lf 123710025212113) (lf 125355600674856) (lf 125905692565637)) (node (lf 12550824099) (lf 139104127590605) (lf 123159664394326) (lf 12550824099))) (node (node (lf 10403111059) (lf 1695949) (lf 3195139) (lf 10403111059)) (node (lf 88521223397517) (lf 14967087323) (lf 3219847) (lf 88521223397517)) (node (lf 6715398561535624495238) (lf 15504007331) (lf 12214403126) (lf 6715398561535624495238)) (node (lf 12416639145) (lf 15973843152) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 13221601413) (lf 8389107771) (lf 1859795) (lf 13221601413)) (node (lf 954846693886673028) (lf 1712335) (lf 3195163) (lf 954846693886673028)) (node (lf 1318945) (lf 123709890928845) (lf 15033171975) (lf 1318945)) (node (lf 837765199746654370) (lf 1108016365720617126) (lf 15302418532) (lf 837765199746654370))) (node (node (lf 79791760605864921497911300) (lf 11732696719070832476190) (lf 16980599019) (lf 79791760605864921497911300)) (node (lf 1261025489527685140) (lf 14698569875) (lf 3506487) (lf 1261025489527685140)) (node (lf 1335331) (lf 69825364418591) (lf 94568469331996) (lf 1335331)) (node (lf 16040452267) (lf 68726792233005) (lf 15033172047) (lf 16040452267))) (node (node (lf 1433735) (lf 125908377247941) (lf 8523604031) (lf 1433735)) (node (lf 120407060603027) (lf 8191327264458147414166) (lf 3318163) (lf 120407060603027)) (node (lf 1368103) (lf 123709890896033) (lf 100067101294636) (lf 1368103)) (node (lf 169328817504276) (lf 13503516619794991923246) (lf 139652339056726) (lf 169328817504276))) (node (node (lf 5704425491) (lf 1794255) (lf 3326211) (lf 5704425491)) (node (lf 121506572181645) (lf 14967070931) (lf 3383707) (lf 121506572181645)) (node (lf 92919941079177) (lf 134706081079461) (lf 138550679928886) (lf 92919941079177)) (node (lf 101717040758936) (lf 1007667) (lf 101717040758936) (lf 101717040758936))))))
set_option maxRecDepth 524288 in
private def p2425204 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x53c09e84d306660a54080864d036d134e17e84cf0202012c32044cf85f60bf410844c784ee09fc19944c5844e091225cc11f04890df6112808b038e077425884b509e6138427d84d505860b1c1fe837d08a111be1ac8615070f0fac1c6411b82a60dbc1c340fb823603ec2374495855e0b0a237c47508e2179c29e85b902720eb4262855c87670fe41fd829307660a121dfc131027204f219dc2f905ee0b7207dc0fb06760efa1dec3e7077a1972236c3e708560dbc1cc8681006e0944150865d054e1982201c38d06ae0fda1dfc3bf07ce0ffe1ff83ad074a15621ffc4ef0aa50efe1fc83bd86ae0e321afc139048d0cee07d811b067604e4262433b86760b0422783bd0a66140c29781a906bd0ef6299852f05ee0fec1fc829307c60a121afc35f071b11bc208846c86bf0fac30a824506be0c9e22485fb064e08da1afc61506d211ac21682ee86770a7c1af82a706ae131429785310bf611b41f383a50a7103ee23a80fa866f0a9414f83f8838b0e34205838682c30abc16b414f84f20a0419940fb823614d40e28555029a053c0fc85790ce612c427984fb0616113c160813d0262088c0b083bd01f617820b0c451086e1624088c229048903ee0e28555029e07e42bc81c7029a19cc25684ff09720cec0b081e90222113c160813d0262170429085bf0b32147c1dc83bf077603ec12282290b1208e419b806300aa125426384cf04ea0bc42c1433780c20fac1fb8289055503ee0e3816103d2028c160813d02620cdc08e80fb04890cde16082f70b0505860af8161066d0cee0f2854d02be0cde2f1842b07ce188a0e2c1fd029f113c160813d0262091a09ec33b04f60cda08dc0bd0112053c185822308ea11c42f385bd03ba077c30681c507fe100c0e38149029a162426985790aaa11241dc842f03ee090c235860903de091c114811b027916f618584710bce17042cd82c1089e12c425a84f309c213ec26a82c307fa0abc22885d7077210b42de83fb051217ec23383e70bc6176e1d285b08b7b0d3c2c1c6050665053e04482230616053c25884b509e6138427d84d505860ab41fe82af08a211c41dc83bd0b2e160c1858089096a138426a82c3055e177c25784f9055a0b1c24d85b9074a09bc2f880c10862028c1fd835d05c1165e2c1859707f610b414f82a706ba0b8416e803504a209ac2fd83e708cd165e2ec85970a3a16f413485af074a176c344c36f0d01160e1ab83fa829f088c18581dd03be18341ff8403038e05240a7814d09a60ee423883fb053e0d7c15383570b0616042ae81f7048d160e1da858308d51a1e28680608b07104c203842f070a15ea1dac4490b0617ea0d0c3b503411a16203840b02da0fa41cc4683814e0302340c42b07ce0e5a33fc3d108a507ce0fb81f28cfb077430d82c2818b031430e81dc8cf7071c0f44679843a077233bc089018919d620881ec8ce7071c2a5460d843e1832338c4030585134e22884d3058519be05381e68cdb1874062466b875216e2334c3ad0b71046608c80ec8ccf02d40f844cb899609d21aac355017d096e12d862c8ccb00f4062466381120b12324c43d0b7210f42d485cd0c92106420483a90bda0f5c1c1865f850e0fea266c3a50b710616063818488fb09d423e84cc8caf01340dc449d89c21272300c42508320dc430084528ca711d42f3464786de195a2a6c16103c90a363238455051a192226bc1f9048d057627f84d682b30564003815c8a97088c0ed44e985fa03aa262c1fd048d124e24984e909891526214815504c20e222a3c5050a86151c32985490a8a0e942a683a90a960dbc32f82a70cc21544238854f084a0f2c1fa83e10c020a1422084528cc30f9c21585fb072e119c1a482688cbf15141d2854d0752152c32e83fb0aa20f2c238854e8cbb0f9c1fc465b884a0f2c22943ed87da11a232cc34508cd195e0a883848ca7194c23a854e8cab106423446538ca611cc2a846538ca60f9c2a683a50a89194e1fa83cb0a960ea42a24639887a18e2323c45908ae0f0c1e886468ca310e410144d389f613cc269445b847a079a22cc4590812116a326c1970c99128e11e8204890b1214251464f869210b4235464d81b20182325c1990429192621f864788820a12322c43d0c87109c197823508ad06360c58145031919060ec81d7002918fe1b783828c7b0a3c14684528c7710f42294637879618da31cc3e708d118de21e842508a5059e0b381888c6b071c0f241f382d607ae0f5841703e518ce0b5818a8c630f4c22a449f89ee127a1ecc42507b21152317c30d058d16562ca80148c5b0abc162462b857201e2314c5830a1a005224bc4f5092d123e02a8275091e13dc2644627865e115a312c23d0aed13f627f84fc816f045c03b80b68c470dbc1cc44bd89e612f225bc327062e0a12243c487096d18861f883668c3f030430ec4af09f2126a30dc60f0969186604782b9059913be1d385b4880b13bc202461780aa00fc24684f509111856097813b00c1184e1e783848c23010c0c5460f890a1352306c1c903b9182e27f84b88c13063403583fa88f7000423cc47b08f1181e0e381dc8c0b0a241fd460389f21342300c315064a0a12241c00104ea11e427884ca8903120c258447f8002120423f45ff89f212ba2fec4750b6d17ee2228447050917e611885f7826a09122fac16f0315) (ReplayFast.packedGroup 6 0xf841d0450f83a60942286c1d50ccd14261b7815502a209441ce45058752161216ac2d50b1d140e215863889ff0dbc099c425070504a6099812887330f841ba8398825304a4030411b86de0f3c0a9811b070a06e400f842905220992146c42505190ed630a83eb07ee0d6c1c642d588e2164423a858909fe0d342c282d50cba14ca16ac5870a1a0aa41538061076a0fac234842b05a913fe2388591071a0f9c16a44f9814e071c044861f0961055e1e78383070a0fec0ab828704c90b761a482dd083611aa27bc66d03bd07d60e9843302e607d2050c0a1070513d615a82ca81430094132409d813a001405044f181120e7a276c125017d0a361e58455051a10641c144e786de0e72272c6490cb5138e0ec80dd0421138616684df8046099a26ec0810cf113660e981d5049d135e1188244847707040bb4055847608e402a410b821608120f3c1cf014a079a247c3e3088a119a124c02b0492123a0f3c23b03cd13562e4801300120044202445b8b76116a25bc43f08820bce1e585c507a2004c00484b6858b0f2c2b642c3839212c2125c2c305350926125824905890b0e15882f305851236246812688b7002422d44d3854e0fea015c02d00560302268c0a3018112660ae84988993020c18682c286ab029c15784ad096a057424e860f04f20d5416144c384660f4c22c44c18ace0f441b6c00906d912de00883b0896302240ee436d8022004c1b6445b8026116a257c25d058d0a3e1c48385051e09920f4c2a907f5032e0af81e90146032c0c080cc829f06640a7801289531024108439f838e0e7c0ee84918bfe12ea13fc44d061106fe13f82e1086206fa140c1d903ae0a020e5c1cb039a11ea23cc293051e0b3a23bc44d01ce0842224c44904210e7e0e381e687370e6c209839e81cf039c140445b80220f7a14ec22d053900562908014880b14a420243ef8a060fba1efc5190b290efe29283de876714141df43b18a460eca1bec52d07610db6284837c8543144c1b642858a2e0a12128c03904a109a61508268837f0a840df42858a1e0a12009c0130509002600482848023004414240158b360052202c5a500290fbe297801487bf168400a43bf8a8600521d9c59f00290ec62d4801486fb158c00a436d8b260052140c28100290946128801484a7094c00a424f849e005212ac25500290d6626f84dc849b13c4126400189ee00021a8c4f909850d0627084d8828713b40a1433989ca0ec2126c4e30499050e254814280ab124402a429d8502134a07ec29d01f90a36127828c866700ac30b432784aa1802155c1cf08b505960fb8632805f00bc0b2424d849a0db2152c29d07bd0a6e14d8340807f00ac01f40ab805a02aa132c24f04c901160198044808f00cc023429f853e0aaa05cc035017102ee01a80ba82ef00dc0bb4179806e05e2131c24f04c5099e127826685470a8c1a8426984a209a2135c2a507dd06fe128826a834306fc0d040b7806a02da16ac58d074a161214ac34906c909e615780a705a9000623b800084ef13fc260414786e6051a13ac4ff0809053e225820e827b034c0008479094103f613a83df099213dc27340fb81f603f409e814f0ace158c160844f08e215cc21784d106720a241d9414f829e091409a8332829f159c2b1844f08e211d42b9856b085e0c9c1be84b6827b03f40a7844f058209dc09e830b077e11c426a84f504f20d6425784d7085e0e3423584d1083a0ce42588293052a18540e081bf03da09040db44af83ee12bc217846b083a12c40f6816b0c2912be08f852d0a7a185404481f3095e028c27c849b017d09e612381f709ae10bc268844f05820ce4144827904ee0eca268c2fb05ee11aa257c4af09a213ce33881dc89af11c423644d584ee04f411381d1048a133c25886150672065c263c293052a06da258c035006e14b421781f4877f113c16083bf09ad11b6334855c829f17e40a7440388e214b21dec5870d0d0df61f18468829f0df407e823108e2113c16084c7029e091409981290ca6018421783eb08d217ec144829307ed0df623a852081fb03ec18580fd077a157c2b284030a7e0df4238856d0ae611b41d2856e880703f407d83bd0ace158c25b84710ae60f8c2018565078212961d4856c88df11c42b943bd81fa11c42fc846f0aee16041d283bd0af911be23784f5038e0c2c25285850a8a16e421b808b03ba12c425a84f309c213ec26a84510772022c185837d05860ab41578596894b0c2c25284f5038e0c2c28f83a50a8e0eb41d4808b077a07742ac85e9096a054c0e284e104ae13541634533874a163228fc3cf074a0ea41de85e889eb089410f854088df089c22782c104ee13d428985b908de091227ac227089e0b0413b830b094a11241228359025e11bc235800b082e133c0758210894b071c2a8822501160df40ee85ed096a0f3c27084d5074a0b1c1d685f104ae046c2ae40fd81f603f4199c4750ad503f6160844f08ea14842528535011203f42c4821f0b7a183207ec13d0462091409980fd06651296227813d04620efc122449387ce0fd2246c055091a13d425242e38862188a16fc3cf02a6071213fc2df082a0b8a13bc27704fe0ce211fc23f09260152277c3e70caa1a02199c13d0462131c19980f902520184109c197041b084c20e820c8667053c09e84d309de0a4c19944ef898e)) (q (ReplayFast.packedGroup 6 0xd5c1fc41e98a5e178c2da81e905a20d141da858d0782134a1dac3cd09a50b46310838c83d3083c2e8845d09ca17bc2da820f0ba214bc2f1852507520ffc2f483fb03d20fd42e482a70ace0f8c1f58413082a1504232858d00c21524184815101c60efa107c3b50c1217bc23885f1041e03ec160852f0bc614941e683c10b8a16341a2864f071a12bc16843b58c1217bc23885f101f60b0429785e30a4a0fec1fa82a707c617141da864f0b1a0d1416846098582083c29783590bc51816112831109e5139629785e30642139410744d3875217a21acc42507960c9c269420f86b217a20e8c1d1041d0126119804881eb03d4109452f86b214ba301c22b048506de0948213032e03dc0db455f856a0ba416642078392081a297c5e908e611d42f783cb084a0fd41fd85f109ca0f8c144858d0a5e0bdc2af80a086b30ea42da424b86b2092a300c0a5024202fa2afc4130abd053e173814e8bf7110421f858c8bf30c8423885ee8baf08b410981068b93102420c85c90b9b09ec13e85a08b93171423885f08b8b111c222858c895f0fac2bc41cd87820f34004407d80fa073208cc303023109d60e4843904e90e7e053839e85970a1400980090022093c12982ca84cf106c220843f059e11e4004826685b70b6c1344087810e12ba2e0c0e30239166e033848c807b053401e444b8896166a049c22b012516fe223865889ef066c0db4213845a084c094403d807a13da1d8c3bf07460ec2089c113017116f615c82b701d916ee1e683fa8b0f161c30345a184be16822d4c25f070515f62be860687930f0c1e4430186020a8a17fc2ff054515d60e381c90ae912661e182f285a30bbc1b240f1839219f2016c30d01e100ae168802d093200aa2d2c089096215f6053858688c7118c1fb456788d611a41a6857c84f30cf413c42918522159a269c4d3014302841c2454b88820c5432d41cb88f6072c0a5854a87df002c00183ee80e701f403980be8b430f341c1459b889a097a1cfc081073d151616682cb0a8a0244127455986e215620b9c36f09820e0c0b98025804a093a2a1c3a5074616ca002c27b0009107e214841e89bf0a241458458800b01640024435884e137a20fc4330b3506be06481ae87db10941f641d3882e107a007c1d3001d08be117854281d708b407540b5886a02d228dc3210a3502be21680ae825b10ac0964173886605ca2aac3cb0aa907360e681dc84b7181c30d825a8963071c258459f87ae0852271c01100120a82017c141005d0bd622684e281d703ac2258010856710941e583270705035617a82b301a9159e00f8264857b0f3c1fd40b5857a02d41704543863a159a03fc1cd00fd138627084f480ff01fc2a141d982a61502075c1d901ba03ac0084543856619f228dc3190b3d08ee0458606828b0e741cb81450475143e14b804e89e717fc30184f2892b11c42e94161861a022c24a40318a0a162a016c02d0062058428d408d812a02321f6c2c50796099401284c08127110c22a408d811a024c1ef43778c36077a0b9c37702e504de11983d8825b11141f640cf826e04b403040af888e0d3c2334043819a033c057804300c11086004801100260ec214ec29d0a8505ce0b9839c852b0b9c09a83230529107e210816f073a107c287459b86de15242cd84228b3f0cac2ca459b82de143c273459984be0e222cbc32b0632006a287c1d50a1d04260848103045203b22cac0110012004c00a4593875a0eac2d9425f84c2097c14280110026093a2c6c011002600241df458988ea17ca150c013054115f61f5806082ef05140bb433782a60dbc30940c9866e032208bc337022d0ed619b83b482530cdc094428d866e0a32004c3370011004619b801080270cdc0094327866e0c9a2bcc3370c29018619b8060898f15cc11185f28203040408482fd01d906c602681b1098e0084084454f845e15f22a2c2cb00460b3226fc2cb059a18f426f41878a12061a23fc06b03150dd61ba844b0a890f562e9854f065a0c6c26a42dd8442181a0f2c07d010a11fa0ccc1cf03c9053e21682dc819303241168199029e07d61ea81b6819308b40cc814f036e00340038579078a004a007c43302e6003c0fa81ed019202e22c3c61d017d160e1a48268829f00340038579045a01340a7457d8886109c31341e5847a07922bcc22d01c21134140864a8adf0fe414583f48ad711c42bf456781c2041a2b1c3e30719157e20c846a8ab30f041c24555879a0f0426a454d86920bac1b2454583360f141f083b68a87038413f452f8c92109c18c845288ef002c23b450d806e00e41cd41d783ee090a0a7c1d7029d045e214811689ff07dc29744ef885613ba26ec1c909b913061b7838487930f4c260436d886a1432162c3cb09fd0a661e982c4842b159c1b641af845a0424082804b01ba0df200dc5cd0012006a0d5c2f7054503ae0cd821480930f2422a401b8b9a004c008837c800b01240028025003606ac0d7821100de0a6407c80ea88ef0764007800508ed15062098407070914e60b7843309cd14d60e881ec8a670f1c22a452f82ca05ac297801b030d09a601c82688a5f016c02281648a3f099c167451984fa146208bc54904c2045c1b8832d0636002220fc1870036062a08bc5490132107c167407780ee045a28cc2830669145e1f58468822f045c05c43a186ea) (ReplayFast.packedGroup 6 0xda21dac4290ab216621bbc31f0626006a046c05f01190dd609d824486ab015c1ba41e783920774256860b03ce0d5433785a509f208e403383b482671094099838504ae05241bb82c684d709ac241423f84d608fa02ac26b00a90ed6135848c849309ac124438b84d611f21bcc26b09950cce1358332804b00941bc84190cbe04ca1b6c35f00ba0db4134422d80ba0ca2012c379045a110421f8419084a0044009802507050de6220843f06f20bca116c441087e10642128379076a00440098009045a0bcc1c543b5883210941eb8384860f0f2c22c4305860a0c1c21143b3825e0182135c26b0b550ec615a84e087430d940368362873b10b41a4848e86d70c8422b411586c60d8408a813b06d3018404983f886a708941d0418583fa061219ac35306690a7e1a9829e866f0da419b436786ce0cda1b2c365066d0d8e1b1833686c30dac19b413b82760cda095c12b066d04be097833686870d0c19b4317862e0cda18ac315066d0c4e1898336827304e419b42e785ce0cda175c2eb066d0d761ae833686b70d8419b42a985520cda1acc35b066d0d5e1ab833686970d2c19b434d869a0cda1a3c347066d0d161a2833686930d2419b42a7854e0cda18fc31f066d0c96192833686470c8c19b42ed85da0cda190c321066d04d609a8336856708ac122426b87620cdc1ce82b30b9600a4135858307190ace1ce83b1066e11c41d485c70b860acc2a581f104be0d621d8c4730b960e7423a819f0b8d0e761d285aa830b033c0b5818503e50e6601c8534866f176c19b839900520e3c0968447073905c6014812d02e10e8604583110cf90e762b785948737145c030439988e2179a0b8c1710ade0f6a1bac02908cd0cde2f2833707320c64220865b06e90e662f28337084e0e6420c843f0b2a16841ba4399884e0e642f083a303e2146c33f859487330f2c32d83f50a36176c02f439783ee180a1cac0cf048d0e3e02b802908d107c61e181d380be0fd2005c05d0072074c00581f1007613421bac3750bc10cde2f285b1074a0ea42f0817987960cdc32f817886eb0ea42d8436f884a14ca07ac0a70555000e00180f4836f000c0db429d8006175a109c0030425009600180248503000c2a24173800605ca12ac0030539033e00180ce8087000c0214129800604a2129c00309b1039e00180e6849f000c140422d8006093a105c00304a908260018252837f000c0df40618006018207cc235065e190c25b8458800b000c11682890526012c06c80f9036206e40cb820b0412001403042e3810213b20f4c2e303d105ce0b981e886bf14e40f44145828a07a219bc3ed03d10ca631181e883a7074c0f44327866e07a2096c12d03d10b4631f81e8858b107c0f4400f801e07a20c3c18703d10a561ba81e8851b139c0f442858a1207a208dc11b03d109ae27781e884b70e640f44233898207a20cfc50303d105e616281e882eb1a240f44171892607a20b7c68503d105b61c783fe82d31a040f4415b8c8e07a20a7c17103d104460ba81e8821305b40f44101872a07a204fc16903d1024e1f481e880bf0f840f4405d82de07a202bc42b03d1012621881e8807310cc0f44037871e05e201ac39b03d100ce1cb81e880530f9c0f4401586de07a2006c38f04d5002e2fa81e880070054294800300160034238837d007200d434481e9074a144a00ac029002a10fc1e1810908a500a601485210642005421f8039006e0034001800b022208cc1df83d907420ec2014c015087e00a402f800d0006002c1a984730a320df421383c307c60124049819f076e0dc401a401582b60a1400a83d3079600cc2914035801a000c005809e802b003400580030202053c1ef82f7062a0054239837d006a0bec02e802909d20c2c1d9835f00be015c0e3808b0cfa086410e8455077a103c224415b82020a2414983fa829f0c641da4101820214b42398521098604240a780330a460f2c2a583270b51053e261811180660d642914033806e00cc006800306f20eac0ad81890a0d0426001800b001a00e401b840b080e10941ce83b0820318dc16840ed880e11a2014c00d0006002c014801508ea14a411a847306fa0a3404fc3b107ce1432046c3c107e500a60148003065214a4006800b064603ec1ef40298bee08a410c813501da01ec1a980ef06be00e40068003001618a40e782350a5211c41be8607095a12d4305849d011a0fbc04f81e7029e0a5428e8239014e00a2046c35f026a03b403d8039001a02342a6851d0a26096c1d285230d121492076c0ed050609f402e80570006002c26b804f021103b626b811100ba015c001800b01da14a411a84590a1e0402076c00d0006002c088847106fa03b4142851308220e940f4441188560f9c2df40ed8016017413d82a701da040c14b83fa8053145401480bf0b360302201c21d047500d601c8035055a0abc28e842d05c90efe20884070c610ed6195828486bf142c01b803306be141c0fb818a86bf0eb428942d18a460ea428942958c1619bc28e8295080507a61ff81e903fa14bc1af85e2841f07f430141e985a207a42f8820f0ba214bc2fc85e285a307a42f8852f0bc6083c2e885b5075211c42f485ef0852196c2a583cb064e17ec21f85a083d314bc2f1852505a207a42bc83eb071a0d6c1fc42d18a5e178c10785d1063e0c4c2c683e30ac6))) (q (q (ReplayFast.packedGroup 6 0x3e40eb40698b7200142c8800d0baa022425a849d0c1e19dc1d2826f02f20b1c2f983110351001600685d501120b0c25a849d017e028c30781c9018a00ec0d085b9074a09bc0bc801900d2198c16385f300920ab418583110aa200f40b3806105520234002836682cf01240d0834b06ce0b94061810107ea0f0400d80db0239030e024801503d2062412d83f1050a006c05080df08120c2201ec09302120ca2006c5b90cd617b40cb803d0b220eb40e4855d034200340ee84b5093a02fc1d280a3003201a417382b500920ef40df82a906960d0c030801b0212096a034c5df04d215f41af8580801b16e41d6855d034210a405e807b010215441918135022e06f42ef81670206013c02d8059055201a41b383fb07f20cf417f830107820b3c0068381058a06242c0815f014e19ec25f849d0682030c0d9c26d05b1068615385ba82cf045c0b380db01ae0df41b981510769059e2148323037a045c09a85bd059e05d418180df07b60df4154815100c201140b341758546097c1b383c105520efa01ec1b302ea065c33585ed085216e401e855d07ea0e9400a815b05a2017c2a481a10896097c073824f042d05d60cb866b0bda16e405e83cd07820ddc00d81b302ea085401e855c842b07dc27f80ce82eb02f42c081750afa177a026c60703be16040a6855d074a01320d9c08103530f942a841978cd617b40c684290b7202bc2f981f50aa2020410a860d03be16440a481a907d203e40cb81b2842b12d424e8665074a07ec2ae41f5826a07d2109c08906220894163861b096106d604481e6834f037c081413781020f5a003c007034e06d2057c137015d07660ec80ae8007000c057420d852a02ba08dc11b015d082615e80ae840f0b7c05741fb864e02ba0abc157015d07d626b80ae83d7130c05741a9898a02ba0d0c1a90341014e0d4805280a306a4028404f8352013a0d1c1a9034506d60da80ae82b306a40ac41a5835206920d9c1b3015d078e0d48236839f0f14057414187a602ba07ec231015d02a613b860b087208f40cc82ab023209d40dd814101520dec1d780fc83730bac1b24137804a04da0cbc197015d06be1e5838281d30d0c1b240b586860aec05a830906ca04bc07441ad835a0f9c29b83a90a6106b60cd8531064205e41d4853683370e9429840ed81da18ea0cac3cd050d06361e780ae830b08e40b1863482cb109c190851e82a711c42f540fd89fa0de407e838b049a118426d827505a60a6a09ec25b00be012413480348267004c004801104a101ae0a980ae806f0a7c23f805b00d6063401b412d83fa0f6208cc1cf047a194202ec36d00ba061a07fc32b0cfd03e611380ae8063137401840dd846a046407c86450b7211cc09a80d90a9e03fc20d843f0882026404880dd054104662d680f981f208d4096831d0662116c08c843f06dd04b611a830702330ea42e7410f839209cc0ca843b040e080c087813c81ff109c197830708b2099c32140f9875203e206ec32f08b2109c26f8479052e0d9c0488119020d02be05780dd030a1592057c0af0ae1037629f8565015e15c406e842509490376057857101fe08742b08443043206bc06e40ff833605942b283a90ada10940cd812d0ad20f9c23980ff06160c9418a82990a7e08540458132833715cc05781ad0ae106160dc84a4825b078c2b9819b030a04b42b841e388e215c40c2c56507520e942b6802507ce07c418c8184837b0ad417382cc8373109407f41b7802a0e220bac2b705ce0d0c0df80b704fd04b623a838f025a111c0db8214815f11d4057846e82e309e403340af815e113c2b28269074a05d40b840af873a15941d28029015e15bc10a41b7863e0a9c0d88463079a06bc2b641b1870e0fa41b341af875215920d6c19f03370e942b24185884e0f2410a832b08a505fe17384f482cb11c42b840ff804a08d422a8457063a0f1c2cf40f78632110415b8434819f033c1d98246819f04ec12340c7819e07ec07b80c7048d033e0b280cf01fd04a623983d881ef03dc0fd817f03d503fe0fd8246812f174c04b840481ef07ec0c2824681d70ae410440dd8532115206cc42706d503260af83dd072207a2033c2ef06c901360fb805d0731012e0f181bd0102181c25a849d0c0203042c38067047d0086227821f044a131c2c880030aa1006609d812f00c2024c084803503d209a2002c3430035000e11380c9000609f414180eb06fa012c1e284f68007089c00280f70006006400d844d01c20a74025824f04210066064804d020e037406c837d004206c400c81b9032e0a2c037806081ef001411381af042604a407b80e1032e07d400d4005800a084c0cd829300360be417b8255000a084c07f822e8337089c0cd8005044e08340d681b6800b0384002801a836f089c0db822e800b032406e800506f9066e0648657037206cc025819b06fa0bd400d432d8c9216e41f7823508aa109419643ef8b720f2c196c3a90bd908be14e822f00360cb419883ee845f08bc18d83ef8be603ec2ea418b8212062a099c37102650e0e213832108a50a1e1c1828707e50d561a2835487db09a401943e9825e04ec03043e7804a196a1f2c22907c304d412243df86b6091a1edc135062e0d9a1ecc139048d0f5e112857c845b00e411643bf80c20f941fa43bd86c202341bb43b788e219a21b4c13b025e) (ReplayFast.packedGroup 6 0x9c004831503d60f9c1418045023e04bc1f482410042150c0078093022206940e14021804e00fc000801b035a002418a80210a8e02041f38543006215d425680c50c1600ec02d83ab0752062c2a94045804e09a4029801b05de002418a83e706c2019c12383f1068e01842a18035021204440ff40278042151c01f8001003606b40048441062a0f9c1a182bb061203440318027016e06fc1ad82b3048a086403240278042002413d831503d6018c1548051057611041a1830907ce014c131801b013a011411580e503a20e5c030819d02b2011c01380e6808b018c0048315088200841f380b507be07dc0224065806215d4256827700ca162c2bd84390945019628283a908721894102406380120c54029801b00460f9c2a18368804308d41f0401b8272006c11a82448037151c004831507ce00fc000801b0b26008200dc009062a07ac01f801b05d6014c1f382f10002173c2d985d900c6162c10783ad0aad018e157808b0b3a08840e480f103ba0eb418784ad096a155c30780c70c5a0e94054857a8037002418a83e70272006c1b2834706c20aa40308269007e000403185b3075a0e942ab8093021200d2031c3ab0041014e004831507ce014c17680f680a7014c2138009062a0f9c13d82e70761014e0d68009062a0f9c220803f0002036411586430a8e00c404084ad096a182c24e854300a6002c02d8505075215dc07a85ae80b7162c2ec80f50af501560898077057e0c22029c32107ce01162c985530752155a004c05306420f9c2a1805306420f9c16080dd03e2016c1fd8383054e106c0048011008a026c0b2405380a607c402d805303e20fec0bc82a700aa1082029c3a5074612641fd85b3054e138c1e1827d06e21094050404d881e1074229404586420bb421382ca807f00fc0268045068a016a022c053008a06c202dc3d105e601561d484e280a701341e8803f062a0bcc00980090022082c12883a302d101361fd803f054e067c0268315009f0e94271404d855210f431d8045080e0d341cd4045887a11ac1c6840707e218ea01fc3e3071a0f8c1e183f7078610f41ab80ec805b0d54000402180420ea42a9402183fa04a200fc36103560cda00ec0950a8d005e07e85468003005c000401b862a03a200bc46d025a11d42f9866b0bda0f9c1e581fd07f60fd4144801703fa184414f401783820e52006c3230a8d0006000853c800b04d42a34003881e12a2000c001000a1622000c00d017a00042c0802d000a0132000c0050be600041db855c800316e41d280050be6000c2ea801b0aa207d408b802103c2005c000811f0b4e14ac05e801d00c6016c02c82a906c20d9c04682e705b60a8c2ef83e501760c0c05385910346007c1be8151013e051c20b828c803f10dc0e38071012218ac20b828d02be19ec25d85ff06a2181c04281cb094e01540858126803b045c0d08429008a013c00f837d01d60a04048801d05ce0b3c08180d702e9007e0a8809f0311007604881a6803700142f98021034202f400185d50b7210a400b8001023e14ac07780810c0e12b425a860b093a0e9400a81fb0a92014c00e83c1003600fc00f838102fe177c053839f0cf6012c122820103c500fe00185d5002e000408f82a906c201bc173803b0d06177a00fc0450312057c084809f0cf601841be80a3068e170200ec0150a9210a40fd81a102b60fd41fd837d01d6017c04982a900220184071834704fe078c1224003800a17cc00085a70a56000c090812301060c442dc80210c0a01fc24d83ad074a15740058581038e12c41098353096a12cc240825704ba09641fe84010562183c27d820708a20ee41dd81c504d609240a4819102c6050a001c5b90aa20b0400b80050be6000408f80bd0112000c25684b50c16057424e8669074a157400f840d02de06840058581048e00fc154801d02e2177a01fc08d0046006a00ec1a100c20d2c1b3803f008a060c0c0801d038a0fc40f4403f86960d9c0b380c30146057c33d400b83ee002a001c0210c0e000c2c0802d842a157200fc2c1002a007c0d080a0803f0b0400a81570aa2022400285f30042005c000811f0a5602f41e683c10036007c334855d02a205541be82bf01be008c15483f1008a013c11681070206160411480750b22079c2ef804902ce00b2011c36106ce0d0c177401f879a0f0400d82c1002a005c000811f017a0a3c0db8023003e040c18180db07b6019c33482a900921574016c03d00c1005e00285f301f617541bb85b907820e940e94005800a19ac2f685b9074a05e2002c001065a15440928649035e0032000c001043200842f9832d0aa2088410e80af028207ac2c885ed002e001418a801b07460832002c001043200842f9832d0aa208840a081eb0c9211542138017000a0cd200bc4df07f5001600080210be60cb42a8821d0b22192410c82210282115420784cf03d500060028589065a154404086690aba00142d3852b017e12b425a80690c161274242860f0baa0b8c33b802d099218bc186816100e60434137801701e6019401f83330916122424f8001092e03540c280aa817f020426e86070b220e5c2c040698c9219ac2f6865b0b2e13340f8400383be18340014005800a11b2026c3b70be5000e0a680030b210016002800d8cd617b2002c00d0baa022400285910b7201a4258804d0b02)) (q (ReplayFast.packedGroup 6 0x602080d70002002623885b700720eb42ad40018022000406b85a280030044004804300ae0054014806501b60fd4000803301be0234134400981aa0022008c4710081003e046800080130b04007847108e600fc0048011011e025c05c802c802300240a4857f038e004411081db095a182c021804702720bb42bf80150026037c26a8031027a032c0bb4011802a010c00e80d1001a033c20a807e801304e4176801500860b0407680f30016011c08a861900120d9415483f1012e0d1c1348061029e00d2007c4710afe071c29d803f002a004c00d814900aa088423981db003e12b425a83ad02ba12742ad80670032177402482e7007a004408a83650552003a02ac015002611cc02a82190436163c12181ff02fa02fc05c813d080a11dc26a40558a76003400f81490afe071c02183ad03b6156c25680b90c16021c07481bd0bb9006e238857f0a7600fc00a804301da03cc2db801b044211cc04083ad00160b742ad84ad096a00640ae849d00ce01542ee40678102029c1cf868308be06ca00dc043002a02ec05b80f30036086410d858f01d6093c0578210803715fc00a80f3008616dc239800501220b041ea82f10a76071c29383ad0ab602f42ee80e9097612f42ff83510a02181c03e81db00f602140a581e508f613ac250801b0b1e10e411e8119040a019c0c980d3054a0cfc230401b856e02d4057801b04fd03a607a804d05a902f602482e7068600f405e405585ce03a201fc04301ee11cc01f401380aa004a01ec03d002503ee0d0801280d701ac009405b80b6004a032c065002503de0fd8012819303240094025804a004a00cc019002503ce1da801281e307a40094015802a004a077c11b002503b6119801281d7112c00940e78412004a070c20700250286050801281bf155400940d98a82004a066c2850025031e0ab801281830f9c00940bf8a92004a05dc389002502e60a88012816f098400940ad870a004a04fc1c50025026e0c6801281330f2c009405d884a004a021c429002500e6009803903ee017200ec013002a152421480d1003a10540758269013e0a3200ec01300920ba40fe801d016e033402180ad0212061a048c559002500fe009818d007e0fd2020c013002a01540204087812202642024083839e074a039c4b9026d004e04d84710025006e00d8303017d01be0378073010d00ee03b83f4802700ec0418012815714c42bb808105b9028e32480df00ee07e41ca409d81560c22034c005048d013e037804e8057022401581b480a706b429d405183ee091c0fb80c700d204bc1f4816b03e607b402881d501ba014c05c403b8076026e2a18078810f023405440838a86035a03fc269028901e6014856f0083015c01480db0081013e02980a8808300a404d402d8ab60eb42db40118626135402f801080270ea42db401187ea002e001800b00221554070401188e20042005c01108e2002c00185b7075a04b42ad400b81760c4c17c82fd05f60bdc17880110616000c24a84710a4e168c2db80e10a7602740c680e30106088400a802100fe13cc2ad849b0032002c2b581c7047619f425a848707fa1004157860f0bba0b1c043804904ae0964137803d0182028c17282e106ba0fe41ee8101002600b420781b702aa093c0618374805b0ee4211807906fe06240208251027e051c135818f0671004e08e806080230a4c06c83c101ce03b40e680130022082c016804f01b103b607382f70129039e06c83c10526000c01480e301f60e942d6831309c5038e1d285b681b30a4c2a1802901b60362038c07300e2138a070c5b7075217aa06fc0690135013e1e08293009d036602b800106ae0fe2016c0db005a015c06c40dd80d202a206dc057083201cc03880d9826600ca06bc0d50052015c324809a81ab11cc00140d185da007400682cc819f00742af40bd86ca0e8405e8060818b03bc19a40c381de078a04ec0ef013902fe0828546817b04ac2a340bb862e151a04cc0990a8d02de0988546816b08a42a340b1846a151a048c0910a8d02be07085468157036c2a3400188ce0002054c46b0001026e2348000812b0e340004093869a0002046c34f000101de1f5800080eb0f8c00040298052000202bc057000101ce223800080e31114000406f885a0002034c42f0001019e138810e80cb00540ca4063884e03fa02dc18d03b100be0dd802e80b30d14000405588521732029c3490001014620e8674809b0f942a3403b88e600ea023c2b705da0c4c166404583321244201403f88520b4413080150126017c1f4825f056e0c4c1fd82a900c20d1c1b282ed05ce0b24134803f0072094c0b980b1060a01e201fc1ff019d00ee0018152804f0c742a34021875a007e00185b680370c6c2a3400f86960182004c3430371000e00d800908820c5402983e7004e0bbc134800f0456116422b840b080e000c181802106c5003e00f802704d200242208315001e115c205840700760fa401f8093006500fe004831507ce150a01dc009062a110400f800f08ae101c2058459004e09a4029801b05de0f9c1b0802187e2150c019401f80a6006c01382ef007e0164154813b003d003e01380530036002418a83e7001e0084033834700c2150c018c09307e9008610c811f07d20904010800908820c542298407009a009c00d81ef00aa0d641fd400f8432) (q (ReplayFast.packedGroup 4 0x11cc00580a3001e002c004816d0001002e000800f08e60094060801301ba0bdc0b680c10132004400583fb05120312009c00f08e60004012805d01321154060801107f60fd4144807500260e942bb40138002066c0008219010204942be83a509c601bc2d7400f80020e942fe400983fa0022005c1f7004a026403183fb053e01b412340098002026406083fb051200da003c03b00c1000606b80790012003c0018079001e000423880210ab500060008013001e11c42e9857f011616dc003822105ba12b425a815d093a183c00c812d00a6019c2ee8049007a005400580df00460d0c15d82a907e20184078801702be1134022858e802b012401e80fb003200042e9801507f60fd405082a900be1024206806109aa0d2c00b830b06ba0cec16382e10202095c05980cd013d005e18480e501860912003c06b0002005406380fb0136038404180ef02de0a4413280f9000d004e03c801308e200b2009c079001e004c0fe80688027004c0bd8001001e15d423885d300a615fc2c78089047a10e400b821b096200ac27884ad096a1774052860b04ee13f43078199040600bc06484ab0496118200bc01701dd004e007804c8023009402e844f0162115c22a802701bd003e239800f00ae005401483ec801f015c23a80290ade0fd406d800f01bd) (ReplayFast.packedGroup 3 0x12000c000812d02d9000e0008009000600041d3800102da002c00480510002001c1d28009001603ec29885110aee01c400280ab095a182c006804f0b5d0036111844f014e01cc1cf867b01860804025400581f60014026858500e21444111804f0b5e029c0da85ad0086003400884ad0ce605240074011800201c402785af0c16057433d839305ae0b64156833d012a0d9c03a80770552138c04e8060801f02442718059012a02a41b383f101b1001e00080090016001c1d28552800f026c073805b00d60aa400380930152106420480ac8017002423880010007000c0714009801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425204 : (runProg 5 (evenMask 217) (s2425204,get4 s2425204 0) p2425204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h26 h28 h44 h52 h58 h59 h60 h64 h88 h90 h95 h96 h100 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425204 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1447,(R u57 Z2926 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R u26 Z452 26),(R u101 Z1898 101),Z3328,(R u26 Z452 26)⟩,⟨Z699,(R u101 Z2316 101),Z3883,Z699⟩,⟨Z1004,Z2586,Z4049,Z1004⟩⟩,⟨⟨(R u65 Z69 65),(R u26 Z1517 26),(R u121 Z2943 121),(R u65 Z69 65)⟩,⟨(R Z492 u90 90),(R u101 (R u71 Z1997 71) 101),Z3445,(R Z492 u90 90)⟩,⟨Z759,Z2367,Z3926,Z759⟩,⟨(R Z1072 u69 69),Z2646,Z4094,(R Z1072 u69 69)⟩⟩,⟨⟨Z179,(R u96 Z1644 96),(R u121 Z3137 121),Z179⟩,⟨(R (R Z570 u28 28) u44 44),Z2117,Z3589,(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z823 1),Z2404,Z3964,(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),(R u120 Z2780 120),Z4119,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1758,(R Z3237 u59 59),(R u71 (R Z333 u69 69) 71)⟩,⟨Z635,Z2219,Z3763,Z635⟩,⟨Z926,Z2479,Z4001,Z926⟩,⟨Z1341,(R u120 Z2833 120),Z4147,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1490,(R u121 Z2931 121),(R u65 Z23 65)⟩,⟨(R u26 Z456 26),(R u101 Z1933 101),Z3351,(R u26 Z456 26)⟩,⟨Z704,Z2325,Z3902,Z704⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z2591 u116 116),Z4058,(R (R Z1019 u88 88) u116 116)⟩⟩,⟨⟨Z88,(R u96 Z1529 96),(R u121 Z2980 121),Z88⟩,⟨Z512,(R u120 Z2057 120),Z3483,Z512⟩,⟨(R u96 Z787 96),Z2371,Z3936,(R u96 Z787 96)⟩,⟨Z1076,(R u60 (R u52 Z2661 52) 60),Z4102,Z1076⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1666 1) 37),(R u121 Z3144 121),Z285⟩,⟨Z578,Z2158,Z3663,Z578⟩,⟨Z864,Z2414,Z3973,Z864⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2788,Z4129,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1813 u100 100),(R (R Z3259 u95 95) u128 128),(R u71 Z361 71)⟩,⟨(R Z646 u69 69),Z2253,Z3823,(R Z646 u69 69)⟩,⟨Z947,(R Z2486 u128 128),Z4008,Z947⟩,⟨(R (R Z1365 u28 28) u59 59),(R u120 Z2839 120),Z4153,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1496 u95 95),(R u121 Z2935 121),(R u65 Z32 65)⟩,⟨Z473,(R u101 Z1938 101),Z3385,Z473⟩,⟨(R u7 Z722 7),Z2348,(R Z3915 u100 100),(R u7 Z722 7)⟩,⟨Z1024,(R u52 Z2601 52),Z4064,Z1024⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1540 96),(R u121 Z3039 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z531,(R u57 Z2070 57),Z3566,Z531⟩,⟨(R u96 Z796 96),Z2375,(R Z3948 u100 100),(R u96 Z796 96)⟩,⟨(R Z1123 u88 88),Z2722,(R Z4107 u100 100),(R Z1123 u88 88)⟩⟩,⟨⟨(R Z297 u69 69),(R u101 (R u65 Z1698 65) 101),(R Z3183 u58 58),(R Z297 u69 69)⟩,⟨Z599,Z2170,Z3708,Z599⟩,⟨Z894,Z2434,Z3979,Z894⟩,⟨(R u121 Z1274 121),(R u120 Z2793 120),Z4135,(R u121 Z1274 121)⟩⟩,⟨⟨Z387,(R u37 Z1883 37),(R u64 (R u60 Z3265 60) 64),Z387⟩,⟨Z675,Z2276,Z3854,Z675⟩,⟨Z956,(R u121 Z2519 121),Z4015,Z956⟩,⟨Z1391,(R u120 Z2888 120),Z4161,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,(R u121 Z2939 121),(R u65 Z63 65)⟩,⟨Z484,Z1957,Z3432,Z484⟩,⟨(R u71 Z746 71),Z2361,Z3922,(R u71 Z746 71)⟩,⟨Z1054,(R Z2642 u116 116),Z4089,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1564,(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71)⟩,⟨Z541,(R u121 Z2100 121),Z3572,Z541⟩,⟨(R u96 Z803 96),Z2380,Z3955,(R u96 Z803 96)⟩,⟨(R Z1128 u88 88),Z2753,(R Z4113 u100 100),(R Z1128 u88 88)⟩⟩,⟨⟨(R u71 Z320 71),Z1723,(R Z3208 u128 128),(R u71 Z320 71)⟩,⟨Z628,(R (R Z2195 u44 44) u59 59),Z3722,Z628⟩,⟨(R Z912 u90 90),Z2465,Z3994,(R Z912 u90 90)⟩,⟨(R u121 Z1280 121),Z2797,Z4141,(R u121 Z1280 121)⟩⟩,⟨⟨Z436,(R u101 Z1890 101),Z3321,Z436⟩,⟨Z682,(R u101 Z2307 101),Z3875,Z682⟩,⟨Z969,Z2541,Z4043,Z969⟩,⟨(R u96 Z1426 96),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1469,(R u57 Z2928 57),(R u65 Z19 65)⟩,⟨Z453,(R u101 Z1901 101),Z3333,Z453⟩,⟨Z700,(R u101 Z2317 101),Z3896,Z700⟩,⟨Z1010,(R Z2588 u116 116),Z4052,Z1010⟩⟩,⟨⟨(R u65 Z70 65),(R u26 Z1518 26),(R u121 Z2945 121),(R u65 Z70 65)⟩,⟨Z493,(R u101 (R u71 Z1999 71) 101),Z3456,Z493⟩,⟨Z769,Z2368,Z3928,Z769⟩,⟨(R Z1073 u69 69),(R u60 (R u52 Z2649 52) 60),Z4099,(R Z1073 u69 69)⟩⟩,⟨⟨Z184,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R u121 Z3138 121),Z184⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3591,(R (R Z571 u28 28) u44 44)⟩,⟨Z833,Z2409,Z3967,Z833⟩,⟨(R (R Z1177 u88 88) u95 95),(R u120 Z2781 120),Z4120,(R (R Z1177 u88 88) u95 95)⟩⟩,⟨⟨Z334,(R Z1759 u100 100),Z3251,Z334⟩,⟨Z638,Z2221,Z3769,Z638⟩,⟨Z928,(R Z2482 u128 128),Z4004,Z928⟩,⟨Z1358,(R u120 Z2834 120),Z4148,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1493,(R u121 Z2932 121),(R u65 Z25 65)⟩,⟨(R u26 Z459 26),(R u101 Z1934 101),Z3352,(R u26 Z459 26)⟩,⟨(R u7 Z707 7),Z2329,Z3906,(R u7 Z707 7)⟩,⟨(R (R Z1021 u88 88) u116 116),Z2592,Z4059,(R (R Z1021 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1530 96),(R u121 Z3036 121),(R u7 (R u1 Z89 1) 7)⟩,⟨Z519,(R Z2059 u100 100),Z3505,Z519⟩,⟨Z788,Z2372,Z3937,Z788⟩,⟨Z1107,(R u60 (R u52 Z2662 52) 60),(R Z4103 u100 100),Z1107⟩⟩,⟨⟨Z290,(R u37 (R u1 Z1677 1) 37),(R u121 Z3149 121),Z290⟩,⟨Z594,Z2164,Z3665,Z594⟩,⟨(R u26 Z869 26),Z2415,Z3974,(R u26 Z869 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u120 Z2790 120),Z4130,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1814 u100 100),(R (R Z3260 u95 95) u128 128),(R u71 Z367 71)⟩,⟨(R Z647 u69 69),Z2256,Z3825,(R Z647 u69 69)⟩,⟨Z948,(R Z2487 u128 128),Z4010,Z948⟩,⟨(R Z1388 u95 95),(R u120 Z2841 120),Z4156,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1497 u95 95),(R u121 Z2936 121),(R u65 Z33 65)⟩,⟨Z477,(R u101 Z1939 101),Z3386,Z477⟩,⟨(R u71 Z736 71),Z2356,(R Z3916 u100 100),(R u71 Z736 71)⟩,⟨Z1025,(R u52 Z2604 52),(R Z4080 u100 100),Z1025⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1541 96),(R u121 Z3040 121),(R u71 (R u65 Z115 65) 71)⟩,⟨Z532,(R u57 Z2074 57),Z3568,Z532⟩,⟨(R u96 Z798 96),Z2376,Z3950,(R u96 Z798 96)⟩,⟨(R Z1124 u88 88),(R u101 Z2729 101),(R Z4108 u100 100),(R Z1124 u88 88)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z3205 u128 128),(R Z298 u69 69)⟩,⟨(R Z621 u5 5),Z2183,Z3710,(R Z621 u5 5)⟩,⟨Z903,Z2435,(R Z3987 u100 100),Z903⟩,⟨(R u121 Z1276 121),(R u120 Z2794 120),Z4138,(R u121 Z1276 121)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1885 37),(R u64 (R u60 Z3270 60) 64),(R u1 Z398 1)⟩,⟨Z678,(R u37 Z2278 37),Z3861,Z678⟩,⟨Z958,(R u121 Z2523 121),Z4016,Z958⟩,⟨(R Z1392 u95 95),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4167,(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u26 Z1505 26),(R u121 Z2940 121),(R u65 Z64 65)⟩,⟨(R Z487 u90 90),(R u37 (R u7 Z1973 7) 37),Z3433,(R Z487 u90 90)⟩,⟨(R u71 Z749 71),Z2362,Z3923,(R u71 Z749 71)⟩,⟨Z1058,(R Z2643 u116 116),Z4090,Z1058⟩⟩,⟨⟨Z141,Z1565,(R u57 Z3123 57),Z141⟩,⟨Z544,(R u121 Z2102 121),Z3574,Z544⟩,⟨(R u96 Z804 96),Z2381,Z3958,(R u96 Z804 96)⟩,⟨(R u7 Z1141 7),Z2762,Z4115,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1726,(R Z3210 u128 128),(R u71 Z321 71)⟩,⟨Z629,Z2201,Z3754,Z629⟩,⟨(R Z915 u90 90),Z2470,Z3997,(R Z915 u90 90)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z2804,Z4142,(R (R (R u26 Z1310 26) u28 28) u58 58)⟩⟩,⟨⟨Z440,(R u101 Z1891 101),Z3322,Z440⟩,⟨Z688,(R u101 Z2310 101),Z3876,Z688⟩,⟨Z970,(R u52 Z2544 52),Z4044,Z970⟩,⟨Z1428,(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1470,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z21 65)⟩,⟨(R u26 Z454 26),(R u101 (R Z1904 u69 69) 101),Z3337,(R u26 Z454 26)⟩,⟨Z701,(R u101 Z2320 101),Z3898,Z701⟩,⟨(R Z1017 u88 88),(R Z2589 u116 116),(R Z4053 u100 100),(R Z1017 u88 88)⟩⟩,⟨⟨(R u65 Z71 65),(R u26 Z1519 26),(R u121 Z2977 121),(R u65 Z71 65)⟩,⟨Z499,(R u101 (R u71 Z2000 71) 101),Z3469,Z499⟩,⟨Z771,Z2369,Z3930,Z771⟩,⟨(R Z1074 u69 69),(R u60 (R u52 Z2655 52) 60),Z4100,(R Z1074 u69 69)⟩⟩,⟨⟨(R Z189 u100 100),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R u121 Z3142 121),(R Z189 u100 100)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3610,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z840 65),Z2411,(R Z3968 u100 100),(R u65 Z840 65)⟩,⟨Z1235,(R u120 Z2783 120),Z4121,Z1235⟩⟩,⟨⟨(R u7 Z335 7),(R Z1760 u100 100),Z3254,(R u7 Z335 7)⟩,⟨Z641,Z2222,Z3809,Z641⟩,⟨Z940,(R Z2484 u128 128),(R Z4005 u100 100),Z940⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2836 120),Z4151,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1494 u95 95),(R u121 Z2933 121),(R u65 Z26 65)⟩,⟨Z467,(R u101 Z1936 101),Z3382,Z467⟩,⟨(R u7 Z716 7),Z2342,Z3908,(R u7 Z716 7)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z2593 u116 116),Z4060,(R (R Z1022 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1534,(R u121 Z3037 121),(R u7 (R u1 Z99 1) 7)⟩,⟨Z523,Z2064,Z3563,Z523⟩,⟨(R u96 Z790 96),Z2373,Z3938,(R u96 Z790 96)⟩,⟨Z1108,(R u60 (R u52 Z2667 52) 60),(R Z4105 u100 100),Z1108⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1678 1) 37),(R u121 Z3150 121),Z293⟩,⟨Z595,Z2166,Z3666,Z595⟩,⟨(R u26 Z875 26),Z2418,Z3975,(R u26 Z875 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u120 Z2791 120),Z4131,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u52 Z1828 52),(R (R Z3261 u95 95) u128 128),(R u71 Z369 71)⟩,⟨(R Z651 u69 69),Z2262,Z3830,(R Z651 u69 69)⟩,⟨Z950,Z2511,Z4011,Z950⟩,⟨(R Z1389 u95 95),Z2843,Z4157,(R Z1389 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1498,(R u121 Z2937 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z479,(R u101 Z1940 101),Z3390,Z479⟩,⟨(R u71 Z740 71),Z2358,Z3919,(R u71 Z740 71)⟩,⟨Z1032,Z2639,Z4086,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1542 96),(R u121 Z3041 121),(R u71 (R u65 Z125 65) 71)⟩,⟨Z535,(R u121 Z2093 121),Z3569,Z535⟩,⟨(R u96 Z800 96),Z2377,Z3953,(R u96 Z800 96)⟩,⟨(R Z1125 u88 88),(R u101 Z2742 101),(R Z4109 u100 100),(R Z1125 u88 88)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1704 65) 101),(R Z3206 u128 128),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z625 u5 5),(R (R Z2193 u44 44) u59 59),Z3713,(R Z625 u5 5)⟩,⟨Z906,Z2439,Z3992,Z906⟩,⟨(R u121 Z1277 121),(R u120 Z2795 120),Z4139,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z415 65),(R u37 (R Z1888 u5 5) 37),(R u64 (R u60 Z3276 60) 64),(R u65 Z415 65)⟩,⟨Z679,(R u37 Z2294 37),Z3866,Z679⟩,⟨Z961,(R u121 Z2525 121),Z4034,Z961⟩,⟨(R Z1393 u95 95),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u26 Z1506 26),(R u121 Z2941 121),(R u65 Z65 65)⟩,⟨(R Z489 u90 90),(R u37 (R u7 Z1974 7) 37),Z3437,(R Z489 u90 90)⟩,⟨(R Z754 u95 95),Z2365,Z3924,(R Z754 u95 95)⟩,⟨Z1060,(R Z2644 u116 116),Z4091,Z1060⟩⟩,⟨⟨Z161,Z1566,(R u121 Z3132 121),Z161⟩,⟨Z546,(R u121 Z2106 121),Z3575,Z546⟩,⟨Z806,Z2382,Z3959,Z806⟩,⟨(R u7 Z1146 7),Z2771,Z4117,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1727,Z3211,(R u71 Z327 71)⟩,⟨Z631,Z2217,Z3755,Z631⟩,⟨(R Z916 u90 90),Z2472,Z3998,(R Z916 u90 90)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z2806,Z4145,(R (R (R u26 Z1311 26) u28 28) u58 58)⟩⟩,⟨⟨(R u26 Z443 26),(R u101 Z1892 101),Z3324,(R u26 Z443 26)⟩,⟨Z691,(R u101 Z2311 101),Z3880,Z691⟩,⟨Z998,(R u52 Z2553 52),Z4045,Z998⟩,⟨(R u96 Z1437 96),(R u57 Z2924 57),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1472,(R u121 Z2930 121),(R u65 Z22 65)⟩,⟨Z455,(R u101 Z1932 101),Z3339,Z455⟩,⟨Z702,(R u101 Z2322 101),Z3900,Z702⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z2590 u116 116),Z4055,(R (R Z1018 u88 88) u116 116)⟩⟩,⟨⟨Z87,(R u96 Z1528 96),(R u121 Z2978 121),Z87⟩,⟨Z503,(R u120 Z2051 120),Z3471,Z503⟩,⟨(R Z782 u32 32),Z2370,Z3935,(R Z782 u32 32)⟩,⟨(R Z1075 u69 69),(R u60 (R u52 Z2656 52) 60),Z4101,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z192 u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R u121 Z3143 121),(R Z192 u100 100)⟩,⟨Z577,(R (R Z2143 u44 44) u58 58),Z3613,Z577⟩,⟨Z859,Z2412,Z3970,Z859⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2784,Z4128,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1761 u100 100),(R Z3258 u128 128),(R u7 Z339 7)⟩,⟨Z644,Z2250,Z3820,Z644⟩,⟨Z944,(R Z2485 u128 128),Z4007,Z944⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z2837 120),Z4152,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1495 u95 95),(R u121 Z2934 121),(R u65 Z31 65)⟩,⟨Z470,(R u101 Z1937 101),Z3384,Z470⟩,⟨(R u7 Z719 7),Z2347,Z3914,(R u7 Z719 7)⟩,⟨Z1023,Z2594,Z4063,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1536,(R u121 Z3038 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z526,(R u57 Z2067 57),Z3564,Z526⟩,⟨(R u96 Z794 96),Z2374,Z3947,(R u96 Z794 96)⟩,⟨Z1109,(R u37 Z2719 37),(R Z4106 u100 100),Z1109⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1692 65) 101),Z3158,(R Z296 u69 69)⟩,⟨Z598,Z2168,Z3670,Z598⟩,⟨(R u26 Z882 26),Z2420,Z3978,(R u26 Z882 26)⟩,⟨(R u57 Z1248 57),(R u120 Z2792 120),Z4134,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z386 u88 88),(R u52 Z1834 52),(R (R Z3262 u95 95) u128 128),(R Z386 u88 88)⟩,⟨Z652,(R (R Z2273 u100 100) u124 124),Z3833,Z652⟩,⟨Z952,(R u121 Z2516 121),Z4012,Z952⟩,⟨(R Z1390 u95 95),Z2858,Z4160,(R Z1390 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1499 u95 95),(R u121 Z2938 121),(R u1 Z39 1)⟩,⟨Z481,(R u101 Z1941 101),Z3422,Z481⟩,⟨(R u71 Z742 71),Z2359,Z3920,(R u71 Z742 71)⟩,⟨Z1051,(R Z2641 u116 116),Z4088,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1551 u90 90),(R u57 Z3112 57),(R u71 (R u65 Z126 65) 71)⟩,⟨Z540,(R u121 Z2096 121),Z3570,Z540⟩,⟨(R u96 Z801 96),Z2378,Z3954,(R u96 Z801 96)⟩,⟨(R Z1126 u88 88),Z2748,(R Z4112 u100 100),(R Z1126 u88 88)⟩⟩,⟨⟨(R u71 Z319 71),Z1712,(R Z3207 u128 128),(R u71 Z319 71)⟩,⟨Z626,(R (R Z2194 u44 44) u59 59),Z3716,Z626⟩,⟨Z909,Z2463,Z3993,Z909⟩,⟨(R u121 Z1279 121),Z2796,Z4140,(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1889 101),Z3319,(R u65 Z424 65)⟩,⟨Z680,(R u101 Z2304 101),Z3868,Z680⟩,⟨Z964,(R u121 Z2529 121),(R Z4038 u100 100),Z964⟩,⟨(R u96 Z1425 96),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u26 Z1507 26),(R u121 Z2942 121),(R u65 Z68 65)⟩,⟨(R Z490 u90 90),(R u101 (R u71 Z1988 71) 101),Z3443,(R Z490 u90 90)⟩,⟨Z758,Z2366,Z3925,Z758⟩,⟨(R Z1070 u69 69),(R Z2645 u116 116),Z4092,(R Z1070 u69 69)⟩⟩,⟨⟨Z164,(R Z1577 u32 32),(R u121 Z3136 121),Z164⟩,⟨(R (R Z569 u28 28) u44 44),(R u121 Z2109 121),Z3578,(R (R Z569 u28 28) u44 44)⟩,⟨Z811,Z2401,Z3961,Z811⟩,⟨(R u71 Z1171 71),Z2773,Z4118,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1755,(R u64 Z3221 64),(R u71 Z328 71)⟩,⟨Z632,Z2218,Z3756,Z632⟩,⟨Z917,Z2476,Z4000,Z917⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),(R Z2829 u56 56),Z4146,(R (R (R u26 Z1314 26) u28 28) u58 58)⟩⟩,⟨⟨(R u26 Z450 26),(R u101 Z1895 101),Z3327,(R u26 Z450 26)⟩,⟨Z696,(R u101 Z2313 101),Z3881,Z696⟩,⟨Z999,Z2585,Z4048,Z999⟩,⟨(R (R Z1444 u90 90) u124 124),(R u57 Z2925 57),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2425204 ok2425204)
