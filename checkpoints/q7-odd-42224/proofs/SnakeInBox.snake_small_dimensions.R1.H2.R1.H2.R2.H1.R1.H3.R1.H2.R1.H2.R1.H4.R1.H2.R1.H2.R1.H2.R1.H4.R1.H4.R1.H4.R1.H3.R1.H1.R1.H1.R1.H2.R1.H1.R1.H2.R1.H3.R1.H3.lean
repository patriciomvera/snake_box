import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16040452263) (lf 53332622934048) (lf 1638472)) (node (lf 86321931657363) (lf 139101174472891) (lf 68726792429613) (lf 86321931657363)) (node (lf 121506572181645) (lf 125908377182341) (lf 8389607516) (lf 121506572181645)) (node (lf 125905692565637) (lf 122609976533143) (lf 94568200896536) (lf 125905692565637))) (node (node (lf 145137145610249) (lf 132504104607919) (lf 1876069) (lf 117661971955796)) (node (lf 87421443301523) (lf 69823350956087) (lf 1957999) (lf 87421443301523)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 140754602934462) (lf 12819112095)) (node (lf 12416589991) (lf 1008925627905638600) (lf 1277980) (lf 12416589991))) (node (node (lf 918820095555379332) (lf 409620) (lf 130857454854310) (lf 139653278580836)) (node (lf 17593863929864) (lf 105015911309487) (lf 1144045712696983726) (lf 17593863929864)) (node (lf 53330676293649) (lf 14832738445) (lf 3293449) (lf 53330676293649)) (node (lf 102815948431523) (lf 139103053766813) (lf 125355869110316) (lf 102815948431523))) (node (node (lf 14026940557) (lf 12953526455) (lf 15638257893) (lf 14026940557)) (node (lf 102815008792731) (lf 106115691421873) (lf 9445818464107209818288) (lf 102815008792731)) (node (lf 123708011454617) (lf 1080978823225868432) (lf 3309863) (lf 123708011454617)) (node (lf 8707709976289488486540) (lf 123710025195735) (lf 1523770) (lf 8707709976289488486540)))) (node (node (node (lf 10000343173) (lf 35737416622125) (lf 123710025179345) (lf 1867876)) (node (lf 117108525703317) (lf 106115557073053) (lf 139104127639781) (lf 117108525703317)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 16980484285) (lf 8117414157133615939724)) (node (lf 161631833538599) (lf 118761685827734) (lf 109961363914776) (lf 161631833538599))) (node (node (lf 13490004101) (lf 106114751766673) (lf 6980149284) (lf 131955623329876)) (node (lf 118208171548823) (lf 69823216705591) (lf 69826438291503) (lf 118208171548823)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 141304359002337) (lf 14966579355)) (node (lf 12416491657) (lf 14832853147) (lf 125354795368476) (lf 12416491657))) (node (node (lf 1302673) (lf 1499191) (lf 1908841) (lf 139654083887216)) (node (lf 119307817394327) (lf 140200551866527) (lf 508967238281003088) (lf 119307817394327)) (node (lf 123705863954589) (lf 62128917192777) (lf 3244303) (lf 123705863954589)) (node (lf 837765199746654370) (lf 123709890863261) (lf 139649520484396) (lf 837765199746654370))) (node (node (lf 14027071633) (lf 549473243359494186) (lf 16175145189) (lf 14027071633)) (node (lf 120409073885339) (lf 106115557171361) (lf 999474) (lf 120409073885339)) (node (lf 11476967587) (lf 6174711828) (lf 3277119) (lf 11476967587)) (node (lf 7449485359) (lf 140202833862815) (lf 125356808634426) (lf 7449485359)))) (node (node (node (lf 11074117765) (lf 62126769446929) (lf 141302345441489) (lf 2080894)) (node (lf 954848892909928580) (lf 1135011022429847708) (lf 132507057823917) (lf 954848892909928580)) (node (lf 4228128799) (lf 1646665) (lf 69826438225983) (lf 4228128799)) (node (lf 12282355879) (lf 119311441764505) (lf 126454038577176) (lf 12282355879))) (node (node (lf 13490135177) (lf 16174817457) (lf 1892455) (lf 131955757547606)) (node (lf 118209782210711) (lf 106115691405487) (lf 140203907735783) (lf 118209782210711)) (node (lf 1318945) (lf 1925339) (lf 141304358772929) (lf 1318945)) (node (lf 1044936280432230564) (lf 68725987057749) (lf 139648446742556) (lf 1044936280432230564))) (node (node (lf 1187857) (lf 30239925518358) (lf 7584161895) (lf 1187857)) (node (lf 7969714099905612644488) (lf 9371810785588751483038) (lf 132507192107217) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 132506252353741) (lf 3227927) (lf 88521223381137)) (node (lf 1417261) (lf 139103053717661) (lf 109963377180726) (lf 1417261))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 16040960235) (lf 10403094675)) (node (lf 981886983952629915) (lf 9445602264933595545760) (lf 16913301716) (lf 981886983952629915)) (node (lf 6778363941) (lf 14832836821) (lf 3285391) (lf 6778363941)) (node (lf 11879702699) (lf 1008928926708973726) (lf 1572928) (lf 11879702699)))) (node (node (node (lf 13221798021) (lf 106114751783085) (lf 9445746397716005191840) (lf 126457259802696)) (node (lf 47832447000599) (lf 35738356244511) (lf 139104127590605) (lf 47832447000599)) (node (lf 6375596055) (lf 114912455614601) (lf 69826371108926) (lf 6375596055)) (node (lf 1035927981531652258) (lf 123709622493385) (lf 94568469331996) (lf 1035927981531652258))) (node (node (lf 95118293082253) (lf 483379) (lf 60480119693350) (lf 138553498501216)) (node (lf 963870386419851410) (lf 106115691372703) (lf 140203773452463) (lf 963870386419851410)) (node (lf 53328528777241) (lf 15906513101) (lf 141303419248833) (lf 53328528777241)) (node (lf 1044936280432214152) (lf 139103322218715) (lf 1409068) (lf 1044936280432214152))) (node (node (lf 5436088337) (lf 104465954168982) (lf 62129454227529) (lf 5436088337)) (node (lf 7969822190145161560200) (lf 4362584112) (lf 141303419314385) (lf 7969822190145161560200)) (node (lf 123705863938193) (lf 132505178546321) (lf 3277089) (lf 123705863938193)) (node (lf 130304812884109) (lf 1826911) (lf 125356540198966) (lf 130304812884109))) (node (node (lf 1946361877) (lf 103366643761306) (lf 1941613) (lf 1946361877)) (node (lf 121506572230805) (lf 117111747322053) (lf 1702429936701104186) (lf 121506572230805)) (node (lf 125905692565667) (lf 770135) (lf 3187075) (lf 125905692565667)) (node (lf 11745452199) (lf 53332690051105) (lf 123158187999296) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 53332622835744) (lf 1736788)) (node (lf 117108257235091) (lf 103916399599773) (lf 132507057873125) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 1026937276964864197) (lf 8389492828) (lf 6936696433977169445004)) (node (lf 1026915284114751620) (lf 122060287959238) (lf 100065759117336) (lf 1026915284114751620))) (node (node (lf 9731907717) (lf 12953460909) (lf 59930430971941) (lf 123159530176596)) (node (lf 100615582834835) (lf 69823350956079) (lf 69826572574823) (lf 100615582834835)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 1153061708313116862) (lf 14966595743)) (node (lf 11879637129) (lf 1008925627905638552) (lf 109961632350236) (lf 11879637129))) (node (node (lf 918828891648401540) (lf 3355738132) (lf 1071984270166769830) (lf 131956831289446)) (node (lf 84122774184073) (lf 105015911309471) (lf 1974385) (lf 84122774184073)) (node (lf 87046200935750735069642768) (lf 15906480269) (lf 3326217) (lf 87046200935750735069642768)) (node (lf 129204227498147) (lf 123709890928845) (lf 126455380754476) (lf 129204227498147))) (node (node (lf 10805715081) (lf 106115288719513) (lf 132506789404873) (lf 10805715081)) (node (lf 120407194837147) (lf 141300197744829) (lf 9445818464106941382832) (lf 120407194837147)) (node (lf 123708011454609) (lf 1080987069898653840) (lf 3326247) (lf 123708011454609)) (node (lf 8707709976289488437388) (lf 140202833862875) (lf 109963645616186) (lf 8707709976289488437388)))) (node (node (node (lf 11074084997) (lf 62126769446959) (lf 123710025179297) (lf 1884262)) (node (lf 117108257235077) (lf 139101174472877) (lf 130307900350637) (lf 117108257235077)) (node (lf 8117414155484147122316) (lf 14362935495) (lf 1153060608667254972) (lf 8117414155484147122316)) (node (lf 11745419427) (lf 122060220711062) (lf 116558433779736) (lf 11745419427))) (node (node (lf 10268844169) (lf 132504104607917) (lf 59380608049188) (lf 138552693194836)) (node (lf 118209782161559) (lf 69823216705583) (lf 1648386740367253550) (lf 118209782161559)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 141304359002305) (lf 12819095703)) (node (lf 15637880997) (lf 14967070875) (lf 126454307012636) (lf 15637880997))) (node (node (lf 1433745) (lf 34638307581975) (lf 62129454243941) (lf 139654889193596)) (node (lf 119307280507017) (lf 140200551833775) (lf 508967238281003056) (lf 119307280507017)) (node (lf 106113677910169) (lf 53331750363153) (lf 3260687) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 139103322218653) (lf 102266795671606) (lf 1053937981860438178))) (node (node (lf 14027202705) (lf 549473243359494170) (lf 15638241481) (lf 14027202705)) (node (lf 120409073901723) (lf 141300197728433) (lf 2072805) (lf 120409073901723)) (node (lf 11476983971) (lf 696340) (lf 3350935) (lf 11476983971)) (node (lf 4228243495) (lf 140202699612375) (lf 131953878499386) (lf 4228243495)))) (node (node (node (lf 13221601413) (lf 11215908654132681342992) (lf 123709622460577) (lf 116561655005256)) (node (lf 954848893111279748) (lf 1564735) (lf 139104396091597) (lf 954848893111279748)) (node (lf 6375612447) (lf 6979977289) (lf 69827176546398) (lf 6375612447)) (node (lf 15503581351) (lf 123709622509769) (lf 131951596797976) (lf 15503581351))) (node (node (lf 900803498022609028) (lf 16174686353) (lf 7382827111) (lf 138552827412566)) (node (lf 819742003801809042) (lf 106115691405471) (lf 132507192058031) (lf 819742003801809042)) (node (lf 35736342749213) (lf 15705260236) (lf 141304224686305) (lf 35736342749213)) (node (lf 1044931881714614408) (lf 53332555767837) (lf 100067101294636) (lf 1044931881714614408))) (node (node (lf 3288473609) (lf 105015642742935) (lf 62129454243913) (lf 3288473609)) (node (lf 7969822190145161576596) (lf 9371810785588483047582) (lf 132507057856721) (lf 7969822190145161576596)) (node (lf 106113677893785) (lf 132505178579089) (lf 3277079) (lf 106113677893785)) (node (lf 95119232770189) (lf 139103053652125) (lf 116560447045686) (lf 95119232770189))) (node (node (lf 10403111059) (lf 104466222637226) (lf 15906726059) (lf 10403111059)) (node (lf 981886983952621714) (lf 9445602264933595480224) (lf 8523849851) (lf 981886983952621714)) (node (lf 160535408902181) (lf 121510330671253) (lf 3309935) (lf 160535408902181)) (node (lf 11879702695) (lf 1144037465621479582) (lf 109964048269376) (lf 11879702695)))) (node (node (node (lf 7231862348606289805445) (lf 132503030849709) (lf 9445746397716005126304) (lf 131954818023496)) (node (lf 47832447049751) (lf 69823350956091) (lf 130307497500845) (lf 47832447049751)) (node (lf 6375858207) (lf 128107668906183) (lf 140203773386943) (lf 6375858207)) (node (lf 11879637157) (lf 123709622493337) (lf 100066027552796) (lf 11879637157))) (node (node (lf 112711552868493) (lf 3959873587) (lf 7382818854) (lf 126459138850916)) (node (lf 1253401) (lf 140200686117047) (lf 1144046262788374758) (lf 1253401)) (node (lf 35736342732817) (lf 15906480325) (lf 1157564759124345056) (lf 35736342732817)) (node (lf 1400875) (lf 123709890977949) (lf 109962706092076) (lf 1400875))) (node (node (lf 5436219409) (lf 101167352037526) (lf 7047258185) (lf 5436219409)) (node (lf 1269787) (lf 4362584096) (lf 9445818464107210014928) (lf 1269787)) (node (lf 123708011454621) (lf 132506252353681) (lf 3309861) (lf 123708011454621)) (node (lf 6936768500368374268044) (lf 69825498701911) (lf 131953610063926) (lf 6936768500368374268044))) (node (node (lf 46731190542357) (lf 104466155389082) (lf 68727060930661) (lf 46731190542357)) (node (lf 121506572230797) (lf 112713432342661) (lf 2072701) (lf 121506572230797)) (node (lf 11611185285) (lf 6308945942) (lf 3195259) (lf 11611185285)) (node (lf 12819226795) (lf 53332689952801) (lf 125357211287616) (lf 12819226795))))) (node (node (node (node (lf 1335443) (lf 8781505959783715651750) (lf 53332488618016) (lf 1753174)) (node (lf 117108525670547) (lf 139100906021037) (lf 139104396091627) (lf 117108525670547)) (node (lf 8117288054694580748428) (lf 954875284611965060) (lf 17249050813) (lf 8117288054694580748428)) (node (lf 1368103) (lf 999917878962077846) (lf 102264782405656) (lf 1368103))) (node (node (lf 10268778629) (lf 11879686289) (lf 7248609381) (lf 125358553464916)) (node (lf 118207768879251) (lf 69823350956063) (lf 62129856897071) (lf 118207768879251)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 140203706269886) (lf 10671579287)) (node (lf 12416508041) (lf 977398781112287384) (lf 116558702215196) (lf 12416508041))) (node (node (lf 918828892453707908) (lf 3355738132) (lf 127558852591782) (lf 138553901154406)) (node (lf 119307280507029) (lf 140200551866551) (lf 62129856946257) (lf 119307280507029)) (node (lf 88521357631641) (lf 8707854109071898083468) (lf 3162383) (lf 88521357631641)) (node (lf 129205167038635) (lf 123709890928797) (lf 131952938975276) (lf 129205167038635))) (node (node (lf 14026940553) (lf 12416639129) (lf 16175145191) (lf 14026940553)) (node (lf 102814874558611) (lf 106115691389089) (lf 9445818463007429755056) (lf 102814874558611)) (node (lf 8265006124671624741008) (lf 1744981) (lf 3178801) (lf 8265006124671624741008)) (node (lf 3288719399) (lf 123710025195679) (lf 116560715481146) (lf 3288719399)))) (node (node (node (lf 13221568645) (lf 35737416605713) (lf 123710025113761) (lf 1966192)) (node (lf 954848893111279762) (lf 139101174472861) (lf 139104127639725) (lf 954848893111279762)) (node (lf 8117414157133615890572) (lf 15436677319) (lf 2089087) (lf 8117414157133615890572)) (node (lf 12282290339) (lf 123709622509781) (lf 117657945423896) (lf 12282290339))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 15369543845) (lf 139652204838996)) (node (lf 100615985488019) (lf 96114251522628260181950494) (lf 132507192090855) (lf 100615985488019)) (node (lf 14966579351) (lf 1794253) (lf 141304358904033) (lf 14966579351)) (node (lf 15637880969) (lf 122060556427418) (lf 131951865233436) (lf 15637880969))) (node (node (lf 1433759) (lf 34088551858214) (lf 7047274597) (lf 1433759)) (node (lf 119307280490633) (lf 140200551833759) (lf 508967238012370992) (lf 119307280490633)) (node (lf 123705863954585) (lf 132505178579145) (lf 3293455) (lf 123705863954585)) (node (lf 1053944578930204834) (lf 139103053717709) (lf 105565330604086) (lf 1053944578930204834))) (node (node (lf 7674638256168252833928) (lf 4501284809600976371738) (lf 16175145161) (lf 7674638256168252833928)) (node (lf 120409073868947) (lf 7121298999747529801888) (lf 2072789) (lf 120409073868947)) (node (lf 93469629776035) (lf 6174711828) (lf 3277151) (lf 93469629776035)) (node (lf 7449468967) (lf 122610245099679) (lf 138550948364346) (lf 7449468967)))) (node (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 9445746397716005191888) (lf 117661166649416)) (node (lf 1237015) (lf 35738356244535) (lf 139104396091565) (lf 1237015)) (node (lf 2080595991) (lf 6979919880) (lf 69827176546366) (lf 2080595991)) (node (lf 15503646887) (lf 123709622509721) (lf 138548666662936) (lf 15503646887))) (node (node (lf 86321394720901) (lf 132504104607889) (lf 60480119693350) (lf 139652339056726)) (node (lf 963857191877664914) (lf 140200686117051) (lf 140203907735727) (lf 963857191877664914)) (node (lf 53330676293663) (lf 14027432133) (lf 141304224686273) (lf 53330676293663)) (node (lf 1044936279761125512) (lf 68725987057693) (lf 102266124582956) (lf 1044936279761125512))) (node (node (lf 5435957257) (lf 855785096552431766) (lf 7047274569) (lf 5435957257)) (node (lf 7969822186296669536392) (lf 9371806279240076607646) (lf 141303419347153) (lf 7969822186296669536392)) (node (lf 123705863938201) (lf 132506252353737) (lf 3195163) (lf 123705863938201)) (node (lf 130303739125901) (lf 9298167940976811344076) (lf 117659958689846) (lf 130303739125901))) (node (node (lf 84672462880915) (lf 104466222637210) (lf 16040943787) (lf 84672462880915)) (node (lf 1286173) (lf 9445602264933327044768) (lf 8389615675) (lf 1286173)) (node (lf 11611185315) (lf 990910679573102740) (lf 3342703) (lf 11611185315)) (node (lf 12819243183) (lf 1144036915530088606) (lf 116561118134336) (lf 12819243183)))) (node (node (node (lf 1122313) (lf 12953460911) (lf 9445746397715736690848) (lf 138551887888456)) (node (lf 1252030385236410391) (lf 35738356211759) (lf 139104127393965) (lf 1252030385236410391)) (node (lf 10805829787) (lf 128107132035269) (lf 140754603065566) (lf 10805829787)) (node (lf 11208532105) (lf 119311307448473) (lf 102265050841116) (lf 11208532105))) (node (node (lf 95118293049477) (lf 3422855189) (lf 131407143297191) (lf 131956697071716)) (node (lf 17593863946260) (lf 140200686117039) (lf 1080995317913796782) (lf 17593863946260)) (node (lf 53330676293661) (lf 13758931085) (lf 1157564758318907584) (lf 53330676293661)) (node (lf 102816082665643) (lf 139103053766869) (lf 116559775957036) (lf 102816082665643))) (node (node (lf 9731940489) (lf 855785096552431766) (lf 7584161865) (lf 9731940489)) (node (lf 155033153011739) (lf 4362469408) (lf 9445818464107210014896) (lf 155033153011739)) (node (lf 106113677861009) (lf 1080987069898653896) (lf 3227943) (lf 106113677861009)) (node (lf 8707709976289488486564) (lf 69825364418591) (lf 138550679928886) (lf 8707709976289488486564))) (node (node (lf 5704458261) (lf 106115557187757) (lf 62129722662957) (lf 5704458261)) (node (lf 121506840682637) (lf 117111478853765) (lf 68727732019293) (lf 121506840682637)) (node (lf 15369347237) (lf 712726) (lf 3219847) (lf 15369347237)) (node (lf 16040452267) (lf 53332555735073) (lf 131954281152576) (lf 16040452267))))) (node (node (node (node (lf 10872832132) (lf 1450033) (lf 123710025212121) (lf 1835104)) (node (lf 86321931657349) (lf 139100906021021) (lf 132507057873069) (lf 86321931657349)) (node (lf 8117414157133615939732) (lf 1026937276964839556) (lf 16980484317) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 122060287959190) (lf 1245208) (lf 56628540203047))) (node (node (lf 110511187370117) (lf 16174686381) (lf 59380608049188) (lf 126458065109076)) (node (lf 100615985504407) (lf 34638576148511) (lf 69826572574767) (lf 100615985504407)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 141304359002353) (lf 12819095707)) (node (lf 15637815461) (lf 14967087323) (lf 117658213859356) (lf 15637815461))) (node (node (lf 148437157003280) (lf 294932) (lf 130857387475110) (lf 138554572243056)) (node (lf 88520954929289) (lf 140200551866543) (lf 62129856946225) (lf 88520954929289)) (node (lf 106113677910173) (lf 1712209) (lf 3211535) (lf 106113677910173)) (node (lf 129205167055019) (lf 139103322218701) (lf 138550008840236) (lf 129205167055019))) (node (node (lf 11879587985) (lf 12953526425) (lf 15638257865) (lf 11879587985)) (node (lf 120407060603027) (lf 141300197744817) (lf 1007667) (lf 120407060603027)) (node (lf 11208532131) (lf 753749) (lf 3260721) (lf 11208532131)) (node (lf 4228259887) (lf 140202833862871) (lf 117660227125306) (lf 4228259887)))) (node (node (node (lf 10000375941) (lf 62126769446957) (lf 123709890961617) (lf 2064508)) (node (lf 954846693886673028) (lf 139100905906333) (lf 132507057823949) (lf 954846693886673028)) (node (lf 2214846487) (lf 15436792007) (lf 69827243663455) (lf 2214846487)) (node (lf 15503515811) (lf 119311441764553) (lf 125354526933016) (lf 15503515811))) (node (node (lf 13490069641) (lf 12953460881) (lf 1062977070777794724) (lf 125358687682646)) (node (lf 118209782145171) (lf 106115691405495) (lf 140203907735787) (lf 118209782145171)) (node (lf 14966841503) (lf 1925325) (lf 141304358904001) (lf 14966841503)) (node (lf 828759099600830600) (lf 1810525) (lf 138548935098396) (lf 828759099600830600))) (node (node (lf 11678236816) (lf 34088551858198) (lf 57731273498697) (lf 11678236816)) (node (lf 6789122479188201341064) (lf 7084410014100092207262) (lf 508966138500743216) (lf 6789122479188201341064)) (node (lf 123708011454623) (lf 114912724066449) (lf 3211543) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 121510330736797) (lf 1490998) (lf 1053944579064422562))) (node (node (lf 10134659219) (lf 105015911211163) (lf 1080992019110461640) (lf 10134659219)) (node (lf 981871590655615122) (lf 9445602264933595545776) (lf 1876181) (lf 981871590655615122)) (node (lf 1351717) (lf 121510599237829) (lf 3318163) (lf 1351717)) (node (lf 7449600047) (lf 140202699612319) (lf 139650460008506) (lf 7449600047)))) (node (node (node (lf 13221666949) (lf 11879702701) (lf 8302034753247350751392) (lf 125357748158536)) (node (lf 30238650343447) (lf 35738356244527) (lf 132507057627309) (lf 30238650343447)) (node (lf 4228112407) (lf 57179973951496) (lf 69827176415294) (lf 4228112407)) (node (lf 127005875364007) (lf 119311441666201) (lf 139648178307096) (lf 127005875364007))) (node (node (lf 95117487743109) (lf 450611) (lf 6980165670) (lf 131956428636256)) (node (lf 963870386419859607) (lf 106115691372719) (lf 140203773485287) (lf 963870386419859607)) (node (lf 35736342732825) (lf 14832771277) (lf 141304224555201) (lf 35736342732825)) (node (lf 1044936280432230536) (lf 68725718556701) (lf 105564659515436) (lf 1044936280432230536))) (node (node (lf 3288604689) (lf 104465954168998) (lf 7584161893) (lf 3288604689)) (node (lf 7969822190145161576584) (lf 1581121) (lf 132507057660081) (lf 7969822190145161576584)) (node (lf 106113677893777) (lf 123709085524113) (lf 3178785) (lf 106113677893777)) (node (lf 103915460010125) (lf 8265136760400524181660) (lf 123157516910646) (lf 103915460010125))) (node (node (lf 1220629) (lf 855787295844155546) (lf 130857723322538) (lf 1220629)) (node (lf 86322065875085) (lf 9445602263833815416992) (lf 8523833403) (lf 86322065875085)) (node (lf 15369281699) (lf 1761367) (lf 3252619) (lf 15369281699)) (node (lf 16040468655) (lf 1843297) (lf 117660629778496) (lf 16040468655)))) (node (node (node (lf 40133852274697) (lf 16174686383) (lf 9445746396616225063072) (lf 139651399532616)) (node (lf 1252047977422454807) (lf 35738356211743) (lf 9298240007368016167116) (lf 1252047977422454807)) (node (lf 10805829783) (lf 128107668971721) (lf 140754603065534) (lf 10805829783)) (node (lf 15637733541) (lf 123709622395033) (lf 105563585773596) (lf 15637733541))) (node (node (lf 112711552966797) (lf 409636) (lf 130857454854342) (lf 138553766936676)) (node (lf 17593863946248) (lf 140200686117023) (lf 1144046262788374702) (lf 17593863946248)) (node (lf 53330676293657) (lf 15906611405) (lf 3227913) (lf 53330676293657)) (node (lf 129204361732267) (lf 121510733455517) (lf 117659287601196) (lf 129204361732267))) (node (node (lf 10805715085) (lf 104465886920854) (lf 128108608659657) (lf 10805715085)) (node (lf 87421711769747) (lf 106115691421881) (lf 8892402629997261095088) (lf 87421711769747)) (node (lf 123705863905425) (lf 1008921229187940496) (lf 3260711) (lf 123705863905425)) (node (lf 8707655931444491223180) (lf 1576329145188270110) (lf 105565599039546) (lf 8707655931444491223180))) (node (node (lf 5704491029) (lf 106115557187741) (lf 68727060930605) (lf 5704491029)) (node (lf 103914386137229) (lf 125907571875973) (lf 8389607532) (lf 103914386137229)) (node (lf 15369281669) (lf 6308945942) (lf 85772107743256) (lf 15369281669)) (node (lf 12819226791) (lf 53332622934096) (lf 138551351017536) (lf 12819226791))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc08380db024e0b540fd81dd02de05f43e785eb0bd215e623d8578819b0a2434487590d5a099c17b87c50c0e14e43e684fb0f3600f401f82930fa2013c0978127020e020406686690f96001c0c286b88fa307ec0ee816f0cd2090c2e547cd852611e43e38077020e036c3e687cf847213d413547cd8daa17ba3e5c5cb06c308dc12640cd806203341b084168f8f19a42f0479b821204343cd812700e20b5407981fb065a0cc40ed8179093d1f161d883668f3704240f0812703f60b523acc6890512012c02480390e9e0b540848081010e03cc19683310cce001c02582670ee200ac3cd82f709aa14c41ae468985121d64159406780ce1a223ddc1a3019d1aee03e8240842f089410b4271815e09620e9c7b10d761f1c01f81d3066603a413846bb8f8a1eec35d47c980fa19ca137c03904de1f1e0868109002a0394047475980721d3c3ac872a8f530edc3d447bb85061eea35dc2830d76043408481db01d20394239808f0666002419c806c8f8b0a0c0ee81e3038200f400387c381ca09d210dc22d0436013a3e0c095030a09423dfc1bd04e51ef60e082728f77075413946bb8506042435d81da8ae3070c0b64567844a013a137c283021209bc0ed45598ace15c42ac47b9804a035a3dbc02b0ee203641a0800f00891ed61ec8382816302c412c476784ca1d9a3d9c4b509c10e1605583848f630a0c3d147af84c20bb2363c2830d8d10be248842e8f5b00ac06747ab88d213923d4c07f0eb915e622b84268a8b1514023455782f6001a2a2c5450af2155a3d3c4910f091e96025804905a91e8e0e282728f430614126479f84ce0bb22a5c5710a951e76125837c8f37099c0ba86ab0d72076c233866a8f3305bc0d947978072040a3cac49709c11e4e017806c8f2301fc330478f84ce0bda3c6c01d06511e2e23d85028f1304ac03a478788f219c23c2c17d085d1e0e05580d2867f138c272833f08e20cca3c0c45108ba18623bfc09506f51df601880d88ef70ae415b804e8bfb08bc2fe477985960b34027477780ee0da23bac0ab01ad02e6024802b01711dce03b86608ee300ac036476f875e0d9a3b6c50308fe18323b5c48108fe18f23b4c349099d1d9e12b8191009e029c12c4765832a09723b1c19504b51d8627985008ebf08c417a475d8d9209023adc09507b20e1a3acc1750382076a3abc175031e07040b64755832612cc220475384661d4601781b68e9f00e43a746cb8d8e1b2c3a7c15102191d3623d83b10a051d2e0f2824c8173035c06c806f01711d260ca8747806206da3a2c0990e6d1d0e27d836509e114fe2bb853e8d0f0984343474184460bba39fc07f04811cf603f83688e770ed4280473988e2138a39bc23704a11cd603c82408e6713b4316472f8e5e064412d47318322095a397c04f02420962396c4690c811cae04387298102001a393c031064d1c961d883688e470c2421f4721846e08fa2b2c099049d08661148219009d084e1098565008d1c7e10782dc8a8f151c023471d80ee090238dc1710d1d1c6609480f28e2f065412b471585260962389c0af04b51c4609b82da8e1f02ac1c4445988b210aa37dc0730df51c3603f86808e170a5416d470981560962383c29304ad1c1603e836a8e0702ac13282588e0308c427240c7818e06ba37fc18d04ad1bf601f81e28df7049407946f98156096a22fc30908be111237bc47f0cbd1bd603e82468de70abc13a46db82ba08bc36d46f1808e0ab42a585710ad11bbe23d84fe8ddb048c0c0c067009d05e60c08179000d1bae24284da8dd30f841c146e7814e013a372c13105b51b8e10f804e8dc3009c17e83268dbf11b427246dd846a088402746db84ce0bd20fbc06703ee013a36cc4a307b6146236bc30f08ce0c2a36ac4f309fd1b4e11c82448da311c425f820303fa09ca367c12907560fca02ac31500aa0c4a366c4e70a2d1b2e01c86c68d73088c35c46b7873e1ada364c4e70a011b1e35f804f0d8b038416182748d7f06f435f46bb837a1aea361c1ff036d1b0625184c88d7f0b0413946bd858e0b2402746bb81c2013a35cc175035d1ade0aa80d085670ac415946b587b6145a351c27504f204843514217842e013a359c2c504b11ac60c882c104a91abe1aa839f083d1ab615e82bf009d1aae0db816703711aa615782588d4f087c0db46a5844e05f40dc46a383f6013a350c17703691a7e113849509c91a760ca81b48d370c241c4469989e6120427f4697831a001a34ac4f50a011a4e17b812105dd062e0c581b28d23063412d4243846e090a347c44d08511a3615d851e85670acc027468783221a1a345c18d04a91a260fa8121009d1a1e15b82548d0b08740c881b68bfb08740274555837206dc0b381828a9f153c2be85548b6f16dc11182270bf916de2db82310b891a0e1ce808301a91a061d9836c8cff0d54194467d8462137233dc23109c5157e2b8855e8cf304a4077467788c2110233ac12500e602ca339c3b706d119c61d785028cdf00e40f1466d82e208fa335c16b033119a611c82408ccf078c0f08169039d199609f82da8cc708e411f4661846e090232fc4f509fd197611384dc8cb7011c10a85658a8a15e42b2465982b205240274657896a147a32ac465032a06da329c09906f91946328863b08a218f2328c457089a190a327c5d908ae176a326c20f05b1) (ReplayFast.packedGroup 6 0xf4c45fc3c106651d6e312807d0b1d159e3b785f483c31d6c28b416d850605b43de41c183c2076c23c816f084d05b60b681f50382049c2b341c183820a0c13c47d3846e15920b6c1c1050605d43e9827902da049c02748bd8552093245dc4e30672137245cc23105d922de242850a916b00f40f14573808e15ca0e3c2b1038d22ce11c866c838f071c13948b184620bda457c1ab09b922b607482749157121419948a98c820a842ec48a784c609622a2c5450285226e13c812f11351fae0c287ea914b125c24383329147071424384ad08ed228607483ac913f05c42e447ad84ce1eb23c2c2270f0922761d8876090df0984437481d84c22072005c261001520d624b883490cf08e439a449f844a127a227c44f084900a623580288ff314bc433454f8932153a391c4630e45126624687f88913122424c47d98a6a1f6214bc2d905ba0a5c0a08548913707ec169486d874e0fd240ac1c504f115ae1da850286930d24229831284f709ec092881481db03b40028001066215ac43682789133065444a4897845e2182446c2af04ad127e0bd849e86370e2c18d8386903b223440e877a8f6b1ed4201489588c21112449c2930d69002e3428191043a224c00581b09127012c019868481631dec058804e912306441608256911f0a341e9850a8e830a2c3a0488d85de0bc410e88329117114c40f488989e61452443c0af07152216227842886970d2c0a084049107113c21b488187b60de243fc25b0256095a43ec12f0715144e2798512889711f40b8844a90f7169c14485be90f305ec0dc402980520bfc192487788fe1b5242fc07310bd21be157827f04b2095c0c8886f045e013c09286f289530a8c254851490eb05fc0dc487388f21b5219dc33b060d21c62fb820f0b7d21be13f883305d921b60fd81ca90d70d1c1ff4869855e0bba433c2bd0cad219623d844b8896109a238c4710981218e01881b890c300bc0dc485f824a02d2006c00d060d217603f80790b15216e279873a830305fc0bb8006823b04740c0416d83f607fc0b64689890e1a2242cc171084d215e11b866c90ab06140d748538146096a428c267109f08bc10e877b009e0976053825c909b028c341484b81560e441c4475d876a01e43ae484982e2120411f84e709fd211e1d7850a908b11f42da469d84ca1a72421c265014e035a420c2650ca920fe06c811f01a920f60ca826504ad20ee0ca82650df120e603f836a9067055c4194723895a1c8a41bc4ad088120d611386fc814302840674833828e013a418c38f07051e16248817d0f0a078c00984ef067a0c12417c1530f1d209615d82f105de20940fb482d88da138a415c02f064920a62da84810bd1209e222818506c1209608f82588877061421d4009801200540da48238896207a410c44b0f35207e2518432812711f4265408d811a0004049481d82ae206e11782f6903305c41234817827202f240ac27b04e609fc0774813853e204609a82da868b0d341a2480f83f205ac0e546e384661b8a406c2370542093a0cbc2630ef6095c12c81970dcd1e561a384de86a708b41a9879490170a8428b480987b6144a153c3b70ec1025e11d8097054d201e257851c900b08ac066426d84760aa4136480380ee0daa400c03f06890a9e153824e8fff0aec12b47fd857609623fdc3d90a2d1fde24c87f68ff31274199449989320cca3fbc1790c791fd60c284348fe7025412c4117822e02f23f8c13d05b51fbe274823b0b9d18de29485270c6d1fb629585350c91129e08881130a2d0aae27b82ab094e14523f5c4a108811fa614587e28fcf000c04747e580e2023a3f1c2f705e20ae410c47e185460a942a447df80f61a0235ac4f70d691f7627b87588fb7049c09783ac8fb30a2c3ebc4950a151f5623c850a8a9f17140bcc4930665036e06d817888b311f422c40dd81ba153c04f47d3850600e40ed47d1830a094404a80d1034a034a337c2830cdd1f3e0e08175031a05b23d1c02b009d1e7e157827d0afb088c3cf457b8f460cca2bbc2c504f515ae2b582748047008c036456f846e093a2b5c0ed000d158e0e283328abb15ac2b145438ad6150a023c56f008d15062b785408aa315dc2ae454d8aee154227cc57d0af613e2023c54d008d15262a480468d970a0c365475388da1d4a3c2c4610f091b861ce86e08f9b113421346a588d21a92342c2610d091d5623287548e4f0b14292466b83f219aa066c0cd0e4d1f2e15d852f05e91e6e25184348e4f1ea42d0454b846e1aea26ac09906f509be184872683a7152c02340cd84de03342f882890ede0d940e987af05120adc15c84d50ef509be06681d304de160c2e586b980fa19a2137c1d3019a09bc11b80cd0d76161226ac0390212043403880f3011e0cc4001817b09a909be334807d0b0d074e06685f105121dbc1b2826f03a513560e781da893f008c0d7426f851209bc159417980ee041a066c5f105121dbc27d80cd04c60bdc17682af056e0ae43bd80390e9e0424040808701e60cb41988667000e135429c849f02f2076c0b586b88eb3128c28a46b980561ae226ac5f1019a0a2413182ed0ef600e415b82af0ede042415c874f010203cc198866705760bdc27d853b09aa1dc2066c5f1051203343cf468983860772066c5f10ede1d64356868905260a2413382f70f8a181c29c87cd019a)) (q (ReplayFast.packedGroup 6 0x1f842a8818910c211444674861886e233a09dc21102760b723b2c8610c1d044e41d83f70946145428c82d905b6139c089821104161d9412048bf917e0b72430c60d10c20d9446e88fb8176175a46ec2a10b9e0a4c46288cf8b0e18e641e860a8b23164431c858e918b128c228843290c313cc28a886109fd22fe02c84cc917b0f2c147850a9137044c2a24861898e0b6232cc277037a1964084467f89c6139424284c081bf11b4371855f032206c2056c0ad01bd157e23686e310c2013a2a9c30f0cfd12a601580d88127083c04943dd84920f7444184a90aa6157c0c4450f8a1e0de21eec24906f20df41ee809c8a1f143c219467f88da19fa21cc37908aa144421c46cf8d9e22f20b2c0e502ca01d241dc50d05ae0d942fc466f80260c1221ac49109c907ae0f58434845b1b1c116866e902b19842e94639832a19da2fcc0af0baf180c0f0c7050b0d02be30881e10bf218e405785d7101b13cc405c23709d11fae16d805703d2188e25385448bf313b405781e10bae08dc31185f9054202ec2b788c505b20b6c12081e500ae043c3b2c07f0a89158e13a827301d2158a0f0c0af03c214f62e782d3846e1c1a0f0c4ed015e14f42e985f503c20b4c31546cf8fd6145229ec1e1113a183a0f0c60303c217c21fec44d086507860f0876506ce0ecc15082db07f2202c27b85a1050e17820f0c8fd0eca203404a82a10e1a0ff405784eb03c20e1c3bf84f70d9e20541b383af0b42178429e816d0206001a40ac5990b6a226c46e47d780b610121fec6030be223f41cb876509d61804150860906ce116c16d83fd06251dfe39081710c111d9605785ce83c307842b747078c1e1b4627984e885a713cc15087611212202a0e2c28f0fad040e143808101ca1f0c13c81c5037a0b4c0818107007e22fa34bc4850a9d1a0e0728815066514f604388ce85a70484169405980b2151200dc03d0035144e150829b0b95136e13280ab00c61a4434140af815e1842181c8850c810b460c6883a81f3020c16840af8c0e03e426d85ff015e216c2cf40af815e0c0c34b44db81f202bc368876509b61dfc29e44db91f609944808095119a065431987610e0e0fe426d851291f71dfc47d46d181f21b4447e490181120994069890f0e5d23ee48586208da3099405780ab00c61c3c1818691061a00c434188fb120d1a5e44085f68d071a0c168c08b000d03e634b80f909da0b4234ec46103021a7229ec19504ca24042d342d1815e1d943bf890281f302bc34b82650eca0654223887f04ae080c02782d10056054414388e501b21b4425f853d08ea03e413c4765832a099405587130eca1a4436b80068d2f13ac2768265122a245c47e80ab04b6061434b49178c4a1c342d44915815e0c0c47e48d789d61822181c26500c6020418146a18c7611ac19386a111ad2436236890c9227096409888e88d2f1a5c488c44d086d0bfe018826508d61a84194832705fe001c05180d700d21cba181c26501560c0c031490d86b20ca234bc6970c4d239e42d85a680c702ac06a80d300c61cba057c0af0c2121f604a837c907705d410b81ae8e2b192422585c881bf037c03a43db89ee1452057c0af0c0d07fe16d82d900ae08242a240af907602bc0ff83d907b617dc0558397061a0e2a0ffc0af03fe0254055837b0bed07fe0578715072207fc2fa471586f217da0ffc2650e2a07fa358c025010e239a0ffc83b072e0c3428b84f70bbe07fc386859e83ff099435887030586013c348890f10fa1ca2057c0af122207fc05588fc80a301443b341ff815e20ec18688fd03fe2432488c39d0c0524361c885a5027a243416d490f8056054406741ff84ca1a4439581fe921b0a4c381490b913a18ca473c0cf028a239a43ec08703fd02be057839711f902be40180ae8dcb13ac2d440af84ca0d941d080ab04b2096c0c6829310760c340578007004a1b9406746978e1a16aa181c0870d2e096a0ffc0ab04ca096412d830303fe033c015887d009d24261fc82da920f1694482c85b0c55240e2d3870d0c411e5e0728797009d1dfe1ed8265032a1dfa41dc83b0c0d240609e87078e0e0b6a3bfc77f04b520ee308883b11f923fe13281950062119c0db82070e0e0b6247ec8810c0923ee38688f9913a16ba47bc19508ca1112181c0c911ed006e086801b07a60c0a47bc1510e5d02be05780750d9e221a47ac6db0f7114fe29f8021862a015401048f384c61a323b2c2650ec921460ca885091e305743bd88a6846b08d427248ef832a21440db48ed8056035a475c15d0296013a32ec4650cb923a614982da88bf11841cb83090062117c34d8327031e029446b40a981a6036405487a291cf054402748e58dc6195226dc4a1088d01ae26d806b09b91ee63bc87668d430634350476384ca1d8a36bc0250f7203540338015035d111e22386d708812076146881c8d1b14ac34648e3809e238607088dc91bf237c31e845b0c35237e22e84570c2d0596083810b023e017c0b248dd850e09d217ec2fd06e92096249834d09b51a36412868c91b7019403581b691b3025435448d785fe001a29ec53d0a15235603f866891a7050410882dc91a319d41c540cd84460332467c03d021523361ed837a919700f4043810c9193099437f48c787960a1c28548b582f622d2462c23705420932461c1710f9922f611d88bc9183) (ReplayFast.packedGroup 6 0x178221dc04f0d7a195a1eec6b90bd90dee1ac86de86370e2c18d830c85f708dc11c85ca85b712243fb84850c790b0e09082ce858308dc2e741c58a4e0712153c54b0bb90a8623a81fd0979045e088811684d71b8c3c94215875619e20ffc475101d043e19e866e81cb039408741e982da16ca087c60f03d2043c13583f709e6006c153821483d3183c087826b07ee13cc15382d905b608341048622828700ac3b3410f8b0e0a8414985cf04ca1c0c467843b0c09039627580578c0607a416080e504d60fdc0ff801b05b20b6c02b8143021e139c3a5854483ff07a416080e504d60fdc16d810f03fd07a63c882c08287015c28a84a703d2050a160c5cf0c120b0c16080e504d6153c41c83dd0036143c17d837a8a1f0b641fb8171041208fc32786cc87bb116c299850f07ba1682287c42902e216e21bdc5330b460f742dd42fb86aa0e7c29982d905b6081c09886af083a0ee41ec851909421a5c27042c38582006c072826b07ee163c2c985330a2e15fc1e581c50b0205c40ff82db047e139c25342c18c1220e4072826b07ee0b0416c82fb0bda13dc3f58514858320e42c380e504d60fdc17d85af05b2081c160844d08b6191447f861c858305543b2837b05820b0c027835b0ee200e435b85c686f709943b287030a1e1c5c31986e50c390bee00d84f30d32085628a82d905b607a402b84a7028708542ac8142853723542f040e58c060394150829304d6006c14d85130bb614cc41c82fb0b350a6e14d837b0bc1127e22d842886f7127c1bd829304ca1c0c38b862f087618ea1bdc26b0526039424f837b0a1e153e00d860c86f70a4c41c8619003609ac1bd8533085205c4350857b0d4222dc28584950a9e22b42cc437b8c32006c2a982650e061c5c318837b0c85127e00d80e505360a4c13585850b26127c2bf851790ba0daa24fc53305f70a1c46388ad09260ccc1e588b681cb09ac07283af05f61d8431542fb84d61dbc072426b8a1a0b5c057883b0b1503961508293093e03942c786250bb2143c3b240e5893e0394150829304d6174c31584f309fe11ec287862884d70a84149826b0a26177434c859084d71d94149850e81cb162c3b285950536161414986990b020a9c2bf826b02da0a0c01f851705f6001c0728658893f182415082930d06127c2c185d30a2617742c8c5b3054e166c0aa8590893f0a4c363858b0c32099438187170c42127c31346c78b0e0a4c30c86c70c3a099438187170c661b961bd86448d8f0a4c30c84f306d613a411e84288d8b1c0c302468385420a4c34186b708b618642e846b782e210a230cc44d08b620f430c46838d3216522e1c0790cc116ae2d08563850616e22aec4ed0bf111ce23982788aa7184c00d861a8a2f0d4424b880085fb022c17e45118032001a287c39f04ca00c438187170aa510ee149837d06f20254288843b04a9127e1bc851108650f7624a88bc86f7143c1ee42ab892622aa135c2830ac505960b283cf077e0a8a108c55d0ae9044e31980ab0b29006e382801a820701ec1b540db8bc2014627b87ee808f182422b84288037006c02382ab0bc1011e41d84c300a2011c1fb80db05b20b6c108810f0a89011e261805110760fdc02380db00361a0c2e5401b89861d94135883b0b0e044c2868051008e0d9416b864d0ade02542dc810302da13ac0038155004a021c0bd86b7003509ae06d85a0844b016426741138a1a20ec261876500a2011c06d82d70b36160c0aa83cb050e19342d9810302da1b1a087c10f094e139c12740db80fe011c33085ce808f130c028883b07ee011c08982d90422082c16d81310c9a161c1328765093e08941e5828f06f613dc11c866901b609aa1bdc83b07ee0b6c098864f0a8a1b34087837b0482179c03b83950f050896112859c893f16d4112c4f70a2d044e2618765008e014432686a11076161c1fb82d90416044c11283cb0d8a127c35f864f009e1b3438e874e893f0b64105821105b6099416b85c3032a193c2a2825b021e02ac1bd8870844b1a841328599044a16ac3ab86bf0586013c0ca849f04b6028c00341138986014408946a1850e0a142cc40478986011a341c4f70556145e28b864f85b60b6402b889a8857116c215426f88ce09ba00dc28f0035164614186e48aa3098447744c785061e5a137c39704dd0a96017890c85470a0c341413382ba1eb2023c04700a21d9409982d9040e13ac13284490ca21d2446f413388ae1642023c05105b201fc12084e70a2a131c03f824705b604cc16c820b0422083c023855b084a05ca028c76510760fdc286829305360a8415182a50aa201442c185cb0b360f2c0aa82870dca16cc35084eb0c9d1b963e187bd0d8f232c00346a1841e0b7402c84cf08fa1f82028c05105361782028c55105261d9441d805108a2115c2c882650e061c5c18787810b560e7c01882870f861a822c8c4eb0b1d089613287170b56208c372405185260a94151883b07ee089413287170b220144107857b0b421bf43e786c70e561d3a37ec20f0b7101461fb822505ba01442a24591850a0a1c2cc85ab041e128c45f42258afe0a1c3e188ad0d8a16442c086bf0f7a1ec4003833302f6127402782250df9164610782dd00b2133426784a1094611f42c8457b87960f1c1dc857b0b3115462a882a10b9d1f8627588a88aa304ec14982a30542))) (q (q (ReplayFast.packedGroup 6 0xf5e23684dc838f0a0445b83d7038e16423f7c35506511fae1ad84130e391f861ad84e08f5b11b43d647b1805e06ca02fc0e900bd0fce1d583f28f4f14e40b1814f0f4d11ce0e1848d03b90d0e1a8841e81ef14dc3d8408f81ee003c1a1808f01da11cc199454f8762153a3e7c35702c610721e1c351078610523e5c35b0d591efe18488308f7b106403484148f630f1c28547ad86aa139219ac18f0e450c9e1948327066a0cca3d5c415083e048c0b187a7809e1b7425984e28dd70e7c0b0841e8d470b5c40240cd85ae0332063c267018d182e13386a284d7012413545f988da17e2254c267095102961cb80a48b3705742cd457f84c215fa303c52f0c150efe1df88a08a7711a43d342fd873a0bf2042c53501090fde1fb853a87430fdc1d043a387ee0e8a1ebc3f707ad0f561fb83d486bf0fdc1af436387ee0d8a1aec3f706b90fce1fb83f287e30fdc1f8441d883a181a20bc4170c0d106e20d8606883310643034415882a181a20fc41f0c0d057e0af860682c7058c30341498292181a0a6c14d0c0d053e0a7860687c30f8430343bb8776181a1dcc3b90c0d05860b086068817102c303438d871a181a1cac3950c0d0e4e1c98606873f0e7c30344098812181a207c40f0c0d104e209860686b70d6c303440d881a181a208c4110c0d0d5e1ab860686ab0d5430343e987d2181a1f2c3e50c0d0f8e1f1860687cf0f9c303435186a2181a1e1c3c30c0d0f261e48606878f0f1c303452d8a5a181a1e2c3c50c0d05560aa860682b3056430343cb8796181a203c4070c0d14e629c860687370e6c30345338a66181a294c5290c0d14c6298860682b7056c30345378a6e181a1ccc3990c0d149e25686ea810b149c29980848b1f0a0429a82310b1d1c8e18484448d9f0b8c45345f984621d1a151c5a106620cbc2dc85ab02da0a8c24387aa8abb0aa436740af89da183a042c0850aba183a042c0af0b0e17e430380af0be204fc16e82070e4618441c486d50bc211e4042884909de1822042c0f50b7216ac0b680850f5722d40034723815e181c2d0875d10b6165a114c27d0451031e4758191018e1a1a351c7230ca9059613e816484d308ec1268269030a06ec102405f80be1a8c083479781461aca3c9c46d10c51e160c7857a89530574254402d88ce00b23c1c4f50ddd186605586b684c7098c30c478185761b6c3b3445388a610da372c37706161b923bac19504c21d4c3bd86be8ecb07bc255457982e215e23b1c7f9009d1d1e13387468297052c36e40a5861202923abc39100c51d56258851c88871194221411d84c204723a5c4ad08ed18de23285350462121425684dc89b723ac06b44a589b60c34425406b898618dc03542cf88fa1292035c4b108ca147c28e84dd00d604bc35e81f50ef20b3a095c0b30256047c17941f1856609d208ec281055e09cc379857f10d207c408e47498502163a391c6bf00561dea38ec77b05e9160615d85808e33098c3e5471784ce0b9c12e85fc8adb0bb413a80e10bf900b60cb802d0aa108a6114856d029608622cdc22f0ee107a62e581e90b351bf603c88168c4f11b41ac882a8c1712d415e8522886310c4313437b88620dea150c4310541133e267860a8af715ec305431b88620c6a085c43102151b3e367860a8dd32104305467f886219fa372c8990c151b7e47b860a8d3b1a7430546c790a2182a22fc45f0c1519de33b860a8d7f1c5c305465d8cba182a35cc8e50c1509be137860a8aa3154430546b78ec6182a223c4470c151abe451860a8d432254305469b8f0a182a34bc8270c151a0e391860a8cf320dc3054197832e182a337c7550c1519ae34d860a8327064c305443d887a182a0c7c18f0c150c26184860a896712cc30544b98972182a25bc4b70c1512b6256860a832b0654305446588ca182a230c4610c15119e233860a88c7118c3054659886219aa25ec4310979066621881988887110c30544418882182a222c4450c1510fe21f860a897710c425d465188621942258c4b10c150c3e218830e898310c4260446f886211ba186c4310619195632a860a8caf08c43d5464f84460bca322c26701ad039638280e48c8701c419e463b84ce0a042b682f1045e0aca313c2030981188e0b8842a835b06b40364619806202ac478859286e70a2c3cf86bf11d50dbe1b7837301b1176e15782728b6711ec2b540c991d6032434345998062099c0dc4593872e1dd2114c2f705e208a415945918566238a2c7c2670ad911c6146882e86f70d64025846d09c611c41bd45818a5e23d22bac02510e9129e0c684a68a87150c2ba457f85ee0bc415c85fc8af700c423381b489b700c41c884da8ae70e0c37483eb015d0cf61d58718860f004c19e8306871308e427b84e8814b02941c4456d85ee0bbc0ae82b28ad3057417b455985f20cca267c167088d129622b885888770f641bf443582de05c42db81b882531af421d8521025209d21efc35909c5059615887be80b3132c26784a500b102160428164855b11a421a41d3827e100408d81d30ada0f7c0e985690a0213d432982ac8aa71204213454f8a02140c27a8828816b047c05a45458d1e17a228cc455086d145e2b984aa84130a7410482d88a27123c272450f839615da0b2c28302c9129e0bb81b0869302542b7410b8c020d24305405f8216017c0834489858a) (ReplayFast.packedGroup 6 0x4ce01682ff089e063401a80c70afe030c13282eb026600c406b80cf073a0dec17a82310c521cac0a1437b85261dec15782e106f6192435a85ea85ff113c0c8803505fd113e01a80c70afe09943e185fd05c2097217fc0a704a61b6c027413386ee0bac44080c7018600d4132864904621f0c17a818d0ef6094c015813309b2035a175c0c7018600d4016826505fe1f0c17a8185031a1dec12982eb02650bfe01a80c70afe030c01682650bfa0b84053868b04aa06140d180cf05d703e412dc4510f360baa063c861018d02c613280b105e9030e01a87808163210c2fe4035805a00d42a8819111d602c418780d3031a133c061825b0c6902c613280ab11da02c212dc07704ca1ff4298852b0e1e028c31980070e4a022c31040c3899e00d42a8819101a601dc475818d0bbe113c05180c3000e187c04585310a56184c392861c818700d42a8819101a623ac26785df089e030c13280a70bfa06e4224825305da013c051802d06ee0c3c0c6818505fe1e4c2da85310a5603e4003808704b616ca2dac377061e001c04585b4889f09943fe844f01ad177e01685510b5b061428c44cf8b5a21f426745b5802e177a2d6c0350aa2064447582650b59133e28684cf006a15440c880d311d606340c2802d04ca16d406b8843014602ac12985fd009e0c3c30a800705da1664152808b002e11242efc3230c160d5a2dac265006200ac0588614899f00d42a8819111d6099426785ad897e035a267c02d062200d42a8819101a601dc475818d030a099405180a70156094c2fe80070e560bb404585a70c4219cc28284ce81a723ac13284a90dce034a2a8c2650e2e06bc25fc02b0ef61d9a173c2e7110214e425f42e7910214da065c02b10a900d6064802d04ca00d406585310a720e7c1cd853705ce0bb43bd802b035e06e40c682530892033c03b84bf0e5615443098629111618b22a8c6730b62207c2d644538c6218d43ee85e68197032413280cb08a617f41178717014e02c40c681a3019e136607c83a088a7114c01680cb006a032413282ed0ef60aec01583f7037213ac2374453806a0324132823110d214d43bd802b035e06e40c6825308d213640678771001e114c27840cb84ca032c11887928197032c173c22f05ce1d9a065c39d04c600c401a802d01920b5c13280bb05da16640d782930ef60aec1578253089211ac0c2818d02660fdc06582eb0a2a1b6435a80f50bbd0bae316872b0b69032e31885510c6900d601680c904ca0bac0658031073a0e7c2cc831f0f2611ac0d78449030a063430587b90ffa14ac3b880a30c3200d400346198c3216ce31486250b4a16cc31546198e1a16bc2d6874d0b51182e1fb828d0a2a18b42dac70d0b611546410862e8a2b1e6c31481438e1a16b2065c26505c61c2417580cb06ca0e8429888410a6e0994384802d097e184436a8761076e050c318847f10f5050e13287f306f9032e13282e30e120bac01680c902861b3c05180a7019606bc0dc818503220634223846f009e1c6429a84d90ee2001c01a8037099e14542a886170c3e1a642dd455191062204320451591ce18d221cc8410a6e10e2229c083000d050e17182eb04ca114c0a181b888a70994171825908d20994175802d019606bc0c284ef0c26114c31443a7874e0fc2267c5190c3910e638487fd04aa0fdc0c2839b0c5a18ac30986290c4213cc21c8758897f191c3258459911618720cbc1970b51111e420839f08dd096e03b87250e561c342d741978e1a0e7a016c265032a1b1c0168197035d00b601681978056065a016c55108921a740b7819504ca18e437c82930576096c0ba84cf094200b21edc6d30bdd00b641d802d0c320f6c22c84278a2a109c27b884484b7065413286f90c720aec12d80a30526065c0ae804b0aa2112434e816f0d8e182c41d802d000e0054008817b004603641a38447094212fc197833106ba1bec1cd840f020a1dac26485b507b719041ed85e88b6b116423e851509ee16d222cc61f08b217223b5c629107216b2223c195088d170631f85e90b821dac32f46198d8e182c30c47c384ca06bc063802b0e3918660ca883b0bd6186431c82930576192427b85150942111a0a6c15f029a013a3bcc3b70b59131e38288708587147429087790d7a080c1614283850602043e186bd058e0b240a884c69143079432d489b830a226604a8736912b106c20c835507490e661cc8355083d21d61968351083604bc1fa477d873e1df2438c4eb09da015a434c2671171218e44e860290c308744754859820e003c08445df8b0a177c2f5859d046214d4238485180620e7406c48418a72058417a480584c214dc2bf8805029e17f4177483d84c208c441e853905dd20f629c8804907709840ca888c8fd70d4418245178922197202ec06100ba0c92262c2b305e5113e018861e81631dec39880b0862714e43f541f383e6066208cc37906fa220c219844f00aa0c4c08c81ed098a145a35bc46d06aa0caa353c1930d4d02b60518081121e02b4027469d8d6e028c34e48378dc61382418c455086520be05380ce82b30564027482b89e6140439d83af06b61fec20d4829856609ca413c3e30ea9208e1dc8817878e0cca408c23306f50cfe2368231067d20163bd81630afd0a6614c88109003065437c47f9872610523fbc21b09c116460a78163009d)) (q (ReplayFast.packedGroup 6 0x8e011800f032200d40c680a301fe034a011c00f033609940c888eb006a094c17a802d01560c3c053804f031a028c288801906ca031c02e80c50a6214dc01140c584ca0d94007819b031a14440c8804f005a0c3c06388eb05da0bd4062850500450316007819b04ca064447582f505da0634016852b018a0fc407780f30aae0a42079c79f0aee07fc39340c58662001c25e852502f60854287829080bb099400c8365001e066c01a80ab04a6063405185110322029c027802d061e031c06288eb05da0bd40cf886f051a008c29883a1064a01741a780f3066212f4292833d074e0412079c0f307aa0412011c26505ea003c1fb8411000e00460088022818f031c4204035832223ac0c6801904ca030c06b8077114e044c2bf872b0069031e31383a0806b0abc007818502de00b40b380350a6a04ca01ac02d030a0a4c0b380c7006a191c27987610eb21de201ac2bb055e059c01a889d001e05bc0d14167855e0aec007816f07b5044e45382e3055e09940c888eb018601dc00c800f02de044c0b387e903471b4c2f641678186003c0c68265114e1cac15780150336067c2aa84eb052104ce36980c70bd5044e157819111d6063427d80cd0e560a42058c8f90b61006613280b10d0a23ac0b381130032001c05180c301ae01dc04085a5034604cc12a41a3801e05bc15786d30bc900d61ca80348267003c0cd818504ca1ff401682f50266050c21c41338c5a096c31485351209006605881130d0a23ac007802d04ca05fc00c80150022030c06980a7015617f4027830f036e008c12986db08220e8431382448227059c34288eb001e00b413284a5022604cc0bf8015002205ec06181a3014e17f402781b70046061412986db03ae16041ae832d065e0fc425e852483af075c31a862f0b7e1a6422586330a6a18c20ebc5190b76185c30f869905cd059e007826502ce213c35541a785720972099c133000d044e01684a5061e04cc34288eb04ca0e743708843000e17f435540b1805a003c1328449033e044c131846d08d60c3c12281d7073a21340588323068e069c13d8007095201dc007816f005a05d44648293055e0bf417f836f08fa0c742e4436f801e05bc36985ea863b128c21342ff8c8218f43ee85e885fb1f3432086c10c7909ee3bd86ff000d03e613280f8834f09943ff40b184ca21341ce846b08da098c007819f034e1124288831d05f205a40ba82fd01620aec37f40b184ca2134131802d001e05bc058815d11d61dec3438205094212ec198827b0852190431785e909ee2022058c39d005a003c0b7826510a201dc04480450b361dec05882ed07ee0a0417f4337889616fa17fc6d30a890bf6016826502c2068c421836f0112107c20b80450a620fd42cd83310ef6013c25d820483af0994016800f0226098c236846b048a067c31086290c4a075c007816f005a09943e6886508fa18ac2de837302ea0a2c2f2800711e6028c316889304a9075e132802d001e044c131846d08d609140b081430146001c0ba81d6848b0c3c00c801502f6075c1ce82fd034612a4191833706c5075e3148625089616f2089c00f033e069c01682650226075c122817f002a004423780c30b0202ac31686211102058442080d90ef60c4c3b84245801e067c0d3802d04ca001c0ba81770df216f4312846f0c42160431688810d32058442085390c561dec40e835b06f6166a0ebc02d04ca028c389868704aa1ff431088eb05260abc31680d70bca220427b80350eb218a2089c1330226075c122800685d70aec132852105ea0fc40b04245805a003c0b7817708de160412286630bdd0916007819f04ca22320ebc113005a0c34425860502660994440839b034602240038161001e069c016826502ea05dc23788410a721dec1ad87b7083d044e0078265002a030c0d1802d001e05fc23781130b021842089c02d001e05fc0bd830d109602ec440862f0b7e1a642768112834705841cd80d88267028c04180c281ff005400340f98d0e136a061c2650d0e23ac06740358ef608bc007868711d6099401a80cf002a20f429c83130ee2075c07f837a806b003c132819d00561dec12a400f806a113c0c2802d018613640078263018e186a007c0c3005a00d4007844f030a18c4063c4510f35030e0618610806b003c06382ff04ca068c067807701ae00d4061802d04620bd40dc82af08d203e431a85ef0c8212941ca82390c5a1c9432582450fd2227a07cc265006a031c227818d05fe068c067823105ea0abc03b80f906d60e242f2400f818e0bfc13281a3089e061401a857f018600b4099814304b20b840dc82eb001e187c32488830e59003e1758265018e0bfc0998143001e136430d400f8aa2068c1328035018e15fc01680c3089e0bfc06780d70266050c12c82e10ef60a4c1bb818506261dc400784cf0682220c02285a3051620ac30e44cf8346099401a80c70afe0bfc12c82e1037211a42a884cf0b5115460638265089e0bfc0d180cf031a0644358872889b300b42d6844e899f068c1328035018e15fc06182ff019e035c099825905c206e43bd829306ee0c4c234882b0ee218fc00787e906f701141a0c34110e90bae13280c705fe04cc0a181a3006a15fc01680c3089e096417081b9089206143cd85190c3d068e22780c7006a099401581a30e39050e018839f01ad) (ReplayFast.packedGroup 6 0x5942dc42d185a216e21b1c5710b710ab615685b886a714ec2dc41c5838a16e20ffc1d103fd08b611685b8869f1b2c2dc416d82da16e21a0c8a50b7107060e085b881db0744076433d8d1216e219bc7410b710cd641a85b88657074440743238afa16e210cc2190b710c7e3ec85b88437086c2dc431d8e9e16e2189c6a50b710c1e34f85b8860707442aa4039807216e201bc0370b7106fe0df85b883ab07542dc404583a201120e1c1c30b7107660ec85b885ff12342dc42fd891616e201ec03d0b710a3e14785b88447088c2dc404383a2010a0e5c1d1039507260e881c885d7199c2dc41df83be16e201fc03f0b7100ee01d85b885cf126c2dc42b9893a16e20eec1dd0b71078e0f185b8852307441484297890e16e2145c4970b710a2624a85b8850b0a142dc417b82f616e20bac1750b71089e11385b884fb0a242dc423b8782017a0f6c23b0e7d06ae0d58440819b03342dc41bd837a16e20c6c18d0e91076e0f681ef06c1035e0ed85b880df035c03780d881f30a0407c420b91a60a6414b820b0a9109ee3bd82ee816b0d5c1d24067816a019a138c85d06d909be24284af08ee201c28f81fb07d209ae02786e30fc1098e1a8883684bb12841fe425b86a616e212ac4910b71084e1aa821282fb11ac0be859884a70d54375424f82fa16e2032c4e311760d7c46d804b00ca09163558198845711fc26542258f3a146210ac7690449084e0a6841c841b10bc2dc4205845616e20fac27d0b7107ae163827283af07d428f41cd851616e20dcc8670bc106be130868d001e165c07c85ef04721aec39940f989d603e208ec079103103e608e853504c20abc12b81850d1a20ec328880501f218442768514828309f414585ec826b04d416e8813041a151a09ac1350282151a0d3c4ed0b1505660f781ea8193032401085410ac105260a4815883470d543f5419f89da180a07cc26101f20abc2b6419b8c4618920cbc4f70ab90636430863a8307064c3a3417f873e058406c4167898616dc1eb414388f6115c2124133853e093a02bc70500ad04be29b850a824b0d2406741138962149202dc4cb00b61322082c46b0062050c3e081b481ff0c1c19540f98bb620cc0fc888c81e711942714067832a119c03340df8a721eb202dc05b0425034e29786070b22106a064c433086e07b40c440c788ce0cd2062c5350cfd030e29c859105e902d63bd82e3102102c61ac826a815b0e341c1400584c2095417a80b502c6047c0008005030606bc06f8032814f0bd4177815b0521022e09283ac81070f9420d406984c2065423386bf00cf098415c877b0bfa1d42011c46d0045018e1138792806b0f8c1dc841a804700c41cf87ee802f09943028063072e005c1868800802f181403386c504ca1c4c0c8803500ee02ac1c583d90526005c01186cd0481019e30280ab04ca1a4400386050156018c1c88067002e099401280830d6201a4098813d019e169403b80e50b621acc12082390b39020e302826503221be2034c01711d21b12031c6c500c604c4474801680c71b1430280ab04ca035c018802b0df206440ca8063009d019e3628605015609941ca86f90322065402e872f009e050c031c12f061a0e1202ec02b02be035a00bc00f0c0a018c13280ab0d22017400380870b3e022c2fa8017072a0ecc3bb40178c0a0994055869100ba001c00b87030dae0654186870e802f0994012859300c6005c1378397002a02ac384802504ca1b5c03381850372112421b405d8c0a003c05582650e2609c40c2819500ba00c42c983970e5e019c0348083122217ea041c46b037210b4195405d801e181403180830bea02042cf82650e260654186805d0e1d018e13280ab0d22029c003871304e2018c0c88195072e0c3401a40a78156099401280cf014e012c39740a7801e099405586b10b3e003c0558265004a03541c885f500bb01fc3408394806b09940318395015602b403a8887024e0eac1f986b301e100b60b888848047008c3dc86108047184401582650f2e00b40518265004500b603b87c68047244c0674019804a21e2008c265031a129c43f86e2801f12fc13280230df2003c00880f90146029c07f80a7002203e4051800f003205fc00340198022099406c8153003200d407c8095004600b4007816f016217e42c0805c81630044254826501b2054c09880d3001e03e405180a70a22006401a802d061e008c0d385fd036e11bc191834706c60cb4197800701de05ec05882eb0a5610141d983b10b5d02c615b84bb040a07340f8840505020ecc05840a7801e05dc00880f9012a008c13281a70bfa06dc224816f06fa10a4317405d80ba1c342d3405d80ba2204181405d919a187a01ac011003209940b0880301b100460118265006a214c00840358192008c13281a70bfa06dc00c8365001e00b4001817502ee00d42fc85810742111c18985390ef61dc41a0804508e213c201ac00f02ee05d40118265034e17f40db802d08de0e7c37f829305760abc17f84530e2a1ad436c85ea802303240118265034e17f40db844900320d94016800f02de001c0bf801502f6030c04a80110ef6111c17a82ed074211b401a80a7051a01740cb88cd066d029e446854f0b82112c2e3405d8a560a0414685b100fe0f6a01ac5c50c6218f42a988cd0fda191a008c17f00220c7c1d0835b08dd)))) (q (q (q (ReplayFast.packedGroup 6 0x184201dc4f5047213a200fc4fb0e0a180c0a1860d0076199409f82dd040e079c424805f00a6180422d801f00aa10a4212823d0e0e13a427e81d280bf0a4c306860511fa0de4329861107b2044c2268433086e1d94108818880a70e3c029844d0d1e10cc21b842502de12840c2847908da137c0d9834706321ed2029c38f08c61efc184866b07b2025420180bf068e1e3201dc0bb1092175c0a1860d01c6139c11b82390d9213fc2e785e1075e11e401d824702de017c09b871105ba030408b81e700a6196a02fc22d0b4100ee11c85e100ee01e411e85a10b5610a4347805f08b60e0c199803b0c01038e0a1860d0176175c42484fb048208fc38384e900f205bc30884f50b421784113856305460cd419983e3077d034e1be8604818b0f9c30840bd846214e406940b3915a1682055c10d0b41020e3bd82e106b61392035c1f504e5019e1ac823480770be401d40438782168201dc3cf007e0d1201ac1bd0b220dba016c5d30f92160a002c0830b0e00ec29983b900d613b418f83310086168403c800500ce0e94016803505020acc285827510520eac42f80eb0656225420a86dd04be04c42698815018200743cc86f4805b13b4002808300ce0e94035802d0a6601241ad81630711023e3988590806b020c021803480cf010c2d080830b0e00ec29983b900d60f841d6806706b6023c26b80ab0cea0e1c20981b905021312047c083008600ec1dc853300d6142c1408035806a1682033c0670a66001401d83b909da020c1f8813107c2010c2d0858708ca01e405e80950635019e0358533000a00ec1dc84ed01060fc42c883e1075a1e9c186800b11a1001601d83b90a660d5400283e10ff100160478355010600ec29983b900d60c7c275802d046211b441e877500ce03140c88004811f13b404185870086168403c881500d60d5401d85330772020c2c380430b4201e418f84eb0166023c04c80bd02620fcc20d40b380d600ec1dc831f09d6175442b862e811f10442ec4043805a020c01d8533077201ac276831f065a0a340ad850b01660d5420d83e507561b74021810702120bcc047883d0f4902ce299803b077201ac146815b0a16020c276831f065a00b41f8835b09ae010c17983ab01d2038c073877b112a0b5405981330715020e035816101ee0a34133808281ef03dc2d0408380d600ec1dc85330a160bdc36e84d7010503de299803b077201ac18f80f702e2063433185e081ef01ac29984ed09d6189446a818d0bd1010e146810910b2010a055c03b07c202a42c380ab072a0e1a054c4ed11f501ae01684eb01ed015e02b8602807713ac0cf803b005a18441b280a900d503de30884ed00d6180c054c02d084d01ee0a68395015101ae2fd80570c4900ee035807b0b4200ec140803500d6003c01d828100f6168427680f7024e174a07bc07b0b4200ec14081cd01ee049e03f82fb048103de27684eb10ae189201dc4ed0c0608c429984850a16034c2c383af00f600ec2d040d382c21e3a03dc53307960a3445b406b8a660ccc155888f0b4203dc14083510a6600b411884e509c21194218803504ce210201ac1b90b0d00b61318035005a0f8c0bc402d82be00b429980d30f96148201dc07b06d100d6093802d00d605841318533006a205c299802d007601ac06983e90dba013c270851b0db501ae01684ed0a66049c01d859102be034c03583e90dba037a0afc2631045049e016835b0d5a14cc29083e90ec501ae069841f07ce0e9201dc2210f6500b6299802d024e13b403583c706a20d0c01d842f02be048c1f384a109620534027830f054a20c41d3415f896a075c270403b805a14cc01d4127892601ae01682630a660ccc1f183b9007710643de82c2805b098c09383e302f213b42eb806b024e0f9c299840709d60e7c285803b050a057c317802d0c2900ee09384eb0812102c1f183e907ce098c135862f066607ec2f384b5047208fc02781710076086c3b8426b824e057e1ec8378824f098c299815f06a20d6c20785210a3a12d40278127075a0cca0afc26b0a66098c0cf87050b0e057c411841a84d714cc13188230586106a131c53304dd07ee21c83e307d214cc0fd83330926098a0fdc53307d2121423b851f03f609aa21cc5330a3910be2998493078e13841a181d70dd90876133821d05d9035e10b817b01ad10b64138610884f109c3084327872e00c42368683061215cc193442788420d9402b85f0882301fc40c415582aa16821e2c223039a0bda1c4c41f10da10721bac3af076a0dd4044c0890b4109f613e85a0831705dc0c5416d82da16821b1c3c50b4107960ad85a083b7076c26581e503ce0d820d0c46d07bd05f61c481a106c5031e111817c814b031c052800687eb089c3d642538a72094a1f9c3d909a90fc620f841b07c20e921edc3510a250f5e118846904c2002c061401f83ce030408b801f0cb504ce186866e8137026c09943d58b2a1c1431540ff81fe01b21d3c5890e0a184a122c245036d070e0e1847683a3174c382858282fb05f42dc4019803216e2053c1d1014d05060a085b880c7018c2dc400583a200121d0c5170b710e4624c85b8871b1fdc2dc4283850616e21c4c4730b7108a611485b8842f085c2dc43858fc616e2047c1d1011d0e0e35785b886f71a8c2dc43738cba16e21b7c64f0b710db634d85b882cb) (ReplayFast.packedGroup 6 0x1425684b300960d641a6804f01160c24199843d09da1f6c033825f0235022e02584b301da0d64027834d095a00341418281000a0ccc27680eb07da022a075c02f096603b40258359009e0d34256833300ce13b40068283050200141c5808b8eea046a033c12d0115012e02585090019012e29a82d4805f00bc1de83cd0c6e0cca017c603001a0a0c140829a801b00bc09480ed001a0c2423180050b9e22040cb85e6805f019c144812101da0034184810709da001413383a304620cc429a84eb08c6012c075866f009e0d64099802f02d203fc1728272809708c40f88279009605a4099412984c20482033c12101da003418481070a6a13b4231800500ce0b8c28583a903e2098408d412181da041c23185350252019c28583a903e208c426e82f705de12cc090877b047904a600680ed0a6a08c417b82ef0242118c09c84e3063204a40954139896610f43a9804e82570d6426b8693009d046e44086210baa07b42f3400d801a099c0768463087e12cc00688eb0a6a22c2006c0ed08c610fc25984450a6a08c400681a5033a1a4c2af400d89da001407684630a6a13ac083832d087e046c268800d07461114198828906561b7c118832506760004095838b075609e406d411b820e14d400282e30a160b541d7834702361012006c321001a0ca208dc1390b0d041e08380ed0a6a118c0cd814908c605ac21e811b104a0cca0cdc0ed08c610fc0768535095a066a083c4ed01da14d42318107029319e40cd410788c614d40838359069a0ccc25684850236052426e81f903920812083c4630a6a149c083833283370ccc1a6810789260b52076c4ed09d60b3430081ff08f20a240cd80050a6a1c3414180430c4608c433782db01da1d6c33485e881db0cc407480ed03e209e40ab81cb0fce041a0ffc005059a14d4171860303fe1cf2171c2830086142a16dc26702a60bda166c63705990b562328700859b14d400282cd06660b5430942cd8c0614d400284c305c60b6c166833285c7001429a82e30e1a0a0c2328231093e05bc0b88289060e078c030835e85c7001429a82d589260b36386828304d6142a0ffc3af07660a0c285406b88c60f7a01ac03500d505a60ff81cb02d21ec2165c03902110b260ba821a846b05d411a82a104e508d60ba8234858709ac1614027804e021c06c42c782ea18e2162c02f06ae00e403642c380860cca15fc211009d0af60438081000d0aee3b381c7009d0ad60e2822084eb16ac0708274855b1b8c41642ab852e0e32152c465087d0a8e0c3821a853312841fe817a85230d541cc846d082a048c07b86e30e72156207ac0f50521024607a8090808b03d4022404181ea0102077c0f501dd03c607a80f0811b03d4046410982121682083c1070b410a3e14785a0852b0f2c2d0428d87921682143c3bb0b4105160a285a0828f051c2d040398072168207ec0fd0b41040608085a0807b00f42d04087810e16820abc1570b4105460a885a082a7054c2d0428587a2168213fc27f0b410a0e14685a0810302042d0403f807e1682137c3cf0b4109ae1e985a081d303a42d040fb81f61682070c0e10b41098e28683f6847b143416a423b8a1a130211ac5250c2108b628e861084431484308421b8a3e1842109c5230c2108461f48610841714c430841fb896e18420f7c3ef0c2107ae163861083d30b2430841d7857e18420e9c2bd0c21071e1658610838b0b3430841bd87d618420d0c4b90c21063615a861083130aec3084187896a18420bec4af0c2105ee258861082f3146c3084175858a18420afc52f0c21056e29586108293071c002408385c6020a09fc17502f904de00783d6826b0e7c109413384660682008c4690021037e11880de825311943534127844e0ab2005c00f0015046e242874a81cb039430141178bfe001430641158dca005a086c1490b41007e382860309de007a07bc3e30c21007e304801f0e0a02bc30140c189da012204fc5290c21012604e810d009205c446b404981ee02740248603022e1c342d087050b0e0dac1b385cf06f201dc1d78813038a030430685e104160a542a6809f0add043607b810c81830a3c060410d8e42173a07bc0490c061c142c38379002d027607b860e809303dc30780f7013a0f64301811700920434306808509121482086c6030e0a045c02485870492143407b809d021a193438f820f11a60a4c08d86f103de0fec26684510c71043607b809d0092180c38685a10e0a161c1b583670bc201dc1d7834e8093180c08b80f7013a1c342d087050092183408a828f0b0e0dac1b385e100ee0ebc060c0c1063a043208ac71f07f20d9a024c603022e02741ec870d0092049c1b0829d0229012604285a10b9607441438129048e01dc11d82ab0092142a094c5a10b960a1c04284eb0bb205c414481e9050604a401b8006824f045c1ec80850eaa061c08ac23707b213a404281170a1a1c342d0811509f204d208bc4c70c2102761ec8603022e02741b385cf07f21c2a04ec2990e0a09242c380170416153404e837c822f180c07286110c1a183c11c870d0b42021408a866d11ad04560e280498a3a12bc46040378092085c01b817b03c5044e0608610821b013c35e88e081ef1f1430140e78cb2077a071c75d0b15037611b87730fa103060de81ea817f089c232801880bf045406e40538a5a)) (q (ReplayFast.packedGroup 6 0x16441748187042608a407b8340835b00ac10586090236178427a816b0056082c0d681d5042506b601581490c1208c4133820b06de026c2f083d9035a061c04581b90b1a160c2c482691106092c1bf41ad842200ac118820b009e0d6c0d681d5853218220d6c38d09c607640d6419780e200ac304811b03a9058e304845700e200ac0a7c20b05ea081c2fe821104261284115411b909200d2038c6090056082c075816300e2046c240814f0c1a0d6c338841a829f046c2bc8608823701c401580eb02c6082c08d835b083a106c1b8814e823700ac0c6860d03aa1822038c02b01d60634105807103d2046c07a8196813f058c04f419782f203dc0cb414f82c6053a0cbc02b031a18240cb81d50c19027e1cd809e83ab1e0c2f0419783ae03ac105835b04ad053e0668602823700ac075820b00e207a4304827d090215e430688c3029101c60158189031a1824038811b05f61cd208dc60900560b7c0c480eb02c6063408d88570b9d046e08c836309e1046601c82cb0c8602aa038c2df04ce06240bc80eb02c606342c1858509ea1bbc306885700e103ee17882ef029e07da079c20b044102e60f2827f05e5022e0c3808a806b082c0fa8034813f099c05c409b83ca09f4179409383f6086a038c20504160bcc0eb80eb06b6096c155823d01ee0cca02ac0c504160e4c3e780fa805700ac27685f1003e01542c3406b82f6065422040558c12015403582cf0c1a014c42485dd05320b2445985e080d70154307802b0c12050c306805300e2014c113808704e603cc19c829700d5021e22680c90c0101563bf860f0c120a942f8802b073618240a1860d00e2015406280ad02360f0c186806a80e30e6c0ea40558c1a0c2c3028279046e113404d8601044a01540ce402b8232182401585f1000a183404f845701261284107819705b100ae08c86030e0a161c13b883904ca027c1478155052a0a6c15d802b00720b2c16880ab00e2021c00342778c12180c08c80050c1a027c2e784570f220a3c14a81298faa109208cc6030e0a161c08c860904ee0a041bb80170251085614f82148503212430442778c120a040948265059e05c4306805304ee18740188023026a0c3c35c42778622221414c830b04ed0a0630482cf0c1a014c2408171118610ac0bd860106aa0a02079c17b01e504662eb86090c1e046414682a580a609d2146c60302861ea4306811b072a03140aa8419050e0a3419941198232014c30681430c1d0a6e10882b48233183c0a1860d023211341398297051601aa08cc1430231044e2d5811282331834212847907ea09cc30281190c010a4622b860c850304d4156427b859e183213cc46502f610fa13bc195088507260c881c8813308dc2b28099052610ec109427582861832139c17b06e509be3c18584838f061c0e3411b82fa046a12bc2ab04b60cca10cc28b066504d60268134838f071c1094203859e1822089c113034a013a0cdc1a50226066c05541eb83d60a8a0f8c261055e07d410181be83df0984105808f027217f4108804a811f0624130808e82eb05d412b41d587ea00c408382910d6d04d6108813482a3082c0f2818904c2060a0a4c23108ca082c0a4414582a2051402785ab0225073e0ab81470226013a0dfc2230f5d03a607481bf021303a416581090566075413b41bf82ae07c2059c18d0165035e00181cf01ad04060f783ab04320b2c07582f281f703ac110403d840a0cf40ee81e3037e03f408080fb007200f402782f30f12001a12fc6dd0ad1090e0bc841a847b106c08384e084530bcc20684e0807f09bc01f80aa840722442c841ff82ae0bb20fcc1f101c2013a0a4c17b09c60d6c0a441f3870a051c0ab821904f507b60ab804e83d3058c40d41cb845e03aa0e4c1c704ad06960f48274833b0d8445082d8833700e402741978526086a0c7c20b02c200ac075818385ea17f41088220829303ac0a44181803e16520bfc2110bf905ae062822082d310fc08d830a829305ec0af821a8273062410582f481bb00f404380aa8143003c130859510ce1bf446c85ec8013000c00481f30ae901a630e863f08d60374391863300d213bc018869d0c56177409c846b014101a630e846b00d1037631f861d030a06542ee81490c6605a40b581950bba064c0c284ef00621cdc04a817f029a03720bfc62b00921c342ff81530c8905ae0ca85dd031e064c0c2816b09de00c41cf862b009217fc386826711d61cdc04a82bd019d05ae0ca85dd030a05a63a28594829318fc22f8149071e0f520a4c1950bba061444c866a82730e7c11b824100ee01fc0aa887d01a101a639186330b2a007c2ff80690ca61772050c4ef006218ac02481390bfe099c47587470e1a15ec2fe81810102028209cc1930e4618cc44081a10ced04ce0c188ea81ab003c2ee824300ee08dc133803102fe2204319839701aa0254331866d0e6e17b40c282290bf2098a096c239046e17b441d85dc8257183c27680568253215c2ee412188b6109208dc0c50459041e3c380ff800a183a056c0c5015903b6101823b048a00ac075c1d703a6013a045c46d06aa14e433d406b885a0cca033c77b056e0b841ad823b09c5012e0c48220805f14d4006817b0436075c36e81d3009e01ac1168107037a0c2c152400d8a6a03b4231800d005e142433e402f805e0034141828101da) (ReplayFast.packedGroup 6 0x2fc31980a50c390146015824900ae01b40288267049200542db8609028201c4018846d00d610d4177808500b501c630e858f0bc501b6304802b00ae00542ff85f30512021412e816680bb0c2434b404f91221aa40df811f03d901360fe823a802b080c00a804f0b0e0474304401585020054015812b022e013c306800f017a08c413380050bba03d442082930566017404d4015809e005442d802a802b013c304870d002a183c08e81a6802b1834027804d0e1a18240b8842900561824224844d08b6003430e862b00620e74118826701b20c0c00a8792809f0a04036804f0c1a00ac304877f00e600342e7883b00e101ce015812b0bfe02a42c3406d8c12013c306817100da1dfc2e781e10f9a11e430782830a6a142c142823f01f208e42f2406d805604ac2ff85870dea067a02dc02b0c12127c06a861c809f013400782c10cda1822026c02b025617c201fc15f016d00f60c4822303ea1aa441d86f305da047c11a83ab00e603ba015c03f007a00ac3ae8609007a0324026804f00b609d2027c609005600f401f804d0192050c306815f007601b4098814702ae0b94027818704260f64201834704c2055c0a3804f030e08140af84e105160aac17282130b9e030419981bd0132179a036c20502be09f4179818d0bc1016e13e815f040a03c201fc03d019201340158609007e0ed404682230f1618340af873b09ea17840c681f505dd00fe01e80c9009a00ac304806d011a016c0af860d007e088c137827d031a024c176403f8c1a1e0c0a9827d012e054c13e803e812f17940c68322807f0c8c04480ab01d600fc1ae80390b3502360468586812709f40e7408d84ce0132036c609007a0324026802b076201b402d815f0f161832036c3b104ce1a543a682230b0a0304306405b84fa088c078403d815e183c01e805b0c0600ac1d9827080b70324026826702b60f1419b815d01d500f601e860e808709f411182da807b01340648609011a00f4017811b005e18340ad827d044606bc078806d0b16174c02d8507008609ac199809303f60a4c0758361007206140d581e280b7056c13e82d70a1611e415c82ff03b60ccc05985e5012e016c250821b045a0b94080406d8ede056c05c403d80560134064860904fa00f4261844d02b6088c07880f3075e141c07e83d907fe10041a3813106de03ac01c806d0352078a07ec15b04fa08b411082a101d600e40e040f382b6113405cc27d025100f6111815b04fa1834144831f0172030401e82eb007203f4075836e807b09f411180f1007a05f445740d98062119c07980d88247051c0f640fb845e07e2064c0fb0c1203240268171109204b411f4119801e174a07dc60901920134017827a81e720fc2fe813281e30bbc17b815701d5038613f818d04c2224437980e103f217f40ff40d784620302064c71b0c1103060af818d04fe07ac1798221024607b205cc15b03a60a8a05bc0b705de052c178408d811a013205bc1d704be03aa055c08910a102360a9826702b60a0c17881cb05b501ae3618244809b17c401580c1009a1824046860d015602dc0c0848110ae02e4035844d084902e600f8582816f1824026817110921c6c42b85dd04ca065433181750bd902ae0268609109217fa030c0610be50236101804d809a13b42f88049005501362f8801f009901ae232806a809b183c2f8802b0c1202d404e80b70b0e1134224804d027a0ed4306817b044e02ac2b5404d8c1a116c11380b908461c8411f86630d920ebc0268265011a1802026c04d0b9502e632f8503075e01342f040b7813a161c30680b701720ed430686c9047e05bc064860101ae173a064c3b5027a0b743f881e710261f5c32d40b9884a089c05c84fd101618042e78265011902e62128479044e1a54364823f02de032405c85cb0bc6035e13280628193109423c86c9047e05bc34a8089044e18042f085ab073a00c423681e3009a06cc07e87d0816f161c212860d044e02dc06b85cf062a0324132801d0ca9035e27e880a816f0d2c34a80b70b9e178406482c6817316ac0f18039022502de409819d053a14fc2a440358b5600d205ac1430c1102ae20284790f2902361ce803108da1e4c426837500eb1aac2884061864e17da026c5ab011200d60a2819a805700ac02680350c1200143068061059e0732030c20b03d203ac10580fb043500de10580f302fe02e201ac04d006a0014101860c806b013401582670b0e082c0e684ed006a03140b5818d03ae03ac0e982e5006e142c20d82ff00c2035c0dc82cb0fca02aa01bc20b006a05ac0c682670b0e06e414a40358416099c2c38037006a023a01bc20b039a13b41338261031a075c07582e5016e04640468139016a099c10581cd09da063407582e50232023413081d7016e0ee4078882305fe00dc03a813f000d04e607581d7031a082c0e680f702f203c409c83910a1504e60e6850700ea00dc41181c3000d046614a8119016b1ef405a841a82370a4430440c3841605840c1405d872a0d2402e409b8bba18cc3e98587013e1e443154035806a06e2047c223013501c645985ec809b183c015804d04c2023c09c82230462058c306404d80e200ac1058609032e1834118811b035a030c17a804d030e084c20680a7041608c4270821301ee0aac10c41ad8c12065c3068071109200ac118820b035a))) (q (q (ReplayFast.packedGroup 6 0xfe3b0801f004e00341db858b00f200fc31486d50482198423f82390ba607c42f2403f808e009e013803f001e003400f807a807f009c00683b5006e00c4057885b0eda0054133800f007e08c40af80f503d60912013c00d003e0232006c00d00d2015c1cf81e5001e099c01885dd004e01bc11b800700e202aa006c06900ae02bc02e860d001a00ac06a400d815e003402ec25306aa14e4143833e80af183c034805700ba07940a880910019017604b805780ae024c160805c81270794053860d08fe1b5427f802b0125029e06f83550a7211e4083807500c6106c19986d501ed015e00a81e5014a1834228881f00ad029602d80de81230054130803701be20f429c823100ea019c17a40698122003c00a809101921f142ee8153006e099c01880a50bda09fc03480fb04890296334872100ee05bc067889b0369026600f862a8127007c27a85e48123024404980c8812f09f401b8223016609840d8889703221dec09181be81271f14069409181220abc13f80e104c22244091857f1172098a048c0c90f8a030200ac01500e602fc01880a4811b1c34071862a802b013c00a408580de024200ac015003e01ac03dc62b0f221772035c7a90191018602d8084808f14e411888730f59005604e8099002a14f403080cb0176011c307806b0c1a17c42e7820f08fe180422e871f04120854326406b82f6014c0b440478c1e01ec30680bb008e0bec300845d00d501ee0bd80530151011e2d5808d0c1a02ec300845d008e01ae11f806b004215042ad40478b5602cc27381a5022613fc10b8039008d018604e853d012e043400a820b00560524306806104ce010c17d80d50bba090403b807b0616024c0c2824d04a20a4c04a87bb014d035637b85e080c3027429e806081a70f742c340cb803e180c2c3854b03a101a6158821c802b027400a809700e60e7c01880690b9e043411b824100ee034404a80d280e7007c2eb406180560bec064805d8d76161a02bc20b0446023c16280ea802b007c00a80e50be1005600f809d03ca017402b82fb002a174c35d858280bb0794133839f006201bc013800700e21e1200ac23701320054306853906aa037c23c81070f560e4c36a86330b0e17b41548564802b026402e8311002a21dc066405d803e17942c582a90fa60174310405780ae11e418886d50029015e04e831100ae037c30688770029015e02b806100e60ccc13f828701d1025e0d080968193007c301409d809e007c04e40c7803e218c30740c1854e165202bc27d0166088c02b4085810a043c0f140978326025a028c0510c19003643b860c80130024006406988be003200ac01500d102fe08a800c817b195c00640b987b6003205bc137001902d60c5800c8167093c00640af818e0032008c011001902ae082800c81530e8400640a58d3a003204dc57500190266230800c812f19dc00640938d420032046c36d00190226093800c810f0d4c006402980520032042c20d001901f6189800c80eb120c006407385fa0032038c177001901ae00a817280c7123c006406185ce003202fc3010019016e12a800c80a311a4006404f89d6003201bc46b001900ae0c68036803f13bc00640158842003600686030056014400a885b015d005600680510056005430185f10256007c04486d1046e173c132875711f9007e00f8015801a180c276860f002a017c027803b80761782027c26104fa0abc027404788f2078a006c05106ca1d0c0068705008d015e0f1803900b5011e028870d00560d9402b85f10b0e003c015836500ae17c4015801500c20a3c023816f0b9e036c2c3815300d50186261874300560d9402b8051002a17fc13180430b29016e13e816503f10146028860300c2016c03181e5002a01c41bd860c80e302d402dc063002a09f402d88050c1d016e03181e5002a01c4133805b0c1d01c603180150b0e01c42a585dd052a079413e85dd025e04241c8407181b600aa031c06300a2180a036c85d0cc1018e03181030b0d018e030816100c600540664063802a0184007879100c501ae133822306460a4c15980cb06c1018e0b085dd04ce016a030c02b00a2015c2f8405b8a6e0f12028c0af016a014402d805f805620342e7405180a20e6c00a860d044e099402f846d0062018c42680750d6d017e028801706ee183418586df049202ec043860880a3014400fc587003e17c2028c60d00b6014429c8267002a00ac113816105ea0a4c1cd84f30a020ebc3fd841880a318342c3801500be01442e7405f80560014169405b81fe1832028c83d03e206e413e402f89422222006c6030056015c017800d03c21c34306801500be11e4028800f0b9d01462ff8085051e211c1b3400d805e005401580570b6e183400680510b0e1f7c13e85cf04c207cc042860e80a300542db860d0bfe17cc2c38289010a01f43ef8167048e0a3c028400d802a00ac02d8267001e17742e88535001a0cdc018846d00d5016e30480150bfe17cc2e68289010a00c4236826502ce1ba40db84a1089a1fd2017c0150056015c2db860d005e017c23c805b03c1017e090860880b702ec304802b093e05bc3868881002a17c4133827d02a6010c17681e303ba02141498039037615bc159805f0bda13dc136402f805e175a028c50b058605bc23a81dc805f00ac4408057002a01440308267005e) (ReplayFast.packedGroup 5 0x32400180730bfe003c306805104ca004444e800701361b8c11981c50ecd003e00f800f000a0124006c01f01ca1834006807300a604d400986e3020e1eb2006c01f002a039430085cf08aa10cc104800d0a8612aa009c073002a014c1aa839f00461054062830e801f1834007807300a2089c13280110032001a007c01500e6000c00f860d00b601440598227010e027400780070346022426f8053002600c41cf8023016a0c3c0a680d1070203942b384168027007c00a810f060a077c197804c801f01cc00a80b3004a004c07381b2801b0084005c0bb00e5002600a8451041e11fc38f82d902220162002c5f100070034007800b0006003400280090526099c0c78161009e00a42ee400984ce030a002c00b001a000c0028009003a063406a401d802a099c228802680130054133818f02c2082c004830d019a088c17a829301d600a400e81188053198403b8124800b0584105805104ce1834002875e804f05840a7401d815a027a006c00d009e183a006c00b000607bc00685870b86173a006c0030076002c01540058462082c075835b017a138c08382428007002c00180270c1a001400680510462003c13388410bba0b04149823f02de1e840d8400d8c1a14e4028823104ce210414986d508f200bc26e4003801a000c027801500121162001c00d10ee000a006c60d0016014400e80050a79000e00a88c50016183400680030016014400e801f00da00b2013c8c50029007629c8009016e20f400a806700ea020a001c0150c1a0014004861d08aa0054102805b0a72014404480b309ba02e41a3835b062e007403e81b304c21964100819903be000c020400d8c1a002c29c808906b60144021808f04fa1dec006400b80160054004810a8017013c005800f001600a4306801502be002413380510462009c032818711d5009e00a815f0012099c028823105ea01940be80ec801700a4013800b0c1a02840af83b50a0611e402580bd07b221aa005c0270c1a00a40c4815f00120984028823105ea002c0914027804e00cc2ca85c30bb900ce3ae8586804f0b0430680270f8a1aec2ca40278052026406b803a801b00340134029809e031a013c0090c1a08c4059860d00a20182006c0150462002413e805b010e02cc0f1805f03ba00e432c803303650026027860f0052007c0078015004e05841cf800d006e099c018877d00120212014c03f003e003401487a90986162c03c86610482174c273823904c213fc2f2847f007900a6306803f003e005402a8047061e1dbc0138355014a082c006808b01be00a42c88063008a106c05882be80ab009c314808b0b22029a023c02700a9)) (q (ReplayFast.packedGroup 3 0x2c004401986ce032200bc01f009100560ac801480271e44064401180360322007c4510029001e03f80c88007032400f8073000a01240aa8001003616ac0b680dd0006001a006c03b0c1d000e04080348003007c0398003000a012400080a301ca0324039800f04ca01dc03f81c904b205540e287a3019d000600f80050092003400f80050092000c000860d0022014c00f808703460222008c01f01c9000e0018077001f0dac0644003809e18340078003003e01cc02480e500a6005c132801106f20f640e3837d029a02540678025000d000e007860d000601cc02882650022001c012809b043e1b8c0a6882e8007) (q (ReplayFast.packedGroup 1 0x400780110006083c32682dd022200240038013027619a400a86f0801300040028017000600243074003800601ac3074003801a000c1d780188013) (ReplayFast.packedGroup 0 0x4f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h58 h59 h60 h64 h84 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1174 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u33 Z4079 33)⟩,⟨Z467,Z1530,Z2771,Z467⟩,⟨Z696,Z1758,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z696⟩,⟨Z909,Z2214,Z3941,Z909⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1217,Z2541,Z4132⟩,⟨Z520,Z1560,Z2806,Z520⟩,⟨(R u71 Z739 71),Z1865,(R (R Z3260 u123 123) u125 125),(R u71 Z739 71)⟩,⟨(R u84 Z1001 84),(R Z2270 u124 124),(R u33 Z3966 33),(R u84 Z1001 84)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2642 u113 113) u123 123),Z4157⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1590,(R Z2858 u103 103),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z778,(R u101 Z1940 101),Z3357,Z778⟩,⟨Z1054,Z2365,Z4011,Z1054⟩⟩,⟨⟨(R u71 Z364 71),(R u84 Z1425 84),(R u84 Z2677 84),(R u71 Z364 71)⟩,⟨Z628,Z1634,Z2909,Z628⟩,⟨Z803,(R Z2060 u103 103),Z3505,Z803⟩,⟨Z1126,Z2409,(R u33 Z4051 33),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1184,Z2466,(R u33 Z4091 33)⟩,⟨Z479,Z1540,Z2784,Z479⟩,⟨Z702,Z1799,(R u122 Z3202 122),Z702⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R (R Z2220 u105 105) u123 123),Z3948,(R (R (R Z938 u3 3) u17 17) u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z1222,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z4136⟩,⟨Z526,Z1566,Z2824,Z526⟩,⟨(R u71 Z746 71),Z1869,Z3293,(R u71 Z746 71)⟩,⟨(R u84 Z1010 84),(R u101 Z2311 101),Z3974,(R u84 Z1010 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2647,Z4164⟩,⟨Z579,Z1595,(R (R Z2880 u64 64) u184 184),Z579⟩,⟨Z788,Z2028,Z3385,Z788⟩,⟨(R Z1070 u69 69),Z2370,Z4016,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1469 u30 30) u157 157),(R u84 Z2686 84),(R u71 Z369 71)⟩,⟨Z635,Z1644,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z635⟩,⟨(R u65 Z843 65),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3610,(R u65 Z843 65)⟩,⟨(R u7 Z1139 7),Z2418,Z4059,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1202,Z2478,(R u33 Z4101 33)⟩,⟨(R Z491 u90 90),(R Z1551 u90 90),Z2792,(R Z491 u90 90)⟩,⟨(R u7 Z713 7),Z1818,Z3231,(R u7 Z713 7)⟩,⟨(R u84 Z948 84),Z2253,Z3955,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1226 84),Z2594,Z4143⟩,⟨Z538,Z1581,Z2837,Z538⟩,⟨Z758,(R u101 Z1901 101),Z3300,Z758⟩,⟨(R u84 Z1018 84),Z2341,Z3979,(R u84 Z1018 84)⟩⟩,⟨⟨Z334,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u60 Z2652 60),Z334⟩,⟨Z594,Z1603,Z2888,Z594⟩,⟨Z795,Z2051,Z3425,Z795⟩,⟨Z1076,Z2374,Z4038,Z1076⟩⟩,⟨⟨(R u65 Z418 65),(R Z1494 u89 89),(R u101 Z2729 101),(R u65 Z418 65)⟩,⟨(R Z649 u69 69),Z1655,(R (R u122 (R Z2998 u90 90) 122) u124 124),(R Z649 u69 69)⟩,⟨(R u26 Z882 26),(R u122 Z2155 122),Z3823,(R u26 Z882 26)⟩,⟨(R u71 Z1158 71),(R Z2430 u103 103),(R u33 Z4065 33),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1210,Z2484,Z4109⟩,⟨Z503,Z1556,Z2796,Z503⟩,⟨(R u7 Z723 7),Z1851,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z723 7)⟩,⟨(R Z969 u67 67),Z2260,Z3961,(R Z969 u67 67)⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1242 26) 57),(R (R (R Z2619 u35 35) u59 59) u179 179),Z4151⟩,⟨(R Z545 u67 67),Z1585,Z2850,(R Z545 u67 67)⟩,⟨Z771,(R u101 Z1934 101),Z3310,Z771⟩,⟨(R u84 Z1022 84),Z2358,(R u33 Z4003 33),(R u84 Z1022 84)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1390 u89 89) u123 123),Z2659,(R u7 Z343 7)⟩,⟨Z598,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2902,Z598⟩,⟨Z799,Z2056,Z3472,Z799⟩,⟨Z1122,Z2382,Z4044,Z1122⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z1498 u89 89) u125 125),Z2753,(R u26 Z452 26)⟩,⟨Z685,Z1749,(R (R Z3129 u45 45) u53 53),Z685⟩,⟨Z897,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3866,Z897⟩,⟨(R u71 Z1167 71),Z2439,Z4072,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u33 Z4085 33)⟩,⟨Z470,Z1534,Z2780,Z470⟩,⟨Z699,(R Z1759 u97 97),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z699⟩,⟨(R Z915 u90 90),(R (R Z2217 u105 105) u123 123),Z3943,(R Z915 u90 90)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1219 84),Z2554,Z4133⟩,⟨Z522,Z1562,Z2811,Z522⟩,⟨(R u71 Z740 71),Z1866,(R Z3262 u123 123),(R u71 Z740 71)⟩,⟨(R u84 Z1002 84),(R Z2272 u124 124),Z3968,(R u84 Z1002 84)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2643 u113 113),Z4158⟩,⟨Z574,Z1591,Z2859,Z574⟩,⟨Z780,(R u101 Z1941 101),Z3359,Z780⟩,⟨Z1056,Z2366,Z4012,Z1056⟩⟩,⟨⟨(R u71 Z365 71),Z1426,Z2679,(R u71 Z365 71)⟩,⟨Z629,Z1636,Z2910,Z629⟩,⟨Z804,(R Z2061 u103 103),Z3506,Z804⟩,⟨Z1128,Z2411,Z4053,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1191,Z2468,(R u33 Z4093 33)⟩,⟨Z481,Z1541,Z2786,Z481⟩,⟨Z703,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z3208 u125 125),Z703⟩,⟨(R u84 Z944 84),(R (R Z2222 u105 105) u123 123),Z3951,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1223,(R (R (R Z2567 u34 34) u58 58) u178 178),Z4138⟩,⟨Z529,Z1568,(R (R Z2830 u39 39) u53 53),Z529⟩,⟨(R u71 Z748 71),Z1870,Z3294,(R u71 Z748 71)⟩,⟨(R u84 Z1011 84),(R u101 Z2317 101),Z3975,(R u84 Z1011 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,Z2648,Z4167⟩,⟨Z581,Z1597,(R (R Z2881 u64 64) u184 184),Z581⟩,⟨Z790,Z2029,Z3386,Z790⟩,⟨(R Z1072 u69 69),Z2371,Z4034,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1470 u30 30) u157 157),(R u84 Z2689 84),(R u71 Z370 71)⟩,⟨Z641,Z1647,(R u122 (R u121 Z2977 121) 122),Z641⟩,⟨(R u65 Z849 65),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3613,(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),Z2420,Z4061,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1203 u20 20),Z2479,Z4105⟩,⟨(R Z492 u90 90),Z1553,Z2793,(R Z492 u90 90)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z714 7)⟩,⟨(R u84 Z950 84),Z2254,Z3956,(R u84 Z950 84)⟩⟩,⟨⟨(R Z189 u67 67),(R u84 Z1227 84),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z4145⟩,⟨(R Z540 u67 67),Z1582,Z2839,(R Z540 u67 67)⟩,⟨Z761,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3304,Z761⟩,⟨(R u84 Z1019 84),Z2342,Z4000,(R u84 Z1019 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1384,Z2653,(R u7 Z340 7)⟩,⟨Z595,Z1604,Z2897,Z595⟩,⟨Z796,Z2053,Z3427,Z796⟩,⟨Z1108,Z2375,Z4041,Z1108⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1495 u89 89) u125 125),(R u101 Z2736 101),(R u65 Z424 65)⟩,⟨(R Z651 u69 69),Z1656,(R u57 Z3106 57),(R Z651 u69 69)⟩,⟨(R (R (R Z887 u2 2) u17 17) u20 20),Z2161,Z3824,(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u71 Z1161 71),(R Z2432 u103 103),Z4067,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨Z87,Z1212,Z2485,Z4110⟩,⟨Z512,Z1557,Z2798,Z512⟩,⟨(R u7 Z725 7),Z1852,Z3257,(R u7 Z725 7)⟩,⟨(R u84 Z997 84),Z2262,Z3963,(R u84 Z997 84)⟩⟩,⟨⟨Z289,(R u57 Z1248 57),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z4153⟩,⟨Z546,Z1586,(R Z2853 u103 103),Z546⟩,⟨Z772,(R u101 Z1937 101),(R Z3311 u124 124),Z772⟩,⟨Z1023,Z2359,Z4005,Z1023⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1391 u89 89) u123 123),(R u60 Z2661 60),(R u7 Z344 7)⟩,⟨Z599,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2906,Z599⟩,⟨Z800,Z2057,Z3495,Z800⟩,⟨Z1123,Z2388,Z4046,Z1123⟩⟩,⟨⟨Z453,(R (R Z1499 u89 89) u125 125),Z2764,Z453⟩,⟨Z687,Z1751,Z3158,Z687⟩,⟨(R u84 Z902 84),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3867,(R u84 Z902 84)⟩,⟨(R u71 Z1169 71),Z2444,Z4073,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1177,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u33 Z4087 33)⟩,⟨Z473,Z1535,Z2781,Z473⟩,⟨Z700,(R Z1760 u97 97),(R u122 Z3197 122),Z700⟩,⟨Z917,(R Z2218 u105 105),Z3944,Z917⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1220 84),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z4134⟩,⟨Z523,Z1563,Z2813,Z523⟩,⟨(R u71 Z742 71),Z1867,(R (R Z3263 u123 123) u125 125),(R u71 Z742 71)⟩,⟨(R u84 Z1004 84),(R Z2273 u124 124),Z3971,(R u84 Z1004 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z4160⟩,⟨Z576,Z1592,Z2862,Z576⟩,⟨Z785,Z1957,Z3382,Z785⟩,⟨Z1058,Z2368,Z4013,Z1058⟩⟩,⟨⟨(R u71 Z367 71),(R u84 Z1428 84),(R u84 Z2680 84),(R u71 Z367 71)⟩,⟨Z631,Z1638,Z2911,Z631⟩,⟨Z809,Z2117,Z3545,Z809⟩,⟨(R u7 Z1135 7),Z2412,Z4056,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1196,Z2470,(R u33 Z4095 33)⟩,⟨(R Z489 u90 90),Z1542,Z2788,(R Z489 u90 90)⟩,⟨Z704,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3211,Z704⟩,⟨(R u84 Z945 84),Z2250,Z3952,(R u84 Z945 84)⟩⟩,⟨⟨Z185,Z1224,(R u122 Z2587 122),Z4139⟩,⟨Z531,Z1579,Z2833,Z531⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z3298,(R u71 Z749 71)⟩,⟨(R u84 Z1016 84),(R (R Z2325 u105 105) u125 125),Z3976,(R u84 Z1016 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 Z2649 60),(R u71 Z330 71)⟩,⟨Z587,Z1598,(R (R Z2884 u64 64) u184 184),Z587⟩,⟨Z791,Z2049,Z3388,Z791⟩,⟨(R Z1074 u69 69),Z2372,Z4035,(R Z1074 u69 69)⟩⟩,⟨⟨Z386,(R Z1473 u157 157),(R u84 Z2692 84),Z386⟩,⟨Z644,Z1653,(R u122 (R u121 Z2978 121) 122),Z644⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3754,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1148 7),Z2421,Z4063,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1205 u20 20),Z2482,Z4106⟩,⟨Z493,Z1554,Z2794,Z493⟩,⟨(R u7 Z716 7),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z716 7)⟩,⟨(R u84 Z952 84),Z2256,Z3958,(R u84 Z952 84)⟩⟩,⟨⟨Z284,Z1228,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4146⟩,⟨(R Z541 u67 67),Z1583,Z2841,(R Z541 u67 67)⟩,⟨Z768,(R u101 Z1932 101),Z3305,Z768⟩,⟨(R u84 Z1020 84),Z2345,Z4001,(R u84 Z1020 84)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1388 u89 89),(R u60 Z2655 60),(R u7 Z341 7)⟩,⟨Z596,Z1605,Z2899,Z596⟩,⟨Z797,Z2054,Z3443,Z797⟩,⟨Z1112,Z2376,Z4042,Z1112⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1496 u89 89) u125 125),(R u101 Z2742 101),(R (R Z436 u89 89) u105 105)⟩,⟨Z652,Z1657,(R u57 Z3112 57),Z652⟩,⟨(R u84 Z891 84),(R Z2165 u105 105),Z3825,(R u84 Z891 84)⟩,⟨(R u71 Z1163 71),(R Z2434 u103 103),Z4070,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨Z141,(R u84 Z1213 84),Z2486,Z4112⟩,⟨(R (R Z514 u3 3) u9 9),Z1558,Z2799,(R (R Z514 u3 3) u9 9)⟩,⟨(R u71 Z733 71),Z1856,(R (R Z3258 u123 123) u125 125),(R u71 Z733 71)⟩,⟨(R u84 Z999 84),Z2264,Z3964,(R u84 Z999 84)⟩⟩,⟨⟨Z290,(R u26 Z1296 26),Z2639,Z4154⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1588,(R Z2855 u103 103),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z774,(R u101 Z1938 101),(R Z3315 u124 124),Z774⟩,⟨Z1051,Z2361,Z4008,Z1051⟩⟩,⟨⟨(R u71 Z361 71),(R Z1392 u123 123),(R u60 Z2664 60),(R u71 Z361 71)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2907,(R (R (R Z621 u5 5) u9 9) u45 45)⟩,⟨Z801,(R Z2058 u103 103),Z3501,Z801⟩,⟨Z1124,Z2401,Z4048,Z1124⟩⟩,⟨⟨(R u26 Z456 26),Z1528,Z2766,(R u26 Z456 26)⟩,⟨Z693,Z1753,Z3166,Z693⟩,⟨(R u84 Z903 84),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z3868,(R u84 Z903 84)⟩,⟨(R u71 Z1171 71),Z2450,Z4075,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1182,Z2462,(R u33 Z4089 33)⟩,⟨Z477,Z1536,Z2783,Z477⟩,⟨Z701,(R Z1763 u97 97),(R u122 Z3201 122),Z701⟩,⟨Z935,(R (R Z2219 u105 105) u123 123),(R u33 Z3946 33),Z935⟩⟩,⟨⟨Z182,(R u84 Z1221 84),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4135⟩,⟨Z525,Z1565,Z2815,Z525⟩,⟨(R u71 Z745 71),Z1868,Z3292,(R u71 Z745 71)⟩,⟨(R u84 Z1009 84),(R u101 Z2304 101),Z3972,(R u84 Z1009 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2646 u113 113) u123 123),Z4163⟩,⟨Z577,Z1594,Z2863,Z577⟩,⟨Z787,Z2011,Z3384,Z787⟩,⟨Z1064,Z2369,Z4015,Z1064⟩⟩,⟨⟨(R u71 Z368 71),(R u84 Z1437 84),(R u84 Z2683 84),(R u71 Z368 71)⟩,⟨Z632,Z1641,(R u57 Z2925 57),Z632⟩,⟨(R u65 Z840 65),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3548,(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),Z2414,Z4057,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1197,Z2472,(R u33 Z4099 33)⟩,⟨(R Z490 u90 90),Z1546,Z2791,(R Z490 u90 90)⟩,⟨(R u7 Z710 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3225,(R u7 Z710 7)⟩,⟨(R u84 Z947 84),Z2251,Z3954,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1225 84),(R Z2590 u113 113),Z4141⟩,⟨Z535,Z1580,Z2834,Z535⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z3299,(R u71 Z751 71)⟩,⟨(R u84 Z1017 84),Z2329,Z3978,(R u84 Z1017 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2650,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z593,Z1600,(R (R Z2885 u64 64) u184 184),Z593⟩,⟨Z794,Z2050,Z3424,Z794⟩,⟨(R Z1075 u69 69),Z2373,(R u33 Z4036 33),(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),Z1487,(R Z2694 u124 124),(R u65 Z415 65)⟩,⟨(R Z647 u69 69),Z1654,(R u122 (R u121 Z2980 121) 122),(R Z647 u69 69)⟩,⟨Z864,Z2154,Z3756,Z864⟩,⟨(R u7 Z1149 7),Z2424,Z4064,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u84 Z1209 84),Z2483,Z4108⟩,⟨Z499,Z1555,Z2795,Z499⟩,⟨(R u7 Z722 7),(R (R (R Z1844 u34 34) u44 44) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z722 7)⟩,⟨Z961,Z2258,Z3959,Z961⟩⟩,⟨⟨Z285,(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z4149⟩,⟨(R Z544 u67 67),Z1584,Z2843,(R Z544 u67 67)⟩,⟨Z770,(R u101 Z1933 101),Z3306,Z770⟩,⟨(R u84 Z1021 84),Z2348,Z4002,(R u84 Z1021 84)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1389 u89 89) u123 123),(R u60 Z2658 60),(R u7 Z342 7)⟩,⟨Z597,Z1606,Z2901,Z597⟩,⟨Z798,Z2055,Z3469,Z798⟩,⟨Z1119,Z2377,Z4043,Z1119⟩⟩,⟨⟨Z440,(R Z1497 u125 125),(R (R Z2748 u113 113) u125 125),Z440⟩,⟨Z683,Z1658,(R u57 Z3118 57),Z683⟩,⟨(R u84 Z894 84),Z2170,Z3854,(R u84 Z894 84)⟩,⟨(R u71 Z1165 71),Z2435,Z4071,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z159,(R u84 Z1215 84),Z2487,Z4113⟩,⟨(R (R Z515 u3 3) u9 9),Z1559,Z2800,(R (R Z515 u3 3) u9 9)⟩,⟨(R u71 Z736 71),Z1861,(R (R Z3259 u123 123) u125 125),(R u71 Z736 71)⟩,⟨(R u84 Z1000 84),Z2267,Z3965,(R u84 Z1000 84)⟩⟩,⟨⟨Z293,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2641 u113 113) u123 123),Z4156⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1589,(R Z2856 u103 103),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z777,(R u101 Z1939 101),Z3353,Z777⟩,⟨Z1053,Z2362,Z4009,Z1053⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1393 u89 89) u123 123),Z2676,(R u71 Z362 71)⟩,⟨Z626,Z1633,Z2908,Z626⟩,⟨Z802,(R Z2059 u103 103),Z3503,Z802⟩,⟨Z1125,(R (R Z2408 u39 39) u45 45),Z4050,Z1125⟩⟩,⟨⟨(R u26 Z459 26),Z1529,Z2768,(R u26 Z459 26)⟩,⟨Z695,Z1754,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z695⟩,⟨(R u84 Z906 84),(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),Z3939,(R u84 Z906 84)⟩,⟨(R u71 Z1172 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4077,(R u71 Z1172 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
