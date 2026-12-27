import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116559775957036) (lf 155653) (lf 155653)) (lf 6644080675) (lf 7822338331541218279556) (lf 1639370194860736556)) (node (node (lf 112711552835717) (lf 126457259802696) (lf 112711552835717) (lf 112711552835717)) (lf 92919941079177) (lf 15906611405) (lf 1007707)) (node (lf 99516071190661) (lf 11215841098488869093392) (lf 123709622493337) (lf 3309863)) (node (lf 102815008776339) (lf 4228341811) (lf 123710025212065) (lf 1597575))) (node (node (node (lf 2483101701) (lf 15302295604) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 44535120453641) (lf 16040943847)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 53331750363153) (lf 140754603065566)) (node (lf 10256777031044749778962) (lf 11879653521) (lf 6510321755) (lf 3326271)) (node (lf 990879889489084556) (lf 35738356244535) (lf 61029942616135) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 8560226109437932765320) (lf 1153052362330144944)) (node (lf 14027202705) (lf 95119232770189) (lf 12470404365078758055954) (lf 3260675)) (node (lf 18143619768329) (lf 12416622741) (lf 53332690034775) (lf 3293515)) (node (lf 14966579355) (lf 96114251527134608588390430) (lf 1908841) (lf 12886179904))) (node (node (node (lf 110511187370117) (lf 15302393920) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 1925315) (lf 1876181)) (node (lf 46730922074131) (lf 7449468967) (lf 531476438915366934) (lf 3227925)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 9371954918371161194702) (lf 3211631)) (node (lf 106113677910169) (lf 1153027619828400288) (lf 1925227) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 1630279) (lf 15906676941)) (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 8560118005452542083208) (lf 1695823) (lf 8523833403)) (node (lf 117108525670533) (lf 11879702701) (lf 1008925627905638552) (lf 3211569)) (node (lf 88521223397525) (lf 1532074) (lf 9445746397716005191840) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 468414498119122952) (lf 16040911023)) (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 123709085556881) (lf 17114710238)) (node (lf 118207768879251) (lf 3557187619) (lf 6510321741) (lf 3227973)) (node (lf 2214846487) (lf 69823350956087) (lf 61029808136231) (lf 13892780056))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 745549) (lf 1153051262549885104)) (node (lf 3422724115) (lf 130304007577741) (lf 46734814781461) (lf 3350935)) (node (lf 17593863946248) (lf 30239992635415) (lf 69825498701855) (lf 3244369)) (node (lf 35736342749209) (lf 4362592289) (lf 7047028777) (lf 1695900))) (node (node (node (lf 110512261177481) (lf 1695939) (lf 110512261177481) (lf 110512261177481)) (lf 6715398561535624495238) (lf 5436448837) (lf 1040503)) (node (lf 46732801155093) (lf 11879702695) (lf 999917878962077846) (lf 3326231)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 1843297) (lf 3342703)) (node (lf 106113677893785) (lf 46734412161093) (lf 7449960547) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 1468229559387799623) (lf 1067481769849749676)) (node (node (lf 1187975) (lf 1867855) (lf 1187975) (lf 1187975)) (lf 58827831861283) (lf 909391) (lf 2089087)) (node (lf 1237015) (lf 106114751766697) (lf 6376104027) (lf 3244349)) (node (lf 121506572230805) (lf 532539) (lf 7181492323) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 114912455614601) (lf 9372022478413690945710)) (node (node (lf 5436219409) (lf 139653010145376) (lf 5436219409) (lf 5436219409)) (lf 3288702989) (lf 14027399313) (lf 17248821441)) (node (lf 118208171532435) (lf 3691405331) (lf 123709890928797) (lf 3227975)) (node (lf 6375596059) (lf 34638576148511) (lf 4353927054535982366758) (lf 15302066200))) (node (node (node (lf 40134926016521) (lf 139650460008506) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794660253730) (lf 1486246157188972620) (lf 974899)) (node (lf 5570224147) (lf 1062944631225090188) (lf 46734747664404) (lf 3326217)) (node (lf 119307817394327) (lf 531458844581576726) (lf 105785658228184424664121374) (lf 3244383)) (node (lf 53328528744465) (lf 141300197695665) (lf 15638257865) (lf 1867932))) (node (node (node (lf 7379454317793297612932) (lf 1867971) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786663433) (lf 7315497029) (lf 8523800679)) (node (lf 10182981059645083369476) (lf 16040452263) (lf 122060220711062) (lf 3244321)) (node (lf 1270064574955216914) (lf 101716973658265) (lf 53332555735073) (lf 10201653272)) (node (lf 123708011454621) (lf 125907840344261) (lf 4501501009324950700074) (lf 98967589650476)))) (node (node (node (node (lf 1597603) (lf 13893009460) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 8486466157489704943750) (lf 69826438291503)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 129204361732267) (lf 1958095) (lf 572024230805094462)) (node (lf 47832447000599) (lf 12953460909) (lf 14967070875) (lf 3211583)) (node (lf 121506840682637) (lf 532533) (lf 15638241445) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 119310502109321) (lf 17248919785)) (node (lf 10805715081) (lf 7315234829) (lf 6107603027) (lf 3195139)) (node (lf 7895918115861830975622) (lf 3557072917) (lf 1008927827197329564) (lf 3162443)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 1071984270166769830) (lf 11544002604))) (node (node (node (lf 9740205152083120300036) (lf 13893107776) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100616656707747) (lf 1925325) (lf 811091)) (node (lf 10403111059) (lf 4228259887) (lf 52232641470487) (lf 3260687)) (node (lf 101715094446217) (lf 12349530278) (lf 140202833862871) (lf 3228003)) (node (lf 10625756967207516225552) (lf 140750441873584) (lf 15638241449) (lf 98967321215016))) (node (node (node (lf 112710479126669) (lf 13893173320) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 15906513101) (lf 7986798647)) (node (lf 117108525670547) (lf 35737416622121) (lf 123709622509769) (lf 3309861)) (node (lf 120407194837147) (lf 833265998702641304) (lf 53332622835744) (lf 12080701492)) (node (lf 123708011454609) (lf 125907571875973) (lf 130857723322538) (lf 13087637548))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (lf 6644097059) (lf 8412634141899923931268) (lf 15906726117)) (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 14832738445) (lf 1007675)) (node (lf 117108257235077) (lf 11215908654132681342992) (lf 119311307448473) (lf 3326247)) (node (lf 120409073901723) (lf 4228341787) (lf 141302345441441) (lf 13422878792))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 44535120437257) (lf 17114718443)) (node (node (lf 2214731789) (lf 139652204838996) (lf 2214731789) (lf 2214731789)) (lf 129205167055019) (lf 12396576851988690042896) (lf 17181958382)) (node (lf 10256777044239291965458) (lf 12953460881) (lf 6241869909) (lf 3350935)) (node (lf 990878240020267148) (lf 69823350956091) (lf 61029942616103) (lf 13087473688))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 8560262138234951729288) (lf 1071986469257216176)) (node (lf 7674638256168252833928) (lf 130303739125925) (lf 1744981) (lf 3285391)) (node (lf 18143619751945) (lf 101167217803412) (lf 69825498701915) (lf 3342667)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 7047274569) (lf 1597596))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 1925339) (lf 1876149)) (node (lf 46732801122323) (lf 7449600047) (lf 531472590289027094) (lf 3211543)) (node (lf 7969714099905612644488) (lf 101717107974313) (lf 9371954918371161129118) (lf 3244399)) (node (lf 123705863954585) (lf 1614019) (lf 7449976939) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 56630687899719) (lf 15906676909)) (node (node (lf 385041) (lf 14362992726) (lf 385041) (lf 385041)) (lf 8560118009301034123400) (lf 663631) (lf 1007725)) (node (lf 117110136348821) (lf 106114751783081) (lf 977398781112287384) (lf 3260721)) (node (lf 88521223397517) (lf 1532058) (lf 9445746397716005126304) (lf 14362402902))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 468418346611163144) (lf 17114718383)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 14027432081) (lf 17249067233)) (node (lf 100615985504407) (lf 3557187603) (lf 6241820749) (lf 3293509)) (node (lf 4228128799) (lf 69823350956079) (lf 4353927054535982596166) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 123157785346106) (lf 40134925950981) (lf 40134925950981)) (lf 30239724199971) (lf 876621) (lf 1007735)) (node (lf 5570207763) (lf 792728653582860428) (lf 51132995510293) (lf 3178761)) (node (lf 17593863929864) (lf 34638307581975) (lf 69825364451415) (lf 3342673)) (node (lf 53328528793625) (lf 35738356162593) (lf 15638257893) (lf 14228357204))) (node (node (node (lf 110512261243017) (lf 14228676692) (lf 110512261243017) (lf 110512261243017)) (lf 8486285992611741450374) (lf 6241787981) (lf 974951)) (node (lf 46732801122309) (lf 16040468655) (lf 122060287959190) (lf 3195163)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 53332690051153) (lf 3252619)) (node (lf 123705863938201) (lf 46734143692805) (lf 8255299691) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 127008023060679) (lf 1957999)) (node (node (lf 1302673) (lf 1867983) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 1712335) (lf 69827243663423)) (node (lf 30238247673875) (lf 97318390276241) (lf 4501428942933745877018) (lf 3277117)) (node (lf 121506572230797) (lf 483381) (lf 6913024035) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 119310502125705) (lf 17248936173)) (node (node (lf 2951695242168969035784) (lf 15436906598) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7315267629) (lf 15101206673) (lf 141304291655872)) (node (lf 118209782145171) (lf 3959840803) (lf 123709890863261) (lf 3260743)) (node (lf 4228112407) (lf 69823216705591) (lf 131407143297191) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109426215) (lf 1695949) (lf 1007715)) (node (lf 3025491222364862709779) (lf 1062946280693858444) (lf 50583239688212) (lf 3162383)) (node (lf 101715094462601) (lf 531454995955236886) (lf 105785658223678075989245982) (lf 3277151)) (node (lf 53330676293657) (lf 141300197695649) (lf 15638257833) (lf 15436316774))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 57727112241161) (lf 3984911095072614285324) (lf 8523800663)) (node (lf 86321931657363) (lf 1071953480082866342) (lf 123709622509781) (lf 3277089)) (node (lf 1270064576834289691) (lf 106115288604825) (lf 53332622934096) (lf 1278087)) (node (lf 106113677861009) (lf 112713432342661) (lf 16040960235) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 116560312827956) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773096719422698307588) (lf 1646665) (lf 13503516619794991923246)) (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 1712209) (lf 572024230804963390)) (node (lf 47832446984211) (lf 11879686289) (lf 122060556427418) (lf 3244351)) (node (lf 121506572181645) (lf 532525) (lf 130307497435301) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 128107668906121) (lf 17248886961)) (node (lf 11879456905) (lf 3984712917445207425036) (lf 5704933395) (lf 3219847)) (node (lf 1253401) (lf 29140413874196) (lf 995415378645057692) (lf 3195211)) (node (lf 10805829787) (lf 69823216672799) (lf 127558852591782) (lf 12080873524))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774371) (lf 1794255) (lf 811059)) (node (lf 84672462880915) (lf 7449485359) (lf 47834326425623) (lf 3293455)) (node (lf 119309428007061) (lf 12349530262) (lf 123710025162911) (lf 3178861)) (node (lf 88521357631641) (lf 140750441873568) (lf 128108474212521) (lf 100066832859176))) (node (node (node (lf 112711552868493) (lf 116561655005256) (lf 112711552868493) (lf 112711552868493)) (lf 468396903785332744) (lf 14832738501) (lf 7986667575)) (node (lf 86321931657349) (lf 35737416605737) (lf 123709622509721) (lf 3162407)) (node (lf 102814874558611) (lf 864792845495894168) (lf 53332488618016) (lf 12214919222)) (node (lf 8265006124671624741008) (lf 117111747289221) (lf 1941613) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (lf 3615787041520735256611) (lf 8412670170696942895236) (lf 15906726061)) (node (node (lf 918820095555379332) (lf 14227767375) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 15906480269) (lf 8523833451)) (node (lf 117110136316053) (lf 97318524526761) (lf 123709622395033) (lf 3309867)) (node (lf 120409073868947) (lf 4501284809600976371738) (lf 9445746397716005191888) (lf 1105999))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 57729796874249) (lf 16040943791)) (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (lf 129205167022243) (lf 14027432137) (lf 17181958366)) (node (lf 87421443301523) (lf 3691421747) (lf 53332555767885) (lf 3178821)) (node (lf 990879889489035404) (lf 35738356211759) (lf 61029808365639) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 56627600613411) (lf 8560262142083443769480) (lf 1153052362329948336)) (node (lf 1204243) (lf 130303739125901) (lf 51132995625029) (lf 3293443)) (node (lf 17593863946260) (lf 1499191) (lf 69825498701911) (lf 3178833)) (node (lf 999887088878043286) (lf 1581121) (lf 7047274537) (lf 13423050824))) (node (node (node (lf 92919001391241) (lf 139650862661696) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 1053962173398220994) (lf 1745077)) (node (lf 29138736029701) (lf 4058562945784431853606) (lf 531476438915268630) (lf 3227927)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 9371954918370892693662) (lf 3285391)) (node (lf 123708011454623) (lf 1630403) (lf 7315742819) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 1468220762757857351) (lf 15906480301)) (node (node (lf 647185) (lf 15033172047) (lf 647185) (lf 647185)) (lf 8560118009301034107016) (lf 647239) (lf 893021)) (node (lf 7822230218758660702340) (lf 11879702697) (lf 1008925627905540248) (lf 3309873)) (node (lf 121506840682651) (lf 12550750362) (lf 9445746397715736690848) (lf 15033491552))) (node (node (node (lf 10000343173) (lf 109963377180726) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 468418346611146760) (lf 140203773485287)) (node (node (lf 3288604689) (lf 15302656096) (lf 3288604689) (lf 3288604689)) (lf 7315234859) (lf 15101206729) (lf 17249067201)) (node (lf 118208171548823) (lf 3959873587) (lf 123709890977949) (lf 3342661)) (node (lf 6375612447) (lf 69823350956063) (lf 4353927054535982596134) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 15302344762) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 876623) (lf 974947)) (node (lf 1812127763) (lf 1062946280693907620) (lf 50583239802948) (lf 3211529)) (node (lf 101715094462613) (lf 279253416822489110) (lf 69825364418591) (lf 3227987)) (node (lf 53330676293663) (lf 35738289045536) (lf 128108608659657) (lf 14362574934))) (node (node (node (lf 7379382255801213173892) (lf 14362894422) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 7315529805) (lf 974935)) (node (lf 10182836929063844724740) (lf 11745452199) (lf 118761685827734) (lf 3277083)) (node (lf 1269787) (lf 106115288703145) (lf 53332690051105) (lf 3187075)) (node (lf 106113677893777) (lf 1459208065542299652) (lf 7449960491) (lf 15302197288)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 7896134315035445444742) (lf 69826438324327)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 96218878664867) (lf 1695943) (lf 69826438225983)) (node (lf 30238650343447) (lf 11879686313) (lf 14967087323) (lf 3326269)) (node (lf 88521223348365) (lf 483373) (lf 7181459491) (lf 10470227992))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 128106595147913) (lf 17248936113)) (node (node (lf 9731940489) (lf 17047519358) (lf 9731940489) (lf 9731940489)) (lf 7315234853) (lf 8265082710607389065360) (lf 3162371)) (node (lf 118209782210711) (lf 3959840787) (lf 121510330736797) (lf 3293511)) (node (lf 6375596055) (lf 69823216705583) (lf 130857454854342) (lf 139648178307096))) (node (node (node (lf 9740061028098951421956) (lf 109964048269376) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144912193109418018) (lf 1679555) (lf 1007699)) (node (lf 10134659219) (lf 1433647) (lf 990910679573102740) (lf 3211535)) (node (lf 119307280507017) (lf 531458844581478422) (lf 123710025195735) (lf 3318163)) (node (lf 53330676293649) (lf 141300197630113) (lf 128108608430249) (lf 17046929534))) (node (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 26940786647049) (lf 14027432133) (lf 8523800631)) (node (lf 99516071190675) (lf 1450033) (lf 119311441764553) (lf 3326241)) (node (lf 87421711769747) (lf 864792845495992488) (lf 53332622934048) (lf 11275395112)) (node (lf 123705863905425) (lf 125908377215173) (lf 15906726059) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 10773132750418740527108) (lf 44535120453701) (lf 13503584176538449985582)) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 53331750395977) (lf 572024230268092478)) (node (lf 47832447049751) (lf 106114751733905) (lf 1810525) (lf 3277119)) (node (lf 720662262378037388) (lf 434221) (lf 1062977070777794724) (lf 100065759117336))) (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 6641602578041397330052) (lf 8560262142083443769540) (lf 15638077617)) (node (lf 14026940553) (lf 97318390292645) (lf 6107619411) (lf 3227907)) (node (lf 18143619768341) (lf 101716973625493) (lf 1008927826794610844) (lf 3244363)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 1071984270166769830) (lf 12215091254))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 1925327) (lf 679987)) (node (lf 1220629) (lf 7449468971) (lf 52232641372183) (lf 3326223)) (node (lf 119309428072601) (lf 101167352037526) (lf 140202833862815) (lf 3195245)) (node (lf 106113677910173) (lf 140750441808032) (lf 15638012073) (lf 102265856147496))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372936) (lf 15906480325) (lf 1040507)) (node (lf 99516339658901) (lf 26941055115281) (lf 119311441666201) (lf 3227943)) (node (lf 120407060603027) (lf 864792845361676440) (lf 123710025212113) (lf 12483354682)) (node (lf 1335331) (lf 125907840311429) (lf 7315742765) (lf 11543371820))))) (node (node (node (node (node (lf 141839281831940) (lf 15302230060) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 8412670172895966150788) (lf 130307900350637)) (node (node (lf 918828891648401540) (lf 14228774996) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 99516339626117) (lf 106114751783085) (lf 1008925627905638600) (lf 3178801)) (node (lf 981871590655615122) (lf 12550750362) (lf 8302034753247350751392) (lf 1695879))) (node (node (node (lf 4630683653) (lf 102266795671606) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 468418346611163204) (lf 17114718439)) (node (node (lf 2214731785) (lf 15302574166) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 15101206733) (lf 140754603065566)) (node (lf 100615582834835) (lf 3959857203) (lf 6510321749) (lf 3195205)) (node (lf 1302559) (lf 35738356211743) (lf 61029808365607) (lf 10201194520))) (node (node (node (lf 22541666164741) (lf 116560715481146) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 8560262142083443753096) (lf 1153052362061512880)) (node (lf 1543675923) (lf 97318390243469) (lf 51132995624981) (lf 3326211)) (node (lf 13745371906056) (lf 34638307680279) (lf 53332690001951) (lf 3211601)) (node (lf 1318945) (lf 4362592305) (lf 57731273269289) (lf 1278031))) (node (node (node (lf 110511187435657) (lf 13423370312) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 1679437) (lf 15302557876)) (node (lf 46730922074117) (lf 11879702699) (lf 122060287959238) (lf 3277079)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 9371950412022486253726) (lf 3309935)) (node (lf 88521223381137) (lf 1613893) (lf 7315742763) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1468229558850879559) (lf 130307497500845)) (node (node (lf 1216014783430770704) (lf 15034081376) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1400875) (lf 778319) (lf 8188166236)) (node (lf 7822230220957683957892) (lf 12953460911) (lf 1008925627771322520) (lf 3195197)) (node (lf 86322065875085) (lf 12550750362) (lf 9445746396616225063072) (lf 1867911))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 110514274869385) (lf 131407411994799)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 3288703013) (lf 123709085524113) (lf 141304358772929)) (node (lf 118209782161559) (lf 3691405347) (lf 121510733455517) (lf 3211591)) (node (lf 2080595991) (lf 34638576148527) (lf 4353900032388126785574) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 876635) (lf 974931)) (node (lf 3422740499) (lf 1062946280693907596) (lf 50583239802900) (lf 3227913)) (node (lf 119307280507029) (lf 531458844581576742) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 35736342700049) (lf 106115288670369) (lf 128108608659625) (lf 15033663584))) (node (node (node (lf 7379454313395251101828) (lf 15033983072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 6241755205) (lf 974903)) (node (lf 10182981044251920580612) (lf 16040452267) (lf 999917878962077846) (lf 3178785)) (node (lf 1270046982769172498) (lf 106115288703129) (lf 53332689952801) (lf 3219847)) (node (lf 123705863938193) (lf 117111747322053) (lf 7181459499) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 12080242740) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 8486430125394151096454) (lf 69826438324271)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 1827023) (lf 572024230805094494)) (node (lf 47830836387863) (lf 106114751766673) (lf 14832853147) (lf 3162431)) (node (lf 121506840682645) (lf 4362510381) (lf 1594332549051342882) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 15302311990) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 114912455598217) (lf 16040730801)) (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 59926403915789) (lf 5839167571) (lf 3187075)) (node (lf 6715326495144419672198) (lf 1482805) (lf 1008927827197329612) (lf 3342663)) (node (lf 6375858207) (lf 69823216705567) (lf 130857454854310) (lf 11275567144))) (node (node (node (lf 9740205143287027277828) (lf 12885549120) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 96218610196643) (lf 1794253) (lf 1007667)) (node (lf 10403094675) (lf 3288719399) (lf 1761367) (lf 3244303)) (node (lf 119309428007063) (lf 101167352037526) (lf 123710025195679) (lf 3195235)) (node (lf 10625612834976808763408) (lf 106115221553312) (lf 15638241481) (lf 94569274638376))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 216195324652584968) (lf 14832771277) (lf 7986798679)) (node (lf 99516339626131) (lf 26941189365801) (lf 119311441764505) (lf 3178789)) (node (lf 102815008792731) (lf 864792845495992472) (lf 436900847076114464) (lf 11543830572)) (node (lf 123708011454617) (lf 117111478853765) (lf 16040943787) (lf 105564659515436)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 95119098552483) (lf 40136939708425) (lf 13503584176538181550126)) (node (node (lf 927837191354318982) (lf 15302557780) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 53331750395921) (lf 572022031244836926)) (node (lf 10256632915856673923090) (lf 12953460905) (lf 53332555817045) (lf 3309887)) (node (lf 990879889489084564) (lf 1423172670513905708) (lf 1892455) (lf 102264782405656))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 1153052362330144976)) (node (lf 11879587985) (lf 97318390292621) (lf 5839151123) (lf 3252619)) (node (lf 13745439023113) (lf 12416622757) (lf 1826911) (lf 3260747)) (node (lf 10671579287) (lf 96114251527134608856825886) (lf 130857387475110) (lf 12483526714))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 1794243) (lf 549504032302579762)) (node (lf 29138736029715) (lf 4228243495) (lf 531476438915366982) (lf 3195157)) (node (lf 119309428007049) (lf 12282282134) (lf 140202699612319) (lf 3244397)) (node (lf 123705863954589) (lf 1153027619828400288) (lf 1049465172316979368) (lf 105564391079976))) (node (node (node (lf 112710479093893) (lf 15302459464) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 13758931085) (lf 1007723)) (node (lf 117108525703317) (lf 35737416572945) (lf 123709622493385) (lf 3260711)) (node (lf 120409073885339) (lf 1531963) (lf 141302345490653) (lf 12886007872)) (node (lf 2617548835) (lf 8412670172896167502018) (lf 7315497005) (lf 13892943916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e6270865d06a1 0x22ee08e8547074e 0x22f633d811909c5 0x9242d6865b069d) (w 0x1186230801a917f 0xf72460c62b0d45 0x77c04f48c383e2 0x1aac35248c583de)) (q (w 0x1b4c3b68706918f 0xf82180c08f0602 0x1b2436348c986e6 0x1dac39e48cb800e) (w 0x233600384510d7a 0x1afe00386bf0d79 0x1ae4467c76f0da9 0xb4a468c007011e))) (q (q (w 0x82415448d380ee 0x22fa46ac2d3059e 0x9241a748bf8cf2 0x7940fc809e91af) (w 0x236e18c83dc91b3 0x36a46ec20b04d9 0x1dc0614125824a 0x23c36486dc91bf)) (q (w 0xd4a36ec7370d93 0x238633c85ad0cb6 0x2202471c1770715 0x198c40a48e58b8a) (w 0x14cc296846491cf 0xb4c05b864891d3 0x16b205bc60b0636 0x14fc34b48eb8492)))) (q (q (q (w 0x23be2a2857491db 0x23c60df80d9026d 0x1cea479c5cf0b6d 0x23c22886d50ede) (w 0x23de1d9869a91eb 0x1bfa47cc1c1030d 0xdc43ef46ff8eca 0x175c41048fb86de)) (q (w 0x21840fb88ac91fb 0x20fc3be801a91ff 0x1e24443809e9203 0x21ae435801a9207) (w 0x24161b883731021 0x241e11685db050d 0x242618a831f0fed 0xc44114836d0505))) (q (q (w 0x1bae3b786ea9217 0x243625686b10c91 0x1342487c60b0632 0x11d42034911896e) (w 0x27a23ac4450886 0x9641ab49138616 0x245e12e8356922b 0x110a48cc3250675)) (q (w 0x6c48dc3e307ca 0x247e3148642923b 0x1cca490c41309d9 0x189c35147338eca) (w 0xa2611182889247 0x249618a822d0519 0x27a493c29b0599 0x81c146492984ba))))) (q (q (q (q (w 0xa5c1c4492b8516 0x24be0dd838a925b 0x58a498c5450d35 0xa6c1c7493383d6) (w 0x24de29384d2926b 0x219249cc177013d 0x1564352493b8766 0x24fe153838c927b)) (q (w 0xe124a0c31f07ad 0x5dc0e245ef8bde 0xa2e2ee828a9287 0x6824a2c39b1009) (w 0x1cec2284947858a 0x252e0bd80da9293 0x13c24a6c297013d 0x1ac41ef494f8826))) (q (q (w 0x254e14b893892a3 0x24b44aac8e3013d 0x25662ad809e92af 0xd42499c5051265) (w 0x217a4adc6750766 0x255a4aec1e903d6 0x195c34d495f80ee 0x192c34e49618ca2)) (q (w 0x2d4036464b8d3e 0xa14143836b0056 0x10a405584268057 0x1a7625b84e080db) (w 0x1a7e0e085190ac5 0x258e24984990c85 0x24824b2c76f0d71 0x1ce42284967825e)))) (q (q (q (w 0x1db439246b78d6e 0x114407583ed0e72 0x1a0433f84cf099a 0x27a4b4c68f0caa) (w 0x27a4b5c0bf05d6 0x110a4b6c323061e 0x27a4b7c06107ee 0x4ac04f430d861a)) (q (w 0x25ce2aa84e692e3 0x25d64b6855d0d4d 0x10524bbc12d09d5 0x189c2da86a10ab2) (w 0x8e4113801a92f3 0x25f605f809e92f7 0x25fe36c87650e39 0x260606b8517030d))) (q (q (w 0x260e24085f508c9 0x261612485c704f5 0x16ea46bc67911ad 0xd724c3c4130b9a) (w 0x4440a24989825e 0x182c4bd859c9317 0x263e0298146931b 0x2646176820b0551)) (q (w 0x264e12383af069d 0x1cfa4cac08305a5 0x9fa361c4510d86 0x9641ac473f842e) (w 0x266617a83d6932f 0x13424cdc0e90675 0x20c0d2499d81d2 0x26861b5835a933f)))))) (q (q (q (q (q (w 0x19ac45b49a3825e 0x269e029814a934b 0xd6a4d4c3e709a5 0x74c0a249ab825e) (w 0x26be09784ec935b 0x13b24d8c4b70999 0x11424d9c4170a1e 0x19bc41d49b58e7a)) (q (w 0x26e620485b4936f 0x26ee19683a111ad 0xd624dec4b7099d 0x1b5404749bf84c2) (w 0x27a35dc6bb1383 0xe1a4e1c317060e 0x19ec1a849c582ee 0x90413e49c78232))) (q (q (w 0x272e29f84f09393 0x273619d865d099d 0x273e08a811311a1 0x16d24e8c655099d) (w 0x149c26749d38826 0x3ec079801a93ab 0x262e4c5891693af 0x13c24ecc0e90295)) (q (w 0x10aa219c4eb0866 0xc941a949db8942 0x277e120835e93bb 0x11424f0c6631169) (w 0xe6443249e38e86 0x279e1b3891693cb 0x16d24f4c4830a6d 0x1dac36749eb8c4e)))) (q (q (q (w 0x27b608981468d9f 0x75a4f7c119028d 0x1dac39449f181d2 0x1db435a800693e7) (w 0x1a0433f84508d6b 0x27de0f381a493eb 0x27da4fcc95712be 0x19f434d49f780ee)) (q (w 0x12f42a084de93f7 0x3740bd819e93fb 0x87c11589190036 0xa6c10649ff841e) (w 0x87c14d82ca9403 0x28162fb82a69407 0x444503c53f09d5 0x282e3be809e9413))) (q (q (w 0x14e629e84570a71 0x22bc31385cb0b6d 0x14f61a788d70482 0x19142eb84770969) (w 0x283604f862b0c82 0x14da507c4630a6d 0x138a508c45508be 0x19542664a13896e)) (q (w 0x12642498646942b 0x28661c987dc942f 0x27a50dc0650185 0x4bc2754a1d825a) (w 0x244e18e8912943f 0x28863ba85c90f05 0x1fba472c8e50fc5 0x1fbe47285c90b86))))) (q (q (q (q (w 0xe2c1ee817712d9 0xf9424a897891cb 0x172c2db89eb0082 0x16f24bcc6270d5e) (w 0x1fb2511c0410086 0x125c3534a25842a 0x16744534a278932 0x28ae30988ec9453)) (q (w 0x28b620985b509de 0x28be23d84770879 0x12bc3178a1d09dd 0x11144e984650afa) (w 0x14142098973145e 0x18be08884e08afb 0x139a4b9c6691349 0x28bc29b89a58a2a))) (q (q (w 0x1a6250ec4fd0826 0x7dc29c4a318c26 0x17cc2324a3383d2 0x17ce32386490902) (w 0x256251ac25d06b1 0x2624277806704ce 0x104c097857d06d2 0x20ec2e884fd143a)) (q (w 0x21d43c987b51156 0x19b433789731132 0x17642ce457d8cd2 0xd64095892892b3) (w 0x12042ce492986b6 0x8b42ce497388f6 0x28de2fd859c9313 0xe743fb860b10c1)))) (q (q (q (w 0x28ee09484ea9473 0x217414d84fd0036 0xfe426684b7071e 0x214c116859d07ce) (w 0x14dc28b85150efe 0x1474116859d08f6 0x19543474a3d8986 0x1e8407484d2947f)) (q (w 0x8b42ce8a3d07ce 0x28e41ce87f710c2 0x28e628e8393107a 0x119451ec29f0711) (w 0x216442987c10a5a 0x290e0c9838e9483 0x28e43e085331481 0xe4c41e839d0fee))) (q (q (w 0x29061f3859c9473 0x1cb251cc5dd1471 0x11c436383ed0e46 0x195425d868f000e) (w 0x84c10c84d3099e 0x291620d851d1232 0x1ca43b5875f0c01 0x11c432f83ed0bca)) (q (w 0x1140b347298992 0x291e1a9827b0222 0x904124898710c5 0x12dc42e84fd148e) (w 0xce43458729099a 0x19bc20d839d0a3a 0x1e8407580dd064a 0x1a2e4308a4501d2))))))) (q (q (q (q (q (q (w 0x14dc522c5170715 0x20f4345896908ce 0x106c28e84c30726 0x28f441e468b90ae) (w 0x14cc29684650726 0x2164429868b12d3 0x1a2e3e0839d0fee 0xfe400d829d0bf1)) (q (w 0x16da523c60b131a 0xc24523801504d2 0x119425686210c86 0x9a2523c60b0a6e) (w 0x292632185b70612 0x14cc26f854510bd 0x217420484b70f82 0x219413489870b76))) (q (q (w 0x89c52486270c52 0x19bc3bf847712e6 0xe743fb860b0b82 0x1a2c43085c510c6) (w 0x1f7c414833706ea 0xe2c41e4a499472 0x292452385170726 0x1dfc42c88530986)) (q (w 0x21842e288630b82 0x20a419b83750d16 0xe743fb8a390fbe 0x28340ee83dc8d17) (w 0x12c429c878d1162 0x175c3248a17121e 0xf72506c3190c16 0x1a9a50bc09f060e)))) (q (q (q (w 0x160446c8a398c56 0x291e0e383dc8b03 0x1fe42f985d7100d 0x23a431189750ffe) (w 0x1ffc3bb87f90a5a 0x1dc22f9c7b9095a 0xfc01e87731266 0x283446187d09267)) (q (w 0xc6426185690d22 0x17ce35885f30d62 0x18041f689f30ebd 0x26c4267847101d6) (w 0x25b41ee48c3896e 0x200c27c858d0ab6 0x23a434785e11186 0x106c28e87b903e2))) (q (q (w 0x1ddc3fc84ad0d62 0x17cc405867d0ffe 0x101e1f184068be7 0x130c2ee890f0ccd) (w 0x1dc29d4975866e 0xf72506c0c30906 0x292618c86b11466 0xcdc525c37907b1)) (q (w 0x25d452483190d62 0x6722f9c4c30be6 0xc941a7497580ee 0x293e1b983d6949b) (w 0x294e5198a51863e 0x212246fc4b111bd 0x295642588510a8a 0x295e336866f1065))))) (q (q (q (q (w 0x2966229845b0a6d 0xf9c34785fb1451 0x134c1078655096e 0x24e2514c9cd099e) (w 0x120c321819d0c52 0x106422049398c1a 0x11dc23d88df1272 0x284429c8a450a6e)) (q (w 0x1024220493994b2 0x15cc26f83e70936 0x212452a84b71362 0x147426189391096) (w 0x296e4a982ce9273 0x291429b8483033a 0x213452eca590a72 0x237c49c85d70c72))) (q (q (w 0x295c1c984c30a72 0x197c2f288c29273 0xc9425b8a5f8d1e 0x1e4c3bd878b0cfa) (w 0xf5c356815b1272 0x147427e8a5707ba 0x17cc51983190836 0xc9446b4a618986)) (q (w 0x209c3ee884f14c7 0x174450e4a658726 0x24e406e8a28943b 0x83c1694a298a3a) (w 0x3740cd8639139a 0x14e428e89391452 0x120429b49398986 0x29765228a5d1453)))) (q (q (q (w 0x64407d89350035 0x284429c8a5d01e6 0x66c4bd82d294cf 0x2134088816301e6) (w 0x92434783530bf6 0x214442783250cfa 0x14741c988270fba 0x15f42618a110a72)) (q (w 0x299c09d83dd0d5a 0x28cc18c853911be 0x1ab449c8a1d0986 0x130c519831907ba) (w 0xb4c305878e9273 0x3740cd8919041e 0x24e401f877b02c6 0x28cc29c831914c2))) (q (q (w 0x24e626185f314a6 0x1ab4405867d14bd 0x14da52fc4b707ba 0x24641078a4512e6) (w 0x4442eb816301ba 0x20241248353100e 0xc9426184fd143a 0x298633783930fea)) (q (w 0x14dc0068463127d 0x5dc0ce8483010e 0xc8c4b6830f01ba 0x200c25b8a5f099e) (w 0xc941c987f514c2 0x1ddc3f987d70cde 0x106c28e8a531272 0x28cc2f98a590a72)))))) (q (q (q (q (q (w 0x17a446149398986 0x1a5c25b868f0cbe 0x295442483250cfa 0x24fe1c9882710a2) (w 0xce42eb8a4109a5 0x9ec2fd884d041e 0x19f42e282490d1e 0x209c3ee8851109e)) (q (w 0x24fc50e8a418726 0xf7453386ad0afa 0x4ec20d851d0632 0x1ac02284c31466) (w 0x17cc49c803d00ce 0x67434f84328afb 0x1ab40a981591006 0x106c1ee83d714be))) (q (q (w 0x120c1928a3314b2 0xe4c3fa8a450a6e 0x130c29c851d0cde 0x566471896c82a7) (w 0x1fcc1c987f502a6 0x14e449c803d0afa 0x54e26185f314b2 0x237a219c669136d)) (q (w 0x16f22bec31903da 0x237e12085bd8c26 0xb4c49cc5fb0d1d 0x2734267820f0caa) (w 0x66e28e80dd0336 0x27c4dbc2970719 0x296452e818d03ba 0x16744264a1d8a72)))) (q (q (q (w 0x19541f3868f0bf6 0x246426784d3041e 0x28743cf882701d2 0x14e428e83930336) (w 0x83c4e64a538986 0x1dc41438a5f81d2 0x14742ee8a530082 0x130c29c857d0632)) (q (w 0x2734074879e94c3 0x18e4169820f0726 0x287418c851d14a6 0xb4a31cc3190986) (w 0x2464347820f0bf6 0x1dc43c980e90cfa 0x6640cb86390ef6 0xde41ec83d70d5a))) (q (q (w 0xcdc18c857d14c2 0x54c26185390a3a 0x175c2ce457d8be6 0xf9c34785fb100e) (w 0x83c26784d30caa 0x1fcc3cc80e91232 0x29861bc83d68c73 0xf62534c1ed00d2)) (q (w 0xde45208a6b8d5a 0x66c2ee85d1143a 0xc6428e833714a6 0xf453484c30a72) (w 0x18e418c857d008a 0xcdc2f9853902a6 0x16da0a9c51d0986 0xb3c46a82ed05de))))) (q (q (q (q (w 0x145c29b84590902 0x16ba2bec539033a 0x1d9436c45f389ba 0x1b664bf808e8c73) (w 0x275c0ce497f877e 0x5dc1c6829b057e 0x294e0c8838a93af 0x29a6229845b0a75)) (q (w 0x1efa277c41309dd 0x54c3454a6d8726 0x25341674153873a 0x1a2e0cc81e703b6) (w 0x25ea4a6c60b1311 0x29be0ce82d302f6 0x1dfc5088a5d00ee 0x182c345860b0a72))) (q (q (w 0x1dfc52c819b10c2 0x130c29c8393107a 0x297630985b68d17 0xc2404f81db13ad) (w 0x2964508868b0636 0x14e41c9883d0efe 0x49404f468b8986 0x1f414b829b0036)) (q (w 0xb4c16680770326 0x275e29c8a591422 0x1bbe369876d0ddd 0x36a538c08f03ae) (w 0xa6c00d809f0262 0x1dc0c9807d052e 0x28440cd82d3059a 0x4c6261853914b2)))) (q (q (q (w 0x9f40e88247139d 0x14c4c7821313b2 0x4c417a89090fbe 0x21742fd859d0b82) (w 0x12dc1f383eb0d1e 0x134c430820f0caa 0x1e84074891913aa 0x217c1c9883d0d16)) (q (w 0x215c3bf882910aa 0x4c60a9839d0a3a 0x1a2e2618a3307ad 0x120400d829b059d) (w 0x11dc0bd8a0d00b6 0x291403b8537033a 0x66c5198a1114ce 0x1e42533c4c30a72))) (q (q (w 0x10446b86990b7a 0x10042ce45bd8086 0x1d943854a73932a 0x14409083030dce) (w 0x9241a9898504f2 0x1c2c2dd87908e17 0x29cc10789cd01c6 0x130c2de83bb0772)) (q (w 0x10c0208009064a 0x1c2a2dec4d70f06 0x265410789cd01c6 0xeec1dc8a450a6e) (w 0x16f42e5879111ae 0x14741ee86ad0f26 0x28cc09d85391422 0x135c3c183250986)))))))) (q (q (q (q (q (q (q (w 0x28841ce868f0bf6 0xf40b185070eea 0x28cc29c819b007e 0x1a2c1b9878f0986) (w 0x8122deca670a3a 0x83c003828f0486 0x120c4ca86bd059e 0x1cf429b876b0902)) (q (w 0x38c1f489f5148a 0x19544ea84cd01d6 0x1e0c3ba85bd0ca6 0xdcc53387850f1a) (w 0x130c29c851d0d16 0x54c533877b064a 0x8ac00d428f8262 0x5ec5018481132a))) (q (q (w 0x29140ce83790a6e 0x28740f6807707ae 0x14e40cd8a11066e 0x13b43c545bd8986) (w 0x1dc407489d5096e 0x16f401f80430f1a 0x4c4261828f0a1e 0xa3e098831902a6)) (q (w 0x16f62618a33149d 0x1a2e2b9841d09bd 0x26c434586ad14a9 0xe4c4258849096e) (w 0x1b8c09083528d7b 0x29943b782490776 0x1c2e586b9109e 0x84c25d83e70b3a)))) (q (q (q (w 0x133c269820f0432 0x1f744138325139a 0xee4385473d8726 0x213c532870b8776) (w 0xe4c3ee8827064a 0x263409480da930b 0x120c0c9807d0802 0xce44c285cb0afa)) (q (w 0x182c428873d01c6 0x66c508839d0d5a 0xf7435e84d70b92 0x130c51985390276) (w 0x1df442685bd0fba 0x4c414783931082 0x23a0cdc51d02a6 0x17ec4ac457d8dde))) (q (q (w 0x83c26786550d1e 0x3a426983e7139a 0x66453083930f3e 0x195434785fb05a6) (w 0x3a44e684cf041e 0x4c419b819b0f3e 0xe4c42684c30a72 0x4c418c828f0a3a)) (q (w 0x25ec4e189d68333 0x6740bb817b106e 0x291429b84810906 0x29645088a3314a6) (w 0x66e3bd84c30a72 0xa3e35686270c81 0x209a2dec60b0b39 0x3a43ce819b0726))))) (q (q (q (q (w 0x20d4327813113aa 0x2872098c1990cde 0x212a0cbc1ed032e 0x178c22841998726) (w 0x20243a182490b5a 0x167436385cb0e46 0x12e41f383e9000e 0x86410986590976)) (q (w 0x24644ea84d3041e 0x17ec403866f0ffa 0x1514345419b8b92 0x67235ec4b71362) (w 0x100401a85370a2e 0x1bbe508853908f6 0x190a385c70b11ad 0x116423b82a705de))) (q (q (w 0x29141c485370412 0x1c2c40485cb0b3a 0x37407183390dde 0x1fd440383250336) (w 0x1fdc519813b0726 0x19f434785fb0986 0x1474402866f0d7a 0x1f5c1ce87fb0b92)) (q (w 0x130c3fb8a33149e 0x672377c39d1016 0x71406e851513d2 0x1f5c0bb812d0336) (w 0x1ddc52c831f12da 0x201428e83930fea 0x1bbc2618a330a72 0x19f434786bd1006)))) (q (q (q (w 0x1fec33787f71016 0x1bbe1ce88050a3a 0x28cc385c6ad07b9 0x5641ce87f70986) (w 0x1fd43bb8a590dde 0x14e41ce87f70726 0x66c3eb46ef8986 0x1a3c2fd859d0bb2)) (q (w 0x1fec40389d50caa 0x134c1f38919041e 0x20143f9879901d2 0x147409887f30dde) (w 0x2182098c153073a 0x3740ce817b12f6 0x1dfc429820f139a 0x54c30282d082a7))) (q (q (w 0xe4c41e829f1486 0x21643e088e903d6 0x54e098851d10a6 0xc640cdc6b107b9) (w 0x26362618a488ddf 0x84c25d84b91199 0x275e4e684cf0432 0x27a625b84bb0241)) (q (w 0x54e0a9898d0261 0xb424c6c3931081 0x83c52186551272 0x20f44e6829f099e) (w 0x3a43e0839311d2 0x147442988590f42 0x1bba49cc1530262 0xde41f049f583e2)))))) (q (q (q (q (q (w 0x2362521c6b10bb2 0xc6452182cd052e 0x1a3c3e885fb0b3a 0x134c107865507ce) (w 0x1dcc07489cd099e 0x130c53483370f2a 0x54c098893913ea 0x4c44fa8a6d0a3a)) (q (w 0x61c1c541539272 0x1ddc0ac819a91b3 0x1fdc09887ff03e2 0x1fd2098c39d02a6) (w 0xe740a981310726 0x4c61ce81530f72 0x11dc0a9c02f1419 0x5ec29b82d30036))) (q (q (w 0x1dc14d8983031a 0xe241c58a450636 0x24e652c8a1112ae 0x24e44c1c3931079) (w 0xb4a49cc77f0986 0xa6c00d415382a6 0x29bc0a9823e941b 0x82423b8a11143a)) (q (w 0x120c24082cf132a 0x27320a9c1970a6e 0xf5c1b3815301ba 0xcdc4ca820f032e) (w 0x291429b84810a3a 0x27320a9c3190986 0x297c3b8419781d2 0xd5c18c8369132a)))) (q (q (q (w 0x12040a9803f0082 0x14742618a450a6e 0x28761c9885082a7 0x2302521c3dd0d5a) (w 0x287404f88c18d5a 0x296452181ed03ba 0x143c2734a1d8986 0x14542eb85cb082e)) (q (w 0x213442485370b3a 0x83c25b83e7132a 0x3a44e689d509a6 0x2964508851d0f3e) (w 0xf5a508c84b0986 0x294e5198a4986d2 0xe4c34785fb1422 0x130c28e8a1d0cfa))) (q (q (w 0x2846098893902a6 0x284250ec3930ef9 0x4c40a98a1d0632 0x1aac35141539272) (w 0x216442989689273 0x2114505496982a6 0xfc02083569417 0x54c4fa89689423)) (q (w 0x25424b4c7c102a7 0x130c29c8a3306d2 0xfc020835e92a3 0x83c0cb8794943b) (w 0x14ec240848305a6 0x2544261851d148a 0x120c167453b94da 0x4d41ad49518902))))) (q (q (q (q (w 0x25a418c853a9467 0xf6a0a9c13102a6 0xe2c3fa453b86d2 0x25a61ee818d0726) (w 0x175c2e581351365 0x16744de880312da 0x130c29b847b0902 0x3a43ff87770ff2)) (q (w 0x1e640cb8807041e 0x5643fa49b38a3a 0x25a43ff87770726 0x25a62618a5282b3) (w 0x7b40ee898b013d 0x262e1b383d7038e 0x1a5c529c53f09cd 0x202c52cc50f082e))) (q (q (w 0x178c35685d70b96 0x133c33f864f0d1e 0x16744de880313ae 0x14dc233847b0902) (w 0x1ddc3fc87fd0986 0x201c10780e90ffe 0x1ac428e8799032e 0x1fd4522898b0fae)) (q (w 0x25a43cc80e90726 0x25a60ac87ff0eee 0x25b44c5c12b06b5 0x5643bb87ff07a2) (w 0x29144d9415992d2 0x25a40ac83930fea 0x2ec4d4803a87a3 0xb9c152809f0036)))) (q (q (q (w 0x64c0bb817b0712 0xf44474838b0322 0x65c10783930fea 0x25a40ac879901d2) (w 0x1ffc3bb87f90a3a 0x4c40a987f70f72 0x1dbc3b04131873a 0x54e228861b0e76)) (q (w 0x6c0bb80f30249 0x1f414b829b013e 0xb4c03b82d3059a 0x5fc4a3838c824b) (w 0x566306860508ca 0x64e0d089530595 0x17e21e8c2c50711 0x3ec50646258c4a))) (q (q (w 0x1dc4fb82cf01e6 0x23a652d81a08e77 0x1cec47482c10711 0xa6c1c44125824a) (w 0x4960ac81248e77 0x76c0acc92d013d 0x9041a948e983ce 0xc2404f49478222)) (q (w 0xafc1c449538636 0x162c31b86a692d3 0x5ec1c546378aba 0xa6c03e801b1353) (w 0x30a4d9c2cd05a6 0x434232802d08f2 0xb2c0bf817b0bea 0x64e0c981a50342))))))) (q (q (q (q (q (q (w 0x28362938a3f13a9 0x28fe0d0817712a5 0x156425684f90b09 0x4c409287c08b0b) (w 0x296e3bf885910a6 0x1f043bf885911d1 0x1d6c30048e994b6 0x1ce622887390eda)) (q (w 0x4323adc8e91305 0x6940d0803702f6 0x26cc1e8819291d3 0x11940bf83868327) (w 0x64c47480830582 0x4cc1ad4387947a 0x1f041c3898291d3 0x214c09884c3066e))) (q (q (w 0x296e3ad877f10b2 0x255a52fc67d0d1d 0x6c23e803b0172 0x5fc0bd818908ca) (w 0xf44165829b0716 0x214c0cb820f1366 0x28f452d877f10b2 0xf463ad87a10f82)) (q (w 0x255a3adc60d059d 0xf44293885f03de 0x1f0452d877f10b2 0x25a451f43d19306) (w 0x2164098877f07a2 0x255a4b4c7c11306 0x1dfc42c8983017e 0x2fe3e0896907a2)))) (q (q (q (w 0x190a1e8c5271399 0x83c1e849698b96 0x27dc16980dd1367 0xa5c4aa49cd80ee) (w 0x5624aac20f059a 0xf4406e819f02ee 0x297c2fd89cd12aa 0x49443788750a4e)) (q (w 0x149c34741258262 0x255629f86a882b3 0x2fc1ee86ad0249 0xe4c52f8850824b) (w 0x17ec0cc8a3f8a4e 0x1cf44264a5b8d5a 0x149c1c989d5096e 0x261431489688e7b))) (q (q (w 0x38c25a88410d7a 0xe4c426873d0672 0x5f400d49698a4e 0xa6614c829508ca) (w 0x58c51680451481 0xa64166897b01b2 0x106c2eb893f09fa 0x20fc4e682ab12d2)) (q (w 0x1f4041819f0cfa 0x214439e80dd034a 0x4c409d83dd14b6 0x2fc1eb8373109a) (w 0x49421985270726 0x25ec14e82cc92d3 0x5e40ba84650036 0x36427e892082eb))))) (q (q (q (q (w 0x25ec420893f109e 0x25a416685c90b8a 0x21340ba809f0532 0x6940cf808300fa) (w 0x1f74428873d01ba 0x149c4e68393107e 0x49452d813b0556 0x10cc09883d706e6)) (q (w 0x4940cc80bf07ba 0x49605f83dd0d5a 0xeec1a881b513f5 0x666124827a82eb) (w 0x2fc1ee86b10249 0x249a092c0bf1492 0x1f40bd801b12f6 0x13a40ad81a5033e))) (q (q (w 0x222c1a983d70222 0x225444c86bd0492 0x175c2e586ad10f2 0x224c30589630c8a) (w 0x125c24c8a4f0fce 0xc9424a88690926 0xa66447866f0a4e 0xa6414ec6b10b15)) (q (w 0x211214cc493092e 0xa6614c86bd8726 0x49414c8a49105d 0x562092c0bf0262) (w 0x27fc0c942998cfa 0x17ec0ac473d866e 0x27c14b8655059a 0x133c03b8177041e)))) (q (q (q (w 0x3a40d2819f032e 0x21bc3d1810d0a4e 0xcdc39e8017001e 0x3a44d9473d8986) (w 0x20ac3ce88350326 0xde20c9c4c3066e 0xcdc1eb81930e7a 0x17ec4ac884c8327)) (q (w 0x83c32a83e702b2 0x149c1e889d509a6 0xe4c3cf884b01d2 0xcdc0c983d706f2) (w 0x64e09280bf0262 0x64e0c9819b017d 0xbca39ec6b9000d 0x354278492784be))) (q (q (w 0x1f400d817b033e 0x17ec16682d30536 0x195425b81591116 0x1254434849713aa) (w 0xa7444740d5841e 0xe4c422891901aa 0x124c41787a901d2 0x2fc0988193092e)) (q (w 0x257c0d24193824a 0xe1c00b800f021a 0x49409884c3066e 0xe1e1b383d6853b) (w 0x178c2eb85cb14b1 0x212449fc9d70b3a 0x17ec1f38471109a 0x19f4269820f096e)))))) (q (q (q (q (q (w 0x149c1e889d5147e 0x212c42887dd01d2 0x130c41f88430f3e 0xe1c1c98a430d22) (w 0x20fc3348a42907f 0xa740c98125017e 0xa7636c83bc8327 0x64e05f819b0325)) (q (w 0x223a06ac0d507a1 0x4c41ee80d50d62 0x64c3d480e9017e 0x3560c986bd024a) (w 0x1ca2092c70b0fa9 0x9ec32c84cd083e 0x64e12485b10b5a 0x49605f80d50249))) (q (q (w 0x1f4a35ec66f0f79 0x17042e585e311d6 0xf9c238859d13ae 0x5644ea84d30cb2) (w 0x182c0cd87cf0a4e 0x19f448c820f0fa2 0x1c8c3b446d98f8e 0x91c090861b0dd2)) (q (w 0xd4446b85450bc6 0x19f44fd8699069e 0x1c4b286e28e53 0xd4c1028121107f) (w 0x10a402886ba92c7 0x1c3e284090d72 0x90412189870b76 0x13243e685cb12c6)))) (q (q (q (w 0x64c32f85450fa6 0x178c2f385e50d2e 0x23a264c7d10f8e 0x2a437386398c72) (w 0xd4c13c827b0242 0x23c238806c8d77 0x1dbc3a186d508a2 0x102436386b90e46)) (q (w 0x261c2dd80070f8a 0x172c35d82410486 0x15142a187d30f9a 0x1f443e386970326) (w 0x233c3ae406d8992 0x11b40578601011e 0x1b434a85750ae6 0x1b61dc87c70992))) (q (q (w 0x13f44c389471459 0x230c2f186968327 0x1f140c987cd0a8a 0x17042e285c90fa6) (w 0x1f4419c872900da 0x19f409d852702b2 0x3ac19281750f8e 0x1ac43e7406d81c6)) (q (w 0x1edc36c83dd00da 0x1af43de82ab149e 0x292406a80bf024a 0x66c3e7406d817e) (w 0x25643e841258a4e 0x297c26985fb07ce 0x1f5436c87b7024a 0x3a448c820f0e16))))) (q (q (q (q (w 0x46427041258f2a 0x4920c9c4b702eb 0x1ef406a80bf00da 0x1f42092c0d50d7a) (w 0x11c41f387cd127e 0x134c25b820f0bf6 0x149c4ea83d102b2 0x1f0c26186b10f9e)) (q (w 0x19f43ca80e90f8e 0x1edc38587d50cd2 0xd9c1ee806d01aa 0x1f2409280bf07ae) (w 0x15642c4406d81aa 0x170c42040bf8d5e 0xfc47840d5909e 0x66e24b869e824b))) (q (q (w 0x28120c8c1911301 0xf403844c985de 0x105e1f2841680e3 0x1052318c4990c61) (w 0xf9420c441587ca 0x158624b85608833 0x159a2b2c4970ac9 0xf8c2024567892e)) (q (w 0x100e1f18402880b 0x158a1ffc3e307fd 0x1041364563892e 0x9a6020826884db) (w 0x2372135c04104d5 0xfc09b469f85da 0x4e601f8138826f 0x1ba25ac4930969)))) (q (q (q (w 0xf8c200406f807a 0x1ae624c896a8803 0x153a2a8c48f0aa1 0x123c2a9454f891e) (w 0x186e248861a8aa7 0x1872251c48b0945 0x124430f461d8922 0x1aee2eb890e8c3f)) (q (w 0x256a35ec5d91249 0x140c4b746c7865a 0x1b662e789888dab 0x54a23ac91b08e9) (w 0x1ac42c041538922 0x1ca633d88ba8b03 0x1a3a1c36b1251 0x1b1400346c18d82))) (q (q (w 0x1b1636b808e800f 0x23a369c6d3011d 0x1d04228408f8db6 0x13063a684c088a3) (w 0x165a36bc7570b2d 0x1db437d45978eb2 0x1bee3b687168db7 0x1b7a369c76d0da5)) (q (w 0x1dbc38746df8ede 0x1c5e3b787268e1f 0x2522393c76f0e79 0x1dbc36b473d8ede) (w 0x1cc63b587308daf 0x1b92370c76b0dc1 0x1dac37e46e58ed6 0x13063b584c08dfb))))))))) (q (q (q (q (q (q (q (q (w 0x1b022cbc76b0b2d 0x1d5439a46c18eca 0x1cae3aa872a8e6b 0x23a003c755000d) (w 0x1d54228408f8eaa 0x1b4639186d088a3 0x1bd2374c7230dd1 0x1c8c38146f58e46)) (q (w 0x1c5639187148e07 0x6a390c7230e41 0x115400d43e387c6 0xf961f2801a88ab) (w 0x6a22fc45f0035 0x219c00d472390d2 0x1d363fc801a8e83 0x6a3aac7e10035))) (q (q (w 0x21c400d475790ea 0x1d763e1801a8eb3 0x6a3b2c8730035 0x204c00d476b90da) (w 0x1dbe429801a8edb 0x6a3e1c82b0035 0x21bc00d47a38f46 0x5e00b84648037)) (q (w 0x1192007c00f08c9 0x1e0423240198032 0x1036246840c88cb 0x1042207c48d081d) (w 0x1e1c3914411891a 0x105e24a84168e47 0x106220ac4950829 0x10434f4419892a)))) (q (q (q (w 0xf9602183e48d3f 0x1d02232c78708c9 0x1ddc3a647418f06 0x1d563ba87548e9b) (w 0x1d623abc7930ead 0x1dcc3ae47598f1e 0x1d963c887648ebb 0x21aa3b5c78b0ed5)) (q (w 0x1de43b647738f12 0x1dbe3bf876e8edb 0x1e8a3c0c77b0f85 0x1e3400d47718ee2) (w 0x64e33d81928037 0x1dba3c4c6ad11c9 0x216414d829f002e 0x1e8e42c829f001e))) (q (q (w 0x182c00c800f047d 0x8fe16782cb0c0a 0x27a042c0350109 0x1c8e14b829b0e46) (w 0x3c3e1c0170ee5 0x1f86443829b053e 0xd423fcc18508bd 0x271404f4813864a)) (q (w 0x214e18383171057 0x1afa3fcc7f90715 0xe2a194c3290656 0x12c4061432b82fe) (w 0x155428d486780ce 0x28f400b4869830a 0x21b61888a4e90d7 0xda41eb898b1385))))) (q (q (q (q (w 0x87c12c820c90df 0x19d41a748718536 0x123436e841090e7 0x90c108827a8dbb) (w 0x22ee1f584d290eb 0x1a92461c243139d 0x230a467c1930a7e 0x643e148c3848e)) (q (w 0x6400b875c8f87 0x6400b890091bb 0x1b1c461834e91cb 0x23c61d98675065a) (w 0x243e00b80190e99 0x186a48dc1070349 0x17b4492c08f0ece 0x1a2434c838505ba))) (q (q (w 0x5c007876e85bb 0x3c3b649298032 0x133a49fc019002e 0x3c48749478976) (w 0x12ec08980d2921f 0x1340e8814a81a7 0x150c2a488f49293 0x256e0b8838492b3)) (q (w 0x103a472c00f11c9 0x24c24b1c6c50e62 0x12744ac49318ce6 0x1a2449849658942) (w 0x3c00b878092d3 0x24fa4b5c82f0032 0xe8c498493f9032 0x1adc3a2496f8d12)))) (q (q (q (w 0xeb4362497b8946 0x184c2da49818756 0x85440349858812 0x237600788dc9313) (w 0x1f0a494c8591251 0xedc34d47c3801e 0x12e428f84ce876f 0x1a242a483b69367)) (q (w 0x12442478696939b 0x7662be81d893af 0x6b60d581ad0d35 0x133c268846f07d9) (w 0x270439287270976 0x6d41db457d8da6 0x20fc09143b78d12 0x144a41fc4b70976))) (q (q (w 0x27fe25c851f0a86 0x281625c8511099d 0x7260e481b50289 0x1a240d683b70289) (w 0x11c0918146876f 0x1c9437383ed0002 0x9e2516c6d30c72 0x28142a74a3f85ea)) (q (w 0x271c521c69b1483 0xb72524c6890766 0x1a244eb83b311ae 0x29663758170949f) (w 0x296e267846f09a1 0xa413f4a618e7a 0x11c42694a65808e 0x122c247857894cf)))))) (q (q (q (q (q (w 0x17be2f7865e94d3 0x29be235846909a5 0x16ba539c4a30af5 0x147c2ba4a758b26) (w 0x29e6029827a94ef 0x29ee07b81070ee1 0x29f613c802104f9 0x73e02681cf0295)) (q (w 0x29fe0e581b30289 0xcbc1a9813f04f9 0xee44e04a818486 0x19bc4064a838776) (w 0x2a1e088835a950b 0x1a72544c2f507b9 0x13e405f469d8cda 0x2a2e17e827e817f))) (q (q (w 0x9f23e1c8870f85 0xec41a84a8d93be 0x2a460418486951f 0x9f21dbc669076d) (w 0xea549c27f03fe 0x15643534a9580fa 0x2a661b083da952f 0xd4254dc6f70439)) (q (w 0x9e254ec34f1186 0x25b254fc2110486 0x1cfa31bc3dd0c6e 0x2a7c35f873f808e) (w 0xbd454086be9543 0x2a741d783dd0d8a 0x29644e04a81865a 0x28143638113149e)))) (q (q (q (w 0xd3c12386890d36 0x48a527c32d0766 0x224447a4a599222 0x134c02383ec9547) (w 0x20b2552c9a70296 0x295c2198835017e 0x4fc13d40bf8cde 0x122c247857294af)) (q (w 0xd0c16383d6954f 0x3dc083801a9553 0x4540a44aab8f9e 0xd845544aad8396) (w 0xfb40028a589553 0x1c5c37280470afa 0x1b144d381450296 0x1a62002c1d91382))) (q (q (w 0x1252cc3b50c2e 0xedc3348a59149e 0xede3318860800b 0x52a527c4b90999) (w 0xe441db4aaf815a 0x2ace33188ac9563 0x256e2f686eb12b5 0x149c55ac6b11565)) (q (w 0x263a55bc6830d1e 0x1b1451686e50246 0x2ae63318836945b 0x2aee18c83d706c2) (w 0x2aec55ec663100d 0x19a434c83b31577 0x178c55fc6ad13c2 0x2b0655b83950d06))))) (q (q (q (q (w 0x11c455a8aa70e71 0x2b0e26784d30972 0x202c554caa90349 0x2b1633484330faa) (w 0x150c4ff838313f5 0x1c3418143838d06 0x2aea564c08f158f 0x11b42bd81d111e2)) (q (w 0x278456283830e72 0x39c06e8aa70d5a 0xe543468ac11586 0x1a6255acab5156e) (w 0x2ad45584ab78766 0x2b06331889e956b 0x2b02561c39110b5 0xe4c4084ab5956a))) (q (q (w 0x25245164ac58722 0xa541664a2d89a6 0x5e43b6809f044e 0x1f4041893f02fa) (w 0x3740d2819f00ee 0xe0432f84bb145a 0x1a6441085450766 0x178c2f28a590d2e)) (q (w 0x1fc434185e10896 0x20643bc8817072a 0x273429383930f76 0x2a4a0bcc5fb0cd2) (w 0x23c393870d0606 0x186416e417d9382 0x5b40be83b50d32 0x19740e88143033e)))) (q (q (q (w 0x15ec06e80e101ce 0x11c423684d3099a 0x1a3c1c181790e72 0x20942938669139a) (w 0x1ac43568319103e 0x2b143f888170f76 0x1a0c1c883950726 0xe061c9881a85bb)) (q (w 0x1e8216ecab505ba 0x198c3d8444b8722 0x29661c9879a945b 0x16da16ec2dd145a) (w 0x198c4264ab584ca 0x9f2566c2dd1597 0xc640364acf8696 0x2b4e1ce87f515a3))) (q (q (w 0x2b344078399107a 0xb7616e877d108e 0xd62551c6631545 0x1a82566c2790482) (w 0x19bc1e046238c46 0xa4432f83850cd2 0x1c7c0b883330b2a 0x270404786eb0e4e)) (q (w 0x224c3c78a168dd7 0x2a7238fc1a500ee 0x198c38f4a178762 0x198c3e8471f834e) (w 0x1bac55e871f15ab 0x1ad454d46eb878a 0x2a6e549827f0e3f 0x20d256bc6590b5d))))))) (q (q (q (q (q (q (w 0x2b6654c87f30dde 0x187c2f84adb865a 0x1654148840d0b5e 0x2fc2be89110486) (w 0x1da402383ed15b2 0x52c4d387370e5a 0x11341e281d90d92 0x106c4bc42919532)) (q (w 0x10cc41b88351072 0x2fe337866b017e 0x17c6226832d142d 0x187e4c781a9134d) (w 0x2b641968115151d 0xcb41d78a9c951f 0xcb44c94add889a 0x2a3c1488ad915bf))) (q (q (w 0xf140028a99017e 0x2a6405f4005889a 0x3341e085ee817f 0x1ad419a84bb0226) (w 0x33610e86f70df6 0xa46456893d114d 0x14f435d89791101 0x1aec44142918522)) (q (w 0xa4614888b51162 0x1ffc40286371015 0xd2c12482910eee 0x2444216865d15b2) (w 0xcdc0668a6509a2 0x9f413f8a93078a 0x1cac1f640cd817e 0x87441f86f909a2)))) (q (q (q (w 0x95430a85aa8523 0x1b9c39986ff081a 0x134448886590246 0xa46148800114ca) (w 0x95419a85910cbd 0x87437b86db0d6a 0xa4421684c514ca 0xa4613e827f1526)) (q (w 0x44c3a7895b0d31 0xa441968a490696 0x2b413e80bf019a 0x1340a3814b015e) (w 0xcdc002808b0112 0x1bac56e8ad8800b 0x9fa148c0bf089a 0x1ad437b821d1512))) (q (q (w 0x13456d865f0b2a 0x39c26380bf0522 0xcdc00280dd01c2 0xcb44c98aa2800b) (w 0xa4605f8a8f15b2 0x1974091834b0709 0x29940b884d11222 0x9f4149821d0002)) (q (w 0x1bb40568a9304fe 0x52c37187050df2 0x1cf422886c3028e 0x2340458089009a) (w 0x21da046c3370522 0x1ff444884270d76 0x54a0b8c48b091a 0x2a2413c429185b6))))) (q (q (q (q (w 0xccc32f82030402 0x2fc0b889b50d7e 0x39c26584c71566 0x14ac002808d01c2) (w 0x1a3c1ca85270a46 0x198c44840058d06 0x19bc54c8ab8811b 0x5c63468004817f)) (q (w 0xa4e17082db04f1 0xcd4199c4bb0cbd 0xe1639683ec866b 0x2b740be86c900a6) (w 0xb5c56443c18be2 0xa40a3827b022a 0xa61e0804714ca 0x9f4066834b0d31))) (q (q (w 0x51c0a580af015a 0x22c044804d1292 0x178c54c8ab90052 0x12ec238808d0e72) (w 0x134c1ca864f0972 0xf143418171099e 0x17c45404029800a 0x1345448a9a819b)) (q (w 0xcdc55d80cd02e3 0x806100827a819b 0x5c41e0ca171501 0x1ce423884cd0cba) (w 0x8020b8c0e701c2 0x1343af86bf0486 0x12e432f83c10c02 0x2ae40b8832d0892)))) (q (q (q (w 0x38419b80cd1532 0x234341839501ce 0x14014868d017e 0x2b0c002c2dd1562) (w 0x23602381468053 0x2fe1ca88db1001 0xa2066c33d05a5 0x1616e8005017e)) (q (w 0xa60d481b50ae9 0x112c1ca88db0f31 0x1fc2002c2dd000a 0x2fe1ca839311b6) (w 0x1616e8005158a 0x2b2a0b8c37b0685 0x1dc0d24201800a 0xcf625d84d085bb))) (q (q (w 0x2b4a1e0c31711a5 0x203c1cc883d0efa 0x1600288470402 0x27aa100c6ab152d) (w 0x13e42c744498826 0x22c444188ab095a 0x11363418abe8897 0x3743638aa91571)) (q (w 0x11c42bd84d3027a 0x178c32187390936 0x1f441c1844d0c26 0x22d43348a5f0bf6) (w 0xc6415586ad1122 0x170455986630a4e 0xe54403444d8d62 0x113622684518cc6)))))) (q (q (q (q (q (w 0x28b422688db08a1 0x113656080051562 0x19b441284491039 0x9943b644498cd2) (w 0x13c403e80d9101a 0x67c47889870826 0x20740e8853f034a 0x15ec2b980dd01ce)) (q (w 0x11c423684d31362 0x20940bc83830e72 0x1fc418c860b051e 0x1eec40b8527072a) (w 0x2084224868302b2 0xe4c40a88230726 0xe0e1c9882082f3 0x1fc440a86bb103d))) (q (q (w 0x5e41c183950726 0x17142e485c1158a 0x14226838114b2 0xf9c2de87f482f3) (w 0xf441ce84d3041e 0xe743fa44498a4e 0xe6441e86bb089b 0x203c07484491096)) (q (w 0x1e7c42688410cc6 0x17042e48179108e 0xebc3624005800a 0xecc4b441798762) (w 0x138409e8574875f 0x12dc339854513aa 0x17a432f44498a4e 0x1316099892088a3)))) (q (q (q (w 0x132e3de81070f01 0xf82268c2f104d1 0x261434b43e18632 0x1a5a29ec67309be) (w 0x1a6a2cac6730a8a 0x19f42f7c3a90cea 0x18de124827c8be3 0x1b6e19783310e4d)) (q (w 0xd641ad826712e1 0x195c34c46eb86d2 0x1bee25684468df3 0xd42382c7311369) (w 0xc32395c3250752 0x82c153430d8642 0x1294243432185da 0x1c9c397840c8ffb))) (q (q (w 0xe641c8880e907f 0x6cc37381209103 0x1b061a9834f0d82 0x1cb24adc1d30799) (w 0x193c54e49699196 0x102427249718cba 0x18fc175863092f3 0x197427042eb8c92)) (q (w 0x1a5a4c2c119138e 0x44427449938d0e 0x285e34388f493d7 0xd3a067c0cf023d) (w 0x12dc26f4a4992c2 0x285e3428a169503 0xd7a547c53f0af1 0x1b9408f4a9784ca))))) (q (q (q (q (w 0x2a8e063811e9537 0x12dc554c0e913a9 0x2aee29089b49563 0x19d42dd82411499) (w 0xea433a8a4c957f 0x2b2636d83529587 0x1c9a567cacf0291 0x51c569c0e101ce)) (q (w 0x2b6e32e84e295b3 0x15d256ec6db1381 0x2b8e0e98ae18a4e 0x2346123824311a1) (w 0x137a572c40b09c9 0x195c4e34ae78816 0x2bae56b84de95d3 0x2bb605580a70af1))) (q (q (w 0x2202350c6ab0d41 0x11fc2004aef8cc6 0x1b6416980350cc2 0x203a578c60b045a) (w 0x1fd4579c39d0cc6 0x20f418f8af115eb 0x172442687dd15de 0x274a06ac84101aa)) (q (w 0x21a577c98709a2 0x21e0cf819d0906 0x15ec04f849b123d 0x149c0e381dd03da) (w 0x203c4238a6d00da 0x182c331884b0cc2 0x1df457a83190d76 0x1a7a241c3c5108a)))) (q (q (q (w 0x10dc14386bd06ce 0x8b432185bd059a 0x241a35dc31f0c16 0x1ab41058649086e) (w 0x17dc17786310552 0x8b435d85bd059a 0xc7c57987f50c16 0x120c42785c50fba)) (q (w 0x139a06ac0d50b82 0x1ab4351448389ea 0x35606a884c8c63 0x211a35dcacb1101) (w 0x1aec41e46bd8cca 0x77404f40d581aa 0x1df618a89948d77 0x1aea48fc62113a5))) (q (q (w 0x6dc36246bb83da 0xb642bd85750162 0x2bde1d489fa95eb 0x1a3a318c6270c61) (w 0x13ec09b4af993a2 0x1dac2ac84f109ce 0x4de00b801907ca 0x2bee24a849709e1)) (q (w 0x23724bec1bb12f9 0xc420347c98f92 0x2376132835c880f 0x1a6a57ec1bf0271) (w 0x19d454189c10a92 0x2c063a284a295ff 0x2c0e3ac80f70fa1 0x2c16110822f0ead)))))))) (q (q (q (q (q (q (q (w 0x19c41d586190d31 0x274c51584e6960f 0x36457e4a2b8826 0xe4c1ca87f095fb) (w 0x2c2e115828c9613 0x2c363e881071605 0x1e82587c67d0d2d 0x2c4e3cd8b118732)) (q (w 0x1514498865509bd 0x2c5e0bd81a2962b 0x15ea58cc4a10af1 0x13c258dc4a103aa) (w 0x28cc04f4b1d8266 0x10560218414963f 0x1fe600a800b0ff1 0x30c243818d030d))) (q (q (w 0xbc15e82c30716 0xb0e03a800b0072 0x226400c80170ead 0x2c8e14f838e9643) (w 0x2c9608881c702c9 0x2b72593c3971015 0x9aa56ec04d008e 0x3c5904b298416)) (q (w 0x5ec3ab4b219132 0x2cae0d2819f00fa 0x106220bc043082d 0x11fc04244198086) (w 0x211642288e4810b 0x29ea472c7ff121d 0x174448f490f81fa 0x27fe34389fe923f)))) (q (q (q (w 0x2bba069c33101a5 0x18343be45cd8b9a 0x29ee1ca8af28efb 0x2562577c4fd12cd) (w 0x19ec4c24959891e 0x22e633d88b8930b 0x2592579c6731629 0x29a457a4965891e)) (q (w 0x1fe600887f895eb 0x2bc2069c0e101a5 0x5fc28d4af1862a 0x181431085f8962b) (w 0x90452e4b2d853e 0x1cae33a872a94bb 0xc9433c824906a5 0x280610f8a00965f))) (q (q (w 0xd6a598c96111ad 0x84c35f4b3386d2 0x14c0a44b358432 0x22d41d48836966f) (w 0x18e437381229673 0x7b403981a49677 0x17d62fa8388967b 0x25aa59fc2970595)) (q (w 0x1e025a0c5350a5e 0x2d0e4d48389054a 0x209c5a2c2a30711 0x4c44188b410726) (w 0x1dc4154b47878a 0xc64302829f059e 0xe4c1ce88270fe6 0x4c44188b41168e))))) (q (q (q (q (w 0x2d061e2877b105e 0x20da5a3c08f0ecd 0x1340a4423b8476 0xb8c34b4b4983a2) (w 0x1f41694b4b8d36 0x2d3e55c880c969b 0x1ab43114b419682 0x2d4633280048c47)) (q (w 0xde25a9c39d1019 0xde25aac0f301ee 0x2d543c084cb01f6 0x2d5e07f837896ab) (w 0x2d4a5acc3931019 0x2d0c4b54b539572 0x2d4c3f94b4382fe 0xdbc5a08b5096a7))) (q (q (w 0xc641eb836d0fb6 0x2d464138b5916a6 0x2d66306860512d5 0x3e41bc8a030f01) (w 0x2d6e0d280ff0212 0x3e40c789350f01 0x2d0c0cf493580fa 0x2d6c041807d126a)) (q (w 0x1dec19b806d1062 0xe3414d8b54926b 0x63c0664b55833e 0x20c03e8b42819b) (w 0x17ec5aa80cd034a 0x19941b6883102b2 0xf5c41a8935101a 0x1e2441d867d0dde)))) (q (q (q (w 0x20bc5a9831916a2 0x3365a083c50ef6 0x5fc0c58b59059d 0x25b45a98297071a) (w 0x1dec41786bb03ba 0x11e432040cd819a 0xe4c5a746ef8c8e 0x251a066c0cd104e)) (q (w 0x1164507483b81c2 0x21ce1d98872926b 0x16c432c869509bd 0x102c33d88d70b5e) (w 0x276a507c5c70492 0x183411f49db80a2 0xe643cd423f859e 0xc944e34b4183a6))) (q (q (w 0x2d3e1cc885e9687 0x2d041e64b51903e 0x2d4e33e89309683 0x20a2500c25b1401) (w 0x282434d4b558732 0x196c326834e96b3 0x2d76098885a96b7 0xd361aa86510699)) (q (w 0x1d6a1aac0fd0685 0xe643ec465192a6 0x227c07487b08eb7 0x27c0bb808696bf) (w 0x21e39d8013001a 0x289a439c32d10e5 0x2d8644c8a278d5a 0x117422981e90f91)))))) (q (q (q (q (q (w 0x13c44454b6388b6 0x277e4ef827a96cb 0x2d9e198811306a5 0x224a5b4c3991031) (w 0x198c40c4b6b8c16 0x1ffc308839d16db 0x184622e845316d6 0x2dae24a84990b7d)) (q (w 0x22625b7c0c706a5 0x125c24c867d0d52 0x2dce124887296e3 0x1b1c5a9811116c9) (w 0x4441a64b658766 0x1f240f483da96eb 0x2dde22d845d08a6 0x18ec5b1cb6307ad))) (q (q (w 0xda45bb463b86d2 0x8545b6463b8c76 0x175c43c805304fe 0xc643ff82f51126) (w 0x191431d87a90b82 0x124c30884990d62 0x9fc16b827a96db 0x3941ce817d0672)) (q (w 0x72c332881901be 0x14c4c78b490292 0x13c427a811110f2 0x1254244849709ce) (w 0x2dde543814482fb 0x191403681c707a6 0x1e1c24984990632 0xf4e07488590c22)))) (q (q (q (w 0xf4c3ff821507a1 0x5f60be888701d2 0x20641e9c6631125 0x2db4447817d16f3) (w 0x170442c863b0f52 0xe4c53f829c82fb 0xa7253fc4891292 0x185439e4b7b8912)) (q (w 0x128c2e88747112a 0x1484294805310f2 0x45c2ba85790292 0x15142448b7b0396) (w 0x2c459a827e96f7 0x7441de85790e36 0x17045bd8089009a 0x29fc06f83930a8a))) (q (q (w 0x2dc45a98b0f1696 0x22642a283d31032 0x5f4445866d144e 0x18ec3d48b6d111e) (w 0x2d920bec859068a 0x20bc5b08495092e 0x9e410a8b788c77 0xc643ff82f50b82)) (q (w 0x2d862e5889294ff 0x2d9653f8249112a 0x9041248b6b1129 0x2d8a5b5c17d105e) (w 0x7a40364b6386de 0x16ba5b6c7ff0f92 0x175c4494b7189b6 0x2d8444a8a0f10f2))))) (q (q (q (q (w 0x22645b18819064a 0x21e642c8b65144e 0x13dc443839d16d9 0xc941a9811109d2) (w 0x116c22e849708a6 0x19bc42c8787092a 0xf5c0f488d8892b 0x20641b78afb0252)) (q (w 0x27443c888b092a 0x114c31d884516ca 0x5f4417845d08b6 0x940a3409d90b2) (w 0x2bfc56e86db04f6 0xd345a483b90776 0x222a229c48906a6 0x1ea4229811115f6))) (q (q (w 0x289c44c867d013a 0x21640be882f0cde 0x1ea422981190b82 0x226433e8b6b013a) (w 0x19bc42c85c1144e 0x29fa04ec17d105e 0x20bc2e588950492 0x223c35886451126)) (q (w 0x124c24c817d013a 0x2d3204ec8590c22 0x1764449417d8456 0xd3204ec09d0fce) (w 0xf4c5b444538492 0xc643ff409d813a 0x2de41cc839d10b2 0x124c308809d0c86)))) (q (q (q (w 0x444272409d8932 0x9a6105826887a7 0x116e083807d0345 0x21b222ec31100d9) (w 0x232c39b448983d2 0x15d423585788927 0x14d4596892888d7 0xe743e087f70a5e)) (q (w 0x125e1cc87c0892b 0x126611c83fd0b39 0xfee08483fb09a9 0x1fda24cc60f0931) (w 0x18ee1cc8611873a 0x1e1e3de867b0f99 0xb2c4a880370349 0x66c27547a98106))) (q (q (w 0x1ffe1ce880a8fcf 0x231240cc39910c5 0x27404f482f813a 0x211604e8956813f) (w 0x25b242cc09d12bd 0x2744fc486d813a 0x221e04e895290f3 0x1e223a1c09d0e85)) (q (w 0x2742c04789813a 0x21be04e886e8b03 0x20aa00cc09d0031 0x274429482b813a) (w 0x222e04e89c290a7 0x5a435c09d10d5 0x2740074017813a 0xc3604e830c801f))))))) (q (q (q (q (q (q (w 0x1aea375c09d0dd5 0x27458f46bb813a 0x4de04e8136911f 0x8fa449c09d12f9) (w 0x274489423f813a 0x194604e8650912b 0x154a043c09d010d 0x1f5a04ec57b0a22)) (q (w 0x16da44cca251312 0x2bf41c548c58c4e 0x244e0d9814891b3 0x254e01f804309d9) (w 0x13524abc66913c9 0x21824afc3f70212 0x216a4b6c6610732 0x25b432783991552))) (q (q (w 0x189c100496d969e 0xe64431885d0403 0x19b4335896d12ae 0xfee29a83fa92db) (w 0x228c33486611169 0x641f1497d8cd2 0x18c44574989802e 0xfee1fd800e9387)) (q (w 0x25b24fcc4a30ae5 0x1aea512c97d0c62 0x1ab446088db143a 0x289441c839d1012) (w 0x25f4337866b12da 0x25f451287d292fb 0x3c11e497d8cd6 0x28962e4887e847b)))) (q (q (q (w 0x19a432789d51161 0x193c4ea4a2781d2 0x289c074866b1386 0x6a327c96d12fa) (w 0x25f600b800f0032 0x3c00b80190ed5 0x289e31888a89387 0x211253fc4f90b19)) (q (w 0x1ffc1ee8851062e 0x1ac40f887930726 0x1f54334864f12da 0x24f45134aa98cd2) (w 0x2aa4336866b0d5e 0x27a327c96d0c9e 0x5fc4be496d84ba 0x2aa62e988c4944f))) (q (q (w 0x22a256ec0cd0f79 0x216a57dc66b0cda 0xe4c4234b1f8732 0x2b141cc883c969f) (w 0x3cc3b74b61866e 0xa462f1829096c7 0x27a5b2c1e702d5 0x19c5b24b6980ce)) (q (w 0x2dae02d816a96cb 0xa225b6c417135d 0x9942dd425984b2 0x18fc06086408513) (w 0x1e00387668183 0x2c5209bc00f026d 0x643ac4b79948a 0x27a5bdc00f002e))))) (q (q (q (q (w 0x5c3b84b7d83ce 0x2a5607d8a9496ff 0x2e060f981e1013d 0x10aa5c1c47b0a6d) (w 0x2ccc4ab46dd8dba 0x19b44558433025e 0x10ce334864f0f6a 0x2c424abc0510855)) (q (w 0xe6442e4b858c9e 0x79c0b14b878cda 0x21145c4c0fb00b6 0x2e3628e85749717) (w 0x1dba5c7c177013d 0x1cec50e89a91716 0x20a424b8b610c76 0xe6442e8829025e))) (q (q (w 0x2e165c2866f0cda 0xd6c50e815b10f1 0xe743e0883d0fee 0x4bc42d81310726) (w 0xe643d0882909ee 0x2e1c5c2866f0c9e 0x10ce2198631170b 0x3e007801916fd)) (q (w 0x2e125bfc12f1665 0x193c3d9812f1666 0x2bec335866f1072 0xe422044338866) (w 0x14d449f464f805e 0x1f9c06d47b38a5e 0x8d43ab40db8266 0x5741ad4839844a)))) (q (q (q (w 0x2e16133835e95f7 0x2e1e5c288e3013d 0x1dca5c5c1271295 0xd6a5c8c0f301f6) (w 0x2844422415182a2 0x2d2c0a986969727 0x2e5e1cc876c972b 0x2e6626189ab0a0d)) (q (w 0x13325cdc1cd0ae9 0x8e44104b9d87d6 0x145c49f847b0076 0x1cc4fb819d126a) (w 0x241cd8b870fe2 0x4bc26183990eda 0x11ee2618b8b0a0e 0x24d61cc839b0fe1))) (q (q (w 0x57c23d89f78e76 0x141c0978afb1732 0x23745cb447b8986 0x2e660ad80f301f6) (w 0x4bc5cc847b1101 0x209223dc4c30a0e 0x3fc5c84b9993ca 0x2e7e03e87729723)) (q (w 0x2e8607f8a1d10f1 0x2d4c49a83c9171a 0x13dc40e8b8d8a8a 0x11ec1cc88251036) (w 0x125c3dd447b9102 0x26d223dc47b1747 0x24c44d98a5b0d0a 0x12dc0e683c91546)))))) (q (q (w 0x103c2348704974b 0x26c42b986850d0e 0x1c162a2893115e6 0x2a024b1c48d12c5) (w 0x33c32f4ba78a8a 0x165449885e9075a 0x147c39e40cf8d0a 0x2e9428fc57508d6)) (q (w 0x1cdc39886e9019e 0x2e9c34e840f0e5e 0x207440d8545096e 0x140c1cc8817104a) (w 0x4ec23d841b09fa 0x67c59f068a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522257818525302825),(3,201762665545732),(7,1053962173263577112),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(20,53332488216599),(21,4706014259377751952948559950749830),(54,53199119357142800555049013),(55,900812294115631236),(56,900812294652502148),(66,108312365498509),(67,56523702268096275570393232),(70,184661330094096389),(71,1824000733125787664),(78,866596112242180292797012377630),(79,95668115996806),(91,9445777926758532939921),(95,1153027619559833659),(96,1153052362330144913),(102,106115087179830),(103,345765270793848843554834389148264173412417),(105,382836206641291283),(106,12483108922),(109,76775054659769703767113875),(146,100065961246871),(152,121501739647029),(155,631420150498008126055739801686),(156,963857191877664914),(168,977382286491394201),(169,4095654622005155168302),(172,67077457846357),(184,58035154771588933200576660),(186,4353854987594686193689),(188,14610172621787475927056),(190,8707655931444424056965),(200,121506639339669),(201,423386199433338905),(203,414377898519330841),(204,3837386668332527419400),(205,139653010940059),(214,572024230804463647),(228,427877700808679444),(231,292756517445337105),(236,29017097651082266016989200),(256,140203236532439),(285,819754649057796150),(286,579421832369809290518511001762),(287,65893098789592479042961548),(300,70126146975197199200444552),(308,819750801170038951),(309,1035923583082487970),(310,1035927981531652258),(324,1044962120432017571),(325,7416419876731041923208),(327,9408902454662783312048),(328,4095668132804037279793),(329,499956736397221924),(332,69826236915797),(334,193137991266184148706750873616),(353,36225682133948456856493475803564220549),(366,8117346603139205333137),(373,77380624464303882124443856),(384,23575861470594267242283024),(390,97318121750662),(400,128654404575399),(404,218256615301124),(405,14698373277),(409,4501537032622934736915),(410,4501537032622934810643),(414,46733807747091),(422,34088551759894),(426,828761848245624985),(448,116560312827963),(449,15302295611),(450,1837510434241421316),(451,869295345208991904),(471,572010484828954679),(475,12886384704),(480,8707732492637753811089),(488,436895896656183316),(489,680108421227929670),(496,1153027619828375712),(497,887298196832829572),(498,109412279795844),(509,8634058129976388198533),(511,1026937276964864197),(512,954875284611965060),(513,1026932878649892996),(514,1026937276696404100),(515,1026937276964839561),(518,179226167279687),(519,179227241021511),(520,179227241136199),(522,14362935495),(523,15436677319),(524,15436792007),(537,974901),(548,572010484829167641),(549,633902075020948267349203140680),(550,102266124582965),(552,4501537039771236974642),(553,463904850170945558),(554,923326993851793540),(557,8117382639083049926789),(558,477897147441575265350059556917),(559,986377388634980484),(560,1058434982672908420),(562,128657491853447),(565,53332622811168),(570,574473094970082794893887996036),(577,999917329072070854),(580,869289847180992665),(585,179772432990212),(586,69823620502997700757159989),(587,12886179893),(588,1044961021390069893),(593,1513254010118275088),(602,1008921229187940496),(608,14647120165776485146642),(610,8523368657784315240595),(612,131403183644834),(613,6715430083433273114678),(616,1076460377775333538),(631,8523395679932774949014),(655,118780872923781789446160416),(668,123160135106716),(669,1153027619761160345),(670,70126220505434775140098130),(679,12913153249393756520478),(680,12913288357932669026334),(681,12913288357382577635358),(688,1144037465621479638),(689,1144037465621479582),(690,1144037465621446814),(691,1144036915530088606),(702,1724197956718882512015388393472004),(704,9408852909017017884806),(706,9445881507354093740233),(714,572024230268117079),(715,1787987333028274210),(734,1044961020786090148),(742,69823915659915026832359586),(759,572024229194113079),(760,69825297129527),(761,292185285143130409415026720791),(762,15906726075),(776,105564659515445),(781,1648378493627318318),(782,1648386740300103726),(783,328785314866995220),(785,140203504943297),(786,129758144094378),(791,680108421227929682),(792,17114652865),(795,3837386668332997222408),(796,1805986334616305680),(797,12886310965),(805,69826371108926),(807,8560226109437932511365),(808,7563944286425543966854),(837,292183169190877664491053064261),(846,51682885672982),(847,126456052408487),(848,140203706294494),(858,213857293451268),(859,1751958535203831884),(860,1076457628526428294),(861,869290396399935622),(862,102266728775738),(863,218255339962372),(864,2393537275542229060697059556999172),(865,1806001730732277836),(866,1783468336479453200),(867,69822948237334),(868,1842015131635269648),(871,3252489),(872,3350793),(873,1751943139087859728),(874,8560248627436069265541),(875,1769972934518792226),(876,8707903660212067082409),(877,216057726263300),(878,2109623164542644871220977918410760),(879,3219733),(880,3252501),(882,3252503),(884,3350807),(885,8523265057397478129798),(887,1153052362061488304),(890,3350817),(892,572022031244574771),(893,8560302678878136598664),(894,3252519),(895,3285287),(897,3350823),(898,2576118588751622079841602439282750),(901,140200685994144),(903,3219773),(906,3350845),(907,3219781),(911,1918659562392644632580),(912,3350847),(913,463041867043928677747883294852),(915,216056316706820),(916,436896996973273119),(917,571992890495377430),(920,3252551),(921,3285319),(922,3318087),(924,4021867639112441888812),(925,12550774947),(926,1769972933713313868),(927,3837138964855463813125),(928,900808995714924616),(929,824251650810183814),(934,774708206148550700),(938,756693807639068712),(939,1144003375592931454),(940,125355198398596),(941,98967321321512),(942,89070912028804),(946,1035916984536039526),(949,963859390498111574),(950,810737003167514676),(951,864780198695960640),(952,729666712316706840),(953,954852191243370580),(958,923333042709495965),(960,819744202422255670),(963,117659959263351),(964,9408708775135029731462),(977,65893984305373307922112576),(980,61963942288379895728021637),(985,8634071639123788275764),(993,1053962173800874068),(996,128657491853468),(1008,65894279507321682803384404),(1011,9371954914522668687510),(1015,126457260343401),(1020,14698373267),(1022,8707854107422362206348),(1023,139649520484405),(1033,531458844581601302),(1036,126456722931765),(1045,6899866003371560403078),(1047,1013405584475791494),(1052,9371761236095836242046),(1053,50583239335955),(1055,3173164278886158188548),(1058,842268248611356806),(1065,58337570675921678262050950),(1068,842268248611332230),(1075,7416383839136856023180),(1076,8302025745498272915603),(1077,981896881503576211),(1078,106114751643782),(1079,7121267466302190198918),(1080,842273747243442339),(1081,69822948237350),(1082,3837170490052855488520),(1084,66497819940297229447889030),(1088,12483723329),(1091,97318390186118),(1093,869292046472691846),(1095,7932928714643535429766),(1097,797232802361991302),(1098,869292046204256390),(1100,1026915284315185189),(1116,423386197889835030),(1117,414377899861377029),(1118,391858252256043033),(1119,4058752127206357917737),(1120,17114341551),(1121,193135270371347692210505252868),(1122,140203303690406),(1123,17114603742),(1124,9445602257235738886297),(1125,224852409729028),(1126,32039854985043495507607556),(1127,9445881431478730416153),(1128,193135270371347694958948777988),(1129,8707655931444088512657),(1130,71335257271255916770336908),(1131,463904850171019305),(1132,117660294774935),(1133,140750441783456),(1134,1040432681274597526),(1135,1044962120431427623),(1136,4058752127205888016406),(1137,12550660253),(1138,1053962173263740972),(1139,125907503743028),(1140,118209849516179),(1141,35667370430758769427669033),(1142,1004372544080232558),(1143,572010485164728352),(1144,314460346208932596312183013380),(1145,1071983720276500646),(1146,32039854985043496313012240),(1147,4686022498754260066359),(1148,1004422574141300882),(1149,833265447134036008),(1150,128106594992180),(1151,1026909235994951744),(1152,837758600931737658),(1153,954858789118541908),(1154,833258850064269364),(1155,69218419556783805007446152),(1156,97318120980524),(1157,7121258459103539544200),(1158,8707908161613006905520),(1159,815240603533221912),(1160,47834460618772),(1161,283744370790965256),(1162,828762948092846230),(1163,828762948495548566),(1164,30240126828564),(1165,8117382631936224231557),(1166,574469467638996418572978274436),(1167,129208120172745),(1168,1040450275608436886),(1169,17181958375),(1170,33551602663459632055566352),(1171,8781690607368437842089),(1172,1053962173263904832),(1173,8560118009301034098824),(1174,12550791341),(1175,12550676639),(1176,572024229395619902),(1177,1013420427010170904),(1178,12081004609),(1179,53332018757652),(1180,17114710241),(1181,9371810715761507786807),(1182,140754602959063),(1183,1053962173263806516),(1184,106115221495968),(1185,8191196629828961018006),(1186,123156845822017),(1187,50583239294995),(1188,436871705521192977),(1189,842259452048605331),(1190,1044961020786090153),(1191,1040453574143320214),(1192,995408229403304106),(1193,14497276039),(1194,17114710111),(1195,3837283095438648746001),(1196,38387305919409498479771664),(1197,436884902143983641),(1198,725165861937872960),(1199,8117540287063193264261),(1200,69825297104947),(1201,3763460089245669244944),(1202,38387305919409498815537198),(1203,8523368657784315240601),(1204,178672921362436),(1205,1053962173263822902),(1206,6752269531134546804870),(1207,572010484829003835),(1208,205521622862499596563317391364),(1209,1044961022464073892),(1210,6383294111765882896529),(1211,999917878961758361),(1212,896281203341713430),(1213,32039854998555396720361488),(1214,1053965472738410592),(1215,311984466314865314643757482000),(1216,14610393306415957008400),(1217,105565599039541),(1218,423386197889835033),(1219,1040457422434017446),(1220,8634058123378244501636),(1221,101167351980185),(1222,109963645616181),(1223,328785314464317460),(1224,128655344099495),(1225,572022031244836955),(1226,8707786537483153735837),(1227,101167352062115),(1228,106115221422129),(1229,382835108740366361),(1230,382851052867067929),(1231,8117490725474308169876),(1232,100616656593046),(1233,118209782292633),(1234,995415928669397190),(1235,328785314934104084),(1236,12550643859),(1237,118209849516185),(1238,436884899660742676),(1239,972895730301067417),(1240,50583374045252),(1241,53332421550100),(1242,1783483732595425356),(1243,102816082665626),(1244,130857454854215),(1245,463906499706937385),(1246,50583374045204),(1247,127005942538409),(1248,1765453937969971216),(1249,1053962173935091798),(1250,102815747006621),(1251,391847256133091353),(1252,752158315597078536),(1253,118210788769887),(1254,572022030372134943),(1255,193135270555792614949463916548),(1256,67626139820052),(1257,1071984270166909129),(1258,53332018872340),(1259,69827176611919),(1260,382835107532316680),(1261,3837359656632314044433),(1262,531454996156563478),(1263,6752183928099157868552),(1264,17047134334),(1265,1837526928123871308),(1266,139650862661685),(1267,869295345141883030),(1268,10256772556582583205911),(1269,999917878962077719),(1270,247711724743057416),(1271,391843405828882440),(1272,713079154663467799570886598672),(1273,3252549),(1274,123708011552925),(1275,102816418127937),(1276,101553347939368097936900112),(1277,69826907979838),(1278,531478088451285062),(1279,572010485097603098),(1280,1040434329870999715),(1281,6899875012220888047756),(1282,52232909922324),(1283,118761685434463),(1284,118761684983831),(1285,837765198806908986),(1286,59380138156052),(1287,38387195193896963911598121),(1288,12349530247),(1289,531472590490353686),(1290,67626139820100),(1291,38387933023129164310626320),(1292,102265856106536),(1293,62870636635070971071570060),(1294,1499271),(1295,999917878961954969),(1296,109962438172777),(1297,130857454854279),(1298,125357748199465),(1299,70730425507637967457575008),(1300,1067476271821963476),(1301,574474001664461016659886293110),(1302,12147949592),(1303,8560284664479895593158),(1304,1076430138118160446),(1305,118209849516191),(1306,101167352111273),(1307,1044961020786016365),(1308,140754602934447),(1309,999917878961709203),(1310,15772115117),(1311,797194311400996900),(1312,105784551419031454325391380),(1313,58156300983702769641159037277811490836),(1314,14832853179),(1315,140750441807905),(1316,4686004471159463534630),(1317,77378373718302819108585624),(1318,531458844581601318),(1319,50583642480708),(1320,106114214789273),(1321,118761685827679),(1322,9371954913421210411066),(1323,31433584114150981452881941),(1324,98966247530520),(1325,46734747738132),(1326,127558851878951),(1327,8523710556),(1328,118780872892251644050915348),(1329,463904850171043881),(1330,3837233542096906035205),(1331,490942942623146004),(1332,6510207008),(1333,140200686059696),(1334,12483526709),(1335,46734680629268),(1336,23576414872910430543740944),(1337,101553347930352102320373776),(1338,4353900032386247475235),(1339,436900847009046560),(1340,3837251552646923583513),(1341,15369453613),(1342,468400752277372933),(1343,77379554490086765215948960),(1344,531476438915391558),(1345,14462819353826146312208),(1346,100067638698036),(1347,12349530135),(1348,140750441676849),(1349,3837125451857222836232),(1350,6752183928099627671560),(1351,122602056712224),(1352,71334740861516989100040349),(1353,468400752277348360),(1354,59243748473242993885773957),(1355,127005875265686),(1356,1153027619761332384),(1357,14646958005399547207698),(1358,2393517470617405200426043208499204),(1359,3837170491702391414819),(1360,982955825293259964260374749202),(1361,10256632915856673923093),(1362,802212953887066343250090729492),(1363,6510313551),(1364,140203236073638),(1365,1008905833206161504),(1366,436879402505281544),(1367,220690126978818056),(1368,436896998315434009),(1369,15033868384),(1370,1071984270166646947),(1371,4686022498755333808183),(1372,12215296054),(1373,14610298741271021862988),(1374,12148113452),(1375,70126220825193095314726965),(1376,14228562004),(1377,571992890495377446),(1378,12886376507),(1379,14905257468874591666192),(1380,14499672296930857369604),(1381,12483731514),(1382,6789226035034750001188),(1383,257510570782376071020819980296),(1384,58337054090504974547550261),(1385,1769961385082691605),(1386,1482908),(1387,4353900032387120152614),(1388,14499523666597409636360),(1389,531472589483565078),(1390,12953501750),(1391,531457195314110505),(1392,53332622876704),(1393,436900846606229529),(1394,4353895523839958917142),(1395,4353895523839958990921),(1396,553990587083579417),(1397,35667149065321336745279526),(1398,53332622319625),(1399,1040449724912951449),(1400,1040457421427155113),(1401,572010484829044798),(1402,14610258206123582955552),(1403,572022030170857527),(1404,59379802611732),(1405,977381735259119766),(1406,117658147291287),(1407,970583378695953346030840692752),(1408,1747441190741540880),(1409,1026920231715643524),(1410,9371761233896812986494),(1411,572024229798092847),(1412,12081004603),(1413,70124486732196270763475077),(1414,125356473598101),(1415,69826908110942),(1416,105563317248024),(1417,105565197107224),(1418,999920078253678749),(1419,8117409651884117090444),(1420,436900845800652817),(1421,436899746289295377),(1422,999917328065290387),(1423,116561118134325),(1424,1144042962843959422),(1425,129205167038618),(1426,7969822186296534376471),(1427,1144008871808344117),(1428,1035923583283822759),(1429,5152276789468475225108085965226110),(1430,129208119943341),(1431,463901001746030614),(1432,4685936917165052977193),(1433,106115154256022),(1434,1787958191875989522),(1435,328785314934104086),(1436,1144039661892018239),(1437,212949262803023434589264822288),(1438,8117436673481881297029),(1439,6899875013320668119180),(1440,6641512467009475428400),(1441,391847256133115929),(1442,15772115119),(1443,1652863947285708816),(1444,436871705521209361),(1445,572024230804963375),(1446,8707655931444088512645),(1447,116560715481141),(1448,123158188687456),(1449,69825498636350),(1450,105565330522165),(1451,64382126009540375590707349),(1452,65289926931165901346029591),(1453,54429986775078),(1454,995412078766850101),(1455,1026937273473998869),(1456,12886425653),(1457,58034416793731346417614912),(1458,65289410679056260041703569),(1459,531454995149824019),(1460,7416374830838089588870),(1461,65288783381669163501232261),(1462,8486475169636829028505),(1463,4353679326865300561939),(1464,292185285143130405016711774231),(1465,572013781484757033),(1466,83017289097254),(1467,828762938897801236),(1468,122060489056413),(1469,128658163056844),(1470,6420192104062886551686),(1471,118210453495961),(1472,869290396399902854),(1473,1008927827197329605),(1474,127005875363990),(1475,69822365989273455750676614),(1476,7969700589106730508421),(1477,6899906528621112754323),(1478,35394488651509729811731739755181432897),(1479,6899865996224600604806),(1480,729669461565677652),(1481,6899911046515733536912),(1482,314473646569893875051563532364),(1483,810737003167514689),(1484,139650863104126),(1485,436900847075991583),(1486,414377900465790981),(1487,64079451742694310860136532),(1488,66498779234053752121172121),(1489,12886376604),(1491,4686004472810408943686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0223dc399103d 0x95612a84110e6a 0x1cd60d2815b1725 0x9e2067c0cf08f5) (w 0xb6416f84bb166a 0x185c2f286990cbe 0x12c1f4832913c6 0x150c2b7842b084e)) (q (w 0x104433e81591696 0x1bcc37a87310c72 0x135c2cf81d70de2 0x27ea194c5c910ae) (w 0x141c19485490356 0x217c42a88650986 0x2a4c12a827c8653 0x22c056805113b6))) (q (q (w 0x215426b85c90652 0x217c2cf83450a0e 0x41f6408b8986 0x2a8c08f8a5b1222) (w 0x1cbc39b87170dd2 0x2e9c34e840f0352 0x13f442e8545096e 0xd1409d808b0836)) (q (w 0x22e42f88650b3e 0x1cd41af804110b1 0x126c2e586490636 0x564098857b0bf6) (w 0x1acc31d867d0a4e 0x217c43288610116 0x130c283812f15f6 0x2d8406787df1022)))) (q (q (q (w 0x47a12ac0cf1022 0x17a40d983bd066a 0x1a142ca89311696 0x1cdc28f86e90e42) (w 0x2e9c34e840f0e5e 0x106c27e885d0a8a 0xd1409d808b04aa 0x1f7c40888570b3e)) (q (w 0x22e067885f10ca 0x95631d84951741 0x954194cac51079 0x33c408808b10b6) (w 0x2182045c0cf0f82 0xdac4df40cf8cc2 0x125607d876c84ab 0x1a62045c2550115))) (q (q (w 0xd941ac46f58cfa 0x117c29b47218116 0x2d402d81a508aa 0x5845088b871716) (w 0x1cd61b2815101fa 0x22c5c9c3651355 0x2ea63328506974b 0x200a5d5cba50116)) (q (w 0x2eb63b5839b046a 0x2eb42a2869d113d 0x2e2c33187350222 0x99407e83650686) (w 0x27ec1c88a548e6b 0x2ec6088869c975f 0xd6c52a8849108e 0xd9439a8baf0746))))) (q (q (q (q (w 0x22c5d28bab0a06 0x1cd604589e10e42 0x2e2c00d82351289 0x2eae07e83650686) (w 0x2eac5d9c3911095 0x22c39082650e6a 0x12dc2e8853c8e43 0x151433e885b0a0e)) (q (w 0x2e94332885f10ba 0x1c86045872110ca 0x1cd607a81010eb9 0x2ed6045836506b5) (w 0x1f345dbc5450d39 0x4443328bb98f96 0x2e94390808b176a 0x1c843e787210faa))) (q (q (w 0x1c8644382ce8117 0xd7c1c482ed04d5 0x2e9644382d284d7 0xd7c5dac20b0711) (w 0x75437289809777 0x26f434e85751546 0x2ef655383ad0a8a 0x440bd8975013d)) (q (w 0x2da601e8b6892eb 0x11ac2bc82ff12f5 0xbb41c4497b879a 0x296c3738aa2977f) (w 0x7340ea8a170c72 0xbe42058152839b 0x12341e6846b12f6 0x1a1c30c81cd14b7)))) (q (q (q (w 0x1514498864b0d0a 0x9aa0e6c48d096e 0x2eec1354bc18e76 0x2f160d98ae49787) (w 0x197a5e3c1db0339 0x2f2e2ca8bc98b4a 0x15d25e6caed04fd 0x2f464fd8bcf8792)) (q (w 0x206c20b85271396 0x2f4e09784f709fa 0x26025dec5271779 0x276c27284bf1536) (w 0x140c40a840b09be 0x2d4c1d68bbd1036 0x17145e9881d0a8a 0x205c41288230fb2))) (q (q (w 0x22c1a2813b0732 0x2bc538447b88f6 0x15d42b981ad1537 0x149c4e58bd39696) (w 0x13dc27e885b082e 0x19f442b813b025e 0xef45e2885497ab 0x1cf442d87190a06)) (q (w 0x185429485270a42 0x2d4c2ca8b4b17a6 0xe4c5ea885d0a8a 0x218c42b83450276) (w 0x2044432885f0cfa 0x2ca223dc08b08f6 0xe241ac8b2985da 0x2f563058ba4978b)))))) (q (q (q (q (q (w 0xd0a5ebc52717a1 0x3f439d8b8b175a 0x2f4452a87cd1006 0x2e4c29383910736) (w 0x1a7252ac47b06ca 0x29542a28365150e 0x2e4c23d4a5588f6 0x2a1c332889a950f)) (q (w 0x21e25d6c47b14aa 0x1f2c4008a1101fa 0x211c5e8839b0a3a 0x19944b7854506ca) (w 0x11ec52a8bad17b3 0x1f3c39d8baa94ab 0x2eae4a283911096 0x2f4a52aca5508f6))) (q (q (w 0x149c543885d0a8a 0x217c42b813b0cfa 0x199442d4bad94aa 0x295423d8bad17b7) (w 0x202c5c5883894ab 0xe441cd834310a2 0x275406e87d506ca 0x11ec54388ab096e)) (q (w 0x20e652a88651162 0x11ec41c86651145 0x272c2ba447b94aa 0x2c1c30a89589073) (w 0x25b41ab49cb8d32 0x268c283496d9422 0x2e5a52ac47b0986 0x5440b08a8781f6)))) (q (q (q (w 0x2df20a8c36b122a 0x1ac0a84b7d83b6 0x2bec0b0415188f6 0xdac0a880f315f7) (w 0x1eea0a8c47b00d6 0xe6440e4b978732 0x15145d88150975b 0x295427e8b97175a)) (q (w 0x1940f3816082a3 0x2ec62a28bac94ab 0x206a5eec9a108f5 0x2f862818bdf963e) (w 0x208c40a8ae51039 0x4440978bb10732 0x5440458be117ba 0x2ec64d1847a82a3))) (q (q (w 0x5845f0c1db013d 0x17c07d8be394aa 0x1dbc0798be297cb 0xd5c12e877f17ca) (w 0x2ec4283806b122a 0x54423d836b0986 0xd5c1208aea9763 0x21542e1840b06af)) (q (w 0x216c27b850310ba 0x218c23d836b1762 0x5443e081510116 0x2f8e34e885c9763) (w 0x216c2818ae510a9 0x444097885d17c6 0x54404588631762 0x13f420b84f095cb))))) (q (q (q (q (w 0x14fc2a2885d025e 0x546045815115ca 0x1daa572c0fd15f5 0x2bee1a18221045e) (w 0xd0c110822f0ee5 0x140c1b58afb176e 0x4bc093814f1752 0x54423d8bdd0222)) (q (w 0xdac0358ae482a3 0x2bee07e87c095cb 0xa0a52aca5517c1 0x5445a84bb1861a) (w 0x2f8e080801a97c3 0x6a5f2c9a31751 0x1f3a5f3c221045e 0x11ec5f08be515ca))) (q (q (w 0xc341464ae582a2 0x19942838be58bba 0x49c095815517ce 0x1e345f08ae5025e) (w 0x54623d836b02a2 0x2952572c54517ad 0x1e4c1b58161122e 0x193c2588742922f)) (q (w 0x1ac1b5830d051a 0x29563c985dd0256 0xdac52a89970ead 0x245e0358917024e) (w 0xc1452ac313013d 0x1d5a10fc21f0506 0x53c07d80f3122a 0x130c28387d5122e)))) (q (q (q (w 0x11ec4d1841906d6 0x2c9a0a7c1510116 0x1e4c5d842838456 0xe5c10f880a922f) (w 0x90448b82830eae 0x55427186590b5e 0xdac08881270256 0x220c20585c30f26)) (q (w 0x268445b88a30a06 0x11ec4d188ab029e 0x22e0a888650116 0x49c0958b0517c9) (w 0x2ea4035879317ba 0x22c412836b1346 0x26ba045c47b02a2 0x281c2bc414f886a))) (q (q (w 0x54601c84470936 0x66c2b18515033d 0x87e2a18a7682ab 0x1db2141c04513bd) (w 0x54421ac35f04c6 0x126c2bd4151813e 0x79c47e8150888f 0x83c1418163038e)) (q (w 0x10c2cf8b6d01b6 0x4bc3ec85c509da 0x10d20a8c3650116 0xa0e0b18b6900c2) (w 0x20841fc85bd1269 0xd7c13183e511fa 0x54414181e7013e 0x4bc06d84ed0086))))))) (q (q (q (q (q (q (w 0x22c2cf8b6d06ca 0x1fc4305882081b7 0xbd417d86130c86 0xd7c120827d0b62) (w 0x53c4d784090862 0x36c0ed8163008a 0x1f642e2859f16da 0x22c1b2812f0732)) (q (w 0x36e1b283990f76 0x2eb20a7c3a31091 0x1fea06dc36501b6 0x25bc2cf88411782) (w 0x11454641518816 0x1b8c122872684c7 0x38c19c8aa304f2 0x10fc1f3891101d6))) (q (q (w 0x58c0e385790936 0xeb40a883c704c6 0x106404581cd0b8a 0x1a741cb84d70b3e) (w 0x4ec1a28ba70a8a 0x5445e187dc82a3 0x203a0a8c96f0b3e 0x25bc2cf81511786)) (q (w 0x12dc31780db06ca 0x2f0a06dc0db0a8a 0x20445b081518b3e 0x2172131c0db06ca) (w 0x98c088812f176e 0x2eec3b640db81b6 0xd940a680fb01e6 0xd9406d83990f76)))) (q (q (q (w 0x1a6c503881c84c7 0x203c34483a312de 0xd9404582630732 0x18ea131c0db029a) (w 0x3ec079876f0e76 0xa0e4088b610f82 0x36e1b280db04c6 0x2082131c0b10af1)) (q (w 0x10c640d82fb8cc2 0x36e1b2839901b6 0x128a21ac12f1785 0x6cc2bc84e50816) (w 0x1c741de8089035a 0x148435b86c30e8a 0x2d2c5e986150a52 0x21742a28b530b2a))) (q (q (w 0x167c1a2813b086a 0x22633e837f10ae 0xd944088b6101b6 0x3fc3e040db81b6) (w 0x20745de8b52877b 0xd6c093876a886b 0xd0c4018235044a 0x10d44d58ae50736)) (q (w 0x10fe4d583450276 0x11ee40d8bd91135 0x36c1cc89ab087e 0x2b940a78bae887f) (w 0x3f457287cc829f 0xe6423d813b086a 0x10fc06d83451356 0x26ac5c68bac886b))))) (q (q (q (q (w 0x36c21a86651746 0xfd42eb843c887f 0x10d4332888088f7 0x2260448435887e) (w 0x47c0e3851f0dc5 0x44430a833502ca 0x2e9c34e85950b4a 0x1514344813b139a)) (q (w 0x216c3328328823f 0x20f44d5885d023e 0x36c04583450112 0xa0a044c43510ae) (w 0x22621a808915f6 0x207c1b2859f1789 0x22442f8bb30732 0x2d43f3819c8113))) (q (q (w 0x10c04f81e702c6 0x4bc5e184ed170a 0x5dc5e340b591c6 0xe6405a881c81b7) (w 0x2e8205acba30116 0x206c49a8a3d0f66 0x2e8c05a839915ca 0x47e33188a6816b)) (q (w 0x26ac08f8ae517b1 0x220405ac0b506ca 0x19940a788468507 0xa0c1b289ab0722) (w 0x1a2c4d840b5816a 0x27dc3b64283896e 0x2e5c07d80f30732 0xcd605a88810653)))) (q (q (q (w 0x4bc27688dd07c9 0x44446e8734886b 0x4143e984351772 0xd9407a80fd0202) (w 0x2d4044808b066a 0x151450f885c816b 0x19f42938bd30a7e 0x2d442b808b0276)) (q (w 0x10d6576827c866b 0xcd605a833510b5 0x69c1f28b89013d 0x2d2c4ed829d152e) (w 0x215429f85c90d36 0x259c5c2840909d6 0x215c1a2812f09da 0x3fc5c5837f0efe))) (q (q (w 0x14745d0863a825f 0x4bc42e854517a6 0x215c045813b0cfa 0xcd45b087c110c6) (w 0x2d404487df1022 0x19f42938bd28113 0x151442b813b025f 0x2245c9885d17b6)) (q (w 0x2d65a88089816a 0x2d20d3c12706b5 0x226044885f1756 0x102c05ac3d306ad) (w 0x3cc0b343358b86 0x69c48e4357824e 0x176c12c844307f2 0x2d212cc06b06d6)))))) (q (q (q (q (q (w 0x247205ac40b0a8a 0x170c05a43d39256 0x10fe01e8166816b 0xfd61fa85db0885) (w 0x177418686d507a5 0x95404443d380d6 0x110e07d876e84ab 0x5a40f381db12d9)) (q (w 0x151419a885500d6 0x268c044451f86d6 0xd5c54381668c5f 0x27a345c36b122a) (w 0x1a2c543812b16ca 0x1ac51a873b06ae 0xcd440a8881126a 0x2eb42a283991046))) (q (q (w 0xdac0458a1106d6 0x9545cb862f0112 0x4be2a2812e84ab 0x215409783d310b5) (w 0x147c19a81270256 0x268c20c885d0a8a 0x2241b5808b0276 0x1f04431877f10ae)) (q (w 0x2241b58255137e 0x2d443f412f96a2 0x22cc2ec836b114e 0x262c18640b58bb2) (w 0x49c0b3425586d6 0x8c43ac435781ea 0x954146892b045e 0x4bc1b58357016a)))) (q (q (q (w 0xdac20b89af1422 0x2f8a05ac08b0112 0x284c0888167122a 0x227443e88a50816) (w 0xd5c4d780b5115e 0x22c044836b025e 0x8bc14640b5882e 0xdac2ee825508ea)) (q (w 0x28444d1841904b2 0x22c044836b025e 0xdac33289bf016a 0x1d0a045c12f0112) (w 0x2240458065007a 0x22611c8a9480cb 0x1944f2408b87f2 0x4be4f08824816b))) (q (q (w 0x29f2032c065016a 0x1b6c05ac63905fe 0x152409086e30dce 0xcc44b084910c32) (w 0x92446b8453117e 0xea41d1882682cf 0xea43f781668463 0x59a12ac82d0fc6)) (q (w 0x1fac12cc5c50752 0x4ec12a84fd1066 0xd5e33188b284ab 0x235c27081cd1061) (w 0x24c457989610caa 0x16a432541cd8a8a 0x17bc32b834f174e 0x15143ed87e90752))))) (q (q (q (q (w 0x197c34985ac87a7 0xd4406384ce88eb 0x12ee39386db0976 0x252c28fc3911099) (w 0xe6c403462f8eb2 0xec28b8b828d17 0x1a4e03e81a5033a 0x18bc1c8873b1099)) (q (w 0xcfc34586930c5f 0x55c0af815d02b6 0x1a14248892482af 0x55a0aec5ef0c96) (w 0x55e03283750cc6 0x1c1439785250e79 0x123420786850d0e 0x186a36acba71262))) (q (q (w 0x192c342834f048e 0x1c162a2893112c2 0xeda131c0ad04c5 0x55e032837502ae) (w 0x1b8c37380b50e4d 0xcc40da86190242 0x2cc422988bf065e 0x2d61d4824911ae)) (q (w 0x2cc42298b5b0be5 0x13422f9c2490b8a 0x13462dd85b5040e 0x48239ac3991019) (w 0x1b1425d86e50002 0x658d80291382 0x59c25dc8191045 0x141c26b813b02cf)))) (q (q (q (w 0x1d0e3f780650e6a 0x1b5212ac2551151 0x73445047b3839a 0x106c27e82550f66) (w 0x956032813b0e86 0xfa42e589b9084d 0x184c2f18739093a 0x5644fd86990a86)) (q (w 0x24d440a82ab0cfa 0x199c1cc83e9902e 0xe6440a474384aa 0x1d0e5ef87430b92) (w 0x106c2cf86d51759 0x124e249840e8fc7 0x5723f1c4fd0fc5 0x1ca44bd824703aa))) (q (q (w 0x17bc3428687149a 0x206c442889b0a8a 0x106c27e87e31062 0x19412a859f0e86) (w 0x10244ed8a7084ab 0x184c4b285bf0af6 0x27ec34c80290bc6 0x172433e852702b2)) (q (w 0x204c42d885710aa 0x91c1208a6310c6 0x1d8c3824743949a 0x21745d3840f0e62) (w 0x298c3a1841b09fa 0x954414881110b6 0x18ba12ac0650276 0xd0c11a86630252)))))))) (q (q (q (q (q (q (q (w 0x8d4112875901fa 0xd0c331839b100e 0x47a317c50701fa 0x13f420d813b0f66) (w 0x15142f847058c5e 0x1c14418889b0be3 0x252a317c62f09fa 0x18bc12a41298252)) (q (w 0x1e02317c15700ca 0x26a41c482090476 0xe6440680fd0686 0x19431783a90462) (w 0xedc12a423b82ae 0xa5c44942558476 0xb4416981a50346 0x4a43b7823900fa))) (q (q (w 0x2d8a317c73b0efe 0x1cec317870581f6 0x4c40ac863b0bf6 0x216c28388610cfa) (w 0x15d454d85728e87 0x21742a285270f67 0x215c09d874309fa 0x20f41dc83bb10b6)) (q (w 0x1d0e03288290766 0x1d0c1dbc3b71021 0x1b5211dc23b04aa 0x106c27e87eb07a6) (w 0x9563ed83a90fd2 0x4a439d82350ea9 0x3f43ee87d70686 0xe643ec83910736)))) (q (q (q (w 0x8ec3ef82550a0e 0x207a0abc15700ca 0x217c1cc823b9566 0x100a0abc15704ab) (w 0x2d544064403806a 0x1f8e27b8bac8e87 0x91c0ae81d514b5 0x1d0c2f887e28fcf)) (q (w 0x33c0ab80650cca 0x199440f45f182ae 0x55c2f8885f0732 0x17c650a869882af) (w 0x125c3a1cad50f75 0x192a0abc1570fc7 0x1a1434384df14b6 0x15141d485ef0caa))) (q (q (w 0x4a607981289033 0x1f41698977110d 0x1cec3c0887d846a 0x209c3f9853f0252) (w 0xe6c4068bd10bf6 0xe6429381590722 0x1dec0ab88330cfa 0x2b9403288310f7a)) (q (w 0x22a452c0651062 0x184c2df406180c2 0xd4412086570d32 0x1b8c090408b869a) (w 0xea43f781669153 0x20542e483e882cf 0xea409d81670732 0xe6440d416789ae))))) (q (q (q (q (w 0x173439d888087d3 0x59c1cc89351046 0x4ec26b825907d2 0x22be1cc882082cf) (w 0x1d6c452806502ce 0x1496292815282cf 0x192c34286870fcd 0x2bcc49881cd149a)) (q (w 0x226c40d85450e52 0x2c9440c41cd8752 0x2eb419485450d3a 0x55c09d81cd029e) (w 0x59c452806506ea 0x192c1708524829f 0x1a143438a4d0506 0x15141e986d50bde))) (q (q (w 0x53c3f487eb0fb2 0x22941d4806502ce 0x1b6c32e8b9c829f 0x2c6c00089c106a2) (w 0xbfc13886dc8003 0x59e2b6856b079a 0x20e6c2350eb1 0x123c123824302ce)) (q (w 0x13bc088808a8003 0x444275408b8826 0xea426b8001069a 0x289443f85490a7e) (w 0x22ca000c4d704b2 0x2bdc29f80010116 0x4ec26b82590752 0x53c45281570cc6)))) (q (q (q (w 0x1a245ac86c68003 0x53c0008ac08117 0x1d54004887c8003 0x1f743eb81290e76) (w 0xe441cd85fb0a7e 0x1fa433e815913f6 0x22941d481570002 0x15144534001829e)) (q (w 0x53c452866315ee 0x2b545cb40018002 0x2c418040018002 0x59e37c834e829f) (w 0x204212cc2d705b6 0x1cec22142718cc6 0x2d84098863b0c5e 0x9c433e81590bf6))) (q (q (w 0x14fc2a2885d1476 0x1f0442d89fb04e3 0x9c43d9428390c2 0x216c42b813b0a4e) (w 0xa0c1dc83bb0f82 0x4032882902ae 0x27aa000c00110c2 0x17142d888e10812)) (q (w 0x2c8c00b41578492 0x38c4a3427182f6 0xc061fc859c8507 0xbea194c3910fe9) (w 0x28244fd43d38cca 0xe641e9444386a2 0x127c36443d38002 0x127e30d81530ed2)))))) (q (q (q (q (q (w 0x192c2bc82e10b52 0x1a1c1a7872909be 0x17bc32b86550d0a 0x1dba277c5450752) (w 0x110a292c1290e76 0x5fc1fd4443864a 0xe241c58525053e 0x33c00043fb8c76)) (q (w 0x102c575400187a6 0x17cc05a43d38b8e 0x95205ac3a90b8a 0xc1459f40018002) (w 0x1244247864a84ab 0xcf6071833c8a4b 0x17c22b6c90905a5 0x18e407682e1004e))) (q (q (w 0x48437186e70dbe 0x18e2076c525018e 0x27a434c86e705c2 0x149407684cf0caa) (w 0x25842d4834e81db 0x151436a8ba70c96 0x2c42bd45f18752 0x5722f9c1d5079a)) (q (w 0x192c0ea840b05c2 0x13bc2f88729174e 0x5761d485250a8a 0xf342bd82db029d) (w 0x7562a48b9a829f 0x3b61a780ed06a1 0xea42a2815d1491 0x17cc0ea80ec82bb)))) (q (q (q (w 0x3b2277c3a901db 0x1cd2076c3a902ba 0xdc449a452586e2 0xca4094874c8be3) (w 0x24d411782210736 0x24d42f880fd0686 0x17c41cd87b88be3 0x17c04488208be3)) (q (w 0x1cec266876d07ce 0x3b4440865d0252 0x22609d87bb0a4e 0xdc4076c22906a9) (w 0x1b5611483428c5f 0x1dbc03e822b0ad9 0x2f4c2a2885d0252 0x18ec1ce85fb0e76))) (q (q (w 0x215c09d8b6102b2 0xedc293867d0f82 0x15b606e83428253 0x8a436ec39b0fe5) (w 0x203429280fd0686 0x149641487bd0732 0x2754293865d09dd 0xdc4114834301ba)) (q (w 0x4ec2f883990112 0x200a044c4d70a4a 0x3f41a1839b0452 0x5743e68bad06e2) (w 0x19409485250112 0x18bc40040898002 0x1f2c1cc839b1036 0x226000808910b6))))) (q (q (q (q (w 0x1994044839905f5 0xd2c56b41298112 0x170c20584e509be 0x21842e785b482bb) (w 0x5760ae88630c26 0x10542a28b53161e 0x13dc281885d10aa 0x110e221885c85f7)) (q (w 0xecc41e83fb0f81 0xfee17d885d0886 0x135c42a841502b9 0x2d4c33e85450b2a) (w 0x1cec4d483e282bb 0x13540ae83f70c76 0x2f4c1d9851d107a 0xfec2a287c116a6))) (q (q (w 0x215c09d83bd05f6 0x4408867d0efe 0x19409488290112 0x2512032c0890cca) (w 0x207c1b880fd0daa 0x1a62044c7cf0732 0xea432f8ac30b4e 0x2240004129864a)) (q (w 0x27ea000c06510be 0xea4094881309b2 0x1cbc20740658cfa 0x4a602888d08113) (w 0x4ba044c0891425 0x2b32000c00113ca 0x2f3c34d412f878e 0x1a6a0aec6870a86)))) (q (q (q (w 0x65a17dc6870a86 0x1a621dec83b166a 0x84c2be414f829e 0x84074804d00a6) (w 0x110e0bf800e87f7 0x1366422831b11a5 0x1d2a277caed0291 0x108c25180590da2)) (q (w 0x15ec0a580ab14de 0x184c321452589a6 0x16b616f85ac8afb 0x1b244ac874b13f1) (w 0x1e8407483d08b9f 0x294a2f8c00110be 0x175c587850f082e 0x1ce42ce85e30b96))) (q (q (w 0x21741f3847110c2 0x17ec55889b309a6 0x19f4074885702b2 0x1e8442d8527073a) (w 0x216c2f8820f10be 0x2b4a2f8c0010732 0x175c3214245848a 0x1b4602984a28c5f)) (q (w 0x16ac32e82530409 0x8c26946d5899a 0xbbc46a47358296 0x2d044e582908ed3) (w 0x15ec23685f30d32 0x170444386488523 0xea44068a33025e 0x1de43ec837d0522))))))) (q (q (q (q (q (q (w 0x5745e885fb0cfa 0x1e6c0e9857b0936 0x53e0ea814e825f 0xc5432485d91041) (w 0x15ec5d6849b025e 0x56449a85fb0892 0x1e6c0e9867d0a4e 0x17ec2238644825f)) (q (w 0x1a64309852702b2 0x256c17a81d30cfa 0x17c4359812f145a 0x2cdc251415d8002) (w 0x1b24372874b0246 0xeac1d683a91302 0x9041af8ab883ab 0x1345a482770222))) (q (q (w 0x20ec2bd846d03aa 0x5641e389d70892 0x149c33e81d30752 0xa4433187ec8523) (w 0x14c2e4827e8523 0x5741488a2c888f 0x42f886b3025e 0x1a6c247814e82bb)) (q (w 0x74c33e8527029f 0xa461cd826f145a 0x1ece1a1873b121d 0x1e7c11483630f2a) (w 0x2b4a3cec7990f3a 0x108c21284210daa 0x48c2518149135a 0x270437286fd0e8a)))) (q (q (q (w 0xeb41d489810da6 0x108e41d81d30756 0x167c2d585c105d5 0x133432e820504a6) (w 0x1bfc39983ed081a 0x1b8c373871715a6 0x52c0a480e70246 0x179c21180ab1636)) (q (w 0xea439c85e10bca 0x20ec2fd83ab075a 0x15ec236849b043e 0x2f44572869503a6) (w 0x19f4137815913ae 0xe8c1d4879d0a4e 0x4bc0ae82910736 0x48e00085f10d66))) (q (q (w 0x2c0a097c23917a9 0x48a0aec8070e76 0x48e34883c50986 0xe443ca87b30f3d) (w 0x1a44000839b0f32 0x94e091820f078a 0xa461ad81111359 0x132c175c73b0fe5)) (q (w 0x10965bb82308847 0xe2c06b82910845 0xe6c1a180dd084a 0xa4610781d30752) (w 0x52c0a7827512b5 0xa441cd834301ba 0x48c107825303a6 0x28b2129c5270cfa))))) (q (q (q (q (w 0xa4634883c50002 0x26b441d89d71675 0x149c33e8ae51292 0xeae1d683ab0752) (w 0x8c63ee83630461 0x2f0c0208b870fa1 0x2845a4811106be 0x2b942bd846d03aa)) (q (w 0x297c1d580e113ae 0x9bc0e985270cfa 0xe8c137837b109a 0x412982910cc6) (w 0x13620eac3c50d22 0x1cec2fd87550012 0x1edc3eb8a5f1352 0x1df44b543ab86c6))) (q (q (w 0x1fcc3de829f02fe 0xe241c583ab06f6 0x8c41d48527078a 0x41d1839b03aa) (w 0x48c10783c50d22 0x11b44ac41d584a6 0x17cc2bd85e305f2 0x1a6c52f869912b6)) (q (w 0x53c293867d03a6 0x754118c39b029f 0x149c33e829103a6 0x1df4195893e83ab) (w 0xd42004253947a 0x221c5a6876c8523 0x20341ad8a330266 0x1cec2fd87790752)))) (q (q (q (w 0x1eec224881d029e 0x297c49a88810736 0x149c33e8123041e 0x17c40ea879b03a6) (w 0xf1434880010986 0x24d412987ba829f 0x83c1d1880f06fa 0x130c2f881d50246)) (q (w 0x53c1e286910002 0x7543cd81d30462 0x17c4000867d0a4e 0x48e34883c50986) (w 0x17c440f8663115a 0x48c34883c50986 0x21cc52e86988247 0x75623e803a829f))) (q (q (w 0x4ac105845f030d 0xd6c1ac838b0712 0x28441a180fd0202 0x8943aa4101834e) (w 0x1d32118c7d7046a 0x8c41148221045e 0x94e25b8ae68463 0x3b63e880ed100d)) (q (w 0x69217cc0f30929 0xf240a443a38a66 0x14b429982708757 0x1006029827c875b) (w 0x108e0bd83ad033d 0x67c03e817b0ed9 0x682212c73b034a 0x133614b8495905e)))))) (q (q (q (q (q (w 0x8fc0ce8177110d 0x24fc3b6829f00fa 0x10942968533075a 0x1eec39d81eb05f2) (w 0x9c22f3c7791102 0x1afa2f8cb170106 0x26522f9c2170422 0x77c0048039110e)) (q (w 0x236413546d5880a 0x1094299893e84d7 0x1bfe299899e8dfb 0x1e641b182290f65) (w 0x8c238bc79b0f2a 0x1bf2080c101034e 0xcac4388a3d05f2 0x4043dd87f103d6))) (q (q (w 0x406137871706d6 0x1bf64b5807d0745 0x1c5e0e48a0511e9 0xa5c14f8465105d) (w 0xd423cec2cd132a 0x4d404f47b38db6 0xbb41344135807e 0x100e23f840284d3)) (q (w 0xbe23f3c36f06a9 0x10cc52642f981fa 0x204e21988129033 0x69a129c67704a5) (w 0x1ab41ed41a786ca 0x21f621989dc90e3 0x4ba452c673174d 0xdc4076412f8012)))) (q (q (q (w 0x22de39d8b2a81db 0xf4a032c67300c9 0x124424f43d38cee 0x24e04982c2893f) (w 0x55a161caa70b9d 0x115c04941578cf2 0x115e25c85128127 0x6c40d7896106a1)) (q (w 0x6b432b8350835f 0x26a43b241a98352 0xb7641782dc8363 0x173e33a86f9138d) (w 0x19e639d84230399 0x24b43b881ef12e9 0xd0c11a88e3108a 0x1e7a37cc73b121e))) (q (q (w 0x1e6437c88d98722 0x19a409187950736 0x19e434546f99422 0x1f4407e81eb0686) (w 0x1efa33cc6690246 0xe4448048dd8722 0xd541128235034e 0x19e41cd832911ba)) (q (w 0x9c20d3c6630df2 0x1dc21aac5350a5e 0x3a33cc0f90212 0x2daa007ca3d0656) (w 0x12c09446f98206 0xe601c83e28253 0x4642e788df0699 0x129c3068a908b9f))))) (q (q (q (q (w 0x12f625e84e091bb 0xeae1ad81110755 0x69246fcadb138d 0x19d40a749018212) (w 0x237e08c88de829f 0x24262ff85fd13c5 0x15e248ac6090b39 0x261248bc46b1602)) (q (w 0x11ac251491d8a8a 0x183436a81a4924b 0x3c487808311ba 0x1e7c3cc87950e76) (w 0x69e1b281a68dab 0xf1400081230f55 0x179a1b2c6690d22 0x24cc22a41018202))) (q (q (w 0x237458b86d507e6 0xdfc00780830a66 0x1e543cc873b121e 0x440048770801f) (w 0xd941cd800e8bcf 0x3e1cc88d90f36 0xe6c08046d5834e 0x3c1b286d5126a)) (q (w 0x69c44041018732 0x191a007c00f0202 0x148c52741018bba 0x208c209881c834f) (w 0x1dc62998b7a8dab 0x1d6403e81a50a5a 0x213439d8b2d0846 0x3f41cd88070722)))) (q (q (q (w 0x1f440f583991042 0x2d445983650f62 0x19a4448800f106e 0xe640768820801f) (w 0x3c3f687b10736 0x14cc3f08388801f 0x1dcc03e81a50a5a 0x211c07e873b0846)) (q (w 0x200458f83911036 0x1f2c0f583c50736 0x3e00783650f56 0xfc448a40b58cc6) (w 0x108e2be869681db 0x15f61e286631625 0xa941c447e1801e 0xa4623f829091b3))) (q (q (w 0x8b418a82d30b7a 0x1d6c49a85d90c16 0xca61cd832888ff 0xb1e16383090929) (w 0x1db2184c4ad0c5d 0x1cec11c84959352 0x24d444083990f76 0xcac138462f8cc6)) (q (w 0xfe41f8876d121f 0x245639d85d70b7a 0xdf41d483ab1019 0xeae1e2813b04de) (w 0x9042d485b91045 0x184c32182f504fa 0x126c20483ab0d32 0x16f41f3842d0852))))))))) (q (q (q (q (q (q (q (q (w 0x14c2e4860b0cd2 0x14ac4de8a409257 0x72431c87170ea6 0x275c0918569039e) (w 0x6720e4c6690cfa 0x4bc0bb81cf83be 0x3744d4876d00fa 0x27ec34c86150392)) (q (w 0x172c4118b070756 0x245440a80531256 0xe643dd873b0c5e 0x24d444081230cfa) (w 0x1eea1d5c6690cc6 0x1d6c1168399122a 0x220449a83ab08fe 0x7221d5c4c30cc6))) (q (q (w 0x1a644fd8b070c2a 0x199a0e4c6690cfa 0x2e9223fc3ab0986 0x18be004807d046a) (w 0xe2414b82dd0e45 0x5ec0bb862f05bb 0x5dc31787588e2f 0x5ec39d847f0eb7)) (q (w 0x9c43ac49158756 0x24540d1845b0106 0x37439d847f0756 0x19a44fd853f162a) (w 0x161c21d8070922b 0x1c8c25980c30c86 0x1c5c0c4818f059e 0x27ec29f826f110e)))) (q (q (q (w 0x19a433e86990c26 0x1c60bb862f02f6 0x288c46e85d10809 0x2cb4038818f88ca) (w 0x5dc0bd862f0eca 0x1cec09184c302fe 0x19a433e86990c26 0x77c391872080e3)) (q (w 0x116c42c81a103de 0x130c3b28b2d031e 0x17c20c7c45b0e76 0x1c458a818f01ee) (w 0x14fc30989150392 0x48c09d89fb0d32 0x19f423f83ab0cd2 0xf8c2e8844080e3))) (q (q (w 0xd7c25680411652 0xe341f287810e82 0x1d6c4d4873b08b6 0x269c08880451352) (w 0xeac09181450296 0x19a4137873b08fe 0xb0415f879c831f 0x7261c681a3033e)) (q (w 0x7240bd817705b9 0x18bc3c08a1d0656 0x3740e4817702f6 0xea41e4832b031e) (w 0x11fc334812300e2 0x119439140718e76 0xc5416688d3053e 0x18bc11887550efa))))) (q (q (q (q (w 0xe2c0bf817702f6 0x1cec155847f00e2 0x1cec1d5875880e3 0x63e3348123075a) (w 0x41c03e81cf0c5d 0x11fc3348123031e 0x1cec23f83ab0eb6 0x63e3348123075a)) (q (w 0x1c20e4c07d05a1 0xb142664071831e 0x48c195838d08ca 0x17ec52f851d0cd2) (w 0x48c0bf8b7a8247 0xeac03886050c1a 0x1c41d587d080e3 0x27c0c187c880e3))) (q (q (w 0x20600480750102 0x1c603883ab0d15 0x147a091c2570419 0x275a038c0710756) (w 0x1dec5c7418f8cfa 0xd8c1c582970f7a 0x73e1148343059a 0xd0c46983630f79)) (q (w 0x73e1148315039e 0x1eec106c4250fe1 0x1f5c3ba884484af 0x1aac49e42d18f6e) (w 0x202c402880305bb 0xeb629f81928757 0xf96340852308ad 0x80e326820306a5)))) (q (q (q (w 0x246a212c5f70641 0x69221dc5330106 0x1a8c08380730afe 0xb743b540738d52) (w 0x14cc04181a5020e 0x132c37f4457826e 0xe8a22dc835026e 0xb743b589c3020e)) (q (w 0x116c50e884500ee 0x5dc39d8389053e 0xe8e19589a90716 0x28a434980bb11a5) (w 0x6c05dc1a5046a 0x211403b83a31556 0x1cec14f845b143a 0xcac4d481770756))) (q (q (w 0x1d321d1c3890716 0x2eec04f842500e6 0x20143f98a1d06be 0xe2c0bb89a90712) (w 0x132c37e878080e7 0x189c49c445b906a 0xd6c1af83631652 0x52c02487fa88ff)) (q (w 0x161c35f8ad309f2 0x28425486c51382 0x4c0fe8533013e 0xbbc2fb84c911ca) (w 0x251440185590d52 0xd0c02e837a8953 0x6c04f82350d26 0xa5c22b878d1556)))))) (q (q (q (q (q (w 0x34c254873b053e 0xe241cd84c3078a 0xcac09d834502da 0xdee1c581771352) (w 0x1b1222bc4c90d41 0xa8404386bf0142 0x374073845703fa 0x1a7429f80d3028a)) (q (w 0xe2c0b68389128a 0x1a0432f40878232 0x1afc36d85510406 0x18e436289c10ea6) (w 0x27c37f84648953 0x37407384a90142 0x1c434e80d3028a 0xe2c0bb832b02da))) (q (q (w 0xa7c33d8119096e 0xe9c1bd8087052e 0x13361c483c9074a 0x6c04f807d0175) (w 0xa5c266878d1556 0x130c1bd80870e76 0xe9c1d283890792 0xe2c0bb89a90656)) (q (w 0x1324009882e810f 0x200c2ac86a905de 0x160c27440bb928a 0x10c3b58559127a) (w 0x234a1bdc82f0012 0x224c11a80b903aa 0x1e3400d897d03f6 0xa7c14b837b03ab)))) (q (q (q (w 0xe241e280bb0e76 0x6240bb89a90656 0x27a05dc38b0316 0x14fc22b80130542) (w 0xe244a281ef0d3a 0xe2c09280bb02ee 0x8c43be41fb8736 0x39c254804d05a2)) (q (w 0x119406981450292 0xf240f7882f0d3a 0xcac1d383a502da 0xa5c14f84b71352) (w 0x46433d81fb0712 0xd141cd81250176 0xe2c043813b00e2 0x1cec14f829703aa))) (q (q (w 0x62c05d811903f6 0x26a40bb80870312 0xe241cd83c50656 0x4ec1c58345024a) (w 0x60c1f987c8810f 0x13c04f803b0f8a 0x52405080dd008a 0x1a7406984a9028a)) (q (w 0x2400e82350102 0x5b41e480710eba 0x1e1c39d83a7074a 0xb743e68119096e) (w 0x1f3c1c4829f052e 0xe2c1a2839b0f72 0x8c0a4401d810e 0x1a742a881a70952))))) (q (q (q (q (w 0x27c05086390ea6 0x7400880c50302 0x1f343c384b70232 0x1ee43e7829705ba) (w 0xd141d283a7010e 0xe2c1cd83c900e2 0x20bc039401d8712 0x135c57e835f05da)) (q (w 0xe2c3f98a1d0756 0x20bc22d40738712 0x20bc1d140878ef6 0x1dc40d240bb943a) (w 0x2bf41ad83410cc6 0x20bc03b80bb09ae 0xa5c0438a1d108a 0x4ec039873b053e))) (q (q (w 0xe2c1cd80710986 0x2acc4d4832b0712 0xb7457e847e818b 0x7406287bd0f9e) (w 0x761c4838b0276 0x1d5c590882f0875 0xa7c14b832b1352 0x22c440587d50e76)) (q (w 0x1c41c4801d0f26 0x14fc571401d8736 0xe2417780c58d52 0x34c39a8726824b) (w 0x27c05089c115a6 0x69e293801303fa 0x69c264895515c1 0xf241d283a7024a)))) (q (q (q (w 0x5dc0b68389003a 0x132406241a78716 0x1b442bd40c58712 0x51456987470292) (w 0x44423383630fae 0xa945dd801906b2 0x28406281fd0416 0x1fcc50e8125013e)) (q (w 0x149c1cd83c9034e 0x5dc1958389003a 0x198c3ac40c58716 0x1a94319862f024b) (w 0xe2c0bb89a90d52 0x2b840d3c53f0e76 0x316062801d0792 0x2dda0eac60d0c5d))) (q (q (w 0x7ee06e84cb0682 0x1a94319863505a5 0x204570853f0d52 0xe2c1e4875d046a) (w 0x1ee414b829f0e76 0x1012105c3890736 0x18cc25184870836 0x14fc24d86a90d4a)) (q (w 0x1b243a58ae10af6 0x27c233807b0142 0x6040c2886b0cc6 0xf24105800b0022) (w 0x130c29c838b0a4e 0x1ee414b801d0ad2 0xe941c4839b018a 0x204169400b874e))))))) (q (q (q (q (q (q (w 0x73c5e14081846a 0x2043ae80d701b2 0x1a9431386330c6a 0x1ef4570853f0d52) (w 0x1cec14f82970016 0xe6c1e480c50f72 0x2e1c4838b003a 0x5dc3ab81d51641)) (q (w 0x1cec14f832b1352 0xe24005880b0faa 0x2e1cd80710716 0x2a0200ec51911f1) (w 0xb7444440818cda 0x225c246848f0102 0x74c53440c580e2 0x2b2c00580c5111a))) (q (q (w 0x2a04444400b8722 0x2aac1a140c5891a 0x35e1b189970452 0x73e36d82030cbd) (w 0x234a062c48f0189 0x1db4255860d0126 0x5fc0bd893f0636 0x1eec51e88450e76)) (q (w 0x203c49a83890716 0x2e1c8800b0ef2 0x26a44ca80930035 0x1cec18d86510c1a) (w 0x80e03c84ab0f1a 0x133a005c3990015 0x80c4be420b8972 0x12b42ac8a7e8407)))) (q (q (q (w 0x1aac2c242d18d56 0xc6e2af86a485bb 0x209a1bdc67b11bd 0xea193c325064e) (w 0x5f202ec05d0456 0x115414b817714aa 0x1cec4d483890716 0xe8e1cd880282fb)) (q (w 0x8c6137839b0461 0xe8a1d3c6630d15 0xe8e29f85590326 0x2c321d5c77d08c9) (w 0x1a3a1f9c6630e76 0x1474299813715d2 0x1dc46981a50bf6 0x2c04f882f0626))) (q (q (w 0xa5c14f80870756 0xe2c1c4832b02ee 0x8a44d4873b0ad2 0x2ea005c3a707e6) (w 0x238c043c13909ae 0xd141b1835b146a 0xe9c15589a90016 0x15a403884c30276)) (q (w 0x1b741d188c68017 0xd141cd80728177 0x15a4038813b0176 0x198c083815c80e7) (w 0x2ec0e681708177 0xaac33183c50276 0xd6a05dc9a90e76 0x130c09d8341010e))))) (q (q (q (q (w 0x238c1a2856900e2 0x15fc491826a810f 0x231c39d813b0ab2 0x20bc42c8087034a) (w 0x26a405d892d143a 0x2e00580730556 0x5f2039c1a715c5 0x27c03e805d08fa)) (q (w 0x1e34555801b12fa 0x5dc19589a90e76 0xe2414f82970716 0x13c43c5405d80e6) (w 0x2c02e40878086 0x8d40b8405d874e 0x26a40398aab0036 0x17439d83c50276))) (q (q (w 0xd0a02ec00b074e 0xd8c118899703f6 0x35c0e989a9068a 0x189c19f8bc480e7) (w 0x1aa4352863309b2 0x238c57182028177 0x2ec29f8845147a 0x198c195868b00e6)) (q (w 0x2e005805d143a 0x21644d4812f0ed9 0x1de4333873b11c6 0xe64261800b126a) (w 0x22041c88aca8017 0x2e1e287e30016 0x17608380f70ead 0x2e64038800b13c1)))) (q (q (q (w 0x2e038800b078a 0x2052038c04f0165 0x2d1c30e40738daa 0x6ac48940bb8922) (w 0x102c2e185ae81af 0xf2453840f78cda 0x4de1038358820f 0xca43fb83951079)) (q (w 0x57601f843e8273 0x1084207824900b1 0x3c41a984bf117a 0x5140a4801f0db6) (w 0xe641c883c30232 0x15ec00585530cda 0x1b8436787311382 0x18e438e87530d8a))) (q (q (w 0x74c2ba81b714d2 0x32c064865e80b3 0x5140a4801f01e2 0x137c08e89628193) (w 0x46c24940cb89c2 0x3c625b869d09be 0x1cc408d840f09c5 0x3c42a589b5119a)) (q (w 0x26dc35d40f1896e 0xa7c42982ce82e3 0x69e332879a82fb 0x1e620e6c54509c9) (w 0x1c3c1cf41fb8e76 0x8c62e384008407 0x1cba135c0e71175 0x258c207804d15b2)))))) (q (q (q (q (q (w 0x90c1248247036e 0x138c0c98353138e 0x24a2194c119096e 0x2ada19fc60f0c0e) (w 0x29b43dd43418d12 0xe8e1cc877886c7 0xfbc4c443a78efe 0x6cc09043ab87ee)) (q (w 0x10aa090c353069e 0x270424e87270096 0xc021e1c9db11ea 0x53427643018bb6) (w 0xbbc1c6414d82b6 0xb1c0368309105e 0xc26305813102f6 0x1e841f7c05313b1))) (q (q (w 0x215403681c703d6 0x1dbc0bd8309058e 0x4c43bf82270472 0xb1e5b087c10c76) (w 0x9c43d181c90edd 0x14c442d41c98e76 0x5ec3b743098262 0x1cec0d2819f00fa)) (q (w 0xfde4d4876e87e7 0x18ec39d870507e5 0x1e844ae840196c2 0x216a202c3090ad2) (w 0x16f431d443b819e 0x21a40e442c7858e 0x83c39d860b0ede 0x217432e833b0c76)))) (q (q (q (w 0xfc41fc8911133a 0x3a41c9883d07ce 0x218418485d7058e 0x243a163c4050876) (w 0x10fe0bd81a10106 0x8e40d0817717a9 0x1cec21f876f00fa 0x269c0e3863b0efe)) (q (w 0xe4c41e82c710aa 0xc24202843b01d2 0x8e41fb42c790c2 0xff424343098e76) (w 0x68c0bf833f0392 0x126c4d4876f00fa 0x1cec1f981c70af6 0x44420b84ec8347))) (q (q (w 0x106c4c785cb0a1e 0x232c2ce872d07da 0x17ec1f3847110ba 0x26f43d082190426) (w 0x1c141e88af909a6 0xa0c18481a301ba 0x2d8409885270e76 0x217c43080cf10b6)) (q (w 0xf0a067c611058e 0x2d6c1a982e30236 0x151c32d85930b22 0xf4c07b89fd0b62) (w 0x172433682490816 0x15ec058827e81ef 0x111a0d1c1d1009a 0xeda0e4c2b3056a))))) (q (q (q (q (w 0x5c40d040cf819e 0xc2603e8900858f 0xb7219fc30f07b1 0x297a168c2d10b02) (w 0x291c2bc42dd8bf6 0x1a9c29f849b0c7a 0x1aec31586410c8a 0x1a2447b43b787ba)) (q (w 0xbe01780c28787 0xf4e1e283570975 0xede3568319076d 0xd4c07280df11a1) (w 0xc942198b49028e 0x62c16743f3955a 0xfde35d8171052e 0x67407c806d1141))) (q (q (w 0xb4c11c876502f6 0xfdc39d83571046 0x1e44431860b0632 0xff403e81b087fb) (w 0x1f4c404884f0e76 0xd5c411839d0726 0x67a0d8c8b307a6 0xcfc35d435586aa)) (q (w 0x13dc275433f87b6 0x6260c4817086af 0xf4e03583730519 0x151427081111665) (w 0x101618f83dc87fb 0x5600a801d0715 0x1a9400a84c90711 0x6415440158d46)))) (q (q (q (w 0x10ee33283a68553 0x240a21fca1d0ef5 0x7a41d344578cca 0xfc07f8163074f) (w 0x24008875d007a 0x1e3a22dc6650026 0xe9c087447d8cc6 0x44004845b08fa)) (q (w 0x1dcc293801a821f 0x4c008800908b6 0x25341cb8776874f 0x26c41f3878f0bb2) (w 0x7a43c5876f06ea 0x15d429f875d09d2 0x71c087815d074e 0x6c1a28043007e))) (q (q (w 0x116c3b9847d0ef2 0x10fc00980110012 0x26f40a6878a821f 0x5a400987730086) (w 0xfc087816301ba 0x2422d8011007a 0x6c22d87730a4e 0x43e00980090022)) (q (w 0x240c0a6c6610f1d 0x5a635686a482bb 0x25c048852702b9 0x24008801b0132) (w 0x1ab43ab415d8026 0x2400881930a8a 0x2c3bf843f0026 0x2424388839e86eb)))))))) (q (q (q (q (q (q (w 0xcb434786bf1196 0x10fc3c28657065e 0x1d5c1ba88ce872f 0x4421f81930a8a) (w 0x4400d80130012 0x4c08785e70012 0x26404b845706eb 0x172c3c743a78122)) (q (w 0x16a43c8845b9446 0x138432a85950c26 0xc941a98545039a 0x11fe21f866f0232) (w 0x11fc3ab862708b5 0x43c2f383a70ef2 0x4c00480110036 0x1e0c1fa878e88b7))) (q (q (w 0x10c01e88bd0816 0xc941a982490eea 0x1afa1fac43f0232 0x1c6c0a28149003e) (w 0x1e144bf83bf03a2 0x6dc0e58574890f 0xe4c1fa84bf090e 0x11fc22d81b1049a)) (q (w 0xc945a1835305be 0x4400d83a70ef2 0x4640ae866f0012 0x4c08785e7087e) (w 0x26404b83751206 0xe9402c43758122 0xb5c4e04059887e 0x1641a687b3079a)))) (q (q (q (w 0x15ec00f85410156 0x23bc0a281490aea 0x4641ba81d30e52 0x24008801b0f0a) (w 0x19bc009810f0bce 0x1e2a02cc15d087e 0x13ba02cc05912a6 0x1984284410f83a2)) (q (w 0x5763c7805909ae 0xfec01081ff0435 0xe7c4f88197028e 0x5bc52f89ff1212) (w 0x1bb436481d312fe 0x1bdc31c87130de6 0x1e140e882df0da6 0x5be293883b0396))) (q (q (w 0x90c4688ad30119 0x1de43a6890b0eea 0x20ec0b78393072a 0x4c00480110a4e) (w 0x1dfc21f8041007a 0x72c16f89c103a6 0x13d43b981d10f0a 0x179c0ae878b00b2)) (q (w 0x4c00480110036 0x1e1402983f2811b 0xe4c4bf416f887e 0x13c40aa83758d22) (w 0x1e1401f814701ba 0x7440e380970086 0x1e2c3ae81d30396 0x16428786650ef2))))) (q (q (q (q (w 0xd4c046815d05be 0x179c21f866f06a2 0x4c00480110036 0xdd63c28374874f) (w 0x118c15382ab0435 0x13c40cd8563071a 0xdd43c986c71416 0x50c024891903fe)) (q (w 0x19943bc816f074e 0x1bdc04687830a1e 0xd441a982df0da6 0x2440218785007e) (w 0x19bc02c8099012e 0x7440ae878b087e 0x6c2f381d30396 0x23600480110026))) (q (q (w 0x66c1d9838b1415 0x25c04883750f26 0x1c2a0a1c43f0132 0x288413e416f8622) (w 0xe743a6816f0eea 0x50c16c83b90eae 0x1dfc00480110696 0x1e2c27a843f0026)) (q (w 0x230a0a1c05902ba 0x5be21f87850432 0xa1a0cdc5d90f1d 0x1dd40cd821b863e) (w 0xf40a1881902de 0x72c0e881c70082 0x4400d81d30efe 0x246410781410012)))) (q (q (q (w 0x4c2f3808d027a 0x10c01f84f1087e 0x21a0a1c15d0f16 0x66e04b803f02aa) (w 0x9f21bac6ad0809 0xd143ba83791332 0xdd40cd43a7887e 0x66e19b815d074e)) (q (w 0xf459a821b0ee9 0xdd62e0820f0082 0xe9e3c789870f21 0xf741ed831f06f1) (w 0x1b141dc87570d5a 0x441a5819b06ea 0x44c1a287850012 0x4c2f38919066e))) (q (q (w 0x177410d419b887e 0x5bc3ba8041007a 0x143c086819b1032 0xcdc48c820f0286) (w 0x7440e3843f00b2 0x1d740e9877f0396 0x4f400480110036 0x4c2f3808d0282)) (q (w 0xdb418f828a8287 0xe9a0b7c041007a 0x29820cdc0410b8a 0x10342d786590b22) (w 0xb6436489c10e6e 0x1e1446b824904fa 0x1dd40cd83a7087e 0x13d43b989b302de)))))) (q (q (q (w 0x19bc02c80410836 0x72c0e8815d0f16 0x4400d81d30efe 0x50409e843f0012) (w 0x1de400985e7011a 0x199428740418286 0x50c3bc8041011b 0x14c0cc404180b2)) (q (w 0x10c01f88388287 0x1040ae878b0a4e 0x4400d814d0ee6 0x162020c0130012) (w 0x1041928779011a 0x144c1cb408d887e 0xfc278853f0a4e 0x2c19286570086))) (q (w 0x10fc19880e70cba 0x13d43b9838b02da 0x179c02c801b011a 0x24008815d0f16) (w 0x1041968a0b0026 0x25c0488099087e 0x11b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,8117522257818525302825),(3,201762665545732),(5,5704785945),(7,1026937271796375576),(10,1153061704890155164),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(14,122606016749714),(20,53332488216599),(21,4706014259377751952948559950749830),(23,62870636617056572025176197),(28,887299847174111366),(32,123155503964210),(44,15034155143),(46,9371761230047985442942),(48,8449514104402369257605),(50,4685936913316963606581),(54,53199119357142800555049013),(55,900812294115631236),(56,24181209833117721066348556),(57,7342614845350193201204),(64,51682885673030),(66,108312365498509),(67,122055858118742),(68,118479084213250051027828758),(69,65289926931163698564653111),(70,123155503964181),(71,1824000733125787664),(73,515045020690834944425465094277),(78,866596112242180292797012377630),(79,95668115996806),(90,954862635328217112),(91,9445777926758532939921),(93,4649079464410648657936),(95,1153027619559833659),(96,1153052362330144913),(98,117655663714383),(100,5598247143644374288597482616332310),(101,2393576901411878191349221695012880),(102,106115087179830),(103,105563652882473),(105,382836206641291283),(106,12483108922),(107,34636696854536),(109,6899798442230055862412),(118,1044961021390299300),(120,1416257950998221217799239996843932277461499908),(123,31133418915283054335811625),(128,9445804936813304217769),(131,23576377979422283124637712),(135,436900842579345425),(143,14362779734),(144,688330328327437770552456183826),(145,788223404620939427),(146,99516675145860),(148,193140711054053807001964789769),(151,1031419433027993733),(152,121501739647029),(154,968374536876777616),(155,101167352029347),(156,12886425772),(161,31435871668052554829561881),(167,70126220505434772992385079),(168,842273746907742311),(169,4095654622005155168302),(170,76775054691264662911295636),(171,67103352950386161659338793),(172,67077457846357),(179,4686004479955556556838),(180,17114579137),(184,58337570657900681810362502),(186,4353854987594686193689),(188,14610172621787475927056),(190,584378730055887329916898869382),(196,58337570657900681810321542),(199,8523792463),(200,121506639339669),(201,423386199433338905),(203,414377898519330841),(209,31435650392684366317953041),(211,117108189331480),(212,4686004453566807547935),(214,572024230804463647),(215,4686004453566807531547),(216,1884262),(228,490932494578032665),(230,4686004472810408820758),(231,973057747469608069064357494788),(234,7563980316871830511749),(236,29017097651082266016989200),(253,842262750716854296),(256,140203236532439),(257,1769949841821433900),(261,50583642480660),(262,544750141209182833666945351724),(271,572010485097603104),(280,3800358068347996520473),(285,15033172020),(286,579421832369809290518511001762),(287,65893098789592479042961548),(290,118780762189245011514826773),(297,463922444504834121),(298,6899870508621260685452),(299,66497819971824075770593324),(300,4686004453566807679023),(305,53332622581777),(308,100067035119783),(309,414377899861417989),(310,1035927981531652258),(312,8043699253277296402579),(321,50583239565331),(324,1044962120432017571),(327,9408902454662783312048),(328,116561655931021),(329,499956736397221924),(332,69826236915797),(334,193137991266184148706750873616),(340,8634058123377506631851),(353,2576128492271936313337056757792784),(355,544751954856225219438200324230),(360,9408852905719020134534),(366,15905841244),(373,842273196815597612),(380,729669461565677620),(381,572022030372397118),(384,8707894637617837539461),(388,8117526754271327133829),(390,97318121750662),(397,140754602909855),(400,128654404575399),(403,102266795630643),(404,292180146544197145004463169561),(405,14698373277),(409,4501537032622934736915),(410,55617339742085306919870537),(414,46733808017427),(415,1153027619828244614),(416,572022031244550199),(422,34088551759894),(426,527418980400933092786827329683),(427,999917329071677590),(433,12483723420),(434,1008922873286893592),(445,391851654649405465),(448,116560312827963),(449,15302295611),(450,1837510434241421316),(451,869295345208991904),(465,12080701505),(469,8634058128326315778182),(470,1004350551364132889),(471,572010484828954679),(475,77077728732925247171379297),(478,14647129172423903354905),(480,8707732492637753811089),(481,572022030170808375),(488,436895896656183316),(489,70125113998057619821199513),(496,1153027619828375712),(497,887298196832829572),(498,51683154108442),(500,116560312827969),(503,3136275284443231682585),(507,584366036113370907830417334406),(510,477900169165679863981299916882),(511,1026937276964864197),(512,66498004349191171386900533),(513,125357748953229),(514,140750441750688),(515,1026937276964839561),(518,179226167279687),(519,179227241021511),(520,179227241136199),(522,14362935495),(523,15436677319),(524,15436792007),(529,584377823914875376269286883422),(530,131403183644839),(536,12080283700),(537,974901),(538,31435650401695414199042065),(541,14295761031),(543,1105974),(545,70729687561297332601552920),(547,328789163828871193),(548,572010484829167641),(549,633902075020948267349203140680),(550,102266124582965),(552,4501537039771236974642),(553,463904850170945558),(554,923326993851793540),(555,815247200670056532),(558,477897147441575265350059556917),(559,986377388634980484),(560,1058434982672908420),(562,128657491853447),(565,53332622811168),(570,2576158204948905274243567503949862),(573,8449581680390435315910),(574,1482887),(577,999917329072070854),(580,869289847180992665),(586,6899893020571278016564),(587,12886179893),(588,1044961021390069893),(591,274854729019146898384798203934),(593,1513254010118275088),(602,1008921229187940496),(606,531476439183843350),(608,14647120165776485146642),(610,8523368657784315240595),(612,131403183644834),(616,8560329690579020873893),(658,240188176051341563911030865924),(669,1153027619761160345),(670,70126220505434775140098130),(679,12913153249393756520478),(688,1144037465621479638),(689,1144037465621479582),(690,1144037465621446814),(691,1144036915530088606),(694,101167217803285),(702,125904282460184),(714,572024230268117079),(715,1787987333028274210),(726,35667370430758769427734575),(734,1044961020786090148),(742,69823915659915026832359586),(743,574474000999981850562608422937),(759,572024229194113079),(761,1787953793829478418),(762,15906726075),(781,1648378493627318318),(783,328785314866995220),(785,140203504943297),(786,129758144094378),(792,17114652865),(795,3837386668332997222408),(796,1805986334616305680),(797,12886310965),(805,69826371108926),(807,8560226109437932511365),(808,7563944286425543966854),(828,7859042644861767557144),(846,51682885672982),(847,126456052408487),(858,213857293451268),(859,1751958535203831884),(860,1076457628526428294),(861,869290396399935622),(862,102266728775738),(863,218255339962372),(864,2393537275542229060697059556999172),(865,1806001730732277836),(866,1783468336479453200),(867,69822948237334),(868,1842015131635269648),(873,1751943139087859728),(874,7416487432919978786868),(875,1769972934518792226),(876,8707903660212067082409),(877,216057726263300),(879,3219733),(882,3252503),(884,3350807),(885,8523265057397478129798),(887,1153052362061488304),(890,69826908110910),(892,65289853400915678338359429),(893,8560302678878136598664),(897,3350823),(901,140200685994144),(903,3219773),(906,3350845),(911,1918659562392644632580),(915,216056316706820),(917,571992890495377430),(920,3252551),(921,3285319),(924,4021867639112441888812),(925,12550774947),(926,1769972933713313868),(927,3837138964855463813125),(929,1278004),(934,774708206148550700),(938,756693807639068712),(939,1144003375592931454),(940,125355198398596),(942,89070912028804),(948,591806674035683027318484590732),(950,810737003167514676),(951,864780198695960640),(953,954852191243370580),(964,9408708775135029731462),(980,61963942288379895728021637),(993,1053962173800874068),(996,128657491853468),(1008,954846692409614360),(1009,1573020),(1011,869294244891959449),(1015,126457260343401),(1020,14698373267),(1022,8707854107422362206348),(1023,139649520484405),(1033,34088551882774),(1036,34088551882790),(1045,6899866003371560403078),(1053,50583239335955),(1055,3173164278886158188548),(1058,842268248611356806),(1065,58337570675921678262050950),(1075,7416383839136856023180),(1077,981896881503576211),(1078,106114751643782),(1079,7121267466302190198918),(1080,140200686059680),(1081,69822948237350),(1082,3837170490052855488520),(1084,66497819940297229447889030),(1086,30240126844950),(1088,12483723329),(1091,97318390186118),(1093,869292046472691846),(1095,7932928714643535429766),(1098,869292046204256390),(1100,1026915284315185189),(1106,572010484829167686),(1108,14462634679850527547410),(1111,15302295617),(1115,628940037776913478527738871934),(1116,423386197889835030),(1119,4058752127206357917737),(1120,17114341551),(1122,140203303690406),(1124,9445602257235738886297),(1126,32039854985043495507607556),(1128,193135270371347694958948777988),(1130,71335257271255916770336908),(1131,463904850171019305),(1132,15772115107),(1133,140750441783456),(1136,4058752127205888016406),(1137,12550660253),(1138,1053962173263740972),(1139,125907503743028),(1140,118209849516179),(1141,35667370430758769427669033),(1142,1004372544080232558),(1143,572010485164728352),(1144,314460346208932596312183013380),(1145,1071983720276500646),(1146,32039854985043496313012240),(1149,833265447134036008),(1150,128106594992180),(1151,1026909235994951744),(1154,833258850064269364),(1155,69218419556783805007446152),(1156,1837528577391312941),(1158,8707908161613006905520),(1159,918837139931898003),(1160,47834460618772),(1163,14315110302044345597968),(1164,30240126828564),(1166,4685909891718998056985),(1167,129208120172745),(1168,1040450275608436886),(1170,101553347939362050354184208),(1171,8781690607368437842089),(1172,1053962173263904832),(1174,12550791341),(1175,12550676639),(1176,572024229395619902),(1178,12081004609),(1179,53332018757652),(1181,9371810715761507786807),(1183,1053962173263806516),(1184,106115221495968),(1185,8191196629828961018006),(1188,436871705521192977),(1191,1040453574143320214),(1192,995408229403304106),(1194,17114710111),(1195,3837283095438648746001),(1196,38387305919409498479771664),(1199,8117540287063193264261),(1200,69825297104947),(1201,3763460089245669244944),(1202,38387305919409498815537198),(1204,178672921362436),(1208,205521622862499596563317391364),(1209,1044961022464073892),(1212,896281203341713430),(1214,1053965472738410592),(1215,311984466314865314643757482000),(1217,105565599039541),(1219,1040457422434017446),(1222,109963645616181),(1223,328785314464317460),(1224,128655344099495),(1225,572022031244836955),(1226,8707786537483153735837),(1229,382835108740366361),(1234,995415928669397190),(1235,328785314934104084),(1236,12550643859),(1237,118209849516185),(1240,50583374045252),(1241,53332421550100),(1242,1783483732595425356),(1245,463906499706937385),(1246,50583374045204),(1247,127005942538409),(1248,1765453937969971216),(1250,102815747006621),(1252,752158315597078536),(1254,572022030372134943),(1255,193135270555792614949463916548),(1256,67626139820052),(1257,1071984270166909129),(1258,53332018872340),(1260,382835107532316680),(1261,3837359656632314044433),(1264,17047134334),(1265,1837526928123871308),(1266,139650862661685),(1267,869295345141883030),(1268,10256772556582583205911),(1270,247711724743057416),(1271,391843405828882440),(1273,3252549),(1274,123708011552925),(1278,531478088451285062),(1280,1040434329870999715),(1281,6899875012220888047756),(1285,837765198806908986),(1286,59380138156052),(1287,38387195193896963911598121),(1289,531472590490353686),(1291,38387933023129164310626320),(1292,102265856106536),(1293,62870636635070971071570060),(1298,125357748199465),(1299,70730425507637967457575008),(1301,574474001664461016659886293110),(1302,12147949592),(1303,8560284664479895593158),(1304,1076430138118160446),(1306,101167352111273),(1307,1044961020786016365),(1308,140754602934447),(1310,15772115117),(1311,797194311400996900),(1313,58156300983702769641159037277811490836),(1314,14832853179),(1317,77378373718302819108585624),(1320,106114214789273),(1323,31433584114150981452881941),(1324,98966247530520),(1327,8523710556),(1329,463904850171043881),(1330,3837233542096906035205),(1331,490942942623146004),(1332,6510207008),(1333,140200686059696),(1334,12483526709),(1336,23576414872910430543740944),(1337,101553347930352102320373776),(1338,4353900032386247475235),(1340,3837251552646923583513),(1341,15369453613),(1342,468400752277372933),(1344,531476438915391558),(1345,14462819353826146312208),(1346,100067638698036),(1348,140750441676849),(1349,3837125451857222836232),(1351,122602056712224),(1353,468400752277348360),(1355,127005875265686),(1356,1153027619761332384),(1358,2393517470617405200426043208499204),(1359,3837170491702391414819),(1360,982955825293259964260374749202),(1362,802212953887066343250090729492),(1363,6510313551),(1364,140203236073638),(1365,1008905833206161504),(1366,436879402505281544),(1367,220690126978818056),(1368,436896998315434009),(1369,15033868384),(1370,1071984270166646947),(1373,14610298741271021862988),(1374,12148113452),(1375,70126220825193095314726965),(1376,14228562004),(1377,571992890495377446),(1378,12886376507),(1379,14905257468874591666192),(1380,14499672296930857369604),(1383,257510570782376071020819980296),(1384,58337054090504974547550261),(1385,1769961385082691605),(1386,1482908),(1390,12953501750),(1391,531457195314110505),(1392,53332622876704),(1395,4353895523839958990921),(1398,53332622319625),(1399,1040449724912951449),(1400,1040457421427155113),(1402,14610258206123582955552),(1404,59379802611732),(1406,117658147291287),(1407,970583378695953346030840692752),(1412,12081004603),(1413,70124486732196270763475077),(1414,125356473598101),(1415,69826908110942),(1416,105563317248024),(1418,999920078253678749),(1420,436900845800652817),(1422,999917328065290387),(1424,1144042962843959422),(1425,129205167038618),(1428,126455314186407),(1430,129208119943341),(1431,463901001746030614),(1433,106115154256022),(1434,1787958191875989522),(1436,1144039661892018239),(1438,8117436673481881297029),(1442,15772115119),(1444,436871705521209361),(1445,572024230804963375),(1447,116560715481141),(1449,69825498636350),(1451,64382126009540375590707349),(1453,54429986775078),(1454,995412078766850101),(1455,1026937273473998869),(1456,12886425653),(1459,531454995149824019),(1460,905319193217540233),(1463,4353679326865300561939),(1464,292185285143130405016711774231),(1465,572013781484757033),(1466,83017289097254),(1468,122060489056413),(1469,128658163056844),(1470,783714856385847430),(1471,118210453495961),(1472,869290396399902854),(1474,127005875363990),(1480,729669461565677652),(1482,314473646569893875051563532364),(1487,64079451742694310860136532),(1497,123157785346113),(1498,12550725795),(1503,12550791335),(1508,36876591429803774273183794),(1509,2576168112700459921436119235354674),(1510,31435650401695414199025681),(1519,116561118920788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de404689d508ad 0x244020865d064a 0x6c21f8099012e 0x10600980090022) (w 0x236297853508c9 0x67c041817f08c9 0x7a451e808d034a 0x1d74505874d01fe)) (q (w 0x25c0488393073a 0x4c00480110132 0x10ec33287790082 0x9e4054827a811b) (w 0xbe41b781608153 0xf4009803f0ef2 0xe643b7403d83d2 0x53600980110012))) (q (q (w 0x5360a6847d0ef1 0x135c283841b07d9 0x3ac46682430242 0x1b9c3928b351232) (w 0x1e1436186b7136a 0xa0c192813b00b2 0x6c293843f0cde 0x1043ae814d007a)) (q (w 0x44004808d0ee6 0x554278415d8026 0x1e2c1eb86ad02b6 0x197c25b831911b6) (w 0xfc33f868f0bca 0xc940f480590086 0x1dcc293843f0cde 0x1d3404b801b011a)))) (q (q (q (w 0x1d740a6803d073a 0x4400980090082 0x5fc31184648087 0x14fc06e8757033e) (w 0x11c42b98af914be 0x4c40f4846708d2 0x149c1c98a0b078a 0xf400d808d0ee6)) (q (w 0x1d7404b80910132 0x10400480110026 0x15040434059829a 0x67c0b683e50a7e) (w 0x1640ae89b301ba 0x4c40f4803f0086 0x1d342448775078a 0x6c0468773073a))) (q (q (w 0x44009875d007a 0xfe0a680410012 0x5fc0418a3d08c9 0x134c06e819f034a) (w 0xf1409881e9007e 0x1dcc29383931416 0x24404c801b011a 0xf41ce874d012e)) (q (w 0x24020875d029a 0x2d201ec0110026 0x1dfa01fc00b0986 0x1dda01ec03d13ea) (w 0x11f43bc803d073a 0x106291820a807b 0x24008803d0eb9 0x11f41d140098026))))) (q (q (q (q (w 0x180c31f40098012 0x4e2e581b08023 0x106201ec59f082d 0x189c0d840438b3e) (w 0x21e2da81b080b3 0x6c2046c5bb0361 0x16e40d840918b6e 0x2662df81b0812f)) (q (w 0x1a7a0a6c59f04d9 0x17440d841558b3e 0x5862cf85de82bb 0x6c20b6c5d50361) (w 0x9840d8416f8ba6 0x66e31081b08333 0x6c20e9c62d0361 0x104c0d8420b8c52))) (q (q (w 0x98613281b08437 0x6c212dc25b0361 0x97c0d842658b66 0x99e13381b084bf) (w 0x6c2136c9210361 0x1b640d8428b930e 0xe5e2cf87ee86eb 0x6c21d1c9270361)) (q (w 0xa3c0d843a7956a 0xf3626281b0851f 0x6c21f2c6eb0361 0x247c0d843f38a7a) (w 0xfee2e681b087eb 0x6c2209ca970361 0x2afc0d8441793a6 0x10ee57881b08833)))) (q (q (q (w 0x6c221fc6310361 0x28ac0d8445795de 0x119650081b088b7 0x6c2234c94f0361) (w 0x167c594447d965a 0xa2614481b088ff 0x6c2100c2010361 0x2e140d8448791e6)) (q (w 0x124e26881b08913 0x6c2254c9bf0361 0x53c0d844b98b9e 0x12ee46281b0829f) (w 0x15d20d8caa90361 0x20a2262c549035a 0xbac41344cb95ba 0xa5c049809e85d7))) (q (q (w 0x63444587a905a6 0x11dc240807d02ee 0x103453a40938012 0x27e004809e831b) (w 0xaa266c0091089 0x24436402b8012 0x134600486b8899f 0x1e2226cc009110d)) (q (w 0x2403644e38012 0x13a6004886e80db 0x1152277c0091055 0x2442944558012) (w 0x1186004846089e3 0xf8a22fc00908bd 0x2444543e38012 0xc36004830c8a0f)))))) (q (q (q (q (q (w 0x1aea1f2c00907c9 0x2444745098012 0x147e00488948a27 0x2e0229cc0090ca1) (w 0x2443c453d8012 0x1176004845c8a83 0x2df201cc0090071 0x241d5454b8012)) (q (w 0x5c600481708757 0xb1a0bec00902f9 0x2416842c78012 0xede00483b685a3) (w 0xcfa1fbc00907ed 0x240c4433f8012 0x260048ad08313 0xabe13d82af04f9))) (q (q (w 0x14f2091c2a10245 0xa5c04f4551977e 0xdae1b584a88aa7 0x9b218dc31b013d) (w 0x784267455f89ea 0x5dc16341e187b2 0x15fe2788507057e 0x12a22c0c0130975)) (q (w 0xa9423044a986ce 0x160e28484e2854b 0xf922c2c39d1009 0x161411d459f83e6) (w 0x6c612d81b08477 0x1ab446085830029 0x9f402686c4802b 0x9a41c445839542)))) (q (q (q (w 0xa361bb828c8b0b 0x19021bbc393103d 0x182c2ec82cd05de 0x181451342ef845a) (w 0x8ec1fb81710c1a 0xd560bd83548b67 0xc161898305013d 0x16d618c836f14d5)) (q (w 0x67411a817b0035 0x1cec3068083132a 0x243c00d45b78476 0x16e611d873b00fa) (w 0x6740d2817f0a6d 0x207c55585b70b72 0x227439d85b30012 0x8ec42f83190f9e))) (q (q (w 0x212c55983768b67 0x22743d7800b0b66 0xd940f4800886ef 0x227411d88b10002) (w 0x61bb813b0f9e 0x6c0bb81d512f9 0x26a41c5832b147a 0xf5a00dc23b0e76)) (q (w 0xd960f481d586de 0x7a411d831903a9 0x1c2c00041d58f9e 0x7a40ea881f0866) (w 0xddc3e7823b0632 0xe6400d881e8003 0x2ecc3e7800110be 0x13c2000c00110be))))) (q (q (q (q (w 0x13c4165401b857a 0x22b4330800083ab 0x1c625080708003 0x15ea0a7c3b3029d) (w 0x213211dc49d0a52 0x14a455d42bd8cc2 0x16aa165ca6915ea 0x2a9a1bbc48d0922)) (q (w 0x1984442448d8a4e 0x10cc2e2837689e3 0x24342cd83d28b57 0x1bec1cc8857063e) (w 0x166e2ec850500d6 0x4553852709e1 0x314168885689e3 0x1e9c33088850016))) (q (q (w 0x10cc44b84f10b36 0xddc2e18877031e 0x22442d587e50866 0x1244219869685a3) (w 0xb461688653091e 0x215c42181f109c5 0x225c3e383990726 0x198444842d185a2)) (q (w 0x2214293857286ef 0x4247848b06ee 0x80444b42d185a2 0x63e1688433031e) (w 0x3140c7848d0001 0x3162198377110a 0x14220c7c21b0119 0x2100c4e31182)))) (q (q (q (w 0x7c400042d189fe 0xdde357800083e3 0x2245c5010001 0x7bc000448d8d62) (w 0x7ae0f5800083df 0x2247c5310001 0x14cc00044918d56 0x129e253800089c7)) (q (w 0x2278c5590001 0x157400044ff8aae 0x14c62ad80008a03 0x2256c4ad0001) (w 0x12cc00044af895e 0x141628280008967 0x227cc4f90001 0x13cc00044fb89f6))) (q (q (w 0x7de0fb800089e7 0x2296c52d0001 0x79400045338aaa 0x78e0f1800083cb) (w 0x20efc1df0001 0x7d400041f983f2 0x15562c7800083eb 0x22abc5890001)) (q (w 0x161c00045598b16 0x62c680008ab7 0x15922aec5690ac1 0x15a42b145618ad2) (w 0x12d62b484b48ac7 0x14da286c5690a19 0x15a428745378ad2 0x15962b486b28a1f))))))) (q (q (q (q (q (q (w 0x28e21b1c37f06c5 0x19d41e145698d5a 0xd0633a83408787 0x2b9a0e6c6730399) (w 0xda40f045878cee 0x6be33a81ae8b13 0x6a20a1c5c70285 0xf1422e41a98356)) (q (w 0x41e0d5810688bb 0x32a004c3c50011 0x19c419a40cb8cf6 0x22e33a808a866b) (w 0x162e28281f70aa9 0x27c267820b0c8d 0x163e13480968b1b 0x86c1fa83ab0879))) (q (q (w 0xeae25682d10a66 0x205a2cdc501099d 0x10f2062c0c50cc6 0x139a2d5c21b09f2) (w 0x22422d9c21b09f2 0x2c3fb40c5818a 0x27241ae45b78f32 0x14ee2c4853a86bb)) (q (w 0x121a00cc0190479 0x3144e7423d8332 0x162606288f0890f 0x26d22dcc0c50d89) (w 0x31436945bb818a 0x23e062808e8b7f 0x18e22e3c0c51381 0x31436445cb818a)))) (q (q (q (w 0x173e06289e28b9b 0x1b0a2e8c0c50e79 0x31447a45d3818a 0x177e06287388bab) (w 0x2a722f3c0c51505 0x3140ec45f1818a 0x5e6062817883b3 0x25c2301c0c512fd)) (q (w 0x3144684607818a 0x18760628afe8c23 0xa72310c0c514e1 0x31450b429d818a) (w 0x4a606281288c47 0x2422313c0c51199 0x3140834629818a 0x3c606280f0820f))) (q (q (w 0x160a07bc0c501ed 0x29c0ec40c5818a 0x7e419183dc8b07 0x460cd80108c5b) (w 0xeaa0cdc7330ea5 0xeae10d848302ba 0x12340fc81e50b19 0x163633188248907)) (q (w 0x123425685550262 0x28bc203462f90ca 0x120c2d58555088a 0x12b40ae84f90436) (w 0x13e60f88a98880f 0x228a28cc5190ac5 0x5922d5c6610c5e 0x16aa317c10506de))))) (q (q (q (q (w 0x16ae282886503ee 0xe64318c6631039 0x227c3318bde8c67 0x18e62f185de8c6b) (w 0x2e7a326c7630c35 0x1cec0cf81a502f6 0x1a414346519722 0x195e27886a480d3)) (q (w 0x1f0a333c1f107b9 0xcac4d48389054a 0x121a152c3b3108e 0x21d410b82f705fa) (w 0x92402981430462 0x19de1ce88008cdb 0x1f2a345c4ad0889 0x27a349c77302f6))) (q (q (w 0x26920fcc1e503f2 0x1da4167469f8436 0x1aa624d8a8e8d43 0xcd2355c415010d) (w 0x31c55043358a8a 0x16ec4a482fd1692 0x7bc04f46af8baa 0x1ace1e289e48d63)) (q (w 0x7c41f0c48d07c1 0x2be4293848c8d6f 0x1aee09888a28d73 0x14d435d46c38a5e) (w 0x17441286c31642 0x1cec432819d058e 0x5f6302817c80bb 0x1552132c2650c85)))) (q (q (q (w 0x12b4163c1eb0a0a 0x1f44d487568d77 0x1d5a361c73b05a6 0x24e39d817b0126) (w 0x6c1fb83c500b9 0x5fc0498b208037 0xe34160801a80bb 0xc64361401b80ba)) (q (w 0x14545bc401b8036 0x6e00d84811642 0x5fc14b85391641 0x5c40dd85090316) (w 0x27a02ec01b116e 0xb4c14b84790186 0x1d5c01b87a9005a 0x20c0d0817b02ee))) (q (q (w 0xcac590402d8e76 0x15fc02e8189005a 0x1f40be401b8036 0x116423182710eae) (w 0xb4a00dc73b0036 0x5aa016c31700ea 0x60404f405d8a7a 0x1cc40c640938716)) (q (w 0x46408a85b9090e 0x864072891882d7 0x214400d87d482fb 0x51a00dc3930ffe) (w 0x18da0c4c1450b06 0x1514131418d85fe 0x97c29e83d68377 0xdcc18f816f012e)))))) (q (q (q (q (q (w 0x6ec21a425f8c26 0x17cc18142718a8a 0x1c1c210827d04f6 0x18842df85b90af2) (w 0x97c3db85c904e2 0x137c270811b0696 0x105409d83c515ce 0x15145a5841b09ae)) (q (w 0x24c41dd85950cd2 0x9f4157830284bf 0x84459a839e8583 0xb0402586bf040a) (w 0x97c30d86590bda 0x1c1c3b386230b2a 0x23c2dc846b0e26 0x9c431085cb0b7e))) (q (q (w 0x46c1a3834b0f2a 0x17241d785450232 0x1f041dc83bb01ee 0x4c3e842058752) (w 0x16541208613012e 0x138432e865506a6 0x3dc2a2866f040a 0x81626b841b082a)) (q (w 0x54e216846f02a5 0xb84094849f0ae6 0x1a1408e811b069e 0x22e432589610d0e) (w 0x172407b82051262 0x1932102c5450cde 0x1a1426f840f0e62 0x1514498864b0caa)))) (q (q (q (w 0xebe057857284bf 0x28e05180a50af1 0x170412f8aed02a5 0x9043098409012e) (w 0x137c2d4849f0ae6 0x25841a782e10caa 0x192c34288b9023a 0x151433789310d0e)) (q (w 0x1540018250814b 0x1c04237842d0252 0x23c06586230d96 0x17042b980a50b7e) (w 0x10242d48097093e 0xd3c26f824105c2 0x195434386850c26 0x192c4b0811d0236))) (q (q (w 0x151433788b91262 0x198c49a4003923a 0x194c2d2859480ab 0x32e5b88474814b) (w 0x151432c80a509bd 0x32e0658352823b 0x4a632e834709c1 0x9242e2811d0196)) (q (w 0x4c0b787ec82a7 0x15140dd8bcc84bf 0x85c43a8726868f 0x25a13ac2750606) (w 0x10d6120834b12f2 0x15d42b980af0c41 0xebe1d7857488df 0x23ec3d0836d0f2d))))) (q (q (q (q (w 0x1514337815288eb 0x24144a041538006 0x2041d7896288f3 0x149c09488a51796) (w 0xeec2a2866f096e 0x127e33e80030772 0x15e40e681190c41 0x1cdc30a84a3081e)) (q (w 0x16fc2e685d50e8a 0x127c21844df8a8a 0x12f42ea45398836 0x178c310849d0232) (w 0x297c2ba83af0ae6 0xeec1d485450cde 0x208224ec0030772 0xd4c25ec4350026))) (q (q (w 0x18842ea81190c2a 0x4a41dc83bb0752 0x12f413845838c26 0x11e43ec8a0f0b92) (w 0x71c2c181d10f36 0x151409483a91022 0x127429485210c26 0x19bc33e85950006)) (q (w 0x190a138c539102a 0x133c41084850026 0x67c0bf8177127e 0x20440f480ff034a) (w 0x46406444798bc2 0x17a430a84790f36 0x12842f385d50dbe 0x151413885790936)))) (q (q (q (w 0x184c1d9880f0752 0x14a4290851d0f76 0xee424e85271036 0x19f42ca80030776) (w 0x32629c88150cde 0x9c62a2866f161d 0x12fc21680270c21 0x43c27083530ae2)) (q (w 0x14c08c81470292 0x1fa43d5849d0b92 0x151400181290776 0x8143db442d8cde) (w 0x12742938ac0840b 0x1f2a138c66504e2 0x10742b944798cca 0x32a20ec0811362))) (q (q (w 0x258c08e85a10b52 0x151409483b90776 0x46408784e50197 0x85c393411d8a8a) (w 0xe7c15d81ff04a2 0x174438185ed0bc6 0x103c39787370e1e 0x13841a984bf0b52)) (q (w 0x103c39885ba84a3 0x136c32f80a50bd2 0x6ec294852104a2 0xea406583af0146) (w 0x32413883b90766 0x2c3c00181290cfa 0x1eaa051c66f0a8a 0x33c3e040a58cca)))))))) (q (q (q (q (q (q (q (w 0x9c60bb84ce84a3 0x199442d83650716 0x73215dc4790d7a 0xaec05281190146) (w 0x32400183b30752 0x2940518080814b 0x12439340a38a8a 0x43c08e81470bce)) (q (w 0x1262a284e1097e 0x1e7c3ca81fb0cf1 0x1240ff887c814b 0x24641ce80a50232) (w 0x2c3c00183b301ba 0x126051866f0a8a 0x102c12084090131 0x46408e887d09ca))) (q (q (w 0x151458786130006 0x137a04cc66f0146 0x32c31089fd08d6 0xee41dd83a90a8a) (w 0x13341ce8798814b 0x2c3c05280a10193 0xecc3cf866f0a8a 0x28c04c87950006)) (q (w 0x100c0f681a48197 0x147426a86610192 0x32c20d849d0a1a 0x2643d0879f0f2a) (w 0xecc1d484d70092 0x19bc2a28b0f0006 0x107424f40498146 0x25a04cc5450a4e)))) (q (q (q (w 0x10242d4826f04be 0x21f4272842d0482 0x2643d58119023a 0x151458786130092) (w 0x126051866f0006 0x26633b873b0ca1 0x216c3e5884703d2 0xea424e851d0a4e)) (q (w 0x2c3c02480030766 0x326051866f0a8a 0xebc0f4851d0131 0x29442d87cb108e) (w 0x151458780c9093e 0x19bc00183b30752 0x266024813b0146 0x32625f811b09c1))) (q (q (w 0x28c04c86611131 0xee4237851d0a82 0x4ec00183a90776 0x26402480ff0a8a) (w 0xc1d982bc8197 0x12452880cb0132 0x47633087d08197 0x9da065c0990196)) (q (w 0x2bb40dd815d086a 0x1edc05287c502a6 0x12409d8003040a 0x19bc2a28b0f0c26) (w 0x9dc2e0843483f7 0xc57681bb068e 0x19bc2a28b0f0c26 0x7c13f415382a6))))) (q (q (q (q (w 0x1c1c2e480ef0606 0x179c2df80a50dbe 0xeec1dc839d02a6 0x130c58780030752) (w 0x324024813b0132 0x28c33789190a8a 0xc241aa8754814b 0x2943eb87dd0e76)) (q (w 0x32c48c80dd03f6 0xe7428e83b314a2 0x12409d846f0132 0xea41dd83b90146) (w 0x1f02052c5450006 0x147405280cb8802 0xea41dd83b908de 0x28c024813b0006))) (q (q (w 0xbbc43040a58a8a 0x18ec2a587df062a 0x1a442b287c1019e 0xea40518049014a) (w 0x7a408e40038006 0x12404c80a50006 0x126256863e8007 0x182c31f84ad0d55)) (q (w 0x60c1c640a58026 0x3be24688da819f 0x125c0fb839d0f72 0x54e3428450823b) (w 0x1f2a08ec0030239 0xf6c3e041bb8cc2 0xdbc0fb83c5091a 0x7ee08e87bb0006)))) (q (q (q (w 0x4ec05ac6650169 0x4743dd81fb0f82 0x71c24683da823b 0x18441bc804d0292) (w 0x1e5443e834504de 0x123420241fb8f76 0xe7449687b883ff 0x7fc31681e5013e)) (q (w 0x3940fd87b7091a 0xeec1dc818901be 0x1eec39588130f82 0x46436387bf15aa) (w 0x476001811d0f2a 0x2d5a0fdc48d0ccd 0x133c0bb819f0216 0xcfc24781f103f6))) (q (q (w 0x8160f881ff091a 0x203c1ce88db0fe9 0x81424681f10cca 0x1552102c3450006) (w 0x2fa12fc2d1095a 0x81433281f1091a 0x29441040bf8006 0xd3c34c85a70c26)) (q (w 0x2c2440d84b70cbe 0x19bc1d9832d0726 0x19f4001848d09ae 0x199c138819e814b) (w 0x12340f8833f02b6 0x203c004844c82b7 0x163c4e24205908e 0x2004267863d04a6)))))) (q (q (q (q (q (w 0x1a5c30988db0cce 0x56c2ab85550a7e 0xcfc33e81f106e6 0x7fc1bc4271891a) (w 0x29f454f800684ef 0xd2c003c2f50c36 0x1724094866702a6 0x1a5c25b869d04a6)) (q (w 0x1f645a580c90d36 0x155c1ce853f1036 0x9dc1b9815b04e2 0xd140528205067e) (w 0xc24681f10cde 0x135c20a867d017e 0x54c0038798814b 0xd2c46d86670b92))) (q (q (w 0x1a7412984750252 0x2d2c064869b0d2e 0x142c2ab853f0326 0x135c337833f06de) (w 0x12dc33e81f1078a 0x1e001848d1582 0x3260c9853f0aad 0x2920adc36f07b5)) (q (w 0x1e92003c0bf000e 0x21ec26b850b0192 0xe7400487fa814b 0x21ec052815b102a) (w 0xc24681f1000e 0x9dc19f4007817e 0x1c25682c7068a 0x29600181f1091a)))) (q (q (q (w 0x197c2d2815d010d 0x1a6c34b81290c26 0x19f433780810812 0x14fc0528ac1096e) (w 0x7c400384ad0ab2 0x1e05f8003091a 0x15642ab84ad0a15 0x184c2d180908103)) (q (w 0x63a052c2410b82 0x78c04f40bf84b6 0x11b421340c983ea 0x14fc58e41e388e2) (w 0x17e02f8b0a83eb 0x1352102c0b51029 0x141434542538916 0x171425d425b80d6))) (q (q (w 0x177412d42718b82 0x9de29f800084b7 0x34606881190981 0x9fe25b854507e5) (w 0x28da15dc1c30ac5 0x37c30842bd87ce 0x9b415d84e681bf 0x1314310426d8436)) (q (w 0x1a1c10f8b4b075e 0x2af43f842bb8a86 0xbbe2488656858f 0x63a05fc16d017d) (w 0x986130816d82ba 0xb1a184c661100d 0x2c243fa42c78c76 0xb1c3dc83370402))))) (q (q (q (q (w 0xd5626783dc868f 0x1ab42b481f90ab1 0xc26184880087e7 0x12340f8848f04bd) (w 0x9b627a826c8803 0xd62201c1c713b1 0x10161c4850905da 0x101420ec4cf07ad)) (q (w 0xb1c58487f511c6 0x7960f284ce880b 0x101655e84050f71 0x12341ed81e507b1) (w 0x109e2e48a7883cb 0x10b629384cf0ccd 0xe4c3fa88e315f2 0xda43cc80e90f72))) (q (q (w 0x101416383610fe2 0x238c21644358612 0x1fc43dc83930fea 0xc2420282c706c2) (w 0x2a940e38354885b 0x84c23886b50e4a 0x65c41d84d30432 0x1f5c4718435085a)) (q (w 0xe4c3fa87b906ce 0x1fc41b4879901d2 0xb1c202830906c2 0x2cd42cb8332885b) (w 0xcce219833b0426 0x1e6407486b90859 0x10141b087f106d2 0xef221ac309058e)))) (q (q (q (w 0x16b400943bd8d1a 0x131434c859d0b72 0x24dc293880b07ce 0x178c24686ad1292) (w 0x10cc074867f0bca 0x10d41de85fb085a 0xd843f883690f32 0x101416383670fae)) (q (w 0x14ac533444d8612 0x11342e0859c88eb 0x24dc107889907ce 0x11d42dd848d07a2) (w 0x10421a85fb077a 0x1fc43cc80e9085a 0xd9c1b083690fae 0x10161638309080a))) (q (q (w 0x176400988eb0fad 0x2464107859d0b82 0x17ec20287f30cde 0x10b640385e30bca) (w 0xc6e253831b11c9 0x13c41f985690966 0x10d633187f087e7 0x1136403842d885a)) (q (w 0x1a5c34c83bb0a9d 0x127623a85de88f3 0x239224fc5e70be1 0x7c458a8559094e) (w 0x14fc28e848d0f72 0x1a5c26989370fea 0x10143f9866f0682 0xfca259c13b0b6e))))))) (q (q (q (q (q (q (w 0x244426988030a3a 0x24dc09d85b70d5a 0x11341f384b31016 0xfce2f0867f0bc6) (w 0xfcc226c0410939 0x197c192843487e7 0x12ce20287f30cde 0x172c204849b12ad)) (q (w 0x13ec3a984e70002 0x12cc25b880308f2 0xee434b853f0b92 0x1fdc0fb848d0776) (w 0x1fcc33786990752 0x141400044b3880a 0x7dc25987fb095a 0x14fc1d487f7091a))) (q (q (w 0x1fcc33786970d32 0x113c1f98799080a 0x201c2f185e50cfe 0x1714475444f889a) (w 0xba418d44b38cde 0x4c32080c10c7e 0x30624880590b02 0x17ec060844f1015)) (q (w 0x1f5c25988070bc2 0x1fcc22685e50bc6 0xf9c21642e9880a 0x113440382e9126e) (w 0x1ee40f4894085d3 0x1fc41cc87f706e6 0xfcc3cc82e90cc6 0x2af41bc42e9900e)))) (q (q (q (w 0x149c2db848d067e 0xba42028af90f72 0x7ac246815a8637 0x12dc2c380c082b7) (w 0x14fc4018567100e 0x15542ac87fb09f6 0x239425381eb0d76 0x124405a880a8183)) (q (w 0x5fc47284850182 0x56c3fb813902ee 0x147407e81a5033e 0x1ee418d81eb0276) (w 0xba42f08af90a4e 0x129c29988e48183 0x200c27d85550aae 0x1234100880b000e))) (q (q (w 0x1fc4584863b0fea 0x7ac28e85e10182 0x2be429387b90636 0x30617484050fe6) (w 0x14409cc2f504f9 0xcf42f383ed0cce 0x123412485c514c6 0x18ec1998219166a)) (q (w 0x1ee429383251232 0x3042dd89f30ba2 0x19f457c852b0082 0xba420287f30fae) (w 0x56c05a87f68183 0xc6c09d80c10fe2 0xba457c85270f72 0x18ec10087f4816b))))) (q (q (q (q (w 0x202c40384350726 0x2c2205ac7b9016a 0x5443887f506da 0x13c405a856903f2) (w 0x155c0f587b8802b 0x16dc27d8af90a3a 0x124417484f1002a 0xc7c24888c8802b)) (q (w 0x202060c0b5058e 0x1e644de851d075a 0x130c20287f30182 0x20600a88030922) (w 0x15a43cc853f02e9 0xb1c04081f903ee 0x19bc00a8803096e 0x1ee200ac4050fe6))) (q (q (w 0x20605a81ff03e2 0x1fdc0058055001d 0x130c00a880b0102 0x2dba00ac2e9141a) (w 0x9413d40558662 0x1a042dd401f803e 0x1c31d40258cfe 0x197c2dd85e908f2)) (q (w 0x147426385270a46 0x943a883250cde 0x92410582f28103 0x1d3404f87d70542) (w 0x239403f807914a2 0x7a420287f30bc2 0x4843008241099e 0x1c0bf817b02ee)))) (q (q (q (w 0x7a4098819f034a 0x1a3c31d89350fea 0xc9406e80810726 0x19bc3dc80e90f32) (w 0x1b8c3af84050fe6 0x3ac35f80250e4e 0x5455e87f101c6 0x2af41a387f0800f)) (q (w 0x1e003880b004b 0x5dc03cc4cf03f5 0x27c15186248103 0x13142bd81d70142) (w 0x5fc0bb88e50102 0x297c0cf85fb08da 0x202c0f481310cfa 0x9431d89350fea))) (q (q (w 0x1c233852b0726 0x3ac06e86bf0de2 0x1ee4074879901c6 0x2af43f8866f002a) (w 0x2392003c4050fe6 0x2cf403f809f168a 0x5fc0bd81770e9a 0x7a409881a5033e)) (q (w 0x2c243fa863b126a 0x1ee4074879901ba 0x7f455e87f1002a 0xc8c0614007800e) (w 0x70428c401583e6 0x1fe096841c804b 0x6e2007c00b001d 0x20608a81af0a92)))))) (q (q (q (q (q (w 0x127a05ac5eb08a1 0x19c02e40c18e4e 0xd4a02ec36f020a 0xeec04040678252) (w 0x1c18440818396 0x3ae1bc81e4800f 0x2072094c689029d 0x20c2096c80d0146)) (q (w 0x1ac20a7c89b0132 0xaf449b417583be 0x149c1e8820f15f2 0x75e17185ac8383) (w 0x264a0f9c5110af1 0x7cc2bd41fb8a86 0xa8605a85d083e7 0x13c21580af0291))) (q (q (w 0xebc5a582c2809f 0x18439d8494815f 0x1a151c9350f76 0x2c3cd42bd8632) (w 0x24fa163c81b0587 0x184456442e989c6 0xbce33a83bb0bce 0x171a184c5bd000d)) (q (w 0x204218dcb4b075e 0x32400043338736 0x141416882c6867b 0x151c0d58578858f) (w 0x7dc1bb83de8357 0x115422f8536868f 0xfce4a1809e86e7 0x220a202c22d000d)))) (q (q (q (w 0x107645588b50516 0x229c10d8059012d 0x17242e0858110fe 0xea40528698885b) (w 0x2c3d840a58cfa 0x2d2407280de886b 0x1a06fc273028e 0x12b42c540e5844e)) (q (w 0x11361918642844f 0x113e512818f114d 0x90412485c10cc6 0x289410d88a688a3) (w 0x113e2e0844e88cf 0xd2c0f280df00e5 0x24430986990776 0x19bc2e0867d011a))) (q (q (w 0x9242e4842d083a 0x4ec22883790482 0x25a039c26f068a 0x21842338b391462) (w 0x10b420e867d0b82 0x29420e40978b92 0x1724120866f085a 0xa2c42e40df8492)) (q (w 0x1cc04b80df10aa 0x9242e4866f068a 0x198443d40738482 0x20541ce80070012) (w 0x244105853d0cc6 0x9242e080730f4a 0x90414582410b92 0x90414588550492))))) (q (q (q (q (w 0x226a04bc2490b92 0x1f3206fc6610012 0xe7400380df03d2 0x25c42e87ad0c62) (w 0x107433780a500e6 0x90412485c9085a 0x1ce1248241089e 0x120c11385150001)) (q (w 0x232000c4ad0a0a 0x170403984d7082a 0x209204bc2490482 0x12b404c80a58036) (w 0xc64330860b0c92 0xe742c640998cc6 0x1cba06fc0070006 0x284c4f7840f15a6))) (q (q (w 0x16ac45187b50232 0x172433782730486 0x198412084bb00e6 0x9ce12485c1012e) (w 0x22608c8ad30111 0xa2e50984090119 0x92433785c10482 0x1b5c3b0441d80e6)) (q (w 0x1a6432f81530c36 0x19f4337834b0692 0x91c25b841d02a7 0xd2603982490486) (w 0x2b0420ec39d1035 0x37c33082730692 0x12ec0398099000e 0x25c12482410b82)))) (q (q (q (w 0x198c0524097878a 0x1cc04b848d0006 0x92412085c10976 0x2194359858c812f) (w 0x9042e084bb012e 0x54c14540998492 0x90c12382410132 0x12dc124866f0b82)) (q (w 0x198431a409980e6 0x12ea04bc0970132 0x2662e082490482 0x22ba007c00f113d) (w 0x29645a800f0cca 0x227a06fc0970132 0x97c2ac87b1075a 0xc24684ad044e))) (q (q (w 0x1c2fe80f082a7 0x19244de8319004e 0x297c4d885fb08e2 0x9e001848d0cde) (w 0x9c44f84010239 0x218424181530a3a 0x22d400184ad01be 0x1cc04b8a250132)) (q (w 0x92412185c10b92 0x15244ed85cc804f 0x6bc0d481b880e7 0xa62a483bb0052) (w 0x1b204bc15b0fa1 0x5642bf85fb07ee 0x24b428440998262 0x42407c875881bf))))))))) (q (q (q (q (q (q (q (q (w 0x176c11683d281e3 0x56e256833c82a7 0x1a05bc0b7000d 0x2c440d341a98c16) (w 0x1a0d7c7e1078a 0x13c435341b9846e 0x574241422d8922 0x6bc3d04237895a)) (q (w 0x904309816684bf 0x59e10d808d082e 0x9ce15a82b304f1 0x1e7a145c6610f55) (w 0x2c441cc80070132 0xa2c1ce87950726 0x28b425986530f36 0x1c35b87948517))) (q (q (w 0x9bc1bc8b11073a 0x1a19ec79b068a 0x28b419e4349873a 0x121a145c7b10516) (w 0x4f400f8acf05b2 0x29f441f413d827e 0x7c4a4433d8462 0x1cbc39b87270b9a)) (q (w 0xf4e0478ac6875b 0x1ad437b83390439 0xce605689a7003e 0x4f41e983cb134d) (w 0x17140a1866d0672 0x4f616c81150492 0x1734023801f155d 0x103439787370e4e)))) (q (q (q (w 0xcf416c8115027a 0x22fc2c985c50492 0x2d9c47084b30b62 0xa2c12485c50cde) (w 0x171408c88e0827b 0x4f6145813d0492 0x27c37b80a10b7d 0x29f414b8177043a)) (q (w 0xe243e8800704f2 0xe641cd83c70716 0x6cc1c883a5109a 0x12cc2c9824911c2) (w 0x28fa10ec5c5117e 0xa2e3f38365041e 0x9242e288210fa2 0x8ec2ea433990c2))) (q (q (w 0x188400181fb081a 0x1c7419c8393077e 0x4ec2e685cb0e6e 0x6cc33785b1027a) (w 0x171445f824911c2 0xce610e84b30b22 0x80643082010fa1 0x213219ec9d5113d)) (q (w 0xee456f88b50402 0x41419e42018cde 0x4161b7834301ba 0x1f406d855303a9) (w 0x1cec5c889a90eb2 0x226442687d10132 0x83c08288210726 0x80419c80a10152))))) (q (q (q (q (w 0x194c124813d04de 0x171445f84b30cb2 0x206a082c21d10c2 0xa5c1f941d58cc2) (w 0x212427b81568403 0x2c3c29f8201169e 0xedc004801b0006 0x4f433781e90782)) (q (w 0x171412488e10222 0x182c18c82cd0726 0x240dd421d820a 0x87453682970a7a) (w 0x4f41288319059a 0x1eea10ec1050c16 0x80219cc1050cc6 0x2dcc587880f0a7e))) (q (q (w 0x7a41e083b7104a 0xc6416686630672 0x2384088813d0cde 0x1c30585c50492) (w 0x1c10e8251020a 0x2a416c83d2843b 0x83c10e431984f2 0x92447081b30632)) (q (w 0x4e210ec5c5117e 0x27540ea4045808a 0x85408284b30cb2 0x171447080c7043a) (w 0x1b0408286630492 0x924337813d0276 0x85c25985930cb6 0x2bb402b40c7843a)))) (q (q (q (w 0x46c26e87270d9a 0x4ec10b80c701ee 0x238433785b1027a 0x87415784b30b26) (w 0x180a02bc5c50492 0x87447081b3072a 0x15c13c82d90152 0x31e2e288bf0492)) (q (w 0x259420f852908e5 0x7ec34b840d0b9e 0x173439b80c70006 0x2a416c82b30562) (w 0x874157805704f2 0x23840d9866f0b62 0x194c2e288bf0492 0x15e202bc4b30b22))) (q (q (w 0x66c206409d813a 0x6340558051013a 0x10841e3827c80a3 0x1d4c39b809d081a) (w 0xf2402885cb0b9a 0xea40d982490b8a 0x238433785b1074a 0x171445f80570492)) (q (w 0x1afc57685b880a3 0x245a063ca7d04fa 0x31c17f83cb0b7e 0x14407b811b09ba) (w 0x6cc2c98057074a 0x238425985b1117e 0x14612485c50cde 0x206a02bc5c5117d)))))) (q (q (q (q (q (w 0x102c2d840c79582 0x41640e881501ef 0x4c43e086bb10a9 0x46c0fb88da8237) (w 0x3dc028813d0732 0x1c33785c50492 0x114324411b873a 0x141425685d7088a)) (q (w 0x1c305811b10f6 0x3dc028813d073a 0x11633785c50492 0x194c26e869713c9) (w 0x124459784b30b62 0x9242e2866f091a 0x46c44f413980a2 0x236a022c139008a))) (q (q (w 0x14409e886111fe 0x11ec1cc8861091a 0x14409e8505095a 0x215403288828237) (w 0x7dc46d848d0922 0x92407b839910aa 0x4f4028866f0b8a 0x1161a480450236)) (q (w 0x19625685d70c91 0xe6442e81f701dd 0xe740038051027a 0x792022c043008a) (w 0x4f4028811b86de 0xdbc1f080068273 0x47c40e418d83ee 0x4e4410411f808a)))) (q (q (q (w 0x26c440d419b808a 0x10f423d851d07ce 0x23f428284ad044e 0x66c2468139020a) (w 0x4f412485c50cde 0x47c022804300a2 0xe44151880e8087 0x17143378811020a)) (q (w 0x10c022813d0492 0x2da40b140458cc6 0x56c2aa85010322 0xe2c1c482970192) (w 0xe6c47080070222 0xe4459c884d0922 0x21fc4308505095a 0x3dc021804500ae))) (q (q (w 0x17143378345023e 0x10e028813d0492 0x21940fb848d06a9 0x13c429886970d66) (w 0x12cc0ab86530a7e 0x14402184fb0cde 0xbbc4124045827a 0x14402180570752)) (q (w 0x1442464057808a 0x55c32988ec8193 0x10c27d866f0966 0x209207bc13d00a2) (w 0x11402180f70cae 0x15c40880c900a2 0xe8449d4045808a 0x32627d815680af))))) (q (q (q (q (w 0x10c27d84f102ad 0x10a07bc13d00a2 0x10e09e80510192 0x12cc329869713c1) (w 0x14fc07b80450cde 0xe4c41240438086 0x15c022c7d50516 0x92443985c50193)) (q (w 0xf7207bc32d11ae 0x1a9c2808b090a0e 0x41656281f706ee 0x14fc25b8bc91501) (w 0x124411686a710ba 0x1a0c07b811f8c26 0x19bc021832d1376 0x1a9c2cd83468273))) (q (q (w 0x41409c837706de 0x3de021861301ee 0x199c3ca81190f99 0x1a9c27885010a0e) (w 0x19bc08f810586ee 0x7c4077411f8c26 0x1c08f80570faa 0x3dc341832d072a)) (q (w 0xd4c43989bb0086 0x19bc19688d70492 0x13cc27884ea81df 0x1e5207bc85b10ba) (w 0x1a9c28084cf0cce 0x1a08fc7a106ee 0x46407b8105072a 0x4444dd8613023e)))) (q (q (q (w 0x3de124832d06a6 0x112c46d866d000d 0x123c0f88119091a 0x15c45187d50b8a) (w 0x21cc02180f70f6a 0xcb446b824906a6 0x32207bc0ef0cde 0xc403740c990e6)) (q (w 0x13540b18437017a 0x122c24780ff0aaa 0xc431787ba8063 0xddc06381f70916) (w 0x7ac248803080df 0xe4c037885b0f82 0xcb41a9811104de 0x171407780f70192))) (q (q (w 0x19bc12488d71376 0x98c5674031865a 0x1ab4128406f809a 0x14c16040bd9376) (w 0x16fc38687450946 0x15e4235806f011e 0x9d2064c2490762 0x171c13e827b0e1a)) (q (w 0x23e0e88141011e 0x2f4353853f0192 0x26ec021861316ce 0x235c1d8835315be) (w 0x17141248031065a 0x2b413e40bd8cde 0x98a053c621014e 0x2b635686a70a7e))))))) (q (q (q (q (q (q (w 0x2f4077c393034d 0x27a405a80ba81ef 0x5e437280f70f56 0x10c309827d015a) (w 0x1e84018835310e6 0xcb446b83b1017a 0x9244dd866f15be 0x2ac05d40ad8b8a)) (q (w 0x149c0ac857b0bc6 0x2b7c34180ef0f56 0x29c056866f10e6 0x2b7c4dd8043017a) (w 0xc419688d70762 0x2ae33785c50492 0x23e12485c5011d 0x14a429380d10541))) (q (q (w 0x15ec0f987510e9e 0x2b3a04ec119013a 0x178c05d804d0162 0x32404e856b0d1e) (w 0x1ed45b38683011e 0x2b7c4dd80430156 0x235c1d8835310e6 0x17141248031065a)) (q (w 0x21cc022408f8cde 0x15c04785c50492 0x942022c32d11ae 0x19841c140579376) (w 0x276124828b0702 0x1f2c1c986650f75 0x23c02b85c5013a 0xe542da8006813b)))) (q (q (q (w 0x2ae1bf8a6d0f76 0x56458485fb076d 0x274055828b0d06 0xc4047804500ae) (w 0x2792018c2490b8a 0xb8c40c401b8036 0xa5c003404585c2 0x23e22e800680af)) (q (w 0x84292409d873a 0x3a41e8852713b2 0xdec20484b88043 0x27bc02387268157) (w 0xcc420780890e5e 0x4641948a13065e 0x2d607089ec815b 0xaba05dc2f30699))) (q (q (w 0x35c2dc40bd80a6 0x114c17e82f70d7e 0x19b41188875042e 0x32612480530286) (w 0x64c34a81b7077d 0x196c19685af081a 0xb8c38c872f0016 0x121c17e80c481a3)) (q (w 0xb8c0688353022a 0x9245b382170e4e 0x46420640c58422 0x3145ad834d0b5e) (w 0x85c10887270e5e 0x342062c24916ce 0x5ac22983530db6 0x9ec0548293008e))))) (q (q (q (q (w 0x2d9c02180c9018a 0x31633782490b8a 0x1a064c04d1515 0x8a400340d1862e) (w 0x38618a800681af 0x1a077c313000d 0x8d400340f78472 0x456112800681ff)) (q (w 0x1a08fc22b000d 0x181400341398c1a 0x5061698006827b 0x1a0a1c2cd000d) (w 0x1ec00341578c1e 0x20e041800680f7 0x1a0b1c2cf000d 0xaac153419191aa))) (q (q (w 0x69e18880068337 0x1a0dbc29b000d 0xa7c003407d80fa 0x7ce183800683ab) (w 0x1a0fdc2bf000d 0xa5400342118592 0x8761628006842f 0x1a03ac075000d)) (q (w 0x241c003407780ee 0x8a64968006844b 0x1a115ca3d000d 0xaac264422d89b2) (w 0x8e65018006846b 0x1a036c06d000d 0x2544003426389d2 0xa2e283800684eb)))) (q (q (q (w 0x1a14ac86b000d 0xaac190429791b6 0xa7e39d80068537 0x1a11fc23f000d) (w 0xaac31d42a18932 0xa9e15589348547 0x1a030c061000d 0xaac212412f825e)) (q (w 0xac65918006855f 0x1a12ac255000d 0x10ec003417182e2 0x260048006857f) (w 0x1a160c47d000d 0x119400342c587ee 0xb361ba80068593 0x1a00cc2ab0031))) (q (q (w 0x15fc00342cf860a 0xb6016800685a7 0x2c2216cc6a1000d 0x17c00342ab8556) (w 0x26604c800680bf 0x1a06fc0df000d 0x804003415382a6 0x1e08280068403)) (q (w 0x1fb2082c43510c1 0x227a0dcc1b901ae 0x1afc0bc4105820a 0xe2c57e815082f3) (w 0x7860f083da85c3 0x15d41d78b4b020d 0x149c33e85451262 0xbbe02b8142820f)))))) (q (q (q (q (q (w 0xf5a179c01b0b19 0xbcc45a42ff857a 0x198400583e885e7 0xa3a182c66304a2) (w 0x184c351428f8026 0x1ab415e828f00a2 0xa3e17981a9060a 0xd14137813b1495)) (q (w 0x5ac5648708860b 0x2a413c80470606 0x924337829304f6 0x11c38f40a98b8a) (w 0x11e124832f16ce 0xf4c20681191691 0x2ab413e82db075a 0x196c19785af008e))) (q (q (w 0x1ba023c24916ce 0x1a9c30181c70a7e 0xd4c0d982e307ba 0x9241e2804711ae) (w 0x1ab418283370c26 0x171402882bd05e6 0x12d2023c66f0062 0xf4c32386ef0142)) (q (w 0x8c40b08aad05b6 0x924137841b00a6 0x11c054406f8c26 0x1ab41e2805100de) (w 0xbcc21f82bd05e6 0x80c2f34047851e 0x2a62cf826280df 0x5860f482c50f3d)))) (q (q (q (w 0x4f409c844302e1 0x240f481610f3e 0x5861ce82bd0726 0x5ae0b180330285) (w 0x29b41ce82290a79 0x80e114809e82e3 0x6041ce829500f6 0x13ac3e6423194da)) (q (w 0x9400d815f023a 0x12ac24686ad002a 0x1f2404f83dd07ae 0x8c40b181d500ae) (w 0x132c15e80d90302 0x29b41ce817104c6 0xd5c3e64015878a 0x2400d87cb023a))) (q (q (w 0x61c0df83dd0d5a 0x98c26582bd003a 0x961e2839d02e2 0x5409e81390f91) (w 0x1f4200ac39d004a 0xb2012c39d0352 0x8a426a809f0072 0x47408187cd09ee)) (q (w 0x1d74004801b0f96 0xf7414f80250d5a 0x540c18517030a 0x5c413184cb057a) (w 0x561e28a6d073a 0x5600a838b14d9 0xf4a00dc22903f1 0x1284213844705ae))))) (q (q (q (q (w 0x40e19b83628073 0xe241b4847f06b1 0x4cc00e8168823b 0xe2c08e815105c2) (w 0x4760748948803b 0x180c00a8795000e 0x298c30980450366 0x743de8043165e)) (q (w 0x1efc3db83c50faa 0x2b840f240078206 0x240e3801506f2 0x1ef40218a630d2a) (w 0x7600387b7066e 0x71c0a2811102a1 0x7408187bf0012 0x149c477415181d2))) (q (q (w 0x98c0fb87cd038e 0x740a8879516fe 0x940a14007800e 0x279c3de8919041e) (w 0x69c08187bf00ae 0x3a40e381450222 0x1c04780150f2a 0x7401081f8803b)) (q (w 0x23c0e380150f2a 0x1d0c1ce800704de 0x762468226800f 0x125a003c0070fc5) (w 0x6c0044025802a 0x3a43e083d1073a 0x1efc01287950016 0x2140a0401b8726)))) (q (q (q (w 0x70415e848d016e 0x1e5400580e90f82 0x85418481a9004a 0x1f44009801b041e) (w 0xe7414b401b800e 0x1d0a042c48d046e 0x15c1d1401b8036 0x29b404e81f90416)) (q (w 0x7941b687bb073a 0x6c3db831f000e 0x840e3806c811f 0x23c3a1839d0043) (w 0x6c3db831f078a 0x1e5400a8742811f 0x3d41a14015811e 0x38402f80d70eba))) (q (q (w 0x1c0b781b10736 0x1f04005879506e2 0x1f5400d87b7002a 0x1e00a87c1007e) (w 0x1e5400380250f75 0x1e00a87c10016 0x6ea00ac1a702a5 0x1ec0a04007800e)) (q (w 0x60404f8295059e 0xe241c58057030a 0x962fd81428037 0x1f4201fc09500b9) (w 0x1760f88007800e 0x2202fc10b000d 0x7ac003407b873a 0x246452b887c811f)))))))) (q (q (q (q (q (q (q (w 0x1faa04ac2130486 0x3f400340b78006 0xfe01f83e481af 0x1f7a07ac11f04a9) (w 0x10cc54240fd84a2 0x194c0eb864a8207 0x42e2378b4b0c32 0x1e4187819b1389)) (q (w 0x42c34a8a62823f 0xba2014c02900a2 0x2d7440840518a5a 0x4c4169806c8217) (w 0x123c1294151878a 0x54e1f187731722 0x4961cc81250ed9 0x7ac0a8818d0ed9))) (q (q (w 0x546092876f02a6 0x1db20a9c2e70335 0x1dbc0a8811b073a 0xe74408411b824a) (w 0x14b42718016824b 0x57e0ba800682a3 0x21820b4c5c50fd9 0x77c003400f801e)) (q (w 0x5d60f7800682e3 0x22a0c0c401000d 0x424003408b8766 0x60e0f480068213) (w 0x6161b486f907c9 0xfec1c8839b05d5 0x9bc4168833106e 0x239a0c3c5c50b92)))) (q (q (q (w 0x2c2be84570732 0x17142e483c50c6a 0x257c003418d8cc2 0xf3413687590d3e) (w 0x21fc27a82610756 0x17241e2818d001e 0x1a0c6c2f30b8a 0x18cc45341b18a5e)) (q (w 0x59a0c6c18d0377 0x2b0c10241678cd2 0x170431a81670016 0xea401385c9078a) (w 0x61c0dd86610b8a 0x157a0b3c2f3031a 0x59c007887f16ea 0x61c01383a90376))) (q (q (w 0x17142e483c5031a 0x19f42ca400f85e6 0xbe40a8820c82cf 0x7ac14f80610236) (w 0x1c160827f102a 0xa9c44081af0732 0x198431a86630016 0x17241e285c10cfa)) (q (w 0x3e17985c5001e 0x292030c0830ff9 0x26406a400f801e 0x13d422d40a58726) (w 0xe74052411b85e6 0x1704003811b113e 0x172443f86690b8a 0xbcc33e800f10c2))))) (q (q (q (q (w 0x61409387588237 0xda428181e902ca 0x1d2449240f181e2 0x258c39881cb0356) (w 0x15140e6810f081e 0x157410084ee821f 0xcac06f84890142 0x45c1c9884d053a)) (q (w 0x1ec41ce810f0222 0x218443f82f301e2 0x582050c837114e 0x2d2c050889f1562) (w 0x184c00383a716a6 0xc2a28167106e 0x170433e811b114e 0x218433485c50b92))) (q (q (w 0xfa050c2f3001e 0xff425b889f0a06 0xfe33480a3106e 0x2134276855100fd) (w 0x26ac120883710e6 0x229c233844f09fa 0x172443f85c5007e 0x28441087b106de)) (q (w 0xfe179800f10c2 0x1fe05086651041 0x71c327856d0289 0x2c741eb81110eb2) (w 0x14fc258832308d2 0x184c10586970a26 0x119c130867d082e 0x17041b08449114e)))) (q (q (q (w 0x172443f86690b8a 0x63a051c89f1042 0x229c42680df8b0a 0x9c078c00310e6) (w 0xfc03f80a3106e 0x17142e0826f0142 0x3c43085c910fe 0x2b4066403f85e6)) (q (w 0x1ec403fc00709f2 0x12341798669012e 0x101c03d8821114e 0x123411b8181113e) (w 0x3c43f8861007e 0x1fa01fc5c50b92 0x14b4003407b891a 0x25e331803e80ff))) (q (q (w 0x1a050c4b10899 0xcac5a740a38656 0xfc403040ad800e 0xa844d4845480c3) (w 0xe745a782c10f86 0x226a056c0ad000e 0xe9c130861302ce 0x3b41528006819b)) (q (w 0x226c10d84190926 0x3406688310006 0x9bc40d887b015a 0x6a40a1400d85e6) (w 0x203a056c39d057a 0xc439881d01be 0x90413480ad101a 0x1b52056c26f011a)))))) (q (q (q (q (q (w 0x1a066c80d0006 0x19f4007839d014a 0x124c05640a585e6 0xf8a056c26f019a) (w 0x167458783f903ea 0x19f433481590bf6 0x33604386130512 0x203a087c67d04fd)) (q (w 0x3dc11a83950712 0x2c3c29f8b1d0eda 0x184c087881d019a 0x3363348289010e) (w 0x33420488a50da9 0x17040528815015a 0xfc2e285c905e6 0x17142e485c1001a))) (q (q (w 0x206a006c097007e 0x7e2042c87b010a 0x6a400486410416 0x214246839d057a) (w 0x171401f8097001a 0x1a042c5c10b92 0x1fc2ac84ff00f2 0x4411b8609127e)) (q (w 0xde203cc48d095a 0x70c08f833f0826 0x9bc2ac8227000a 0x133c24684ad046e) (w 0x1940038051057a 0x12b4246801100f2 0x25c0068085102a 0xfc2e285c90b82)))) (q (q (q (w 0x4941608b60801b 0xcac5b040519022 0x1c0308929000e 0x42c40881250352) (w 0x2154331805180a2 0x17142e4800f001a 0x3601f8661007e 0x1a007c48d080d)) (q (w 0x264003403f834a 0x196246862c80c3 0x1e629585ff0d1d 0x1861e2867d00c1) (w 0xbca042c4f105e5 0x7542fc40978922 0x2961cc80c68133 0x1a02cc05905e5))) (q (q (w 0x4bc41040ad9352 0x2b43b6807d01b6 0x1c3cd829f05f2 0x2c440839b0732) (w 0xed434c40c7814a 0x33634486690526 0xbca06dc0f9000d 0x8cc18040f992aa)) (q (w 0x3b62eb80ec821f 0x32008c0130021 0x14140ad400d84e2 0x3e1d5800e822f) (w 0x962000c48d0001 0x19ec033411b8772 0x47e33d832880cf 0x222083c673020d))))) (q (q (q (q (w 0x131418d40898cf6 0x4be35682f2824f 0xbca0a2c62b05e5 0x1404179415183a6) (w 0x58635382f282b7 0xbca0b2c6a305e5 0x1a442b041678d4a 0x616348855c8303)) (q (w 0x1a0c3c6910ac5 0x62c003417b82f6 0x5de0bb80068317 0x1a0bfc17f000d) (w 0x20c003418d8a6a 0x3ce07980068107 0x1a0c7c1e7000d 0x65400341a583da))) (q (q (w 0x3ee07d8006832b 0x1a03ec07d000d 0x774003407780ee 0x6ee0ed80068357) (w 0x1a0dfc4e3000d 0x684003419f833e 0x1e0ce80068343 0x4020cec14502c9)) (q (w 0x5dc0e24101861a 0x3ec079876e8383 0x5d425780c2838b 0x18c03e80f5013e) (w 0x5ec167829f0ede 0x67a061c38b02ee 0x5ec3b7417582fe 0x13b40e181868397)))) (q (q (q (w 0x6840fd838c830f 0x1260ae80488387 0x27a0e6c13508d1 0x75e0de81d3834a) (w 0x118c04d819b019d 0x1640978164819f 0x76e1ca884c8337 0x2920eec08502c1)) (q (w 0x77e0d780a58016 0x79641380031091 0x79e18e81a507ad 0x3ee03e80fb007d) (w 0x7a6191812f07bd 0xb607b81570059 0x120423b802f0281 0x77420a402f80ea))) (q (q (w 0x15bc2114075810e 0x131405741578936 0x1b6c3748120815f 0x1b02090c72f0e6e) (w 0x10342d7865b0b26 0x92402a801f0242 0x123429d401f8b8a 0x48609581c080ab)) (q (w 0x24fa0e0c1770715 0x5aa0eec13d0272 0x5ec5bd875903aa 0x17c082416b82fe) (w 0xbc1ff40d781ae 0x1d6407f805b0076 0x1c01f886702f6 0x8b404f8077031e))))))) (q (q (q (q (w 0x8a406b829f0382 0xf140828391109a 0x199444f403b8cca 0xee1cd803a80b7) (w 0x35e11782210eb1 0x1994234850f09d5 0x18e2082c1b90062 0x227c506893708e2)) (q (w 0x4141a1866501ba 0xf0c17d81110a7e 0x4ec1d986c70682 0x41600188a70cd2) (w 0x6e6114892f03a5 0xf641ed81ab099d 0x21820f5c03b10c2 0x7ac01d81ed891a))) (q (q (w 0x4bc1ca810483df 0x7ac01d886103de 0xe2c0bb809e820b 0x1dc0bd800683e3) (w 0x8a407f81f10eb2 0x37e0ae80de83ef 0x1fb406281c910fe 0x297c45380ad01ae)) (q (w 0x227c29383450006 0x35e01d8861025e 0x1d6404981a503ed 0x199406b822901fe) (w 0x2184082884d03d6 0x24e58681ef0076 0x24e0498b0d0685 0x179c127861905c9)))) (q (q (w 0x4440e884690baa 0x14fc0a3814b10fe 0x49c011826b0102 0x229c2e88627025e) (w 0x11c415985fd055a 0x274441d8af9137a 0xa7c29389370082 0xd0c33280dd113e)) (w 0x2184082884d0cde 0x7f40f581ef0076 0x238126 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70125778116882415158607968),(1,69825498636343),(2,8117522257818525302825),(3,87971266199692),(4,869282694717415468),(5,5704785945),(6,11140931625),(7,8412683682045311631456),(8,1153050712592744550),(9,15638241382),(10,8449514115398290841644),(11,128657491853459),(12,70730204146705235390537773),(13,8707705468840966250540),(14,990902431893364832),(15,292184982284369091667976978453),(16,435784213415814263568765091865),(17,8412544059459800326169),(18,792727003912314924),(19,57728051781671),(20,172883050618400210696231758981557062541336),(21,574464631271698236443916009613),(22,8449532129795189547052),(23,66800715491499987897983020),(24,56628808704041),(28,1967594299905833852116760302698521),(29,15302303809),(30,13423403111),(31,120957017686156),(32,6107602964),(33,60480052191273),(34,61026586763311),(35,58335319812791835864408089),(36,9445804952206466400352),(39,3837251568588969656337),(40,69218825497753863399981120),(42,106115154255968),(43,102816082649132),(44,16040050790),(45,15302303828),(46,12953329760),(47,14295670933),(48,58337570450699909746565164),(50,12953198688),(51,3468379733663284510742),(52,70125113921492577663877265),(54,6493974536619681030188),(55,314456115116151416197023629328),(56,29319144566479895058849804),(57,8295819996099162096197009821515817),(58,77380034150460426097049696),(59,9731940396),(60,67075914178605),(61,32071296806634036808067719755785904153),(62,9463439404),(63,14832853088),(64,572010482681241625),(65,13758472236),(66,122609975935072),(67,130857454583910),(68,252566065287064976206617321493),(69,972895725535322167),(70,127556637737062),(71,10805780576),(72,130857454321766),(73,8412544059459666108441),(74,3837170494450901999641),(75,17248010336),(76,1071986469458370604),(78,869287647553167413),(79,11678236816),(80,8781713156154645291153),(81,1794235),(82,14227611673),(83,257510872681758054504749842456),(84,869295343664939052),(85,70122383470058209267867673),(86,1532051),(87,2576168112700570601904410454491208),(90,382836206574133256),(91,7895963138110584709160),(93,314453394221310453901389070340),(94,3837251554846148182041),(95,968384432145981542),(96,21103887893607287786381126137806979076),(97,60755606827625465990610988),(98,3800412115392084123673),(99,14228553793),(100,3837125451857222901777),(101,8117432171531856248885),(102,4685941401522220113956),(103,986391133604274221),(104,106114751537196),(105,382836206641291283),(106,12483108922),(109,14295408787),(111,7933005278036761051238),(112,11879653420),(114,125905155678252),(117,7121262966551390388320),(118,125907840344228),(119,97318121644076),(120,38552236764859101011260422859008696358),(121,10268876947),(122,6899870506420291018796),(123,125905155432492),(124,15972941919),(125,990879889220476972),(126,12886278208),(127,99516876365868),(128,9445804936813304160414),(129,12215287927),(130,8412544059452753895449),(131,572010484829167640),(132,14295408773),(133,995412078767800384),(135,1062975419631083653),(138,99516876611628),(139,9445732875369163464800),(141,572022027553480751),(142,3579051185407789309969),(143,26297272847400128269852697),(144,8191196642473411862681),(145,842269348928454819),(146,105565196386349),(148,1044904939383906359),(150,7896026217644439642164),(151,17248559230),(152,121501739647029),(154,968374536876777616),(155,101167352029347),(156,15906480172),(158,15906725932),(160,1062946280089681964),(161,1062946280492531756),(162,16040452222),(166,819750800901554279),(167,7896161326732772384852),(168,131407411134566),(169,1053939631060697133),(170,100067035111527),(171,4787223123837444722041542645784609),(172,67077457846357),(173,122606217838688),(174,15638012006),(175,11678261344),(176,140753462083710),(177,1062946280492335148),(178,17181819006),(179,17181687934),(180,125355600715879),(181,584376614841531375587056377900),(182,118210990227558),(183,15637749862),(184,10805829728),(186,990912327095419028),(187,12550660251),(188,19042758622447779639853060),(189,12550627475),(190,247727119315181573),(191,14698373275),(192,1004420375252033633),(193,12953329817),(194,1004422578033385569),(195,67405658196827444154982497),(196,29016581061174612226916372),(197,10805797005),(198,14832804045),(199,10805780625),(200,71335257271255916770066476),(201,423386199433338905),(202,10805747853),(203,414377898519330841),(204,100616656707686),(205,12953043046),(206,17181302910),(207,120957017735316),(208,120957017735308),(209,31435650392684366317953041),(210,12953329809),(211,106114751733804),(212,15906676780),(213,12953329823),(214,572024230804463647),(215,83571407069208),(216,14832853205),(219,102815814148140),(220,106115422756908),(221,10805829785),(223,14832738400),(224,1532063),(225,8117409662880038731820),(226,864780199165861952),(228,490932494578032665),(229,7084391986505630908480),(230,67103315993887756396920934),(231,973057747469608069064357494788),(233,106114550341790),(234,129205167022124),(235,122608499933345),(236,3542063117819367899152),(237,15302344749),(238,1067472970534256684),(239,116558434132033),(240,140750441873561),(241,490949539156009030),(242,7896044233142460751930),(243,106115221495953),(244,869295893890867326),(245,140752790683829),(246,141302545776704),(248,12550783120),(249,106114751782956),(250,968382783817932895),(255,106114214789216),(257,102814941577260),(261,16040452198),(264,130304007315500),(267,96218744381484),(269,118210990497894),(270,130303604662316),(271,572010485097603104),(274,69218419556781605782618156),(276,12550791212),(277,15772114988),(282,131403116462125),(283,905329638778912864),(284,6899875010021461950508),(285,53331481927712),(286,1071982617677865062),(287,65893098789590829641072684),(290,118780762189245011514826773),(298,6899870506421901688876),(299,66497819971824075770593324),(301,905332388095271008),(303,105563317854232),(305,869295344135118892),(306,71335183583371458252169318),(307,100617059360870),(308,100067035119783),(309,414377899861417989),(313,490949537008263206),(314,995408229403279404),(315,9445705857618749947999),(319,70122383560138450501558357),(321,50583239565331),(324,1044943977483362406),(325,106114751643692),(326,4705994452035039537439940606623880),(328,116561655931021),(331,140750441676844),(332,69826236915797),(333,128654337433645),(335,12550692908),(336,1044961021389742124),(337,12885336109),(340,8634058123377506631851),(341,12080078893),(343,131403116503085),(344,129205166882860),(349,314472436869247952883886325784),(350,12953460780),(351,1031434277172854828),(352,129205166456876),(353,810731501515186228),(355,8006792250477536354356),(356,842266049990410284),(357,14610298741269008359456),(358,8707894634869057962028),(359,97318121750572),(360,119311307448416),(364,72242025639121463295442988),(366,15905841244),(375,8707705472689995284524),(383,106115221422124),(388,1044961020786016300),(403,102266795630643),(409,105565196288045),(410,55617339782617703767531593),(422,34088551759894),(430,55617339886201041664155656),(437,100616656592998),(441,8154415732770865184865),(449,15302295611),(450,1837510434241421316),(451,869295345208991904),(459,109962437927015),(471,53332622934033),(478,14647205733617568653337),(489,2361403943108284235792),(497,108312768168068),(503,3136275284443231682585),(506,129207046316134),(509,69218936178212807294337126),(513,725126272807804936),(514,125905424130092),(519,179227241021511),(520,179227241136199),(523,1071984269093052518),(526,116560312827949),(536,12080283700),(537,974901),(547,328789163828871193),(548,572010484829167641),(559,120407396073604),(560,129203489095812),(570,59929088598036),(575,94019519832167),(579,16624427273292065200537604),(582,17248559200),(585,8560181062994285076582),(590,4021867639112911388692),(596,106115154387046),(598,14027399264),(599,114912455172192),(610,4686022498754461663263),(613,12214337590),(615,12953460894),(616,131403519107230),(647,977397680794959969),(649,968375087236759696),(655,106114751733918),(667,995415378645057633),(670,106114550341785),(685,8191345279406278180960),(702,125904282460184),(708,38385571736285695195611140),(729,999917328265953376),(733,217710416576588),(739,215507366297616),(742,224853215133712),(743,224307486343244),(744,216061149134924),(745,220459195646028),(746,3911115109377417396240),(751,490950639540076588),(755,1765480877145907216),(759,572024229194113079),(762,15906726075),(771,25087498400989216531152900),(776,16624242828372074685399044),(782,118479416344720865891827728),(783,328785314866995220),(787,3911115109376611991556),(788,224307687669805),(794,14228652116),(841,7822261749454012973140),(852,122609573044256),(853,1071984269025935462),(855,144297005506039696147721904331605575712793),(863,218255339962372),(874,7416487432919978786868),(877,216057726263300),(890,69826908110910),(903,3219773),(906,3350845),(911,1918659562392644632580),(915,216056316706820),(920,3252551),(927,3837138964855463813125),(940,125355198398596),(950,810737003167514676),(953,954852191243370580),(993,1053962173800874068),(1020,14698373267),(1053,50583239335955),(1088,12483723329),(1108,14462634679850527547410),(1111,15302295617),(1132,15772115107),(1140,118209849516179),(1150,128106594992180),(1179,53332018757652),(1183,1053962173263806516),(1188,436871705521192977),(1196,38387305919409498479771664),(1204,178672921362436),(1209,1044961022464073892),(1217,105565599039541),(1222,109963645616181),(1223,328785314464317460),(1224,128655344099495),(1229,382835108740366361),(1240,50583374045252),(1254,572022030372134943),(1258,53332018872340),(1261,3837359656632314044433),(1271,391843405828882440),(1289,531472590490353686),(1292,102265856106536),(1293,62870636635070971071570060),(1298,125357748199465),(1306,101167352111273),(1313,58156300983702769641159037277811490836),(1314,14832853179),(1320,106114214789273),(1324,98966247530520),(1327,8523710556),(1329,463904850171043881),(1330,3837233542096906035205),(1337,101553347930352102320373776),(1341,15369453613),(1342,468400752277372933),(1344,531476438915391558),(1348,140750441676849),(1353,468400752277348360),(1360,982955825293259964260374749202),(1390,12953501750),(1404,59379802611732),(1406,117658147291287),(1414,125356473598101),(1420,436900845800652817),(1422,999917328065290387),(1431,463901001746030614),(1433,106115154256022),(1434,1787958191875989522),(1442,15772115119),(1444,436871705521209361),(1447,116560715481141),(1455,1026937273473998869),(1456,12886425653),(1459,531454995149824019),(1469,128658163056844),(1471,118210453495961),(1482,314473646569893875051563532364),(1498,12550725795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xacc2fe873f0c4d 0x10441d8af908e2 0xe22020c527126e 0x213404980230412) (w 0x4dc41b4023820a 0x69401f40938046 0x118428985370066 0x2bf406c817f08b2)) (q (w 0xd6c1c5829b05da 0xe54426838906b2 0xce01d88610cca 0x7ac01d812f10c1) (w 0x112447488a681af 0x19943ac889f01ae 0x20dc09d803301fe 0x227a019c0930046))) (q (q (w 0x1fb4006805f0082 0x2c340fe8221040e 0x2c32006c03301ba 0x36019800d022a) (w 0xb740a0819507ad 0xd62019c343057a 0xcc1ca884d176a 0x199444f8527161a)) (q (w 0x218400680d70686 0x3601188370076 0x1232011c07d0eb1 0xec43081eb001a) (w 0x634041803e801b 0xf7418781f08067 0x16a020c05d00ca 0x218202fc67d02b2)))) (q (q (q (w 0x1234032c03b0082 0x17e01d886100be 0x594309804300b1 0xec4308093825e) (w 0x13415b80b281af 0x15e44ac80c905fa 0x184c021820a8167 0xb54059849b0c8a)) (q (w 0x71c0d281ab013e 0x7c2059c5fb07ba 0x2cc064c30f0646 0x35c02f85fd0bfe) (w 0xd8441b836d0fda 0x194006803b10c2 0x2ce02e83dc80cb 0x19f42908543015d))) (q (q (w 0x91c5b38aa0815f 0x19bc2dd86af05ee 0x3640e480ae81b3 0x17f4032848d0102) (w 0x1fb406b805f0bfe 0xd8441b866f06da 0x76c01d8861001a 0x19624680b280bf)) (q (w 0x218402f80af857a 0x46c1e940b38076 0x1624037860681af 0x9f2037c94913aa) (w 0x15ea06cc61101ae 0x36407fc1d10942 0x227c293826b016a 0x19bc43f80530cca))))) (q (q (q (q (w 0x1fb402f80470102 0xd8441b80b306da 0x416006803b10c2 0x15ec38f80b11525) (w 0x227c29380e70346 0x2d2402686650226 0x17c19b894903a2 0x20dc059836d0fda)) (q (w 0xec430800d06c2 0x184409f80ba8163 0x5b2037c06f01b2 0x229c53e82410492) (w 0x2c406b81050006 0xdb43f680470102 0x20dc337805f0166 0xec006886106c2))) (q (q (w 0x227c41d806e8177 0x20433783370cca 0x2cc02380b10176 0x20dc1b687ed00be) (w 0xec430800d06c2 0x11c293805a808f 0x9dc03340478166 0x1ec44f834d05a2)) (q (w 0x3c11b88a70232 0x2894337848d095a 0x20dc3f680270b92 0xdb4023816906c2) (w 0x3e01d8861001a 0x9c51285c101e1 0xdb402381690fda 0x341b08837001e)))) (q (q (q (w 0x66a007c03b10c2 0xdb4023800f02d2 0x3601d8861001a 0x2132007c12b1665) (w 0xc3c191839503e2 0x9e01d8861057a 0x9c1b7818307ad 0x343d8803b10c2)) (q (w 0x47c02989ee801b 0xe32013c0e9064a 0xee0bf81a1043a 0xf7406881f303e1) (w 0xa7c3ac404790c2 0x17414b405b8212 0x341c1405f90c2 0x344574067909a))) (q (q (w 0xfc0bd802280df 0x1bc02f4023833e 0x1ee0bb81c280bf 0x8c06d81090eb1) (w 0x2c60d383868047 0x17e03781ed00bd 0x2be402b820f0049 0x2d7c145809f032e)) (q (w 0x60c0d281ab0f62 0x149c0068821008e 0x9602f8861113e 0x94023c3931099) (w 0x2184097800d1042 0xbc0db8372804b 0x5fc0bd853704ea 0x1e03b803f000e)))))) (q (q (q (q (q (w 0x344108061008d 0x218402f889f004a 0x2dec0bb82b0804b 0x8c0d8818d0516) (w 0x6e4012886107ba 0x8e0338861053e 0xbe07a82390eb1 0x4f414f816b0719)) (q (w 0x17e15e8b7b03aa 0xcc02f81b102e9 0x16a019c02510c2 0x96012803301b6) (w 0x5ec0c5802f047d 0x27c02b838d02fe 0x941ea81a50356 0x11c0118861001a))) (q (q (w 0x80a011c00d1042 0x8a012c18f0376 0xe7400688210732 0x7fa006c00d1042) (w 0x79c0f8402380ba 0x56c08b402f946a 0x11e11481f08067 0xca02dc0dd007d)) (q (w 0x57404840338136 0x19e04780ca80bf 0x12b402c80330201 0x1dc2578a1a8067) (w 0x70411482cf013e 0xe74199406f811e 0xce04b80328137 0x2ce02c81990121)))) (q (q (q (w 0x1f6205dcb4f1035 0x31c07e40d1873a 0x2660a8809881af 0x3660a08077008d) (w 0x27a059c16f0165 0x27a06dc18f0376 0xda429e81e9001e 0x3c618783de801f)) (q (w 0x6741ee81d702cd 0x6f426840f5825e 0x5940b383db07b2 0x4160d581d28203) (w 0x4260c182bd00d9 0x782089c18b0719 0x3241ee4115825e 0x2540be80c08193))) (q (q (w 0x1c2060c669064a 0xd9c017407183a2 0x37e1a280de805f 0x189c376817301a5) (w 0x60c52840d38ba6 0x27c02b838c822f 0x47e0c384e68237 0x72a06dc2ef01b5)) (q (w 0x49e01f819f00fa 0x4ae15e848d07b9 0x19a41da86190de9 0x4fe0e28126826f) (w 0x17e133820b00bd 0x44e02b811302c5 0xfc0cf807d0d25 0x1ee03d828a80fb))))) (q (q (q (q (w 0x27a0a3c18304c5 0x6ac0d2828b0226 0x44e30b86f4813f 0x32025c04b0851) (w 0x198c006414b8cc2 0x56e2ed800c82a3 0x320b2c3f10019 0x6a400641678bb2)) (q (w 0x5ae2ce800c82d3 0x320b9c6090019 0x175c006417587f2 0x6362cc800c830f) (w 0x320cac2330019 0x894006419d8446 0x6a6184800c833f 0x320d8ca7b0019))) (q (q (w 0x15f400641b78542 0x43e087800c8377 0x320dec2bf0019 0xfec00640138026) (w 0x7164b9800c8387 0x32008c0110019 0x39400641cb847a 0x74e166800c81cb)) (q (w 0x3200ac0150019 0x3dc00641d7880a 0x146028800c81ef 0x32076c0ed0019) (w 0x276c060400d805a 0xe4c06a87dd1082 0xb41c9879e805b 0x15ca016c3c50996)))) (q (q (q (w 0x2dc3ed415782ae 0x2034045880e816f 0x117c0eb801a8117 0xd40b680bf1322) (w 0x74c0a081430522 0x118c0a581d7034e 0x9a415e81428037 0x57410d816d0926)) (q (w 0x2fe1488140806b 0x38c01641db8352 0x124c19d8409169e 0x4c15e81db041e) (w 0x143c04583270296 0x52c00d80a3006a 0x234217819e8037 0x50c14880a31322))) (q (q (w 0x75c0d381d30282 0xb6231814b02de 0x58c134818d0121 0x146c0c5814105b2) (w 0x140d5828b0302 0x6c01680b70146 0x203a016c14b08c6 0xe74096408b872a)) (q (w 0x38e1ce808a816f 0x46a016c02d0146 0x5fc01d81a50356 0x46e0b4802c8077) (w 0xe740b1c2991035 0xb42fd811b0303 0xde417f402d8296 0x75c0d380d88237))))))) (q (q (q (q (q (q (w 0x2d3a06cc09f0236 0x6c096811b8262 0xb40a583c501b2 0x38c522802c8037) (w 0xb428e82dd0036 0x203400981288037 0x245a7402d901e 0x26016814b0306)) (q (w 0x179c30e81130b9d 0x1cc420889db03c6 0xe7c388870f0e2a 0x1f6433e85c902c6) (w 0x19a40a5880d102a 0xcec06e800681b3 0xaf40ed820f008e 0x44e192814b0026))) (q (q (w 0x6e00d80a30011 0x53c1c9806103c9 0xe740164129825a 0x6e00d80a3025b) (w 0x5a0a7c14b0301 0x50c0b283e303aa 0x75c0d381d3021e 0x74a00bc29f0386)) (q (w 0x52c0eb81a7017e 0xde404f82fe817f 0x43e00d8017017e 0x50c0b285f70551) (w 0xd40eb81a703a6 0x57420b816d05e2 0x30201ac10f0036 0x1e7c41387dd023a)))) (q (q (q (w 0x149c1c9828301aa 0xd405f802d169e 0x1f0a016c14b021e 0x4e409e8a5f0a4e) (w 0x52c01680358bf6 0xaec06c402d8036 0x149c0a5881b0cd2 0x2fc1e2814b1036)) (q (w 0x20c40c181128183 0x4ec0a580c100c2 0x135c00d801706fe 0x4a40168009005a) (w 0x2600d814b006a 0x3b4220828101bd 0xfd449f8165094a 0x5e009821b02da))) (q (q (w 0x179c197824b069d 0xb62e885d501a6 0xb42a18157043d 0x9ac3ec831f005b) (w 0x5c40a81c900e2 0xae43cd880d0026 0x13141ce82b30bfa 0x1074293807902b2)) (q (w 0xdfc334814b0cfa 0x2407180090036 0x9e41238072806b 0x104408b87d90b92) (w 0x2e542dd88150e62 0xad415d80170c52 0x56415985fd0bfe 0x52c40d880d0a4e))))) (q (q (q (q (w 0x4ec26b83c50cd2 0x2400d839d0cfa 0x5e004812d006a 0x53a00dc3e702d5) (w 0x2dc00480170bf6 0x97a004c1510012 0x3740748127004a 0x17ec0e983e7126e)) (q (w 0xe740ac8b610592 0x42c40880fd0cfa 0x5e0a58635018e 0x260cd800902a2) (w 0x1b40c780b90519 0xe4c41e804701de 0x3f41ce816f03ae 0x52c06388110c6a))) (q (q (w 0x14da004c1510012 0xa7c0e14025838a 0x102407c8a80806b 0x11e2198059010e) (w 0x222039c07f0075 0x62439780e7039e 0x284c2a683b9081e 0x12dc08c81930156)) (q (w 0x8e00480228113 0x96c0708265050d 0x75c0b4806b095a 0x2044199800b035e) (w 0x1ae0a5863502de 0x52c0ef839d0185 0x494164813e8157 0xe6408580ab011e)))) (q (q (q (w 0xe644c1814b00d6 0x1ae004802300d6 0x1bc40740ab8336 0xccc005879b0722) (w 0x1be0a586351022 0x30a042c0850b65 0x11c3d640b7814a 0x214037816f016e)) (q (w 0x1bc151814b0c6a 0x2ac0378b610066 0x74a019c00900d6 0x5dc0d082910422) (w 0x11e0a5806d059e 0xcc011809b0379 0xce16188108047 0x1ae02c809700e9))) (q (q (w 0x12b415e81690c91 0x1cc3e1406f891a 0x1b2039c139027a 0x1ba03ac13100f6) (w 0x3aa042c15d0012 0x24fa04dc0230012 0x400880ab837e 0x574246801d095a)) (q (w 0x212000c0090136 0x2aa000c001073a 0x17bc29f855b00fe 0x19f404784ad0582) (w 0x203416380331102 0x52c31a88110666 0x224033825e8023 0xe745b0803510ba)))))) (q (q (q (q (q (w 0xe64414810b0cfa 0x57400086350022 0x52c08180090836 0xfac02540018046) (w 0x7624680408023 0x10605780358116 0x24057404b8012 0x21a025c04b073a)) (q (w 0x4600980110812 0xcc436d81b51151 0x244120834f069a 0x19c26b86aa80cf) (w 0x17bc34c86130022 0xea433e85c90026 0x203440a87d90016 0x52c31a81031022))) (q (q (w 0x23c1f7825e8017 0x1d445214011838e 0x187c05a8b350696 0x9c4cd827d131e) (w 0x97c17a80e900a6 0x172400880cb00da 0x1f7c192867d073a 0xe64414810b10aa)) (q (w 0x402586350016 0x8c0a581030012 0x25c0b480488003 0x4c035400b80b2) (w 0x3ec079876c8047 0x24fa013c29f04ae 0x1fc0df81dd0132 0x23c1c8880f004e)))) (q (q (q (w 0x66c40883330066 0x4004814b1036 0x6fc09887c2804f 0x2c011403380fe) (w 0x4013804b0546 0x17ec05f40018012 0x5a40ed400994be 0x52c00982bd0017)) (q (w 0x60a880008047 0x732013ca590f3d 0x184c03b86970a7e 0x17c15e84170322) (w 0x1260ae8669103a 0x3a4107801b126d 0x17ec13f8049032e 0x149c000815d02b2))) (q (q (w 0x2ec23180270cfa 0x28c071814b0146 0x1a4c1c5401b802e 0x6dc0b580e5004f) (w 0x8ac3e181650272 0x5740a5881b073a 0x3dc15783888093 0x2c743b6817502d6)) (q (w 0xa2430986970a7e 0x207436a841702da 0xe74030404b82ba 0x9fc2fd804b00b3) (w 0x574334867d02b2 0x5aa024c0170092 0x1a5a025c17501ee 0xa24309876d03ea))))) (q (q (q (q (w 0x57440e86d5082e 0x252423a8a7280bf 0x140748749038e 0xe4c3ee879f077a) (w 0x17ec025805f0262 0x19f40ac80e304fe 0x77c02480bb0a4e 0x12a400d815d0836)) (q (w 0x19a40a58001002e 0x1260a580ba8037 0x68c1e9405f8146 0x8c1078447019a) (w 0x1f6440788150b92 0x38c00481df0f36 0x19a433e8527098a 0x100c00240678296))) (q (q (w 0x21043ee879f00a6 0x2403381310726 0x149c0a581df01c6 0x6c051805f0013) (w 0xa7c013405f802e 0x1f0c009814b036e 0x52c40d839d0456 0xe4215402780be)) (q (w 0x8c398820f0822 0x1724029839f0e22 0x1f6440a84490392 0x13140ac81df0f36) (w 0x52c334867d0a4e 0x12a4013837f00b2 0x8e00b801b0002 0x6c01180090092)))) (q (q (q (w 0x46c0024009802e 0x52c0ef881b0fd2 0x203c1ca806e802f 0x286200dc01d02ba) (w 0x160ef8131000a 0x7400b801b0296 0x2402e80010952 0xdc0bd810c802f)) (q (w 0x1ec01f81a10282 0x1f0c019801b8106 0x28c02e80730456 0x2a24223401d9036) (w 0x1fa400e8215091a 0x77c40d887b0f56 0x6fc00d401d80ba 0x1740ee822b127e))) (q (q (w 0xb7c0ec401b8146 0x1024309804f0d32 0x6b4120808d0122 0xd7c08881490026) (w 0x14c00d80bd0482 0x1f6440a867d0b92 0x12a40ef86690f36 0xe7403a401b8296)) (q (w 0x6c02e814b03be 0x6e0a584a9003a 0x17440783950255 0x52c5a7401d8036) (w 0x8c04e80048047 0x5c00d801d0296 0x5e004800100ba 0x6e0a581df00a1)))))))) (q (q (q (q (q (q (w 0x57c268802b04a9 0x5bc02381d702e2 0xd7200ec1990396 0x263c036811105ea) (w 0xdf42e480530022 0x6c42a801d0fbe 0x3a41ce8393107a 0x18d4408810b04be)) (q (w 0x52c0ef8001002e 0x6e403a40098012 0x240cd4011878a 0x31c05980fc802f) (w 0x52c00b80090002 0x9fc5bf881c8013 0x19f40a5881b0026 0x402a80090002))) (q (q (w 0x2a400040138012 0x66c0098009073a 0x241b5814b01ae 0x432000c1510002) (w 0x5ec1458007001a 0x8a41c581c103e2 0x1f64018880e800f 0xefa004c001101a)) (q (w 0x1c6413e82cb0c2a 0x1c9c35f804d03a2 0x2d9c02281b3090e 0x9240218a63165e) (w 0x19ac2e2817d012a 0x27c003400d8002 0x8ac3e18139000f 0x52c40d839d0146)))) (q (q (q (w 0x4e0a5881b169e 0x291401d401782a2 0x24fa00dc09f03ba 0x28c26181dd000e) (w 0x1e00b80110456 0x1a4008c29b071d 0x56c09181f1063a 0xa1a00ec17f08c6)) (q (w 0x117c28f80630022 0x118c0ad801d019e 0x117a008c17f0ff2 0x1fe4008819d032a) (w 0x53403481f08023 0x40ad893f168a 0x121402d8af8803b 0x8e0b2816b0bf6))) (q (q (w 0x74185831d03e1 0x24fa00ec01101da 0x48c082802311b2 0x56c293839d003a) (w 0x56c26180250022 0x8d405040118022 0xe74056876c803b 0x460088195033a)) (q (w 0x20343cd80c50fb1 0x5c008839d0002 0x5d40b54011800e 0x23642fa817b0eda) (w 0x28c076893f0716 0xe2400e81f08047 0x7646c8b450bea 0x82411a81530c85))))) (q (q (q (q (w 0x640b984a50712 0xe7447e8023003a 0x1c008802f0146 0xebc1268178800f) (w 0x44429f835306a2 0x207407384ed09ce 0x26c449b8439085e 0x5ac0aa83e7033e)) (q (w 0x1a0c0ac85fb0286 0x1e6c407832d1076 0x19ac0eb815b101a 0x1e7a008c0010a4e) (w 0xf1400883930042 0x1f72008c1a704de 0xe4c413879f001a 0xf1400880198012))) (q (q (w 0x1c0d88007002e 0x97408280b08023 0x69c0eb8367050a 0x85c3b6401d82b6) (w 0x20741af8133026a 0xf9c23f80771362 0x6a40a181410096 0x400e82bd030e)) (q (w 0x171c12282788047 0x68c09b89cd07a6 0x429385c50cd6 0xf740a28104804b) (w 0xe12013c12f0c82 0x173449b847514ca 0x4dc4e6802507a6 0x8c10781a3004e)))) (q (q (q (w 0x5642fd88fd057a 0x1f6440785c50d06 0x7420d83c50f36 0x8e000866b0a4e) (w 0x864109896907d9 0x65c57c893708ea 0xe4c3cf87dd01d2 0x106c29380230506)) (q (w 0x440038017003a 0x44003808a8023 0x322003c011073a 0x3d40978011879e) (w 0x1e0a88006802f 0x14743b980f300f9 0x29c34a8577053e 0x211c32180930936))) (q (q (w 0xc417181b30c26 0x298c59782490086 0x52c40d87e90b8a 0xaf40c384cb0096) (w 0x60c09d83c502d2 0x60c1318001002a 0x8e1ce8430803b 0x6141eb8121099d)) (q (w 0x4540c18b7f0146 0x8c00e402586d2 0x1f6403a8a18803b 0x7c24e4023878a) (w 0x18540018a5f0576 0xf1426580430126 0x429380230cd6 0x4ec0c1801d002a)))))) (q (q (q (q (q (w 0x51c00340038836 0x342001c0070006 0x297a00ac18314a2 0x7e00085c504e6) (w 0x92400f80170229 0x9bc1ce8add0012 0x560008527002a 0xda4007812f01e1)) (q (w 0x2dfc1ce881d020e 0xc0c1813b002a 0xe0a88007003a 0xd4003c18700dd) (w 0xc003839d0006 0x59c005400382a2 0xc0d3800783ae 0x3e0a5841d0017))) (q (q (w 0x2f415e801b07ad 0x20543cd80090492 0xc1cb87d9101a 0xc400640098002) (w 0x206c41887e90f56 0x400783c50296 0x29c58c85d4801b 0xee430a85210a52)) (q (w 0x10c01486950776 0x20c43f48a630492 0xe5c218814b10f6 0x3c3388003078a) (w 0x36000800d0276 0x440a83351039 0xcd45bf889a801f 0x52c43d801306d2)))) (q (q (q (w 0x36000800d0006 0xb2004c3790011 0xacc2fe82b900e2 0xc7c00380790556) (w 0x9ac2fd800902ce 0x58c33e85270102 0xc40688150f36 0x4338800d0986)) (q (w 0xf140308018800f 0x1c1ce84c30016 0x28c08f4007801a 0x260008003007a) (w 0x171c1e98a930e4d 0x24029880f026e 0x143c1e2800b0fb2 0x20ec33e84c50986))) (q (q (w 0x3fc224881d04d6 0x1e6c29386710b86 0x40068003102a 0x203c01787d88013) (w 0x297c00483950392 0xc40a879b0a4e 0x2632003c007001a 0xfba004c00300c2)) (q (w 0x143cf87dd038e 0x2426180610726 0x1c00684c30016 0x177a002c007073a) (w 0x131415d80a70476 0x4338867d0a4e 0x10c12486190c2a 0x149c2e18a5f101a))))) (q (q (q (w 0x3a003c0010fb2 0x2c003836916fe 0x2054261813b078a 0x92400f40038006) (w 0x9456e81170fb2 0x149c0018395101e 0xf1408440018002 0xe7400680050002)) (q (w 0x6002800d0002 0x51432286a902c1 0xaf41ee81c7020a 0xe000812f02d2) (w 0x4bc07a80110201 0xe7400080030116 0xaf403280018006 0x40204003873a))) (q (q (w 0x494000c1510006 0x50c02b815e8007 0x5a40eb80e100da 0x5444088b610042) (w 0x52c31a826f01c2 0x407e80010f42 0x140a88002800b 0x52c05281ba8007)) (q (w 0x406b40038006 0x38406d40058296 0x2d84065816903ae 0xc408810b073a) (w 0x31c002814b0002 0x1510296 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h44 h50 h56 h58 h60 h62 h64 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z821 1),Z1760,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z292,Z4109,Z292,Z292⟩,Z999,(R u101 Z1939 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z480,(R Z1205 u56 56),Z2262,Z3505⟩,⟨Z637,(R u30 Z1448 30),Z2465,Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4028 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,Z1825,(R u120 Z2833 120)⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,Z1060,Z2029,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z515 u3 3),(R u120 Z1227 120),(R u62 Z2332 62),Z3612⟩,⟨(R Z702 u94 94),Z1554,Z2600,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,Z1867,(R u120 Z2907 120)⟩,⟨(R u71 Z370 71),Z1108,(R Z2086 u33 33),Z3323⟩,⟨Z551,(R u122 Z1330 122),Z2383,Z3668⟩,⟨(R u71 Z746 71),Z1578,Z2647,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z182,(R Z4073 u50 50),Z182,Z182⟩,Z952,(R u101 Z1899 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z444,(R u7 Z1148 7),(R (R Z2193 u44 44) u171 171),Z3415⟩,⟨Z593,Z1421,Z2429,Z3820⟩,⟨Z790,(R Z1658 u94 94),Z2700,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1765,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1020,Z1958,(R u57 Z3118 57)⟩,⟨Z484,(R u120 Z1212 120),(R Z2272 u124 124),Z3546⟩,⟨Z679,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2484,Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,(R (R Z1842 u44 44) u164 164),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z340 7),Z4142,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z2052,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z523,(R u57 Z1244 57),(R u62 Z2343 62),Z3635⟩,⟨(R u7 Z710 7),Z1560,Z2613,Z3950⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,Z926,(R u37 Z1875 37),(R u120 Z2911 120)⟩,⟨(R u1 Z395 1),Z1118,Z2126,Z3328⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1355,Z2392,Z3691⟩,⟨Z764,(R u30 Z1609 30),(R u60 Z2667 60),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,Z964,(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z456,(R u71 Z1161 71),(R Z2218 u105 105),Z3430⟩,⟨Z597,Z1426,Z2435,Z3825⟩,⟨Z796,Z1723,(R u37 Z2712 37),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,(R (R Z1791 u3 3) u33 33),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z319 71),(R Z4120 u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1041,(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨Z493,Z1219,(R u37 Z2278 37),Z3601⟩,⟨Z685,(R u62 (R u30 Z1504 30) 62),(R u57 Z2499 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1851,Z2858⟩,⟨⟨(R u7 Z344 7),Z4152,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1090 30),(R u120 Z2056 120),(R u120 Z3310 120)⟩,⟨Z532,(R u57 Z1251 57),Z2368,Z3645⟩,⟨(R u7 Z720 7),Z1565,(R Z2619 u179 179),(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,(R Z940 u3 3),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2922 57)⟩,⟨(R u1 Z402 1),(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3359⟩,⟨Z579,(R (R Z1364 u28 28) u155 155),Z2406,Z3753⟩,⟨Z776,Z1650,(R u120 Z2679 120),(R (R Z3974 u14 14) u50 50)⟩⟩,⟨⟨⟨Z191,(R Z4092 u50 50),Z191,Z191⟩,Z976,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨(R Z465 u14 14),(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3471⟩,⟨(R (R Z621 u5 5) u14 14),Z1434,Z2450,Z3896⟩,⟨Z800,Z1750,(R Z2722 u181 181),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4024,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1817,Z2824⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z503,(R u120 Z1223 120),(R u101 Z2317 101),Z3608⟩,⟨Z693,(R u62 (R u30 Z1513 30) 62),(R u122 Z2582 122),Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,Z1859,(R u120 Z2896 120)⟩,⟨(R u71 Z365 71),(R u30 Z1096 30),(R u57 Z2070 57),Z3319⟩,⟨Z541,(R u30 Z1305 30),(R Z2378 u126 126),Z3661⟩,⟨(R Z728 u143 143),Z1571,(R Z2643 u113 113),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4069,(R Z164 u3 3),(R Z164 u3 3)⟩,Z945,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨(R u65 Z424 65),(R u7 Z1137 7),Z2183,Z3386⟩,⟨Z586,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2414,Z3769⟩,⟨(R Z782 u14 14),(R (R Z1654 u94 94) u95 95),(R u120 Z2686 120),Z3981⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z3014 57)⟩,⟨Z473,Z1187,Z2254,Z3495⟩,⟨Z629,(R Z1444 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3904⟩,⟨Z804,Z1754,(R (R Z2748 u113 113) u125 125),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4009,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),Z1761,(R u120 Z2780 120)⟩,⟨⟨Z293,Z4113,Z293,Z293⟩,Z1017,(R u101 Z1940 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z481,(R Z1206 u56 56),Z2264,Z3506⟩,⟨Z641,(R u30 Z1450 30),Z2480,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1831,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z336 7),Z4139,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1064,(R Z2034 u56 56),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R Z519 u3 3),(R u120 Z1228 120),(R u62 Z2335 62),Z3613⟩,⟨(R Z703 u94 94),Z1557,Z2601,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,Z1868,(R u120 Z2908 120)⟩,⟨Z386,Z1109,Z2117,Z3324⟩,⟨Z557,(R (R Z1335 u89 89) u94 94),Z2385,Z3670⟩,⟨(R u71 Z749 71),Z1579,(R u60 Z2655 60),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,Z954,(R u101 Z1901 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z450,(R u7 Z1149 7),(R (R Z2194 u44 44) u171 171),Z3424⟩,⟨Z594,Z1422,Z2432,Z3821⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1773,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z305 7),Z4117,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1021,(R u37 (R u7 Z1962 7) 37),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z485,Z1213,(R Z2273 u124 124),Z3548⟩,⟨Z680,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2485,Z3924⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4037,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,(R (R Z1843 u44 44) u164 164),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u120 Z2053 120),(R u120 Z3298 120)⟩,⟨Z525,(R u57 Z1245 57),(R u62 Z2346 62),Z3639⟩,⟨(R u7 Z713 7),Z1562,(R Z2615 u179 179),Z3951⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,Z928,(R u37 Z1876 37),(R u57 Z2919 57)⟩,⟨(R u1 Z396 1),(R Z1123 u94 94),Z2135,Z3351⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1358,Z2394,Z3696⟩,⟨Z765,Z1614,(R u120 Z2674 120),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z187,Z4086,Z187,Z187⟩,Z966,(R u37 Z1907 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z460,(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),Z3443⟩,⟨Z598,Z1428,Z2437,Z3854⟩,⟨Z797,Z1727,(R u37 Z2714 37),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,Z1799,Z2806⟩,⟨⟨(R u71 Z320 71),(R Z4121 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),Z3226⟩,⟨Z496,Z1220,(R Z2299 u173 173),Z3602⟩,⟨Z687,(R u62 (R u30 Z1507 30) 62),(R u57 Z2503 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1853,(R u120 Z2887 120)⟩,⟨⟨(R Z360 u136 136),(R Z4153 u50 50),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u30 Z1091 30),(R u120 Z2057 120),(R (R Z3313 u124 124) u126 126)⟩,⟨Z535,(R u57 Z1253 57),Z2370,Z3647⟩,⟨(R u7 Z722 7),Z1566,Z2639,Z3955⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,(R Z942 u3 3),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨(R Z410 u137 137),(R Z1128 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3382⟩,⟨Z580,(R (R Z1365 u28 28) u155 155),Z2408,Z3754⟩,⟨Z777,Z1651,(R u120 Z2680 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,Z980,(R Z1931 u166 166),(R u57 Z3011 57)⟩,⟨Z467,(R Z1177 u95 95),Z2250,Z3472⟩,⟨(R (R Z623 u5 5) u14 14),Z1437,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3898 u14 14)⟩,⟨Z801,Z1751,(R u101 Z2729 101),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4025,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z887 u50 50),Z1818,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2011,(R (R Z3234 u64 64) u191 191)⟩,⟨Z509,(R u120 Z1224 120),(R (R Z2325 u105 105) u125 125),Z3609⟩,⟨Z696,(R u62 (R u30 Z1515 30) 62),Z2586,Z3942⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,Z910,Z1864,(R u120 Z2903 120)⟩,⟨(R u71 Z366 71),(R Z1099 u150 150),(R u57 Z2074 57),Z3320⟩,⟨Z546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2380 u126 126),Z3663⟩,⟨(R u71 Z733 71),Z1572,(R (R Z2644 u113 113) u123 123),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,Z947,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1139 7),Z2185,Z3388⟩,⟨Z588,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2415,Z3810⟩,⟨Z785,(R (R Z1655 u94 94) u95 95),Z2689,Z3982⟩⟩,⟨⟨⟨Z289,Z4105,Z289,Z289⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1936 101),(R u57 Z3015 57)⟩,⟨Z477,Z1193,Z2256,Z3498⟩,⟨Z631,(R Z1445 u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨Z809,Z1756,Z2753,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z833 u145 145),Z1762,(R u120 Z2783 120)⟩,⟨⟨(R Z295 u69 69),Z4114,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,(R u101 Z1941 101),(R u57 Z3116 57)⟩,⟨Z482,Z1209,Z2267,Z3524⟩,⟨Z644,(R Z1473 u157 157),Z2482,Z3919⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1837,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z338 7),Z4140,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1067,(R u120 Z2049 120),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z520,(R u57 Z1239 57),Z2340,Z3632⟩,⟨(R Z704 u94 94),Z1558,Z2606,Z3948⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z921,Z1869,(R u120 Z2909 120)⟩,⟨Z387,Z1112,Z2122,Z3325⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1341,Z2388,Z3689⟩,⟨(R Z754 u95 95),Z1606,(R u60 Z2656 60),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z184,Z4078,Z184,Z184⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z454,(R Z1151 u151 151),(R (R Z2195 u44 44) u171 171),Z3425⟩,⟨Z595,Z1423,Z2433,Z3823⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1787 u3 3) u33 33),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z306 7),Z4118,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z490,(R u120 Z1215 120),(R Z2274 u124 124),Z3550⟩,⟨Z682,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2486,Z3926⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R (R Z1844 u44 44) u164 164),Z2843⟩,⟨⟨(R u7 Z342 7),(R Z4147 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1085 30),(R u120 Z2054 120),(R u120 Z3299 120)⟩,⟨Z526,(R u57 Z1248 57),Z2359,Z3641⟩,⟨(R u7 Z714 7),Z1563,(R Z2616 u179 179),Z3952⟩⟩,⟨⟨⟨Z158,(R Z4059 u50 50),Z158,Z158⟩,Z932,(R u37 Z1880 37),(R u57 Z2920 57)⟩,⟨(R u1 Z398 1),(R Z1124 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3352⟩,⟨Z575,(R (R Z1362 u28 28) u155 155),Z2401,Z3701⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2676,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z189,Z4088,Z189,Z189⟩,Z969,(R u37 Z1908 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z461 u14 14),(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),Z3446⟩,⟨Z599,Z1431,Z2439,Z3866⟩,⟨Z798,(R (R Z1735 u33 33) u50 50),(R u37 Z2716 37),(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,Z1813,Z2817⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),Z3231⟩,⟨Z499,(R u120 Z1221 120),(R u101 Z2304 101),Z3604⟩,⟨Z689,(R u62 (R u30 Z1509 30) 62),(R u57 Z2506 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,Z1854,(R u120 Z2894 120)⟩,⟨⟨(R u71 Z361 71),(R Z4157 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1094 30),Z2059,Z3317⟩,⟨Z538,(R u57 Z1254 57),Z2373,Z3649⟩,⟨(R u7 Z723 7),Z1568,(R (R Z2641 u113 113) u123 123),Z3959⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4067,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z943 u3 3),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨(R u65 Z415 65),Z1129,(R Z2165 u105 105),Z3384⟩,⟨Z581,(R (R Z1366 u28 28) u155 155),Z2409,Z3756⟩,⟨Z778,Z1652,Z2683,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z285,Z4102,Z285,Z285⟩,Z982,(R u101 Z1932 101),(R u57 Z3012 57)⟩,⟨Z469,Z1182,Z2251,Z3475⟩,⟨Z626,(R Z1442 u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3900⟩,⟨Z802,Z1752,(R u101 Z2736 101),Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,(R Z889 u50 50),Z1819,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1056,Z2022,(R (R Z3235 u64 64) u191 191)⟩,⟨Z512,Z1225,Z2329,Z3610⟩,⟨(R Z699 u94 94),(R u62 (R u30 Z1518 30) 62),(R Z2590 u113 113),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z911,Z1865,(R u120 Z2904 120)⟩,⟨(R u71 Z367 71),Z1103,(R u57 Z2076 57),Z3321⟩,⟨Z547,Z1328,(R Z2381 u126 126),Z3665⟩,⟨(R u71 Z740 71),Z1574,(R Z2645 u123 123),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,Z948,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨Z440,(R u7 Z1145 7),Z2188,Z3390⟩,⟨Z591,(R (R Z1391 u89 89) u123 123),Z2418,Z3811⟩,⟨Z787,(R (R Z1656 u94 94) u95 95),(R u120 Z2692 120),Z3983⟩⟩,⟨⟨⟨Z290,Z4107,Z290,Z290⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1937 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z478,Z1194,Z2258,Z3501⟩,⟨Z632,(R Z1446 u124 124),Z2463,Z3908⟩,⟨Z811,Z1757,(R u62 Z2762 62),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4011 u50 50),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),Z1763,Z2786⟩,⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,Z1957,(R u57 Z3117 57)⟩,⟨Z483,Z1210,(R Z2270 u124 124),Z3545⟩,⟨(R Z647 u69 69),(R (R (R Z1494 u89 89) u94 94) u95 95),Z2483,Z3920⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z339 7),(R Z4141 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R u120 Z2051 120),(R (R Z3262 u95 95) u123 123)⟩,⟨Z522,(R u57 Z1242 57),(R u62 Z2341 62),Z3633⟩,⟨Z705,Z1559,Z2607,Z3949⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,Z922,Z1870,(R u120 Z2910 120)⟩,⟨(R u1 Z389 1),Z1114,Z2124,Z3327⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1353,Z2389,Z3690⟩,⟨Z758,(R u30 Z1608 30),Z2657,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z185,Z4080,Z185,Z185⟩,Z961,Z1905,(R (R (R u122 Z2998 122) u124 124) u126 126)⟩,⟨Z455,(R u71 Z1158 71),(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨Z596,Z1425,Z2434,Z3824⟩,⟨Z795,Z1712,(R u37 Z2710 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R (R Z1788 u3 3) u33 33),Z2798⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4119,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z491,(R u120 Z1217 120),(R Z2275 u124 124),Z3599⟩,⟨Z683,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2487,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1848,Z2845⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1087 30),Z2055,Z3300⟩,⟨Z529,(R u57 Z1250 57),Z2362,Z3644⟩,⟨(R u7 Z716 7),Z1564,(R Z2618 u179 179),Z3953⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z935,(R u37 Z1885 37),(R u57 Z2921 57)⟩,⟨(R u1 Z401 1),(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3353⟩,⟨Z576,(R (R Z1363 u28 28) u155 155),Z2404,Z3752⟩,⟨Z775,Z1649,Z2677,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z190,Z4090,Z190,Z190⟩,Z970,(R u37 Z1910 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z462 u14 14),(R u71 Z1171 71),(R Z2221 u123 123),Z3469⟩,⟨(R (R Z620 u5 5) u14 14),Z1432,Z2444,Z3868⟩,⟨Z799,Z1749,(R u37 Z2719 37),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1814,Z2821⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z500,Z1222,(R u101 Z2311 101),Z3606⟩,⟨Z691,(R u30 Z1511 30),(R (R Z2511 u33 33) u50 50),Z3940⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4044 u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1857,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1095,(R u57 Z2067 57),Z3318⟩,⟨Z540,Z1288,(R Z2376 u126 126),Z3651⟩,⟨(R u7 Z725 7),Z1569,(R (R Z2642 u113 113) u123 123),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4068,(R Z163 u3 3),(R Z163 u3 3)⟩,Z944,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨(R u65 Z418 65),(R u7 Z1135 7),Z2170,Z3385⟩,⟨Z582,(R (R Z1388 u89 89) u95 95),Z2412,Z3767⟩,⟨(R Z779 u14 14),(R (R Z1653 u94 94) u95 95),(R u120 Z2685 120),Z3980⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z3013 57)⟩,⟨Z472,Z1183,Z2253,Z3488⟩,⟨Z628,(R Z1443 u124 124),(R (R Z2459 u64 64) u176 176),Z3902⟩,⟨Z803,Z1753,(R u101 Z2742 101),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z891,Z1822,(R Z2831 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4134 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,Z2026,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z514 u3 3),(R u120 Z1226 120),Z2330,Z3611⟩,⟨(R Z701 u94 94),(R u30 (R Z1521 u14 14) 30),Z2594,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z914,Z1866,(R u120 Z2906 120)⟩,⟨(R u71 Z368 71),Z1105,(R u57 Z2080 57),Z3322⟩,⟨Z548,(R u122 Z1329 122),Z2382,Z3666⟩,⟨(R u71 Z742 71),Z1577,(R (R Z2646 u113 113) u123 123),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,Z950,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z443,(R u7 Z1146 7),(R (R Z2191 u44 44) u171 171),Z3413⟩,⟨Z592,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2424,Z3813⟩,⟨Z788,(R Z1657 u95 95),(R Z2697 u124 124),Z3984⟩⟩,⟨⟨⟨Z291,(R Z4108 u50 50),Z291,Z291⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1938 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z479,Z1199,Z2260,Z3503⟩,⟨Z635,Z1447,Z2464,Z3910⟩,⟨(R u1 Z814 1),Z1759,(R u62 Z2773 62),Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
