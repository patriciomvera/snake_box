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
private def s2479550 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1384489) (lf 6510256201) (lf 12214919222)) (node (lf 1187975) (lf 11879702701) (lf 1876069) (lf 13087637548)) (node (lf 7895918115861830975622) (lf 1423172670513905708) (lf 1957999) (lf 13893173320)) (node (lf 123705863938201) (lf 876623) (lf 140754603065566) (lf 123705863938201))) (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 6510321755) (lf 100065759117336)) (node (lf 11879456909) (lf 3959873587) (lf 131407143297191) (lf 13893009460)) (node (lf 1270064576834289691) (lf 141300197695665) (lf 16040730801) (lf 17046683727)) (node (lf 1351717) (lf 15906480325) (lf 3162383) (lf 1351717))) (node (node (lf 40134926016521) (lf 3984712917445207425036) (lf 1826911) (lf 12215091254)) (node (lf 10182981044251920580612) (lf 101167352037526) (lf 7047028777) (lf 139650191573046)) (node (lf 88521223348365) (lf 11953868503918762827780) (lf 811059) (lf 139653412798566)) (node (lf 125905692565667) (lf 15101206733) (lf 3309863) (lf 125905692565667))) (node (node (lf 95117487743109) (lf 4228243495) (lf 6510338141) (lf 102265856147496)) (node (lf 7822230218758660702340) (lf 864792845495894168) (lf 16040960235) (lf 116561118134336)) (node (lf 14966595743) (lf 127008023060679) (lf 1007675) (lf 14966595743)) (node (lf 10846928735012546469922) (lf 1761367) (lf 3293515) (lf 10846928735012546469922)))) (node (node (node (lf 1597573) (lf 468400752277356552) (lf 5704851481) (lf 1105999)) (node (lf 1302663) (lf 106114751766697) (lf 486444291670442020) (lf 116559775957036)) (node (lf 101715631349911) (lf 69823350956087) (lf 13503516619794991923246) (lf 125357748158536)) (node (lf 106113677861009) (lf 1794253) (lf 141304358772929) (lf 106113677861009))) (node (node (lf 13221568645) (lf 96218878664867) (lf 6241820749) (lf 109961363914776)) (node (lf 11879587985) (lf 29140413874196) (lf 127558852591782) (lf 125356405981236)) (node (lf 120409073885339) (lf 140750441873584) (lf 1153052362330144976) (lf 125358553464916)) (node (lf 29140078370853) (lf 15906480269) (lf 3326223) (lf 29140078370853))) (node (node (lf 92918464454789) (lf 95119232770189) (lf 69825364451415) (lf 13423050824)) (node (lf 99516339626131) (lf 101717107974313) (lf 15638257865) (lf 12482895930)) (node (lf 8117288054694580748428) (lf 125908377215173) (lf 1745077) (lf 8117288054694580748428)) (node (lf 99517145063557) (lf 14027399313) (lf 3178801) (lf 99517145063557))) (node (node (lf 95118293049477) (lf 16040468655) (lf 123710025212065) (lf 11274936360)) (node (lf 30238650343447) (lf 1532074) (lf 1941613) (lf 126456722931776)) (node (lf 1318945) (lf 1646665) (lf 8188166236) (lf 1318945)) (node (lf 100616656707747) (lf 122609976533143) (lf 3277151) (lf 100616656707747)))) (node (node (node (lf 1597587) (lf 101716168335497) (lf 598041) (lf 15033491552)) (node (lf 1695919) (lf 12953460909) (lf 1062977070777794724) (lf 126455380754476)) (node (lf 6789122479188201341064) (lf 69823216705583) (lf 16040911023) (lf 14228774996)) (node (lf 8264866511433774596240) (lf 1794243) (lf 3187075) (lf 8264866511433774596240))) (node (node (lf 13221798021) (lf 129205167038635) (lf 123709890928845) (lf 117657945423896)) (node (lf 1812127763) (lf 279253416822489110) (lf 7047274597) (lf 105565330604086)) (node (lf 120409073868947) (lf 1153027619828400288) (lf 1153052362061512880) (lf 125358687682646)) (node (lf 55528088969221) (lf 778319) (lf 3277079) (lf 55528088969221))) (node (node (lf 92919001391241) (lf 1062946280693907620) (lf 140202833862875) (lf 14362574934)) (node (lf 117108525703317) (lf 101717107875993) (lf 15638241449) (lf 123157785346106)) (node (lf 990879889489035404) (lf 8412670172896167502018) (lf 974935) (lf 990879889489035404)) (node (lf 125905692565637) (lf 12470404365078758055954) (lf 3227973) (lf 125905692565637))) (node (node (lf 918828891648401540) (lf 1071953480082866342) (lf 1153045214564941984) (lf 123156577386536)) (node (lf 100615582834835) (lf 4362559541) (lf 7315693613) (lf 1695939)) (node (lf 88521357631641) (lf 114912455598217) (lf 572024230805094494) (lf 88521357631641)) (node (lf 127005875314855) (lf 14430027926) (lf 3252619) (lf 127005875314855)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 14832853147) (lf 10470227992)) (node (lf 3288473609) (lf 11879653521) (lf 4353927054535982596134) (lf 105565196386356)) (node (lf 828750302635278472) (lf 1581121) (lf 16040960233) (lf 15034081376)) (node (lf 11208532131) (lf 14027432133) (lf 3285391) (lf 11208532131))) (node (node (lf 1368199) (lf 1053937981860438178) (lf 1008927827197329612) (lf 139648178307096)) (node (lf 10403111059) (lf 531458844581478422) (lf 7047274537) (lf 116560447045686)) (node (lf 88521223397517) (lf 55530505183301) (lf 974899) (lf 126458870415456)) (node (lf 95119098552483) (lf 1827023) (lf 3178785) (lf 95119098552483))) (node (node (lf 6198790635083801870468) (lf 1062946280693858444) (lf 140202699612375) (lf 17046929534)) (node (lf 99516339626117) (lf 106115288604825) (lf 1925227) (lf 13087801408)) (node (lf 4228112407) (lf 8412670172895966150788) (lf 8523800631) (lf 4228112407)) (node (lf 30239321546787) (lf 6241820741) (lf 3162443) (lf 30239321546787))) (node (node (lf 385055) (lf 35737416572945) (lf 6913040483) (lf 98967589650476)) (node (lf 118209782161559) (lf 4362510381) (lf 15906676909) (lf 15302418532)) (node (lf 123705863954585) (lf 1044949476249747592) (lf 572022031244836926) (lf 123705863954585)) (node (lf 6715398561535624495238) (lf 712789) (lf 1278087) (lf 6715398561535624495238))))) (node (node (node (node (lf 1106053) (lf 468400752277372964) (lf 794709) (lf 12483354682)) (node (lf 1302673) (lf 106114751783081) (lf 486445941139456068) (lf 109962706092076)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 69826438324327) (lf 116561655005256)) (node (lf 106113677893777) (lf 1486246157188972620) (lf 17114710238) (lf 106113677893777))) (node (node (lf 9463472261) (lf 1400875) (lf 6241869909) (lf 102264782405656)) (node (lf 14026940557) (lf 3691405347) (lf 130857454854342) (lf 116560312827956)) (node (lf 102815008792731) (lf 141300197695649) (lf 17248919785) (lf 17047347326)) (node (lf 24741763391523) (lf 13758931085) (lf 3211535) (lf 24741763391523))) (node (node (lf 40134926082057) (lf 97318390292645) (lf 69825498701915) (lf 12483526714)) (node (lf 86321931657363) (lf 101167352037526) (lf 15638257893) (lf 105565599039546)) (node (lf 121506840682645) (lf 117111747322053) (lf 549504032302579762) (lf 121506840682645)) (node (lf 99517413531813) (lf 14027432081) (lf 3326247) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 7449468967) (lf 53332690051105) (lf 105564391079976)) (node (lf 7822230220957683957892) (lf 1531963) (lf 15906726059) (lf 117660629778496)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 8523833435) (lf 10671579287)) (node (lf 10847144907794660253730) (lf 52232641470487) (lf 3342667) (lf 10847144907794660253730)))) (node (node (node (lf 1204359) (lf 92919941079177) (lf 696345) (lf 1695879)) (node (lf 1433735) (lf 97318390276241) (lf 486445941139210276) (lf 117659287601196)) (node (lf 101715094462601) (lf 69823350956079) (lf 16040943847) (lf 126457259802696)) (node (lf 123705863905425) (lf 1925325) (lf 17248821441) (lf 123705863905425))) (node (node (lf 11074117765) (lf 102816082665643) (lf 123709890978005) (lf 10201194520)) (node (lf 7674638256168252833928) (lf 101716973625493) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 102815008776339) (lf 140750441873568) (lf 1153052362330144944) (lf 126458065109076)) (node (lf 24741763391493) (lf 8707854109071898083468) (lf 3178773) (lf 24741763391493))) (node (node (lf 92919001325701) (lf 130303739125925) (lf 69825364418591) (lf 1278031)) (node (lf 117108525670547) (lf 101717107974297) (lf 15638257833) (lf 13893058618)) (node (lf 990879889489084564) (lf 117111478853765) (lf 15302557876) (lf 990879889489084564)) (node (lf 125906229469349) (lf 15101206673) (lf 3326269) (lf 125906229469349))) (node (node (lf 112710479093893) (lf 11745452199) (lf 141302345474209) (lf 13892911144)) (node (lf 47832447000599) (lf 1532058) (lf 7315742821) (lf 139650862661696)) (node (lf 35736342700049) (lf 40136939708425) (lf 2089087) (lf 35736342700049)) (node (lf 127004935774371) (lf 14899929286) (lf 3318163) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 128105521160359) (lf 6376104027) (lf 15301927012)) (node (lf 927837191354318982) (lf 11879686289) (lf 1892455) (lf 139649520484396)) (node (lf 720660063086346376) (lf 69823216705567) (lf 17114718383) (lf 14362001487)) (node (lf 8265006124671624741008) (lf 1925339) (lf 3195139) (lf 8265006124671624741008))) (node (node (lf 7231862348606289805445) (lf 102816082649251) (lf 123709890928797) (lf 123155503644696)) (node (lf 5570224147) (lf 531458844581576742) (lf 57731273498697) (lf 13087719478)) (node (lf 981871590655615122) (lf 1614019) (lf 1153051262549885104) (lf 126458199326806)) (node (lf 55528894341157) (lf 909391) (lf 3326231) (lf 55528894341157))) (node (node (lf 110511187435657) (lf 8707655931444491223180) (lf 140202833862871) (lf 15033663584)) (node (lf 99516071190661) (lf 106115288703145) (lf 128108474212521) (lf 125356808634426)) (node (lf 1302559) (lf 7822338331541218279556) (lf 974903) (lf 1302559)) (node (lf 125906229436549) (lf 1744981) (lf 3211591) (lf 125906229436549))) (node (node (lf 253969) (lf 1450033) (lf 9445746397716005126304) (lf 125355600674856)) (node (lf 118207768879251) (lf 532539) (lf 15906726117) (lf 14228676692)) (node (lf 106113677910173) (lf 1044949476249747652) (lf 572024230805094462) (lf 106113677910173)) (node (lf 100617059360931) (lf 122060220711062) (lf 3187075) (lf 100617059360931)))) (node (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 14967070875) (lf 92369177608216)) (node (lf 3288604689) (lf 12953460881) (lf 4353900032388126785574) (lf 13087703092)) (node (lf 828750302635262088) (lf 4362592305) (lf 17248936173) (lf 15301640271)) (node (lf 11476967587) (lf 14832771277) (lf 3326211) (lf 11476967587))) (node (node (lf 1630343) (lf 1053944579064430763) (lf 1008927827197329564) (lf 11275567144)) (node (lf 84672462880915) (lf 101167352037526) (lf 57731273269289) (lf 123157516910646)) (node (lf 121506840682651) (lf 55531042054213) (lf 1007715) (lf 139653010145376)) (node (lf 99517145063587) (lf 1958095) (lf 3277089) (lf 99517145063587))) (node (node (lf 7379382255801213173892) (lf 4228259887) (lf 9371954918371161129118) (lf 94569274638376)) (node (lf 117108525670533) (lf 864792845495992488) (lf 7449976939) (lf 109964048269376)) (node (lf 6375596055) (lf 1630279) (lf 7986798647) (lf 6375596055)) (node (lf 30239724216359) (lf 51132995510293) (lf 3195211) (lf 30239724216359))) (node (node (lf 647199) (lf 11215841098488869093392) (lf 7181475939) (lf 100067101294636)) (node (lf 118209782145171) (lf 532533) (lf 15906480301) (lf 15436636262)) (node (lf 123708011454623) (lf 1044949476249731208) (lf 140754603065566) (lf 123708011454623)) (node (lf 8486285992611741450374) (lf 794711) (lf 11275395112) (lf 8486285992611741450374))))) (node (node (node (node (lf 1204357) (lf 468396903785332744) (lf 6510256153) (lf 12886007872)) (node (lf 1433745) (lf 11879702697) (lf 486445941139456036) (lf 11543371820)) (node (lf 1253401) (lf 69823350956091) (lf 69826438324271) (lf 117661166649416)) (node (lf 123705863938193) (lf 1695949) (lf 17249067233) (lf 123705863938193))) (node (node (lf 10000343173) (lf 10994736874783114616866) (lf 6510321749) (lf 105563317338136)) (node (lf 10805715081) (lf 3691405331) (lf 130857454854310) (lf 117659824472116)) (node (lf 120407194837147) (lf 141300197630113) (lf 15906709681) (lf 117661971955796)) (node (lf 55528088969251) (lf 15906611405) (lf 3244303) (lf 55528088969251))) (node (node (lf 9740205143287027277828) (lf 97318390292621) (lf 69825498701911) (lf 12886179904)) (node (lf 99516071190675) (lf 12282282134) (lf 128108608659657) (lf 13087752250)) (node (lf 121506572181645) (lf 125907840344261) (lf 1876181) (lf 121506572181645)) (node (lf 95119098552453) (lf 15101206729) (lf 3195179) (lf 95119098552453))) (node (node (lf 112710479126669) (lf 7449600047) (lf 436900847076114464) (lf 13087604776)) (node (lf 1237015) (lf 4501284809600976371738) (lf 16040943787) (lf 123158187999296)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 8523833403) (lf 14966579355)) (node (lf 10847144912193109418018) (lf 47834326425623) (lf 3277139) (lf 10847144912193109418018)))) (node (node (node (lf 1335431) (lf 128104447402149) (lf 794697) (lf 14228185172)) (node (lf 1433759) (lf 11879686313) (lf 15638241445) (lf 123156845821996)) (node (lf 88520954912905) (lf 34638576148527) (lf 17114718443) (lf 139651399532616)) (node (lf 123708011454617) (lf 1794255) (lf 141304291655872) (lf 123708011454617))) (node (node (lf 13221601413) (lf 102815948431523) (lf 123709890977949) (lf 13892780056)) (node (lf 1204243) (lf 101167217803412) (lf 130857387475110) (lf 139650057355316)) (node (lf 120407194820755) (lf 140750441808032) (lf 1071986469257216176) (lf 139652204838996)) (node (lf 55528357437477) (lf 1695823) (lf 3195157) (lf 55528357437477))) (node (node (lf 110511187370117) (lf 130303739125901) (lf 105784551419033653416149022) (lf 1695900)) (node (lf 86321931657349) (lf 106115288719529) (lf 128108608430249) (lf 116560715481146)) (node (lf 990879889489084556) (lf 125907571875973) (lf 1040503) (lf 990879889489084556)) (node (lf 125905424130181) (lf 5839167571) (lf 3350935) (lf 125905424130181))) (node (node (lf 112711552966797) (lf 16040452267) (lf 1153045214564942032) (lf 116559507521576)) (node (lf 10256777031044749778962) (lf 12550750362) (lf 59930565189677) (lf 13423370312)) (node (lf 10625612834976808763408) (lf 114912455614661) (lf 69827243663455) (lf 10625612834976808763408)) (node (lf 100617059377319) (lf 122060220711062) (lf 3211631) (lf 100617059377319)))) (node (node (node (lf 873787397950718084) (lf 97318121808009) (lf 6376087579) (lf 15436144742)) (node (lf 1187857) (lf 106114751733905) (lf 61029808365607) (lf 100067638165556)) (node (lf 828750302635278484) (lf 69823216672815) (lf 140203773485287) (lf 14362992726)) (node (lf 2617548835) (lf 1053962173398220994) (lf 3227907) (lf 2617548835))) (node (node (lf 1122439) (lf 129205167055019) (lf 123709890863261) (lf 125354526933016)) (node (lf 3025491222364862709779) (lf 531458844581576726) (lf 57731273498665) (lf 109963377180726)) (node (lf 981886983952621714) (lf 1630403) (lf 1007735) (lf 139652339056726)) (node (lf 55528894275589) (lf 1712335) (lf 3244315) (lf 55528894275589))) (node (node (lf 110512261177481) (lf 1062946280693907596) (lf 123710025162911) (lf 15302099044)) (node (lf 117108257235077) (lf 106115288703129) (lf 15638012073) (lf 126456320278586)) (node (lf 4228128799) (lf 8412634141899923931268) (lf 8523800679) (lf 4228128799)) (node (lf 8412526037914533249156) (lf 5704933397) (lf 3227975) (lf 8412526037914533249156))) (node (node (lf 385041) (lf 26941189365801) (lf 1153045214564843680) (lf 126455112319016)) (node (lf 100615985504407) (lf 483381) (lf 15906726061) (lf 14362894422)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 572024230804963390) (lf 123705863954589)) (node (lf 127005875298467) (lf 122060220711062) (lf 3219847) (lf 127005875298467)))) (node (node (node (lf 4630585349) (lf 8560118005452542083208) (lf 122060556427418) (lf 94568200896536)) (node (lf 9731940489) (lf 3691421747) (lf 4353927054535982366758) (lf 109963242962996)) (node (lf 1269787) (lf 35738289045536) (lf 16040960209) (lf 15302516836)) (node (lf 11476983971) (lf 15906513101) (lf 3350935) (lf 11476983971))) (node (node (lf 1122313) (lf 1053944579064422562) (lf 995415378645057692) (lf 11544002604)) (node (lf 1220629) (lf 12349530278) (lf 7047258185) (lf 125356540198966)) (node (lf 86322065875085) (lf 55530236715013) (lf 1007667) (lf 126459138850916)) (node (lf 125905424130211) (lf 1712209) (lf 3178789) (lf 125905424130211))) (node (node (lf 7379454313395251101828) (lf 7449485359) (lf 9371954918370892693662) (lf 98967321215016)) (node (lf 117110136348821) (lf 864792845495992472) (lf 7449960547) (lf 12885549120)) (node (lf 10805829787) (lf 56630687899719) (lf 7986667575) (lf 10805829787)) (node (lf 56628003282983) (lf 14832803989) (lf 3244363) (lf 56628003282983))) (node (node (lf 647215) (lf 97318524526761) (lf 6778806307) (lf 102266124582956)) (node (lf 118209782210711) (lf 532525) (lf 130307497500845) (lf 17047249022)) (node (lf 88521223381137) (lf 647245) (lf 17181958382) (lf 88521223381137)) (node (lf 8486322024707362447494) (lf 712777) (lf 11543830572) (lf 8486322024707362447494))))) (node (node (node (node (lf 1335429) (lf 468400752277372936) (lf 696393) (lf 13422878792)) (node (lf 1695889) (lf 12953460911) (lf 468429893160960036) (lf 13892943916)) (node (lf 88520954929289) (lf 35738356211759) (lf 69826438291503) (lf 123158724870216)) (node (lf 123708011454621) (lf 1679555) (lf 17249067201) (lf 123708011454621))) (node (node (lf 11074084997) (lf 10994736881380318601250) (lf 6510321741) (lf 13087473688)) (node (lf 14026940553) (lf 1482805) (lf 1071984270166769830) (lf 123157382692916)) (node (lf 102814874558611) (lf 106115221553312) (lf 17248886961) (lf 123159530176596)) (node (lf 55528894275619) (lf 14832738445) (lf 3260687) (lf 55528894275619))) (node (node (lf 84122371432581) (lf 130304007577771) (lf 69825498701855) (lf 1597596)) (node (lf 117108257235091) (lf 106115288719541) (lf 128108608659625) (lf 109963645616186)) (node (lf 720662262378037388) (lf 112713432342661) (lf 1876149) (lf 720662262378037388)) (node (lf 125905692598437) (lf 123709085524113) (lf 3309867) (lf 125905692598437))) (node (node (lf 112711552868493) (lf 11879702699) (lf 123710025212113) (lf 109962437656616)) (node (lf 30238247673875) (lf 12550750362) (lf 130857723322538) (lf 125357211287616)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 893021) (lf 14966579351)) (node (lf 96218610196643) (lf 52232641372183) (lf 3342675) (lf 96218610196643)))) (node (node (node (lf 1335443) (lf 101716705222823) (lf 794649) (lf 14362402902)) (node (lf 1695903) (lf 106114751766673) (lf 130307497435301) (lf 125355869110316)) (node (lf 101715631349897) (lf 69823216705591) (lf 17114718439) (lf 14227767375)) (node (lf 123708011454609) (lf 1925327) (lf 3162371) (lf 123708011454609))) (node (node (lf 11074183301) (lf 129204227498147) (lf 121510733455517) (lf 116558433779736)) (node (lf 1543675923) (lf 1499191) (lf 1908841) (lf 102266795671606)) (node (lf 120409073901723) (lf 1153027619828400288) (lf 1153052362329948336) (lf 123159664394326)) (node (lf 55528894308389) (lf 647239) (lf 3211543) (lf 55528894308389))) (node (node (lf 110512261111941) (lf 792728653582860428) (lf 123710025195735) (lf 14228357204)) (node (lf 99516339658901) (lf 106115288719513) (lf 15638241481) (lf 117660227125306)) (node (lf 990878240020267148) (lf 117111747289221) (lf 974951) (lf 990878240020267148)) (node (lf 99517413499013) (lf 5704933395) (lf 3178821) (lf 99517413499013))) (node (node (lf 918820095555379332) (lf 16040452263) (lf 1013431976714698912) (lf 117659019165736)) (node (lf 87421443301523) (lf 12550750362) (lf 7315693645) (lf 1597519)) (node (lf 10625756950164884619280) (lf 110514274869385) (lf 69826438225983) (lf 10625756950164884619280)) (node (lf 127005338443943) (lf 14899929238) (lf 3285391) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 14967087323) (lf 17046757502)) (node (lf 2214731785) (lf 12953460905) (lf 4353927054535982596166) (lf 102266661453876)) (node (lf 828746454143238280) (lf 69823216672799) (lf 9372022478413690945710) (lf 15033172047)) (node (lf 3615787041520735256611) (lf 6241755205) (lf 3252619) (lf 3615787041520735256611))) (node (node (lf 1237127) (lf 129205167022243) (lf 121510330736797) (lf 126454038577176)) (node (lf 10403094675) (lf 531454995955236886) (lf 7047274569) (lf 13893025846)) (node (lf 88521223397525) (lf 1613893) (lf 974947) (lf 125359358771296)) (node (lf 88255274378863047984037892) (lf 1695943) (lf 3277083) (lf 88255274378863047984037892))) (node (node (lf 110512261243017) (lf 1062944631225090188) (lf 140202833862815) (lf 15436316774)) (node (lf 117110136316053) (lf 101716973658265) (lf 1049465172316979368) (lf 139650460008506)) (node (lf 6375612447) (lf 8412670170696942895236) (lf 8523800663) (lf 6375612447)) (node (lf 1368103) (lf 51132995625029) (lf 3342663) (lf 1368103))) (node (node (lf 647185) (lf 26941055115281) (lf 1153045214430625952) (lf 139649252048936)) (node (lf 118208171548823) (lf 483373) (lf 130307900350637) (lf 15033983072)) (node (lf 106113677910169) (lf 1044945627757707400) (lf 572024230268092478) (lf 106113677910169)) (node (lf 127005875364007) (lf 6510272597) (lf 10201653272) (lf 127005875364007)))) (node (node (node (lf 2483200005) (lf 8560118009301034123400) (lf 1810525) (lf 98966247473176)) (node (lf 10805715085) (lf 3557187603) (lf 4353927053985891008550) (lf 12080242740)) (node (lf 1270064574955216914) (lf 106115288670369) (lf 16040960177) (lf 15436734566)) (node (lf 93469629776035) (lf 14832738501) (lf 3227913) (lf 93469629776035))) (node (node (lf 40134925950981) (lf 1417261) (lf 1008927826794610844) (lf 12080873524)) (node (lf 29138736029715) (lf 12349530262) (lf 7047258153) (lf 126456051843126)) (node (lf 121506572230805) (lf 55531042021381) (lf 811091) (lf 139653278580836)) (node (lf 99517413499043) (lf 14027432137) (lf 3211559) (lf 99517413499043))) (node (node (lf 1155085) (lf 7449468971) (lf 1843297) (lf 100066832859176)) (node (lf 7822122132367603810436) (lf 833265998702641304) (lf 7449960491) (lf 13893107776)) (node (lf 10805829783) (lf 1468220762757857351) (lf 1040507) (lf 10805829783)) (node (lf 56628540153895) (lf 120960574849172) (lf 3260747) (lf 56628540153895))) (node (node (lf 1216014783430770704) (lf 106114751783085) (lf 6913024035) (lf 105564659515436)) (node (lf 6715326495144419672198) (lf 434221) (lf 1067481769849749676) (lf 13422420040)) (node (lf 106113677893785) (lf 745551) (lf 17181958366) (lf 106113677893785)) (node (lf 8486322024707295297670) (lf 712729) (lf 12080701492) (lf 8486322024707295297670))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e39283fb0e4d 0x1d161fd840f0c61 0x1d1e39783fd0e0d 0x1d1c1fd840d0e09) (w 0x12642a082b28e8f 0x144c2be474983be 0x1d360c3832c8e97 0x166e000859d0b35)) (q (w 0xe0c2ca85f10bb9 0x165c2ca474f8002 0x168a2cbc0010b2b 0x403f85930bea) (w 0x1d4e0d684848ea3 0x18c12c475588f2 0x9540cd823c8eaf 0x156c3a4475984b2))) (q (q (w 0x1d6e0ef82b28e93 0x1d760bd818f0125 0x7fa3afc2910659 0x3bc05d41ff833a) (w 0x1d8603180aa81df 0x167603f859d0b51 0xada2d4c41f0ad1 0x1d8e2ad84990a82)) (q (w 0x1b6a3b2c12305d5 0xffc382476785fa 0x10d421683948ed3 0x1db60ef84988ed7) (w 0x3fa3b7c4410ae1 0x176a07fc1630172 0x1fc1c185a30bea 0x1dce18785748ee3)))) (q (q (q (w 0x198a3bac1650265 0x4623bbc2d505ae 0x63439b4779831a 0x180c00a477b8dce) (w 0x1c4404946038d8a 0xf141bc46c58c1a 0x1bce37980148efb 0x86c16b828d0cf1)) (q (w 0x17d42e2477f843a 0x1e0606381168b8b 0x1e0e0e384d30435 0x1e1614682970cfd) (w 0xa240e182d3042d 0xf142c585328f0f 0x1e2e27c82910f13 0xde41bb839906b1))) (q (q (w 0x1e3e14180928f1b 0x1e461da83b706f1 0x1e4e14181ed043d 0xaea3cac1e90575) (w 0xea4037479783da 0xaa2037c24f04a2 0xcd41bb43a9853a 0x1e6e00a87998666)) (q (w 0x1e7623c84b1090d 0xfc20f3c1e70435 0xa34110479f86c2 0xc242b947a18386) (w 0x1e960de821c8f47 0x8823d3c1ed0125 0x11da3d4c21f0332 0x8ac17447ab878a))))) (q (q (q (q (w 0x8ce11982e88f5b 0x15d23d7c15d05d5 0x60408947b1888a 0x1ed611682ee8f67) (w 0x1baa3dbc1230125 0x114c2bf47b9861e 0x1ef61e2846e8f77 0x5323dfc2fd0d19)) (q (w 0x176c1c147c1849a 0x1f1609380ba8f87 0x1eda3e3c58b065d 0x1d9404947b78456) (w 0xc3c15a47c98f5a 0x60437247cb8ab2 0x18c3e447cd82fe 0x14e429e85748f9f))) (q (q (w 0x15e429a85768fa3 0x59420d845a8aef 0x136c26e84828af3 0x26404b831c89bb) (w 0xbac20d85828fa7 0x1f5e23c84848fab 0xe0a3ecc0f90f3d 0x24a2c8c5910bb2)) (q (w 0x24a134c0a904d2 0xdda2ecc29b050e 0x24a3edc04d0696 0x3d40494285850a) (w 0x1f7e22b85808fbb 0x143c29887e18bb2 0x1f9607b83ee8fc7 0x3042c785f30b55)))) (q (q (q (w 0x106409945ab8002 0x138c1ca47e7816e 0x12ec10247e9874a 0x77c10147eb83be) (w 0x156c3ad47ed896a 0xd8426284a88eb7 0x1fc607c82c08fdf 0x1fce135819d0479)) (q (w 0xc360ed830d0565 0x126a3fac06d04b1 0x16642ef47f783ae 0x7a415e45998706) (w 0x85e08382168bbf 0x3e43fcc2d1057d 0x1ff62a787408ff7 0x80a3ffc0f9057d))) (q (q (w 0x3e41f8480183ae 0x201623c84829007 0x1b022eec5dd0705 0xc0c3ad48078aa6) (w 0x7c415e48098542 0x2036133823a9017 0x1fa407c479092d 0x9fc04945a38b46)) (q (w 0x48c1734811851e 0x201619d880485cf 0x1d42409c1af0751 0x128a3a8c0e901ce) (w 0xa7415b481586c2 0x20660eb82c4902f 0xe0a40dc5470e7d 0xbec37545e38bc6)))))) (q (q (q (q (q (w 0x207e16982ac903b 0x294012810d00b5 0x436166879680b7 0x167a3cbc50f0945) (w 0x15c10f459f8be2 0x17462f885d0843f 0x163e2f9858f0001 0x1f3c410c17d02a1)) (q (w 0x18c41047cf8f92 0x208e2af85749043 0x20960f785110949 0x67a413c1270295) (w 0x8b41274829845a 0x139411c482b8372 0x39422083ee905b 0x10fc1c4843a905f))) (q (q (w 0xe1c1c884388877 0xeec1da8530887f 0x20ce02880aa9063 0x114c22b860f0125) (w 0x20d61fc84750772 0x1e3a41bc0f907dd 0xcd41b94295852a 0x1dac31d478f8666)) (q (w 0x119c2c048398cca 0xcb409185d89077 0x1764297483d85d6 0x119e2c4846708ae) (w 0x143c2c4883b0fc5 0xe401d84aa8fc7 0x6cc0d486728957 0x1f8c1db87968367)))) (q (q (q (w 0x12ae28784c90956 0x1f8e1dd83b90b01 0xdca41dc5890f75 0x1ff241fc39f0736) (w 0x105c1f547fd8a9a 0xd8441f84391083 0x5fc0c6843a9087 0xe942708394908b)) (q (w 0xaf2423c5310a66 0x3d43d3484983da 0x12423d3c2bf057a 0x100c372484b838e) (w 0x213e11882e8909b 0x1b64322842d072a 0x213432284350dbe 0xbd436182ff0cfe))) (q (q (w 0x214e0d782a890a3 0x1b0a42ac41905d5 0x10b41ca82f5109e 0x1b7c36c884d086a) (w 0x215e1fc86e2909b 0x1d7442cc5130b01 0x13d4297446988d2 0x61c23a475d8a1a)) (q (w 0x216e1e283b90c9a 0x1d743b5883b0ca1 0x20d23aec291078a 0x20404585f7108a) (w 0x1bd241ac40b07a6 0x11a43ae847508a6 0x11a61fc8835078a 0x196c34781af0fad))))) (q (q (q (q (w 0x12bc26a84cf09d2 0x1a1c34088470a5e 0x10b43b5850d0fc2 0xf1434385fd0d02) (w 0x12ae25586910c7a 0x1d76264850f0a61 0xd42fc87b30bed 0x216c234476b806e)) (q (w 0x162c25583c50b16 0xea41ea854288d3 0x1a4434781af08f2 0x135426484cf0cb6) (w 0x105c22a85d9108e 0x1a2c30e884508ea 0x153414e83f90816 0x17f4343867b0abe))) (q (q (w 0x162c1e986930d02 0xd621eac469078a 0x1e2c2a543598666 0x11a615383d309aa) (w 0x2ac1d380630879 0x12ae3c78846887b 0xa442c588450659 0x1e3e27d852e8f17)) (q (w 0x162c15382df0651 0xf54234878b0522 0x18c0a343d587a6 0x1ece14e82b288d3) (w 0xa5c3f0c2d9064d 0x1d8241dc845106b 0xe3421c47618792 0x1edc12a4847870a)))) (q (q (q (w 0x10e41d381470f6f 0x216e423843b10aa 0x100c42ec3f90e5d 0x218614e875a90bf) (w 0xbd435786610daa 0x210e264884290c7 0x215442d83a50871 0x3343da801490b7)) (q (w 0x10ec42d80c3027e 0x100c368485b887e 0x1d8442d886585ea 0xf4c42282910876) (w 0x96427c861290cf 0x5141d481a1035e 0x18042fd8113017a 0x10ec1488867006e))) (q (q (w 0xf4c1ea883b108a 0x219e201868c9077 0x1b4241dc3d51076 0x100c35d873b061e) (w 0x161c42f884310c6 0x2114148832d10b6 0xd4029805707a6 0x1a3a41dc3d51076)) (q (w 0x1d942ec4843835e 0xf5441d886690b7 0x100c20586329077 0x201e2a6880690c7) (w 0x219e14881830ec1 0x218a434c22b05d9 0x126a1eac3d51076 0x17bc2d3483b87ce))))))) (q (q (q (q (q (q (w 0x17be07281148b4f 0x190a1f9c36107e5 0xd43bc486b85ea 0x102c30c4779806e) (w 0xbfc1ea885090db 0x214627c884a87ab 0x16e2437c5010949 0x1fc0b685a10be6)) (q (w 0x168620386da82db 0x7640cb45f387aa 0x101c2018706832f 0x21ce1f8860e90e3) (w 0x12421eac3d510e1 0xbd4357487589f2 0x21e62c3832c90ef 0xa4443dc58b0659))) (q (q (w 0x1e2e1e9878a90fb 0xf5243fc58b0e99 0x21f23c5c5f30f16 0x17cc4368881830e) (w 0xbaa2f9c78b07aa 0x216c43d478b8266 0xf5434381870bfa 0xf5617f85f30cfe)) (q (w 0x19f2233c4670b01 0x17cc1ea888385ea 0xbfc2f9863d05fe 0xe6c013843c87ab) (w 0x49c21c8259002a 0x18c11687e90276 0xba417588550526 0x10f6423843f0f92)))) (q (q (q (w 0x10f421fc2f50d85 0x5221ec60507a6 0x161c3a545f3845a 0x211e16783268fd3) (w 0x1f344234885908a 0xf5421e840310c6 0x46a21ec43d0522 0xe415d484780ae)) (q (w 0x3e41f64887806e 0x10f4440884c9113 0x1f1a426c645087b 0xf4c21d8845059e) (w 0xdc01c82c48f8f 0x1f1e3e3886c908b 0x22061d283a704a9 0x18c2445c0fd057d))) (q (q (w 0x1f1a446c3f90816 0xf5421e884d0522 0x1f1e167832a887b 0x4ec17a82eb0cf9) (w 0x216c33e484d865a 0x213434385fd05ea 0x216e1e98884909b 0x216c442c40b0c39)) (q (w 0x223e07a82be90b7 0x17f434383210bb2 0x18f4442885b109a 0xbfc1ea843d0cfe) (w 0x176c2fa85ec8643 0x16d21eac3830a12 0x47e08f80010b2a 0x3ba21ec0530ec1))))) (q (q (q (q (w 0x24c00a81230186 0x944034822b045a 0x165612c806304b2 0xe5409487c105d9) (w 0x17ca2dac4fb09ea 0x208412a80c3019a 0x1edc0a645db80c6 0x17cc12482e88be7)) (q (w 0xba22cac5950bb6 0x16d42ca45db845a 0x5c43d680928b2b 0xa0404945b582fa) (w 0x91417445f38526 0x11cc29085808ec3 0x49c175452188ae 0x53409185f28f6f))) (q (q (w 0xc842ca86448f83 0x208630286df0db2 0x213624285410551 0x191430286df0b69) (w 0xafa2dac43f1042 0x157c2b4482181f6 0x2246205862490b7 0x150424245b58b6a)) (q (w 0x225627d82549127 0x18142da87610f81 0x191421f86df0642 0x10fc05487c88ec3) (w 0x1d842da86050dbe 0xcec24540a98c8a 0x165420186f68b6b 0x10942b445958642)))) (q (q (q (w 0x8be11782508ec3 0x8122cac59510c9 0x162c2ca47c183be 0x1c622cac0a9065a) (w 0x162c23948658806 0x16541da83b910ca 0x1d822cac0a90642 0x165443148658abe)) (q (w 0x165443d80a88b2b 0x62c980008b2b 0x1eaa138c1ef04e1 0x169c03f45938b16) (w 0x19242c986528b4f 0x2a41908403080e 0x11e424c40a98b2a 0x3fe01b80fe8b2b))) (q (q (w 0x1f9a2bcc3b90af1 0xd402d47e7827e 0x20b6136882c80b7 0x145a1b2c33506c9) (w 0xcd41b145178776 0xd9e19a836686c7 0xd5a22ec3b908b9 0xccc1aa43578666)) (q (w 0xd46199835086ab 0x1d0a22dc3b908b5 0xe40fc474390be 0x7ee01c81fa83f3) (w 0x7fa0fec03903f9 0xdc08141ff84d6 0x40601b81008207 0x17202cc03500b1)))))) (q (q (q (q (q (w 0xccc1a9405d806a 0x9a61dd826886a7 0x1132412c4cb1049 0xecc284444d8762) (w 0x1e4e16687928a13 0x1f5a3e5c2a10f95 0x6342c947d78962 0x131e263884a8b27)) (q (w 0x1d5241cc66b1071 0x1e643c64755896a 0xf561d983d48f1b 0x1e9a255c8310955) (w 0x169403f479985a2 0xe0e2f0838280ff 0xf422d2c5e507a1 0x17d42d643d18bce))) (q (q (w 0x62fa80008b5b 0x17522f0c5f50f85 0x17ac1c145d58be2 0x16ce2e685b28707) (w 0x172a2e1c5cd0b85 0xccc00a45cb8b9a 0xe1e1c380148667 0x5219ac3350029)) (q (w 0x1bbc00a43918722 0x179637880148b9b 0x522f3c6ed0029 0x199400a45eb8d02) (w 0x17d637e80148be3 0x52332c6f90029 0x1bec00a46478c8e 0x1bb637a80148d03)))) (q (q (q (w 0x5234dc69b0029 0x1acc00a46d98db2 0x189e31380148d67 0xe5200ac6f70029) (w 0x241ca40118022 0x4e00983948013 0x17921afc3af06bd 0xedc1b243958c16)) (q (w 0xd8e1db836286cb 0x7fa1b3c3b706cd 0xec19a40398072 0xcd630485cc83ff) (w 0x17aa2e6c6070bcd 0x17ec2f845e58bfa 0x17ae30b85f48bcf 0x191a2f8c6130cc9))) (q (q (w 0x185434045f58bf2 0x17ee30786ec8bf3 0x1a6a2fec60d0de5 0x181436c46098bfe) (w 0x184e30086b28c1b 0x52313c5f70c4d 0x161c41e40158c22 0x8c4008860c8c8f)) (q (w 0x8c400486df045a 0x240ea46658dbe 0x93c27a84f90026 0x13bc0db468184aa) (w 0x163c2cb85bd0bba 0x8b41ca8092836f 0x442fe45bd8456 0x8b411880090d37))))) (q (q (q (q (w 0x4c41c846b38e22 0x1bb614e82b48db3 0x24a377c41905dd 0x11f42a142e785ce) (w 0x178c2cc85a50b36 0xb9a2d2c443088a 0xbaa378c27f051e 0xf2405546f38252)) (q (w 0x104431843c980a6 0x1da431446f587fa 0xfec38a46f58dea 0x1be6207873a8def) (w 0x1bee35d840f0c41 0x1bf631383ff0bf5 0x1da6380840d0e31 0x18b237bc6f70e31))) (q (q (w 0x423d3c719081e 0xa243f047c3909e 0xc9c44788108fc3 0x7a40cf483d859e) (w 0x40a425c22d0372 0xaca081c1630172 0x68c102485f8ab2 0x4c34d41a383b2)) (q (w 0x4c00885f48d37 0x4c0088602912f 0x4400985e49133 0x227607f83ee9137) (w 0x4c00880090c19 0x440048608913f 0x2444d48a18026 0x110c22387709137)))) (q (q (q (w 0x226600488989147 0x77c25a84790935 0x155c3d848a58ab6 0x2400886128f63) (w 0x2282453c6b70026 0x12d424248a18d42 0x6a442148a988f2 0x225e00488969087)) (q (w 0x1a6a44fc6df113d 0xc4c2ba469b8012 0x4c00885e68627 0x73c15648ab8012) (w 0x22ae33588aa915b 0x22be1d983b10ae1 0x15d2058c0b1023d 0xc4a08fc15502ae))) (q (q (w 0x2c20aac56502b6 0x9cc10140b1882a 0x32406c862682af 0x80c00d82068627) (w 0x22c60d284848037 0x168a459c1af1099 0x1a6a18bc317062a 0xb1c15e469b8e22)) (q (w 0x22de03683aa916b 0x160245cc0690065 0xb1c19548bb88a6 0xcb429085d8917b) (w 0x22fe38d87708a43 0x52458c47d1161 0x230632980c901b2 0x222e193888b1021)))))))) (q (q (q (q (q (q (q (w 0xb92461c4110e05 0xc3c2b948c5861e 0x232617986e0918f 0x23242c5840f0e4d) (w 0xbd434c48cb8816 0xbd435148cd85e6 0x23461798624919f 0x18d2462c2a11189)) (q (w 0x162c43148d38a8e 0xbd430f48d591a2 0x232c46a862e91af 0x1b3420586229197) (w 0x2a2465c8cb11ab 0x151c45f48d98522 0x177423e8596917f 0x80c0eb82bc91b7))) (q (q (w 0x237e286857a91bb 0xc32470c5470ca9 0x11ec241430d8542 0x239612e83d491c7) (w 0x239e131825d0405 0x17f21e7c3cf0a85 0x2322474c0d90192 0x1d7c34448eb8816)) (q (w 0xaac12c48ed85ee 0x17142f6850891df 0x102c47688ea8a13 0x1d7c30e45c59196) (w 0x232c2e288d105ee 0xbd43af86788b8b 0x11ec3a945ed85ee 0x17162e288d49197)))) (q (q (q (w 0x17e245dc5851175 0x1e5a468c6570192 0xd84397479786c2 0x1eac38648d58e0e) (w 0x1c40a847ab8e76 0x23b617a86a891d7 0x23c632080d90c25 0x234632b80d911a1)) (q (w 0x1d4a479c26f03f1 0xa4419848f589e2 0x155c222857091ef 0xc242ac857491f3) (w 0x81a47ec55f11f7 0xf0c3c748ff83be 0x3ac15c478f8526 0xa8c15280009203))) (q (q (w 0x232e27688ca9207 0xaf415f81f70fb9 0xf141bd47dd859e 0xd7c2ea85dc920b) (w 0xa7418482b48bab 0xa1614c8284920f 0x8e6135819d0471 0xd7a14cc3bf0755)) (q (w 0x1a5a1dfc0010ba6 0x242e17d890985e6 0x22a2486c5610d5d 0x3941f648a9835e) (w 0x244619b8482921f 0x8f2489c53b0ad1 0x1a412c824f09c6 0x6bc2454915838a))))) (q (q (q (q (w 0x24664898482922f 0x156425481d70f65 0xc242ac87b29237 0x3941ad83f0923b) (w 0x14aa48fc2b70936 0x16142bd4921851a 0x15141d183529247 0x71c2638259005a)) (q (w 0x23cc40a492589f2 0xe9c03847ef8fde 0x15f21d3c14b028e 0x157c3d149278b0e) (w 0x24a60b980928f47 0x1292495c28d0fe9 0xb4c10c492d8a16 0x142c40a492f852e))) (q (q (w 0x24a60c189289263 0x24ce08d815f022d 0x24d616880f50231 0x163e2c785cf0681) (w 0xb0a2e7c50f124d 0x11ec46d42c381ea 0xa7c05f82a891b7 0xee41fa40bf835e)) (q (w 0x193444b429f876e 0x225e01483588c9b 0x249e08a80250231 0xb0208cc05d0231) (w 0x58c080493783ea 0x15602a82208203 0xdca49cc0570441 0xe141da83b7112e)))) (q (q (q (w 0x168c22385749277 0xd6249ec559062e 0x141c2b943598742 0x4022aac5550616) (w 0xbdc33c41018172 0x714110493f85ea 0x250e2af85709283 0x187c4a2c2fb0c49)) (q (w 0xce419e874e928f 0x252e093814e9293 0xca419582831251 0xd8e01d83628507) (w 0x253606d80cb0c11 0x175622284430ba9 0x2ac1d5813b0265 0x9c121824b05d6))) (q (q (w 0x92e03080050062 0x1c8c00980110bd5 0x254611882ee929f 0x253a4a9c19d03f5) (w 0x17aa4a7c7230012 0x5440a58069024e 0x7060e0822e92ab 0xd9a117c03b06c9)) (q (w 0x1b2c44c43658076 0x2266343889a86cf 0x23a2189c0cf0625 0x1324498489b81ba) (w 0x24c649d879091d3 0x702259c4b31009 0x13143f741c189ee 0x201627d892a8fdf)))))) (q (q (q (q (q (w 0x175248ac0071229 0xec445145d58762 0x15762ae89009147 0x1692290c58b0a41) (w 0xeec25345a58762 0xa344924901876e 0x24ae094841c924b 0x8c427a850b09cd)) (q (w 0x255e094814e9277 0x241a437c1d710dd 0x77c15b49078ab2 0x20a24acc29d0ab6) (w 0x1f443ad495b8372 0x257e16782be92bb 0x1af24b0c4b511e9 0x209a4b1c73f0612))) (q (q (w 0x1ae2413c0c50302 0x1aec2b484250a92 0x1d3633d82910e9a 0x1b040a8841f10b5) (w 0x13a43a685870646 0x1a44788259055a 0x19ec34a8291039e 0x1abc48682f705ea)) (q (w 0x93a191c007000a 0xc8435c474d8456 0xc6406c80db0d2a 0x324190869492cb) (w 0x10bc11686b90c26 0xe9427a88a70dde 0x188420586b88ddf 0x184c06180cb12cf)))) (q (q (q (w 0x1bbc12a822d12d3 0x259414881450632 0x9640cd89688ddf 0x2594148814504aa) (w 0x25a618c832092cb 0x259448684e90b51 0x10bc45345a98dde 0xbbc43b46ef886e)) (q (w 0x216a09fc695027e 0x1b042a386bd09e2 0xbdc357864710ef 0x107c30086b7027e) (w 0x4fe2d4867b0286 0x10e2406c80d0659 0xe4c27184e508ce 0x161c323880d0716))) (q (q (w 0x180435b80dd10ee 0x16a433d8143083e 0x25a435c413f827e 0x4fe09f869507ba) (w 0x50e2168435114d 0x1edc17482370c25 0x119e11a82e887bb 0x1ae437782f50d5e)) (q (w 0xb9a2d4c3190642 0x13d4118825500c6 0xbfc357867b0522 0x1ae437785a905ea) (w 0xc6430086b70642 0x1bbe2a486948b53 0xac0a3480d8b52 0x19ec278856890ef))))) (q (q (q (q (w 0x74e0e981cf0d7a 0x2034486c4030d71 0x9942b8480d8d76 0x1a412c49658aea) (w 0x13c433d829112d3 0x107c0e985470d7a 0x74e27485a90d2a 0xca419581730bb1)) (q (w 0xbdc35745a98b0e 0x21fc406496b8cf6 0x25b6091814690ff 0x74c17b80710d5e) (w 0xa6c33d841f10b6 0x1adc30085d90522 0x61c09f843510fe 0x4fe360855f101a))) (q (q (w 0x176409f850d0fbd 0x20342c5814310fe 0x237a09fc6010d6e 0x15242e241438b0e) (w 0x52c091832283a7 0x119c09a47df827e 0x4fc002814b0726 0x4d635b86010126)) (q (w 0x4d445381290645 0x1c43ef813f0296 0x184a09ac13f02a2 0x48c09380930466) (w 0x52c30086b712d6 0x4d409f815100d6 0x374067896680d7 0x1a5209ac2ff0d2a)))) (q (q (q (w 0x4d433d423385fe 0x32416f406b80d6 0x33416f41358186 0x4d609a861311e2) (w 0x1a52191c0d105bd 0x8dc17747df85ea 0x21ee14d887a901b 0x1ae443fc4f10ec1)) (q (w 0x8cc2a385490d7a 0xf7445342338abe 0x8cc35d43dd8252 0x1ae035887b0cf6) (w 0x74a119c2ff0cf5 0x8cc34a81d385aa 0x1adc30086470b52 0xc9a035c06b0d82))) (q (q (w 0x1f7c035829103a6 0x20ac30941d38d5e 0x34406d80cb05be 0x1ed4309423382a2) (w 0x16a603480cb027a 0x1a42d483dd0295 0x2a435c823300da 0x4d2119c601054e)) (q (w 0x4d60a582ed045a 0xf722d4c13d11dd 0x16a40a8806d00d2 0x1ae43b084e9026a) (w 0x8cc34a854905a6 0x157c43e83270d76 0xa440e986470d82 0xc6430086b700d6))))))) (q (q (q (q (q (q (w 0x5fc37d406b827e 0x14aa035c06b030e 0x93a09ac531073a 0xc3c42f413f8452) (w 0x95427d868083a7 0xf7617d861e8467 0x1a9c2d4c2fb0dc9 0x1b062af87b08d03)) (q (w 0x121237dc43308dd 0x95412784e90342 0x1f7e0f5895a8f6b 0xaca42fc82f0ae9) (w 0x1ca243dc5410a6e 0x1b82477c66d097e 0x14e415848f18642 0x33c15642b18572))) (q (q (w 0x22562f988948573 0xe9a4adc2fb0cb9 0x3400380930246 0xbcc36543a78bb6) (w 0x148c02d88f692d7 0xb4c40f878709aa 0x63406f405b925e 0x1c642c58331030e)) (q (w 0xab42a487110ec2 0x74e15081d281bf 0x1c8c3c3c5870fc5 0x1adc0ef81d312df) (w 0x19ac2b080df058e 0x13a417a86a100b6 0x25c6256871e81bf 0x91c4b586df01be)))) (q (q (q (w 0x3c003819b033a 0xeec365823d0476 0x37e1db8091071e 0xe3c1c2817f0c99) (w 0xfd438a419b871a 0x8f6208862c8477 0x1c8a1fac32d0336 0x1524350496b8fc6)) (q (w 0x1c444bac2fb12e7 0x1c024bcc76112ef 0x1c4420389319262 0x49c06d839492f7) (w 0x1e9a4bec14d02a2 0x25f6326897d0336 0x13e426182391201 0xedc2514239871e))) (q (q (w 0x11b438c497f8776 0x15a420f83b512f2 0x160c391855f09d2 0x1b7a4c0c3bb0772) (w 0x148c380898107ea 0x13fc123897f0992 0xe3c1c2871f0472 0x1c0425989768473)) (q (w 0xf642b443f589aa 0x11e44ba87110906 0x25de2af84af0e3a 0xb3435088a90cd5) (w 0x25dc36f8329058e 0xee41dd85830e46 0x39c15b49818e3a 0xf642c78983854a))))) (q (q (q (q (w 0xe5c196819b0c5a 0x77c2ad855f0ad2 0x1f5c24188b10362 0x11e424984d706d2) (w 0x1f8c39184af0e3a 0x61c3b443d98cd6 0xf6426a832d0c9a 0x1adc1c6838f070a)) (q (w 0x91c27c85231302 0x25dc4b543d989d2 0x13a429183d90dbe 0x24c21ecc4f90472) (w 0xbec350458f8966 0x1c74274858e9263 0x1b7c4ba84f90e22 0x15a420f897c8b1f))) (q (q (w 0x1c642af87610e22 0x163c2c3858b0e46 0x91c12683d91062 0xe341c78385045a) (w 0x37e11c80df09d2 0x8e617f85470d41 0x91e326818708e5 0xee41c28569083e)) (q (w 0x9361c6838f076a 0x1a1c1ecc23909fd 0x37e1c7838501be 0x12b22c7c4cb1201) (w 0x1c7a4bec3b70776 0x83c41849818fae 0xbf4343420f8426 0x1c7c0f886b68427)))) (q (q (q (w 0xe3c1c283d89063 0xbec36f43d98d0e 0x1f8431649858b0e 0x166c09c80e7130f) (w 0x6840d381b5049e 0xe5400b85a481cf 0xf5405787df0ae2 0x39c3eb82a90e3e)) (q (w 0x19ac14683ad0bc6 0x109421082fb0dbe 0xa742af8569084e 0xd9c06f82ed024e) (w 0x1c74274864d05ea 0xe341c783d909f2 0x13c1ca41a7870a 0xcdc3ef870106ea))) (q (q (w 0x1214244871f097a 0x6d61db83b50fae 0xf4409c80eb130d 0x6d40d080e7049e) (w 0x69c23d85430166 0xadc18a82ed024e 0xa3406f829d0f66 0xbd41b385230cd6)) (q (w 0x10841c2838f0c9a 0x1b7c2c58719084a 0x1c8c2af856905f6 0xf6427c871d130a) (w 0x1ed2059c4e9071a 0xbb423c84b10272 0x7c4166871f064e 0x39c05986b681cf)))))) (q (q (q (q (q (w 0xbec1b386df0c9a 0x37c1c7838505ea 0x1c741c6866b051a 0x2ce0eb83d909f2) (w 0x1c02073c13d05dd 0x1c7c1ba81a78966 0xe5415681eb0422 0xd641778127027a)) (q (w 0xed42a480690e22 0x70c38e84e9076e 0x1409982ee827b 0x21c127813d00de) (w 0x160e1838d011e 0x1c6406e84250e21 0x193436f858b103e 0x1b2c2b0856905e6))) (q (q (w 0xe3c1c281c3000a 0x13e414684e9071a 0x154c41840058a46 0x2ce33580b30a9e) (w 0x37c05980050d41 0x1c52002c66b07b2 0x152438840b387d6 0xfd419486de827b)) (q (w 0x14c4265871f041e 0x1414683bb076a 0x13e438e866b09d2 0x160c391400587b2) (w 0x6d61dc83bb0abe 0x1b7c2c582d90f4d 0x14291821905f6 0x19ac0d083d9051a)))) (q (q (q (w 0x49c0cf8394841f 0xbcc1b3819f85de 0x83c350892f0dbe 0x148c10d802300de) (w 0xe34043838f070a 0xa340d0824f000a 0x1be06f866b07b2 0xeec1da83f50a61)) (q (w 0x1a40cf420f851a 0x1a8417a83670c9a 0x1bc10786df00b6 0xe143eb81a1049e) (w 0x1c7c14684e9071e 0x1427c871d0b1e 0x37c33583d9071a 0x16e0d78204800b))) (q (q (w 0x1a1a037c8890ded 0x24020cfc4f90472 0x25fc38f420f9002 0x1a842a4897a8423) (w 0x8e60cf86df05f6 0x1c641acc5850fc5 0xba41b3437592f2 0xe3c1c283750ac2)) (q (w 0x83a1bac6df071a 0x6b44c0871d097e 0x14c413982910d0e 0xf463eb871c841f) (w 0x13a41da83bb041d 0x77c0e9420f8e3a 0xfd60d7897287b3 0x157c3b0871107a2))))) (q (q (q (q (w 0x1c8c108871d0e32 0x8e410785870b16 0x83e00284e9033e 0x66c35080bf0c59) (w 0x36c1278151039e 0x1934056839500d2 0x11ec20f84211292 0x22c4242848b0ad2)) (q (w 0x1c643b0871107ea 0xeb41c6838f070a 0x61c32640ad8e02 0x8e60da824c8423) (w 0x12b40fa81b5015a 0x12bc1db83bb0992 0x1c444548972815b 0x9360da87190ec2))) (q (q (w 0x1a84163821111ed 0x2b438f824d1152 0x2b61c6838f070a 0x157c2b4841f08d9) (w 0x4f2108c3b50772 0x8442b48719084a 0x1a843f187230abe 0x4f638e871f1152)) (q (w 0xe143b082470e31 0xe341c783b50772 0xee42364211883e 0x66c1964247876a) (w 0x172c18080bf0c5a 0xcf419c874f0bc6 0xfd4242848b08f6 0x8fc18c83ad05c6)))) (q (q (q (w 0x12bc45885250a46 0x132438084e9000a 0x39411d40bf841e 0x8ee18787cb0d82) (w 0x1c6421080bf0d96 0x107c1088711048e 0xedc1dc855f0ad2 0x149429180ad0d6e)) (q (w 0x83c27480df000a 0xe1427f813d12d6 0x83c291871d071e 0x1da2002c4e9000a) (w 0x6b43eb871f0992 0x2fe2a6896a815b 0x1c044ba84070e21 0x25dc391413d8992))) (q (q (w 0x13a409e871f06ea 0x1436f820f01be 0x5fc1954005833e 0xe341c783850c9a) (w 0xedc1dc806e81bf 0x4f60cd832680df 0x37a0cdc2cf0a4e 0x2ca06fc19b059e)) (q (w 0x2ce1db83b907fe 0x18b20cdc5470e39 0x2ce36f80df0166 0x25bc1db83b90475) (w 0x66c35040df8d6e 0x12bc10181ad0352 0x66e148868704e6 0x130c38e84f10159))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c0cd81df0e3e 0x25f438f40ad8522 0x2cc35b81d703be 0x24f42d680c0833f) (w 0xadc01f8041015e 0xeb414e881300b6 0xb5409e403f8abe 0x19340bf80a88183)) (q (w 0x1c0417f803f0d0e 0xe1426184c90e3a 0x1b7c305838d071e 0xfe08284af0aa6) (w 0x11e42a183e50935 0xff438084cf0e3a 0xa7415b803f0e3e 0x1ec418a80c10d42))) (q (q (w 0x1c8c2af84af0aa6 0x1b7c22f80ad0f0e 0xa7448782b6807f 0x3062a983b70772) (w 0x3cc193817f0f15 0x30435082d5053e 0x2b4047803f0e2a 0xe341c280df06ce)) (q (w 0x2cc35b845f071e 0x13c43eb403f8dbe 0x13240218700815b 0xfc3d340c1840e) (w 0x25c201fc45f033e 0x66a06fc1d703be 0x1adc261871f03be 0x1c742788238827b)))) (q (q (q (w 0xa44343858b027a 0xfc38c858b0a5e 0x141da83bb0166 0x70c40f403f8dbe) (w 0x4f60e289688167 0xa5c297858b0ed1 0x1b7c01f866b09aa 0xfe00283b50776)) (q (w 0xc240cdc1df0561 0x39438f866b0d6e 0xfb426484d500de 0xee43b486f70f4e) (w 0x1be22f803f076e 0x2ec0a5810905c1 0x16f40648127055a 0x21c12c825100d2))) (q (q (w 0xbba0cfc60b011e 0x324093894b0492 0x67c0df81cf072a 0xee41dd8582833f) (w 0x1c8a037c06f0e46 0x2fe2a680bf0b0a 0xe540df80e704ad 0x21c06480d90b7a)) (q (w 0x53a073c60b011e 0x924297814708d6 0x49c17781a98486 0xab40e781bf072a) (w 0x141da83bb01ce 0xed41dd81a881cf 0xe5409382ef000a 0x4020d4c1cf037e))))) (q (q (q (q (w 0xedc1dc82c507d6 0x75c06081fa8203 0x1a412c82730202 0xbac17485db0b7a) (w 0x23c04381a90f6e 0x12bc002860b0122 0xb2c31682c90cd6 0x504239409181ce)) (q (w 0x94412b8527028a 0xaac06480d90b7a 0xd9c32680e70122 0xe1417e82f30d0e) (w 0x21c1c783b50772 0x14305838d011e 0x23e0378719007e 0x135416b83e10de9))) (q (q (w 0x9e42f4866b089a 0x136c12e87710b32 0x161439185750ae6 0xed41dd82730a5e) (w 0x1c6405f8005075a 0xb5c47f866a8123 0x1dc43e9816b0c5a 0x30618e83ad07aa)) (q (w 0x1d4131855d02dd 0x16e42f4844d0182 0x15cc26d85910b32 0x30618e83ad0aea) (w 0x304080c3590e45 0x39c05f84af0122 0xe341c283670c9a 0x402048c719071e)))) (q (q (q (w 0x172413d40c1823e 0x2394158859103be 0x15d42b9815b09b6 0x9cc29785850e46) (w 0x1e403980c1063a 0xeb41da83bb0122 0x1c6411f80bf000a 0xb5c11e870080e7)) (q (w 0x37c158407989aa 0xee41dd83ed01ca 0x11240804091876e 0x1e433580910e2a) (w 0x208c08040798d6e 0xd9c32680e700f2 0xfc05f808f05e6 0x1c641c7838d070a))) (q (q (w 0x13bc039407980de 0x151c38e856900f2 0x1bc04786b705e6 0x149c2394073807e) (w 0xee4170819f0302 0x1e60738005076a 0x132c26a81a70e3d 0xc644ba871100f2)) (q (w 0xbcc1b385470e3a 0x107c1c7838d070a 0x1c64047864d0ace 0xe341c2803f00de) (w 0x157c0804079871e 0xc244918722817f 0x1ca060c3b90776 0xbf43438079017e)))))) (q (q (q (q (q (w 0x1c6404786b70182 0xfc498803f00de 0x1142cf807e807f 0x1b7c1488686808b) (w 0x1632037c2fb05fe 0x13c434382910b06 0x152438e87110ec2 0xeec03786a10a8e)) (q (w 0x1be0da87190772 0x14b2039c0f10581 0x1401f852900de 0x24203cc3bb076a) (w 0xfb407c86b70182 0x1c4203fc3b70772 0x19340c086fb07f2 0xe3c1da83b9070a))) (q (q (w 0xa34335408f871a 0x1c5417e868700fe 0x1e42c586df011e 0x1401f85290a5a) (w 0x16203cc3bb076a 0x1c043c883730052 0xedc043828d0822 0xed41dd803f0a5a)) (q (w 0x84c03c862d000a 0xfc294858b0dbe 0x1bc1dd83b5000a 0x1401f85290a5a) (w 0x7e2002c3bb076a 0x5fc193403f833a 0x1a40a7406f859e 0x5fc3f0407981b2)))) (q (q (q (w 0x10dc49d889e80ff 0xbfc322867f085e 0xa401283de810f 0x1912047c1c50436) (w 0xd3c1ef409185f6 0xbfc33f40bf81b6 0xbc0a840c185f6 0x37e036824f1102)) (q (w 0x1a4a073c57907dd 0xbec374410185fe 0x24e0028092823f 0x17620a2c0050f91) (w 0x143e7416b800a 0x69e00285f2833f 0x191a0d4c0050f31 0x1441e41b5800a))) (q (q (w 0x4e0028012841f 0x1bc2108c00505cd 0x144084213800a 0x8ee00287c28473) (w 0x22008c0050021 0x142904009800a 0x91e002888a847b 0x1f72126c0050509)) (q (w 0x14494427b800a 0x8ce0028232850b 0x225214ac0050529 0x141d3429f800a) (w 0x1600282828557 0x6ce0d988430cb5 0x214a141c50f0949 0x153440e42c18a72))))) (q (q (q (q (w 0xbbe00985cc85cf 0x1e5a180c34b07bd 0x21c1ef43158992 0x121c17a83370d86) (w 0x6bc25f82c1017a 0x151417d86e70dd2 0x198a160c5370a9e 0xb06160833985f6)) (q (w 0xb0417d84050dc1 0x151439242c18b52 0x1b8c28788ba867b 0xb0417382fb0dd2) (w 0x2fa160c5510a9e 0x153437c40bf886e 0x4c00485f886b3 0x4c19943678022))) (q (q (w 0x2fc00443758022 0xd642e782c0870b 0x1d7c4228284871b 0xbfc34885870fd2) (w 0x153c160838d0d7e 0x195a1acc3590aa6 0xd662a78359071a 0x4400480130029)) (q (w 0x4400985fa871b 0x173c399438f8012 0x1b5c1478144872b 0x185c17a8101065a) (w 0xd64160858b030e 0xe9e2a686590a9a 0x153c2c487bb0729 0xb041ac83a70aa2)))) (q (q (q (w 0x7c416682bc8583 0xb9c16087fd06b3 0x27c0c94395900e 0x27e0a5814f02be) (w 0xa0a0afc1290719 0x1ba435881f10996 0xb042a7855305f6 0xd641604283872a)) (q (w 0x1ae035864086b3 0xd662a9828306b2 0xe9e2a785510e65 0x161c1d6c2970651) (w 0x154c35f82cd076b 0xb0414183590a9e 0xbc43664283872a 0xbec37042c18dc2))) (q (q (w 0xe5617a86cc86b3 0x1b0a1dbc2f50d9d 0xee615388cd05f6 0x18321ddc40b1185) (w 0x14c04943d18186 0x7a60f487a487cb 0xfd6149817d0879 0x17c2202c8551255)) (q (w 0x10f600480110026 0x24a226c17d0125 0x45408d80f700a2 0x1226008862688d7) (w 0x15ea257c0cd1171 0x132c490445988b2 0x6240bb80928a43 0x14961cf84388a47))))))) (q (q (q (q (q (q (w 0x201c07c895f05cd 0xa0c31c85510e6a 0xa0c4a242e78a9a 0x14de2a286e08a4f) (w 0x44a29cc2fb0dc5 0x514066804702fa 0x176c42287b70c1a 0x1ac404883b90182)) (q (w 0xbec37186b101f2 0x149e29385530aa2 0x15762168435071d 0xb9e17385cf0a4d) (w 0x122600480130911 0x257a032c06502a1 0x257c293456781f2 0x1afc141863701f2))) (q (q (w 0xb9c1d3854f0aa6 0xb9e164880a8507 0x1f120fbc1f70589 0x3342fe43a781e2) (w 0xf542b845278186 0xbec304457992ca 0xbec17e86788b1f 0x149a2cdc5db0b23)) (q (w 0x1a42fe452781a2 0x1696048863e8b3f 0x1b9a2d6c8cd0d85 0xb4440545b98a8a) (w 0x172606686088b7b 0x1ffa2e5c55f0ae5 0x73c3df45d98596 0xb2c15683a7002a)))) (q (q (q (w 0xbcc36843a7819e 0x17ce16582be8bd3 0x193c305c3f90ca1 0xba413581fa8c5b) (w 0x69c12c41fb858a 0xb140ce82e88c8f 0x49c23480928cd7 0xd41f244698016)) (q (w 0x7ee33581fa87cb 0x139a335c171028d 0x9ac4a946878462 0x1ade17482bd0d43) (w 0x221c0cfc0cf033d 0x1b2e2a4866c8d83 0x1b4432985db074d 0x1cb21d3c7bf05e6))) (q (q (w 0x15b424c46df8a92 0x5c4226456d8a76 0x1bc617d863e889b 0x1a8a37ac2fb0d49) (w 0x7242fd46f786b2 0x72430646f98376 0xbc436846fb8376 0x6ec0e480148e03)) (q (w 0x11e42a286a88e23 0xd6c16281d70936 0xfec352471587e2 0x100c35187150e33) (w 0xb2c17d865d0972 0x1c5407c87188e2b 0x7ea38ac2cb05f6 0xfec371471d81f2))))) (q (q (q (q (w 0x1c76249871d0e3f 0xb2c34c83b90e2a 0x1ffc3a147158e2a 0xbcc36647238e2a) (w 0x1ffc1fd86f48e6b 0x15244ad46f58a92 0x1c5437a87228e9f 0xd2426783728deb)) (q (w 0x1c8e23c89608e2b 0x16b238ec6f50e39 0x1c7420186e10a92 0x124c35b45ad8dea) (w 0xbec35382cb0deb 0x16b62d686e50bd2 0x44c04e80e7028d 0x7dc01d809302fa))) (q (q (w 0x1d9407c81fb07e2 0x7de091866a81cf 0x169417d80e70d49 0x15243a140e787f6) (w 0x39c0fdc2cb0ffe 0xb0616086a281cf 0x39e0fd80e71215 0x30c17d859b0c11)) (q (w 0x39c48586f1019a 0xfc449b81fe83f7 0x35c32b862d01f2 0xb2c06280cf01a6) (w 0x39e07385ad03f6 0x1b820fdc8370dc5 0x103436d459b8806 0x16b4374871f0fb2)))) (q (q (q (w 0x16b634080e781ce 0x16b2316c0f1057d 0x39e07386e5074e 0x45a1d3c47911e9) (w 0x1e6a2d6c0f10186 0x7a41bb834d0c5a 0x7a602b82d109a6 0x9343ed87a90f35)) (q (w 0x39a1bbc05709aa 0x3540ff45bd8b7a 0x1fec073466b8f02 0x24cc01b83768e3b) (w 0x34402b85ad022e 0x39c16887430e8e 0x16f4378871d06ca 0x39c3fd871e86ef))) (q (q (w 0x9321bbc68106ee 0x1d0a2d6c2d1111e 0x8822dec22f1006 0x13542d6878d0392) (w 0x1fec1b281e905a2 0x39c1688377110e 0xb442a4880b0b7a 0x6a20f4c37701ce)) (q (w 0x39c0f48051006a 0xd340e884ae81cf 0x169c13c801a8353 0x16bc2d8890303d3) (w 0xecc283844701da 0x66c3a482a50fa2 0x1aba1bbc1df0eb6 0xdda223c309060a)))))) (q (q (q (q (q (w 0x14921bbc4b90612 0x5440a380330832 0xcfc24344af80d2 0x16c40f480008a4b) (w 0x56c28380ed0b5e 0x66c3a482a3054a 0xc240ef875b12ba 0x66c43d883a82b7)) (q (w 0x66e0ef84b912ba 0x12a4251819911e5 0x169e17d869483d3 0x23f22d6c11f0d55) (w 0x3cc3e245af888a 0xf4606683d08b63 0x1a622dec02d06a9 0x152435346818a92))) (q (q (w 0x1c7606185b08de3 0x1a412c87e5034d 0x39c4864747839e 0x13602681a88ed3) (w 0x16ac2ed80170bf9 0x204c0ec8689015e 0x241c3d982f90e3a 0x41435182c10e52)) (q (w 0x140425640af8612 0xad40eb853d0ae6 0x131448d41a98562 0x1a8c395870306c2) (w 0xddc1848403081a 0x2ba158c10507c2 0x256c3b482b10806 0x98e13182b2815f)))) (q (q (q (w 0xc72057c0af0e85 0x6a20b4c16904f2 0x6a61b083f301ca 0x1caa158c0e507dd) (w 0x136c4a442c186ee 0xa944498573090e 0xfce29e85410546 0xc241f982b10569)) (q (w 0x1f2a158c4430882 0x12ba243c56510be 0xab41f7810b0212 0x1c742ed81a10bfa) (w 0xbcc38186cd0562 0xbf422086890352 0x151c47787291046 0x414201870f0582))) (q (q (w 0x2bc06787690612 0x6c4292410987c2 0x179c00187468217 0x198432d871d0bb6) (w 0xbcc17e84e90882 0x19b42af87611046 0x2bc3b483090212 0x100c32740af8e86)) (q (w 0x77c2ca40af815e 0x2be057859a8213 0x12743b1835b121d 0x420d8c1df0972) (w 0x22b2158c12712a2 0xd3424842c181a6 0xc240cd8376895f 0x1316206869c86ef))))) (q (q (q (q (w 0x1aac41184410352 0xdde08283770612 0xdda26dc2f30cf9 0x208a1bbc6ef0a92) (w 0xdda15ac2b5105e 0xdde05782fb01ce 0xddc292c5490cb9 0x1a921bbc2fb015e)) (q (w 0x1bbc2a4853d8b5e 0x2bc07382fb06ee 0x1c742ed860c86ef 0x16ae14e82b48b2b) (w 0x165411881290709 0xe1606082e905d6 0x1a042d5830f0d86 0xddc057871f0d62))) (q (q (w 0x2be1bb864501ce 0x56a1bbc85f0dd9 0x56e18484b90336 0x56c39c81a910e1) (w 0x208c22081050e2e 0x1edc00a419b8612 0x66c42e87268b2b 0x1b9433880e70d76)) (q (w 0x16a20cdc0af0e4e 0x2bc0cd86f1015e 0x66e13e874c815f 0x16be1d983b10aed) (w 0xfca38bc78504b1 0xfce34e86a9097a 0x169a38fc4b1101d 0x70c15c474385ae)))) (q (q (q (w 0xab23a6c2d70e8f 0x71438b47698386 0xbf433d471780d2 0x1d0c06782ad0386) (w 0x1d0e32082fb0d2a 0xab417e81c30d15 0x1a223c0c2d7019e 0xbec17e86a30e9a)) (q (w 0x2bc20186e10c9e 0xbec29e86948f0f 0x13740db84828a7b 0x150415182a507e6) (w 0x23ec22182b50ae6 0xcdc1a5869d097a 0x1a42a280330d52 0x182400b804b038a))) (q (q (w 0x242c2c885b10bb6 0x157c34f820105fa 0x1a54184863f01a2 0x39c3c380af05f6) (w 0x1e1c2a480e70a7a 0xad62d586e2836f 0xc3c36183850c89 0x1a641fd86e3056a)) (q (w 0x39c0db86b10f0e 0x86a073c7870a92 0x1efa0dbc1b903d6 0x1a9c16b80cf0ed2) (w 0x15ca15ac65305f6 0xc242a1891d092a 0xad40574385853a 0x208a057c0e70dca)))))))) (q (q (q (q (q (q (q (w 0xc241c286ed07c6 0x100c39640e78abe 0x20721c2c0af0e76 0x152435643e3815e) (w 0x2be057838507c6 0x18ba1c2c31b11b9 0x15d21f1c40f10c6 0x1d5a1f9c5630886)) (q (w 0x179a221c1450526 0x196c2ed80c901b2 0x9b43ac44958c76 0x158e05788628a7b) (w 0x8222d5c4ef0ad1 0xc4a260c0430982 0x14ca2d8c2ad0bb6 0xc642b146ed89f2))) (q (q (w 0xb41a945638ad6 0x49c04f80ba8eaf 0x74c4378572813f 0x6741c881328177) (w 0xaf417582e901ea 0xab406780d3057e 0x179a0cec62d110e 0x1d6632d81cf037e)) (q (w 0x70c0dd81c90bc9 0x1d1c34747598eb2 0x13543be47698caa 0x1a0a3c3c3650efb) (w 0x1d1e32482fd0e8e 0x172203ac07502dd 0x14408d416f8186 0x604067811a8b93)))) (q (q (q (w 0x93402a80928f17 0x7b410c405589aa 0x15626a824d00aa 0x1e3621684350561) (w 0x52a3c8c043040d 0x18223cbc1270f1a 0x5440a58069024e 0x10541ea47998bb6)) (q (w 0x1e9609181a6882b 0x8c40348233028e 0x10d43c688a10c12 0x6040b78799085a) (w 0x17fc485863f0bb6 0x252c03682b08f1b 0xc40d387f48f4f 0x1ec61ab81750006))) (q (q (w 0xbbe008800905dd 0x21ec2f085bf03c5 0x78e24188e308fa 0x228223ec4290b55) (w 0x6841c245ab886a 0x1e621c2c2cb033a 0x1a42f345ab8b56 0x70c2d845bf82a2)) (q (w 0x187c30c861d0592 0x67431687588b63 0x213c0b785aa833b 0x19e40c086f31096) (w 0x16c4168819d0c7e 0x15c3c545ab8402 0x136c3a686428bcf 0x24a3acc2f31216))))) (q (q (q (q (w 0xfa3c5c03701fa 0xe8c2de403f84d6 0x16f616a82b884d7 0x5ba1f1c45f07c5) (w 0xb2c316416f819e 0x1ece14188168c5b 0x15b2084c4b50211 0xb5c3b444b58a6a)) (q (w 0x15b62ed89548a6b 0x91a073c55701cd 0xbec0434247910e 0x6a62ac81a8810f) (w 0xdda125c0830495 0x156c08443778506 0x155e17e87588213 0x6c23acc4bd0b69))) (q (q (w 0xe2412541b18ab6 0x1da63db85f88497 0x184a3ddc1270bf1 0xb123e1c15100d2) (w 0x1adc31147c583e2 0x1f26249820105e6 0xbcc17e85b10c45 0x4522d8c7c90c36)) (q (w 0x73c0df860301e2 0x19f406781810572 0x1bd417982fd0c86 0x1bd62a682010ac6) (w 0x19bc38280570f0d 0x124c1fc84070ffe 0x16c437a854d0ac6 0x189c0c284688b63)))) (q (q (q (w 0x73c3b281450f5a 0x11a62ed8313055a 0x11a4337c2f30c45 0x158c30c82fd0c3a) (w 0x17e2234c8870a9a 0x33c0c081cf0f2e 0x1a4432b82b90bb6 0x7d40df88288deb)) (q (w 0x314069863d0bea 0xfe434540d3819e 0x73c1fc85fa83eb 0xab40fa85db0f2e) (w 0x34c2b1860b0302 0x1bd43ff854d05fa 0x34e2a6856305fa 0x190a37ac2f30da9))) (q (q (w 0xbcc301478785e6 0xae40df81cf0c5a 0x34c17e84db0f0e 0x10bc15840d388d2) (w 0x27e04f82b9886e 0x11a606580db0c4d 0x180e42786f30911 0x1f2621684350011)) (q (w 0xc023e7c0310665 0x176c44d430181aa 0xf0427d88b68fa3 0x1f7613583de8fa7) (w 0x1f8e06580db0029 0x2ea3f2c0db02a1 0x176c3e140bb8ab2 0x19040c080cf104e)))))) (q (q (q (q (q (w 0x18843e1c4470cf6 0x13ec3d881508c43 0x180c189806d0fa6 0x188c30e86190bb6) (w 0xb2c2d880d28f63 0xa9c18287b101a7 0x193c16586c08b63 0x16c431786cd0d12)) (q (w 0xbf431082fd060a 0x5bc3cc45b18612 0x19e431f81810bb6 0x5be2c8823f1216) (w 0x16c44a3862185f6 0xbec35445b18632 0x252c1a386268d83 0x176c03687d30626))) (q (q (w 0xbf430e86190c06 0xc1418c8623128e 0x200602b87a08ffb 0x12c447782e70e55) (w 0x34e15380d285cf 0x193a3e1c3090f85 0x221c3668689033e 0xbf43e182cb01a6)) (q (w 0x18842d887fd060a 0x18ba0cfc5b10ffa 0x15ac18c80af0ac6 0x180c30e45638a9a) (w 0x188c30c82fd086a 0x16c62b1819f060a 0x16ac3c6462181a6 0xbf42c882fb0b57)))) (q (q (q (w 0x18862d885630c42 0x18843e1c0d31215 0x213c45346218b62 0xbf421684350cf6) (w 0x188422383090c82 0x6720cfc563033e 0xb2c17382fd070a 0xc1436687290b62)) (q (w 0x1bdc184819f0d72 0xe1a0cec319033e 0x252c3d883470ed6 0x180c03684350fa6) (w 0x18742ed831305c6 0x187c2b182fd0c32 0x34c0cfc2fb0cde 0x164417e85aa81a7))) (q (q (w 0xbec0cf856301a6 0x14c2069c19f0f86 0x1edc313419f89aa 0x176c18982ad039e) (w 0x187430c82f30c46 0xb8417d82fd0c3e 0x2012170c3190402 0xb9e17e861d0386)) (q (w 0x15a4244841f1255 0x135429684e909ea 0xa342038629078a 0x188c30e84410a02) (w 0xbf417388230ae6 0x157c30d861f05e6 0xb8417d854d0c32 0x13a434342e18ac6))))) (q (q (q (q (w 0x10b421a8569114e 0x184c0348151083e 0x1abc06785db0f2e 0x19ec17986950a02) (w 0xbf417d81810ae6 0xb9e2a686410abe 0xc72182c54d02b5 0x23941ea85bb00ea)) (q (w 0x16bc224844b0b32 0x1a43e4815080eb 0x176c3cb893b0b9a 0x1a0c3858181019e) (w 0xc4e324869d0d8e 0x10d403a84d91131 0x6a43de868b085a 0x117c31e86910302))) (q (q (w 0x13d434343478882 0x10b421a8009070b 0x176c3cb87bd0bf2 0x195c37a8181019e) (w 0x1ef40b485a2888f 0x42c2a1841f1206 0x13ac23d85050ad2 0x11f41e6844b00ea)) (q (w 0x208c220855f0ae6 0xbec17984070626 0x12fc2d7830505fa 0x1ef20b4c45f0a9a) (w 0x1b3c0c0893b0aba 0x111c0d481690ca2 0x11f410083470f1a 0x15cc28088230882)))) (q (q (q (w 0xbcc20383130abe 0x16bc18282fd05f6 0xb842b182e70a9a 0xb843a1865e82d3) (w 0xb9e0ce80d302d2 0x60423783851071 0x199c330863b078a 0xb5c3a343058cb6)) (q (w 0x6843bf43478d3a 0xcdc24d879d03ae 0x15c3be890506b6 0x101c182834709aa) (w 0xbec17982fd08f2 0x18f21a3c5010a9a 0x135416b85e70f42 0x24ec1c7438580ae))) (q (q (w 0x1d421684350352 0x18fc33c816f0d56 0x241419b84dd070a 0xc1426a80570aae) (w 0x14041a384070626 0x208c2b9847d0882 0xbf42af854d08be 0x228203ac2fb05e6)) (q (w 0x1aac21684351276 0xe1431f867902de 0x5be17d82fd0aae 0x176c41c87970b7d) (w 0x18ec49d84950302 0x197432d86750cc2 0x12c425e831302de 0xbf417982fb00ea))))))) (q (q (q (q (q (q (w 0x34c0b482e10ac6 0x10f203ac2e7033a 0x1a40a8842d086a 0x176c49d87970be2) (w 0xbf434782f30da6 0x60417d86a9019e 0x1cf42b186350caa 0x1c6c06986bd02b6)) (q (w 0x1aa2069c0750a9a 0x18d417e82fb0a6a 0x1d603a80d30ce6 0x34e16b84d51001) (w 0x10b421a86b305d1 0x1e5c2fe806902a2 0x1a8c36680cf0bb6 0xbf4344835905e6))) (q (q (w 0x18bc32781810632 0x151c03ac0750ac6 0xc642a3894682b7 0xba20b7c07502d3) (w 0x176c2fc419d846e 0x8de1d187568353 0x1822170c2fd09b5 0x1bcc15842e78f6e)) (q (w 0xc4e1e9854a860b 0x191a1a3c4410af1 0xd660018069039e 0x1520cec19d0bc9) (w 0x157c45740558592 0x18fc3cc8678870b 0xf3627d83588747 0x1dc2223c41b0ee9)))) (q (q (q (w 0x1e9412a444b8e26 0x18540a28690892b 0x1d2c04944d98daa 0x1cf42a386aa89b7) (w 0x1240e2803289bb 0x141648984848093 0x14d6174826d0b05 0x17aa2a1c50d09cd)) (q (w 0xe322a5c0d90192 0x24522abc437085e 0x64e0c980850516 0x222aec42f12ad) (w 0x4a40a545a389ea 0x16be01788768b57 0x1b0a15ec1990579 0xb86170867f05ee))) (q (q (w 0x1b9c33f81ad0cc5 0x16ee26886ec8b63 0x18322dfc0cb013d 0xa122f3c0db0196) (w 0x84c12a460390d2 0x115c0a146138462 0x18862a286348287 0x1872323c5490c3d)) (q (w 0x8fc38b465f8bb6 0x15fc0b282ea8ce7 0x12ec3c844db89b6 0x1abe2b288c68d0f) (w 0x17fa359c30f090d 0xdd235ec60505f6 0x3b21bac34b0686 0x3b615b82b302b2))))) (q (q (q (q (w 0xfc208cc9270231 0x134c25740f381e6 0x1e5433581168567 0x15c16880f91006) (w 0x15c266821c822f 0xc8421986e0843b 0x1a4093860c895f 0x19ae2ed81510296)) (q (w 0x10dc217866505d1 0xf4433583210dc2 0x1eb422646ed8bb6 0xbfc33f86050dda) (w 0xf0c125444d8772 0x96411586650126 0x181427481a70466 0xf7a376c12900d2))) (q (q (w 0x1c5e24586f7866e 0x1a40a7815d0dda 0xbfc33f82a70402 0x12fc0d7840b0dc2) (w 0x1bb43db860c8ddb 0x1bb617f867f0bb6 0x10dc217866505d9 0x1b842f386ed0276)) (q (w 0xbfc33f85db0816 0x13a424a81468ddb 0x1994306850500d2 0x12bc21b842f013e) (w 0x179c376866b083e 0x1134312840b0dc2 0xbfc1dc867f0bb6 0x27e0d784bf0c0a)))) (q (q (q (w 0x3042ed83d10cd5 0x18943e683d18772 0x16e2226c4af08be 0x113420586e1013e) (w 0x1b942018536889b 0x1a0404f86e7089a 0x32c2fc409f8b36 0x1256301814c889b)) (q (w 0x1e5a257c0690fc9 0x176c25785f90196 0x195c36a81870866 0xbfc17a811f0d22) (w 0x7642848224823f 0x73c0df85f883b3 0x14de2a4872a8a13 0xab428482fd0d21))) (q (q (w 0xb2c3168657019e 0x1524395840b0c6e 0xbdc348459b8dd2 0x166c16382ac8b73) (w 0xb1c2ef85e791a2 0x91c2dc466b8b36 0x1e2c36a86570306 0x1a842f381f305d2)) (q (w 0xb1c15f88b50cd6 0xbdc36a41f38b36 0x17e434881c90d6e 0x20840f982bd0a12) (w 0x14da0f9c59b058e 0x7ce0f9873307f2 0x91e148887f0d21 0x157c36a81b50e81)))))) (q (q (q (q (q (w 0x195c30a82470ac2 0x91c2c58738848f 0x91e19583270e56 0x152412382a709b9) (w 0xaf61438328848f 0x195a15fc17f0cad 0x61c32b4509850a 0x1524205872a8a6f)) (q (w 0x158415f86368ac3 0x11540b54247848e 0xf142c5832d08ea 0x13040d684dc857f) (w 0xafc34882730e16 0xa9c30a887d065a 0x162c33a82d50c6e 0x216a15fc24705a6))) (q (q (w 0x137620f84c189d2 0xd9a15fc537057d 0x5ac21684350286 0x18540c3832d047a) (w 0x50e3a086570b16 0x61c196876502d5 0x1f2c36a858b0c2a 0x18dc15f873301d6)) (q (w 0x50c0f986bf05aa 0x9020a1c657048e 0x2340c841f380be 0x6b42824085810a) (w 0x8f625f819189e2 0x2aa15fc5650ee5 0x103c39c4505804e 0x91c16a86370286)))) (q (q (q (w 0x50c37a86e88287 0x48c1e68366848f 0xbac37985f90462 0x1a442ed87b705d2) (w 0x50c374865705fa 0x13c43ac4143848e 0xc640a185ac848f 0x8ac09c82548a6f)) (q (w 0x1caa2b0c2850c06 0x49c0a380cb0152 0x1aac12c81d10bf2 0xa442b085db0286) (w 0x166e30a86e909f2 0x166c2d6c0690ed1 0x195c34886d50bb6 0x50c35582ff05ea))) (q (q (w 0x1b522cdc73d0a6e 0x1aac32b82f50f6e 0x10bc25745b98286 0x1d841b382850e56) (w 0x13a427d84f50336 0x17e433981c500d2 0x195c34885db0b72 0x185417a82ff0daa)) (q (w 0x1d042af81430d56 0x16e629b86e90b0e 0x13ec27a842f06cd 0x52a2f3c673095e) (w 0x49c065866b8572 0x179e2ed85e70bf2 0x13ec27a812906cd 0x18542f385610c06))))) (q (q (q (w 0x1ba22f3c6e9052e 0x142630a85370a12 0x119c136813506cd 0x16e414b86f305d2) (w 0x1b5209ac5370dd2 0x21409a867385ea 0x117c0a186ab0a12 0x14dc37482d909aa)) (q (w 0x179c17f8690810b 0x1caa09ac1430d56 0x14dc32b81350802 0x4d60a186ab0ce6) (w 0x1c2c00280850659 0x1ba42dc8297026a 0x1632b86150a6e 0x1a440a182ff0d55))) (q (q (w 0x1aac17f84d8810b 0x4d632b82e30286 0xaf619582bd0509 0x1ba432b81830269) (w 0x1d7c04241358a6e 0x19cc09a85370dd2 0x219a042c1430d56 0x110c0a281d5004e)) (q (w 0x150424284e9004f 0x19d40d784810c2a 0x4d62ed81430d56 0x176c2408615004d) (w 0xbfc34882f50daa 0x1429b86e90cae 0x9e0a186ab0b36 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216056316706820),(2,126455179427937),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,468400752277372933),(19,1062975969386348641),(28,126456052408487),(31,100067035119783),(34,193140408490507962174721302532),(36,59243748495756043683463301),(38,8449514104402369257605),(42,60755274759210546018631814),(44,756688309946753156),(45,3837377660033761067016),(46,900812294115631236),(50,8117490718327281189009),(53,12953501750),(55,869295345208893593),(57,828762947891437715),(58,1026937271796375576),(60,8117382639083049926789),(63,869289847180992665),(66,17181753446),(67,8523391174682336518197),(71,574470677007600956211587235973),(72,12886179893),(73,95668115996806),(79,864777446627999785),(84,53199119357142800555049013),(86,56631627194404),(87,1144037463540572278),(88,3505034512886631948292),(89,869294245496037524),(93,70126220505434772992385079),(95,117111746961541),(96,12886310965),(105,905323042515001497),(111,61963942288379895728021637),(115,4685936913316963606581),(118,688330328327437770552456183826),(119,716157013416116371),(121,118210788794515),(127,100065961246871),(128,139649520484405),(129,117659959255191),(132,495452590638030889),(133,3837377684775725506565),(134,869295345141883030),(139,7933059328928938008729),(140,60453080139243292447654032),(143,1035951623648362549),(154,313093178335625577769316982498049231986739),(158,8707655931444424056965),(159,6494042138999314997388),(161,15436521574),(170,572022027821768727),(171,797194311400996900),(173,954862635328217112),(175,70730425507637967457575008),(180,125904282460184),(181,106114751643782),(182,23576414872910430543740944),(183,954846692409614360),(200,468429892758118441),(201,37222278565187532453612453860167843973),(203,29620711947609596695445539),(205,6899870508621260685452),(206,8670811982341606506540),(207,9445804936813304217769),(209,3837170490052855488520),(211,97318390186118),(212,8486344542154266804326),(216,8191322703126977765417),(217,1026915284315185189),(218,9408708775135029731462),(219,70126220726139199461548168),(224,1058471818326024355),(233,69822948237350),(236,2251609940123301666887350513639463),(241,1204381815134998452524159677858374645667184680),(243,70124191579785292424700040),(244,8560329690579020873893),(249,5202468243937148878884),(250,117659287593004),(251,6899798442230055862412),(252,819750800968704162),(253,8191219160471078355008),(254,1035927981531660455),(255,109412279795844),(263,7121267466302190198918),(264,6899866003371560403078),(265,58337570675921678262050950),(267,455615133428830169469295992983),(270,69822882502617717389164697),(271,70125113957525223174881433),(279,15436677319),(281,65893098789592479042961548),(283,116561655931021),(284,869292046472691846),(285,981896881503576211),(286,55531511586857),(291,454910296507916324),(293,515045020690834944425465094277),(294,97318121750662),(305,4353931535042644164655),(308,1076457628526428294),(309,125357748953229),(312,8781690607368437842089),(317,8523265057397478129798),(321,974901),(322,869290396399935622),(330,869292046204256390),(332,8707854107422362206348),(335,7563944286425543966854),(341,56523702268096275570393232),(344,8043699253277296402579),(345,8707894637617837539461),(346,1008899235531980865),(348,8154420250116200046739),(350,1153027619828244614),(351,572022030170808375),(352,828761848849571973),(353,828762947891486873),(368,12886425772),(371,6899893020571278016564),(375,1053962173263970376),(384,990909029500002437),(386,918837139931898003),(390,531457195314110505),(393,15302295637),(394,140203236450505),(395,14462819353826146312208),(400,121501739647029),(401,64382126009540375590707349),(409,887298196832829572),(410,89070240825423),(412,105564390989864),(414,125908443381844),(419,552159645417589404103428751436),(424,1026937276964864197),(425,954875284611965060),(426,1026932878649892996),(427,1026937276696404100),(428,8707678449441822711941),(431,179226167279687),(433,14362935495),(434,15436792007),(435,1053968771273293926),(442,8634058128326315778182),(443,7932671975922153742389),(449,1824016129241759820),(450,8523792463),(451,923326993851793540),(454,1053965472738410592),(455,1053962173935091798),(456,986377388634980484),(458,116560715481141),(465,66497819971824075770593324),(467,468430992873725993),(468,30240126828564),(470,140750441873577),(474,140200686059689),(475,117660227125301),(476,12886425653),(477,14228717593),(479,3173164278886158188548),(484,7416383839136856023180),(486,7563980316871830511749),(487,4501537032622934736915),(488,66498004349191171386900533),(490,4095654622005155168302),(492,572013781484757033),(494,98966247579672),(497,14228324449),(498,905319193217540233),(505,572022030372397118),(506,905318643394617489),(514,122060489056413),(522,33551602663468979917799451),(541,123160135106716),(542,1053967671761666148),(543,105565599039541),(547,122606016749714),(549,529870376669163829950157144080),(550,69521093670486039111696486),(556,1153061708313092311),(557,1144037465621479582),(558,1144037465621446814),(563,15772115119),(564,7859042644861767557144),(565,532369833900643925107808567430),(574,67076987985997),(579,7932671973723130519607),(580,1053962173263577112),(586,544751954856225219438200324230),(597,77379812740001846789742768),(599,8117526754271327133829),(601,486445391383535689),(602,4686026994657910317094),(608,15905841244),(610,109963243167796),(611,8707903660212067082409),(621,1153061704889925766),(622,15906611327),(642,62870636617056572025176197),(651,1144045712696983726),(656,9445804952208480247977),(657,869290396399902854),(658,117109263073320),(659,729669461565677652),(666,140202632241327),(667,15435874369),(668,117660629778485),(670,591806674035683027318484590732),(673,140203572158634),(677,9371761230047985442942),(682,572024229798092847),(683,8634085154322931490912),(686,8080633273820288024716),(688,584366036113370907830417334406),(689,1008922873286893592),(691,118210453495961),(694,628940037776913478527738871934),(699,69826371108926),(700,314473646569893875051563532364),(711,810737003167514689),(712,12081004609),(713,1013430875927879833),(714,8264983607223176429664),(715,218255339962372),(716,1806001730732277836),(717,15435874404),(718,1842015131635269648),(719,64079451742694310860136532),(720,109964048375872),(721,1067472972145860741),(722,12886376604),(723,100067638255670),(724,123158187999285),(725,8117553783565672751252),(726,69520134489336551432101990),(727,743181909983707269),(728,8412580083309285474341),(729,3350807),(730,3984965149813551734820),(733,9445764404414980137129),(734,869294244891959449),(735,554661519984136834711439999123),(737,3350823),(738,116560716103832),(740,6789163015433339699345),(741,69826908110910),(742,900808995714924616),(743,17114652865),(744,3252549),(746,38387305919409498479984711),(748,118209782390937),(749,12550774947),(750,1783483732595425356),(751,101167352062115),(752,1769972933713313868),(753,1837526928123871308),(754,774708206148550700),(756,123157785346113),(757,1144003375592931454),(758,1153027619559833659),(759,828750302635261975),(760,1026909785281298532),(761,100617461899414),(762,89070912028804),(764,1035916984536039526),(765,963859390498111574),(766,954852191243370580),(769,58337570657900681810362502),(772,810737003167514676),(773,14362574933),(774,864780198695960640),(777,584378730055887329916898869382),(784,117108189724696),(787,729666712316706840),(790,100617461899411),(803,117108189331480),(806,128657491853468),(815,842262750716854296),(818,65893984305373307922112576),(821,527418980400933092786827329683),(823,102264782463000),(832,117110873784372),(835,3800358068347996520473),(845,1053962173800874068),(855,572022031244550199),(857,968343746792349751),(862,12886376583),(864,125356405981249),(866,954858789118541908),(869,99517077291048),(876,8080516166485946712196),(879,139650124464212),(887,117110202613812),(888,123159597285428),(889,14698373277),(891,120960574455877),(892,7896021708000048857174),(893,7084364968756828586048),(894,963859390900879492),(896,1008908577555357749),(904,8264956589474239889504),(906,1031441426616492230),(907,66498779058372130336710692),(908,117659824562228),(910,968376734759198867),(911,531485236082286662),(913,56631627194409),(922,116560715481153),(930,14362542177),(932,4058752127206357917737),(934,815246651652546713),(935,117109263179816),(936,193135270555792614949463916548),(937,3984965149814423920681),(938,486445391383207977),(940,486444290798067748),(941,463904850171019305),(942,9445881510651823202480),(943,140750441783456),(944,67077457846357),(945,4058752127205888016406),(946,12550660253),(947,109964048269357),(950,35667370430758769427669033),(951,1004372544080232558),(955,833265447134036008),(956,1013416031379726471),(957,8412440461270913384512),(960,64684209831932002661220417),(961,69218419556783805007446152),(962,97318120980524),(963,12483526721),(964,8707908161613006905520),(965,968374536876777616),(967,1153052360249286801),(969,8560158545546373832840),(973,70125113858429536483459204),(974,56631627382820),(975,127008023060630),(976,8560118012050081652872),(977,572022031244599351),(979,66498963701488990584733843),(980,8560118009301034098824),(981,77380624392205599041650760),(982,12550791341),(983,12550676639),(985,30240126844950),(986,53199119402182096639008866),(987,12550643859),(988,9371810715761507786807),(989,69520134439794206617665638),(991,123156845822017),(992,3837386668332527419400),(994,127005875314838),(995,1153027619761160345),(997,69822948237334),(998,725165861937872960),(999,887299847174111366),(1000,6899897530218219479124),(1002,140203706245307),(1003,59380540940324),(1004,1040449724912951449),(1005,8560248627436069265541),(1006,8412706206640988389517),(1007,1040434329870999715),(1008,869289847181017241),(1009,8265100700813488201824),(1011,121506639339669),(1012,17114341551),(1013,3800358072196287201288),(1014,3800484172986323378212),(1015,69823915659915026832359586),(1016,968375087236694169),(1017,128655344099495),(1018,8707786537483153735837),(1019,6161744002556537618502),(1020,100616656593046),(1021,118209782292633),(1023,118209849516185),(1025,118210789040281),(1026,923333042709495965),(1028,463906499706937385),(1029,127005942538409),(1030,129205166956698),(1033,454893802491289620),(1034,1071984270166909129),(1036,12282150951),(1037,139650124464228),(1038,139650862661685),(1041,69826907979838),(1042,15503581353),(1045,6899875012220888047756),(1046,131403183644834),(1049,62870636635070971071570060),(1050,106114214789273),(1055,1044956623343788230),(1056,121510733471942),(1057,1026915276597567525),(1058,1499271),(1059,7416419872882147139732),(1060,101167352111273),(1062,3984965149811403948052),(1063,15772115117),(1064,1044961020786090153),(1066,14832853179),(1067,117660629770304),(1068,140754602934447),(1069,8523710556),(1072,463904850171043881),(1073,15033630805),(1074,69826236915797),(1077,12483526709),(1078,10470228053),(1081,108861718585430),(1082,1044961020786090148),(1084,140200685994144),(1087,549494686386659373),(1088,995408229403304106),(1089,102266124541996),(1090,94568201232428),(1094,14362542165),(1096,105563317510208),(1097,486445941139071012),(1099,1026937276964839561),(1100,1053962173263740972),(1101,815240603533221972),(1102,999917326991319192),(1103,1053962173263904832),(1104,1053962173263806516),(1105,38387305919409498479771664),(1106,463926291654434857),(1107,1053962173263822902),(1108,486445391383273513),(1109,1053962173263708200),(1112,486445941138989091),(1113,3984965149811403989012),(1118,1153027619761332384),(1119,448166334445281627679515459600),(1120,1008905833206161504),(1122,4686022466316049661978),(1124,116561118134331),(1125,481942341511651369),(1126,12886376507),(1127,116560312827963),(1129,99516003680280),(1130,8523404677778193956936),(1131,98966247530520),(1132,58337054090504974547550261),(1133,30529029805962833669799940),(1135,140754603040990),(1136,12147982436),(1138,4095654622005155168305),(1139,499956736397221924),(1140,129208120172745),(1141,544755278848768290661585780868),(1142,125356405981243),(1143,1026937274548166740),(1144,995412078766850101),(1146,468429893160771625),(1147,1153027619828375712),(1148,572024230268117079),(1149,572024229194113079),(1151,3837386668332997222408),(1153,216057726263300),(1154,1044958822098567304),(1156,102266661511220),(1157,12483723329),(1160,887268507200036962),(1163,3984965149812410720297),(1164,486445941139406916),(1167,532349884041778841740244303910),(1170,1040457421427155113),(1174,129208187412646),(1178,6752269527286323290248),(1180,70125113957525223174865049),(1181,129208119943341),(1183,12081004603),(1184,70124486732196270763475077),(1185,69826908110942),(1186,105563317248024),(1190,7859123712404174839860),(1191,1144042962843959422),(1192,129205167038618),(1196,463901001746030614),(1198,4685936917165052977193),(1201,9371972910221762240575),(1203,116560447602742),(1206,6899802946929463296140),(1217,531454995149824019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107c09486030295 0x13d427d856906ce 0xaa405e802709d2 0x1d042af8615026a) (w 0x195c17f86910b0e 0x21425f82f50daa 0x19d40d785370dd2 0x50c355859b000a)) (q (w 0x107c05e83de804f 0x245c2b4884d066e 0x12fc2c387410abe 0x9c38584010e56) (w 0x166c0028675035e 0x1ba404281430d56 0x12bc3dd40058a6e 0x184a042c5db0296))) (q (q (w 0x10bc2fc836700d2 0x176c30a82b9086e 0x12bc2268084826b 0x142748561026a) (w 0x9c38584010e56 0xa4417a86d50bb6 0x1ba417f86910cae 0x50c35586150a6e)) (q (w 0x30c06681a8800b 0x21609b8602804f 0x4d602b82d90441 0x18da09bc5db0b59) (w 0x47c35541458816 0x1ce40a2872b0286 0xa5c1964145800a 0x3c22382ea8353)))) (q (q (q (w 0x3c41682e8801f 0x542007c57d0afe 0x1ba40c68027026e 0x1439c81450a6e) (w 0xbd434886570daa 0x50c355832105fe 0x1aac08f872b0a6e 0x1600287390286)) (q (w 0x9e19084330d89 0x17d208fc8450c01 0x17d209bc1130302 0x9c2c941438a4e) (w 0xb5408985ff01c6 0xc243028779031a 0x110422986171046 0x184430385f707da))) (q (q (w 0x100c203840b0c1e 0xdc00585fd07f2 0xec01a800d0006 0x154c04580890102) (w 0x50c0894027823e 0xc01b800b031a 0x9c1e98035001a 0x35c09b40818d7a)) (q (w 0xd401b80270102 0x9e001800b001a 0x2c01383f10df9 0xec0068003006e) (w 0x541fd8872804f 0xc01b800b004e 0x120a001c03b001a 0x1f02005c7d70042))))) (q (q (q (q (w 0x264102400d8086 0x13cc29440218406 0xd62618004804f 0x145a01bc493045d) (w 0x124c1b2403b8926 0x22628780048103 0x12045c4a30009 0x129400240e38952)) (q (w 0x4de2538004823f 0x7f20a1c4ad0009 0x124c01c41458926 0x7f626480048073) (w 0x12117c49309ad 0x132c00242b9899a 0x7c60f8800485c7 0x121b2c50b0009))) (q (q (w 0x144400243678a2a 0xd861b0800487db 0x120f5c1eb0009 0x7bc00244018942) (w 0x110e3cf800483df 0x12226c75d0009 0x9c40024493898e 0x1286412800484e3)) (q (w 0x12251c8d50009 0x24b4002427b84f6 0x129e4748004894b 0x12254c7ef0009) (w 0x249400244ad902a 0x131e2e780048987 0x12264c7df0009 0x21c00244cb9276)))) (q (q (q (w 0xc5618a8004810f 0x12266c5210009 0x7a400244d78fb2 0x6de0db800483d3) (w 0x1226cc80b0009 0x2ec00244f38f8a 0x1610e80048177 0x17f417d85490c11)) (q (w 0x1ac358421d8816 0x8ac12580928a13 0x4ec11c80df04b2 0xe6c1d280690246) (w 0x6b43ac413b8006 0x24e00180928497 0x9a20b5c00302d5 0xc0d342698006))) (q (q (w 0x6d600181b4834f 0x83a054c0030151 0xc108420f8006 0xe1e00183868423) (w 0x1e6a109c0030425 0xc1c8450b8006 0xcce00183328723 0x1b6211cc0030471)) (q (w 0xc126450f8006 0x9ee001827a849b 0xa52142c0030509 0xc14f42958006) (w 0x11ae001846a853f 0x152288c0030a45 0xc3e740558006 0xdd600183748a2b)))))) (q (q (q (q (q (w 0x136a28bc0030c05 0xc30944db8006 0x125600184948a43 0xaf2291c0030ac1) (w 0xc04242bd8006 0xe00188d8810b 0x149e04987af064d 0x16c12d80990089)) (q (w 0xadc43081590fda 0x1160ef829d0506 0x24a02dc0eb0f95 0x7c4002409981ea) (w 0xb4426c400585a2 0x158616182948a6f 0x176c3f1459385b2 0x143e28782ea8b37))) (q (q (w 0x45e08b80371005 0x15ea09bc2e3026d 0xd84079457b8112 0x1a9c06e865281e7) (w 0xca40bb816a8b5b 0x46607a811882ef 0x8e412281230929 0xb6410f45b98426)) (q (w 0xb3616684d8843f 0x1a322e7c2850369 0x17cc35345e785fe 0x5ac03745f78bce) (w 0x9ea037c5f701ea 0x1bc32945f78312 0x1bc3df86e480df 0x17e62f386f080df)))) (q (q (q (w 0x1cbc2fc83f90e4d 0x128c0fe81e88bff 0x13c412587d70e0e 0x68439385470e6e) (w 0x2bc34685bd0a92 0x1bc35d86710aa6 0x17fc1f085e70d4e 0x1edc368424b8ca6)) (q (w 0x194c2de871105ee 0x154c34680af0496 0x179c353806f0d76 0x1b943e681b480df) (w 0xbdc3df86d10ca6 0x1722037c06f0d1a 0xdc04441898312 0x3a125c3eb0b02))) (q (q (w 0x3e2c387e90b9e 0x18cc2fc840b0e4d 0xfc174406f80de 0x8c427b82568947) (w 0x1574092819284af 0x155c1c684af029e 0x36c09e824f09c6 0x882092c06f00d2)) (q (w 0x16fc00a419385ba 0x886380806f0bb6 0x15243538805024a 0x1c9c329806f051a) (w 0x49618c81050816 0x70c0e282210d4d 0x102c3938653024a 0x49618c806f020a))))) (q (q (q (q (w 0x18ca110c4d51271 0x1652092c125056a 0x4fa15ac06f0bb6 0x230419382850282) (w 0x1a9c0e180b305a6 0x494372828905ea 0x13d40af413f80de 0x1bc291851709f6)) (q (w 0xe342ab85aa8283 0x176c3f184fb09ea 0x49c33542dd80de 0xb7409e801509c7) (w 0x50405487270fc6 0x1bc2ed86e50512 0x1bc46080b2827b 0x50409e86a68283))) (q (q (w 0x1b9409f86d10bb6 0x496329806f024a 0x14440f682170219 0xa2c13e8092827b) (w 0x5064318726827f 0x1bc0a3852102bd 0x1a4182801482bf 0xa10bc06f0bb6)) (q (w 0x1cec057856302fe 0x414329872700de 0xf341c640af8282 0x1bcc42780150246) (w 0x1bc2ed87b705d6 0x9f616a8326802b 0xa4413e42dd82fe 0x9f6329817f00de)))) (q (q (q (w 0x1a9c1418879015d 0x1bc148817f04fa 0x1a9a057c1410ca6 0x2bc37282fb002a) (w 0x2bc37285e90ca6 0x9643fa8216802b 0x90c10940af80de 0x16bc09d815e8283)) (q (w 0x504034852302a2 0xb020afc06f005e 0x151400a421385aa 0x194c2cd86d0842f) (w 0x9f600a806f05ea 0x1e743f5836b1149 0x2bc0af81d4860b 0x22a432984e90bb6))) (q (q (w 0xbd436882170e6e 0xa4415381250ce2 0x5437885a900de 0x5413e85ac815f) (w 0x157405f838c824b 0x1b4426582b500d2 0x2bc037865305ea 0x542a486a7024a)) (q (w 0x1be18780ba802b 0x2be1d783b3092d 0x4d205dc2830972 0x1b7414b8789091e) (w 0x134402b890505f6 0x57e14b821e824b 0x1e0c10bc2f90d09 0xa3410b421f80ae))))))) (q (q (q (q (q (q (w 0x13440af86dd043e 0x57c207862a82bf 0x102c387415f802a 0x57c092862b0a8a) (w 0x127c25b81d70dfe 0xecc1d78283015e 0x2ba05dc0bb0cd2 0xa0c05d871b0962)) (q (w 0xecc14185708177 0x49605d853b0762 0x1b7436481870369 0x1c8432582fb05ea) (w 0x151438d4125824a 0x1c3a05dc0bb08f2 0x49400a80bb0806 0x114c2c2824a8177))) (q (q (w 0xe1439041258e26 0xff400a812502bf 0x4961418369081a 0xcd20dac36101c5) (w 0x85e00980110012 0x520c3c1870029 0x162c00a421f8b12 0x6160c280148497)) (q (w 0x520c0c1810029 0x161400a427d8866 0xbe621a8014856b 0x5219ac4310029) (w 0x114c00a436b8782 0xebe2288014871b 0x521d8c4570029 0xf1400a43b388aa)))) (q (q (q (w 0xf161e380148783 0x521e3c3cb0029 0x10ac00a418d831a 0x10ae21680148797) (w 0x52216c44f0029 0x5e400a417b82f6 0x5d60ba801482f3 0x520c7c18f0029)) (q (w 0x11dc00a418b8316 0x10ce23680148863 0x5221ac4710029 0x11bc00a444f88e6) (w 0x5623a801488a3 0x117221dc45f0875 0x117c22d445388be 0x10e622f843888ab))) (q (q (w 0x214222bc45f0b19 0x161c42c445b89a2 0xafe2ac82be88bb 0x62222fc5590d5d) (w 0xb3c0bb418985b2 0x11be16c84d888db 0x3209ec2d90279 0xc64001400d8976)) (q (w 0x11c62ac84868007 0x14c2239c18d0861 0x11d6049816b07da 0x10cc2188161031e) (w 0x121e1c6844a88ef 0xfaa247c3f90e1d 0x152434f449786c2 0x10ca25bc125093f))))) (q (q (q (q (w 0x1bfa25dc36b066a 0x15440af44b7896e 0x129c1b287130b02 0xf0421983cb042e) (w 0x2ba0afc4bb096e 0x2be25884790a9e 0xe120afc71b02be 0x15140af42178a9a)) (q (w 0x12de10b872082bf 0x15342a884870e41 0xdf403e807b00ee 0xdca243c38106fe) (w 0x10b41b084a706ea 0x69c06044d98782 0x1c841d8844d02d6 0xf0405d8487070a))) (q (q (w 0x152434f81250dfe 0xad4390415f82be 0x57e0af8217842e 0x12b41c280890e41) (w 0x1bfc24f80bb03fa 0x57c1fd844b081a 0x1f403d837d06fe 0x127a0afc38100ee)) (q (w 0x85a0afc15f0506 0x85e0af870f0806 0x123a141c3b102d5 0xc54225438582be) (w 0x1ec1be837f070a 0x12dc1c0807700fa 0x4942a3869e862b 0xdca092c3150dfe)))) (q (q (q (w 0xdca18ac3610782 0xc54225438586c2 0x1ec03b83f90806 0xe041bf837d00fa) (w 0xc560fe815f0e1e 0x14a429983b304d1 0xe7c1d084330862 0xf0418a8379112e)) (q (w 0x112c37f836103fa 0x1dc1fc8403080e 0xdfc1be807d00f6 0x85c0af870f0702) (w 0x22fc0578125824a 0xdf403e807b00ee 0x2ec34f838106fe 0xb4c1da4077824a))) (q (q (w 0x189c2ed866e80f7 0x102c06780d90192 0x224403ec0cf110a 0x69c12c40af819e) (w 0x49623687c68177 0x10c20afc94d0c7d 0x1dc3a8421786d6 0xc5603b85dc84d3)) (q (w 0x178a1bec0770b39 0x1dc2f0437f80ee 0xe7e03b85988703 0xc5a1c1c0770705) (w 0x1dc0b6431780ee 0xe8603b88da82db 0x1120f1c07703c5 0x174418a404580ee)))))) (q (q (q (q (q (w 0xa6c19640778682 0xd940134341831e 0xfac0fe84d8804f 0x5ec23a43b586c2) (w 0x225a219c24b031e 0xe142188379107e 0xf040fe83610866 0x112e20d8454870b)) (q (w 0x113606b82d50229 0x167a08cc0830231 0x176c0a58151024e 0xf342d1835888db) (w 0x1e9c2fe807902ba 0x176c44d86f308da 0x11b61c6857e80f3 0x11d627d84f50d35))) (q (q (w 0x9a2243c1870659 0x68c0d5827504ee 0x77c021800d0d0e 0x10e1e08378801b) (w 0xe942fe81cf04b1 0x2ea0d1c0790f6e 0x8ac049806708ea 0x59417482310d36)) (q (w 0x193a05dc2eb0836 0x176c05d82430346 0x594115809300ce 0x106c17482310d36) (w 0x49c32740bb85d6 0x63c04941a38bfa 0x69c297418f82f6 0x90e2a688228357)))) (q (q (q (w 0x25b205dc0bb0afd 0x17f41ac80690f5e 0x107c2b487b709d2 0x193c2ed80790fa2) (w 0x2ee05d872d0abe 0x1712134c53d04a9 0xf8a13ac33105aa 0x9d4327818702fe)) (q (w 0x1b3446482910176 0xa3410c40bb8176 0x70c16481f105c6 0xcac0bd829484eb) (w 0x1b82164c2d30652 0xbdc366435985fa 0x123e15e864e88eb 0x3c23a449f85aa))) (q (q (w 0x532007c0bb0d12 0x844091822303e6 0x193c366831f083e 0x6b417b848f0ad2) (w 0xa5c143829b0cda 0x1ca4278827302d6 0x103c24341f38abe 0x7cc24f862f0c9e)) (q (w 0x2ec344800f0e5a 0x151c05d868906b2 0x2ee0c0811a801f 0x20720f9c1850125) (w 0x101c39642118632 0xf041bd431f8a92 0x33c05d435989aa 0x152439684030cb2))))) (q (q (q (q (w 0xb5c18f870d00ae 0xc7e12588f68177 0x1d9414a437b830e 0x2ec205863888eb) (w 0x102c36f40bb8dbe 0x127e190872c891f 0x10dc24f44ad885e 0x152c35684ad129e)) (q (w 0x176c3758147092a 0x127e27a8520892b 0x10c2200c4010a59 0x17aa256c3c10302) (w 0x176c12c80690f6e 0x49c09d85ea896f 0xc6424a413b8bb6 0x253a0a0c1410a46))) (q (q (w 0x50209dc1290276 0x4ee09d82ed0492 0x4ee09d8291096d 0xe944a784170809) (w 0xa7c4a7413b8276 0xa1409c81290456 0x4ec2b6851702ba 0xe7405580928283)) (q (w 0x37c01282590456 0x49c09185eb005e 0x37e2ed806d029a 0x21406f86f3129d) (w 0x21609d85b90282 0xac42f58069093d 0x176c042838b0726 0xa3c0308258810b)))) (q (q (q (w 0x694151819681bf 0x196209dc5970742 0xbd408086d7010a 0x4061b58352810b) (w 0xcba0a0c27911fd 0x16420aec24b031a 0x152432741978a8e 0x9262a4862e834b)) (q (w 0x11a204fc09f0c89 0x9e631186190cbe 0x14a214fc3d10c89 0x92c3af42a38782) (w 0x63417f863d073b 0x1912202c3fb0122 0x63418c824b0656 0x101431f83fb05aa))) (q (q (w 0x56e2a4815a88d3 0x11a43228495820a 0x113a202c4050c7e 0x92c0d444698866) (w 0x10141ff86188353 0x1016125848687ff 0x48c0a580dd0645 0x9f40c3840502d6)) (q (w 0x61c0d4824b057a 0xbfc3af867c857b 0x92c0c385490d2e 0xaf615783fb057a) (w 0x17b2191c3c10861 0xaf42a481870496 0xb5419542bd87f6 0x7ae0f581b4880b)))))))) (q (q (q (q (q (q (q (w 0x5e60c581790125 0xb442c9813d064d 0x62404c8114827b 0xc9a0c4c51105a2) (w 0x1fe407ac0f5052a 0x62e0f6851105a2 0x82c15d413d827a 0x4420f6c13d05a2)) (q (w 0x436168810d0a22 0x714088c2ff0d05 0x6e4088420b827a 0xb44039820b0b9a) (w 0x432088c13d041a 0x1a72105c0f1018e 0x4f40dd81118222 0x17340e481108377))) (q (q (w 0x4f4381820b0376 0x6ee17f868a8223 0x71401b880307fa 0x1a9215dc46f027a) (w 0x4f40e482bb07fa 0x11bc01b88030222 0x1a940dc81ba8393 0x4f41fe85fb0df2)) (q (w 0x11bc01b88030222 0x1c920ddc1c90416 0x83416887f107fa 0x135408881bb027a) (w 0x142c14a87a88223 0x144416887db126a 0x45c040820b0f26 0xff42fd41bb88de)))) (q (q (q (w 0x24d414a87a90b9a 0x45c3c9851105a2 0x45e0dd820b08de 0xb440cc85610f51) (w 0x3d40864199827a 0x4f41688117005e 0x62207ac7930a22 0x4443c9813d005e)) (q (w 0x434061864e805f 0x3d401785fd01e2 0x572017c1110332 0x62c16882c3052a) (w 0xc9a017c02f0806 0x85416881ed020e 0x177a017c13d005e 0x12c4a040f585a2))) (q (q (w 0x4361688848820f 0x194401787810dc5 0x1a9401785388223 0x10a088c7fb0222) (w 0x170c1bf404380ae 0x4f61468220822f 0x1a2a021c4d50085 0x6261fc861d0ace)) (q (w 0xb2c1fc87ff0d15 0x19e20c5c679110a 0xad423641998a92 0x7260cc86888377) (w 0xae40f5418b8316 0x155425a857683d7 0x77628381dd0616 0x62a0f6c1fd0369))))) (q (q (q (q (w 0x9f431e418b8182 0x8360b5832c8417 0x62c2b384110c39 0x61c13e8322842b) (w 0x103c30e42218496 0x8841fd868b0ace 0x1a2a14ac18b0d12 0xa54341821507fa)) (q (w 0xfec34542158c7a 0xcac1338284852b 0x5ac19342678652 0x5ee0bd816a8577) (w 0x8540c5840b0311 0xcac0bd83288313 0xa941e7417b8496 0x154c25c876c8317))) (q (q (w 0x6041258404842b 0xc2e13982068587 0x6600c801f0409 0x22425d84591131) (w 0xdc1c682b511be 0x10341b4838d07d6 0x101c34483fd0d16 0x816206820a803f)) (q (w 0x19fa105c0d10c79 0xddc18483298496 0x1a4c2af85490cf2 0x10340c4867b003e) (w 0x50a1e7c3fd0d16 0x7e432d81b3060a 0x44c11a82d907d2 0x1c01482e90236)))) (q (q (q (w 0x15c444c83550a02 0x10c4220842d0732 0xc2433f818d086a 0x1a3c35983770cfa) (w 0xf7c2a485450cf2 0x7c349855f0416 0xda40c4867b0aa6 0x1a2c208861d081a)) (q (w 0x1e10283cf07fa 0x19ec06082bd0c79 0x1c344401f8312 0x5942254143880e) (w 0x7e619084ac8367 0x10dc050802300e1 0x40c0a58147064e 0x34408a811b0312))) (q (q (w 0x3dc15d40a182fe 0x2840bf80d1022a 0x48c23380928143 0x3dc023819c81ef) (w 0x226416a86791106 0x3de0508437085e 0x17920cec71d1105 0x19f440681470046)) (q (w 0x5fc0ce80f705ea 0x226416a867901a2 0xa540508437085e 0x129c341402384fa) (w 0xfec345800712b2 0x2264011811301ca 0x19ec13e842f086e 0x196c068817f0312)))))) (q (q (q (q (q (w 0x28416a867905b2 0x52c0f681028047 0x62433d87b303ae 0x23aa07bc0e50d06) (w 0x1e7407b811300a6 0xd241a5868f1086 0xf7c34183370686 0x3440bf8023000e)) (q (w 0xb5433c82d90cb6 0x101430e40078142 0x92c11086890816 0x1d2011c1870cf2) (w 0x35c1ef40538816 0x35e18382628143 0x226415582f900c9 0x160c17484e5105a))) (q (q (w 0x18f40c080af0de6 0x100c1c68535110a 0x1a4c1fc868b0b22 0x65c344840b00ea) (w 0x19f418c80c10332 0x1354295406585e6 0x19419440758f0a 0xbac0d9889c815f)) (q (w 0x1c0cc82f50cfa 0x15ac20186890c7a 0x2bc032867f0312 0x2bc2c38692815f) (w 0x15f2057c0650cfe 0x121c142845504da 0xb7c1f78475065a 0xbac133812301fe)))) (q (q (q (w 0x19f405786f305d2 0x1c0cc82a7127e 0x18f40c480650cfe 0x18740fc8022800f) (w 0x19433f84030816 0x2bc00386890c7a 0x19e2011c1f5000f 0x1a2c0118689003e)) (q (w 0x8c0e44007800e 0x5ea003c007054e 0x50c341401f85be 0x15940374007800e) (w 0x1961fd87248047 0x7ca057c3c10201 0x9840f040f782ea 0x406124861e81ff))) (q (q (w 0xb9a0a1c2d90759 0x164431f804d0bb6 0x6261488006809b 0x1a0cbc40b0c3d) (w 0xd2c10e419990ea 0x176c4a687b707be 0x103c13e863e833b 0x1a8a0e4c40b0d46)) (q (w 0x104434e840b033a 0x242c0e4863f0b22 0x103c110863e833b 0x102c35184110d3a) (w 0x1a620e4c19d0d32 0x12f434e41e185fa 0x5e400a41f38d52 0x63410f832e83eb))))) (q (q (q (q (w 0xe1c1c8843883f3 0x82e0e38006840b 0x1c9211ac55b123d 0x18d2124c6310816) (w 0x440ff42618816 0x11ca131c0130012 0x1eb428842678782 0x1832142c2d5064e)) (q (w 0x176c21582f90562 0xa460c083b907a2 0x10cc13384170029 0x148c05442958782) (w 0xc843b085b909d2 0x134c0e381348557 0x71e1e081f4826b 0x1a0fac54f0e3d))) (q (q (w 0x10bc30c42bb89f2 0x251432342bd8912 0x5be0b782e78632 0xc1e15a838d0b01) (w 0x10ca194c78f000d 0x1892197c3c103fa 0x424469434982de 0xdde2a2862e86ab)) (q (w 0xbec00382ab0c45 0xbfc30c82f5128a 0x85429d861f06ee 0xdec30c437786aa) (w 0xb7c4a282ff000e 0xdee30f82af0402 0xdea1c3c2ff000d 0x18d21aac37706aa)))) (q (q (q (w 0xefa1aac3550212 0x19521bbc6870036 0x9cc125832d030e 0x1d8c075849d06ee) (w 0x77c4c1821508fe 0x103c37385530972 0x11fc07583770636 0x8543a48763093a)) (q (w 0x12e42a981091306 0xde218dc35503be 0x15141dd83c1099e 0xdf400b809500b2) (w 0xd7c2e985d70002 0xd6c1bb825b0822 0x12743a480e908fe 0x154c4c18763042a))) (q (q (w 0xc6c0ef84b90402 0x3ac3b1400186aa 0x200bc1df0972 0x61aa8017081e) (w 0x16f416e81a102ad 0xf601e830a802f 0x1d2202cc33d0e61 0x100c02c40958972)) (q (w 0x3941f883fb0212 0x77c24e835b0ec6 0x11202cc5530972 0x1a8a00cc1af0032) (w 0xd7424e4045801e 0x55e352869d01d3 0xc8432284ad0db5 0x96c0c6875e84b7))))))) (q (q (q (q (q (q (w 0x3a402c800105f6 0x1c2a984b903be 0xf4299430b85fe 0x1c0c1e084cf06f2) (w 0xbfc00384f90616 0x12e40ef80e900b2 0x15c440e403d8aa6 0x85424e853b07ce)) (q (w 0x154c12582b512b2 0xc6e02c81df0972 0xc6c01e830b0e51 0x1d7a01ec21508f2) (w 0x16400086e70ef6 0x42417d86e70496 0xc2e02c83c10e2a 0xad436d80e70e19))) (q (q (w 0x1b6c0c6875f0496 0x12e40ef80e905f6 0xc2c00080590aa6 0x14ca01ec387007a) (w 0xe72073c3c1099e 0x417d86e3031a 0xf417f800700b2 0xb540bd403d8102)) (q (w 0xc6e00080590617 0xb5418fc31f000d 0x424398433d831a 0xd5601e86a50a8e) (w 0xf418d81090d51 0x1c541fc86a286bb 0xd7418d81570782 0x1640ef84b90aa6)))) (q (q (q (w 0xc6e1aa803d0102 0x55c179804d0d2d 0x77c25c85530d32 0x151c18d803d0002) (w 0x1f9c1f28112807b 0x5e40e384310762 0x39417582e90456 0xad417e8763000e)) (q (w 0xf0417989630da6 0x25408487090dce 0xd54074831b007a 0x77c25c8553055e) (w 0x83201ec0590002 0x844375818d0496 0x11041c683b30ae2 0x154c10a81b10a76))) (q (q (w 0x60008059007a 0x25418481bb0d59 0x1360008059007a 0x1dba04ac0590495) (w 0x154c10a81b10a76 0x11b435640e9807a 0x164000803d01d2 0x40268699012a)) (q (w 0x13618187b88003 0x16401e838d0361 0xf60d8803c80b3 0x85429d85711035) (w 0x16408480010aa6 0x1ab2000c03d0882 0x13432c801705ea 0x77c0e984b9007b))))) (q (q (q (q (w 0xcb202cc2a10eb6 0x16041d8893f0472 0x256466818d043e 0x3a6280830710ad) (w 0x55e000880900b2 0xb542c0828303f1 0x16404a8157043e 0x194202cc0010a02)) (q (w 0x121c04ac61901d6 0x16041c683b10472 0x14040748157843e 0x19640c3839c81d3) (w 0xbdc00380e9009a 0x74c404800100b2 0xa843ad81df056e 0xe341f740598aa6))) (q (q (w 0x121c30c40e98dc6 0x87c2c083b102d6 0xbdc00341b18c4a 0x6c407580e902ae) (w 0xadc07288090a02 0x1a074c1df0542 0x92c3d5875f001a 0x196425c827d030e)) (q (w 0x3a431c804d0e5a 0x77c15b81d30002 0x1642a982a10eb6 0xf60e9803c801b) (w 0xdc4053802900b9 0x34421883df0226 0x113431f402984fa 0x87c022818d0052)))) (q (q (q (w 0x60415a8028809b 0xbd402686e10c8a 0xa8415b80e50402 0x12e402c800d007a) (w 0x154c0ef875b1012 0xa6207800d8542 0x5b404b809b040d 0x8d423c8620807b)) (q (w 0x77c150874507c6 0xa600680290972 0x1360068809013d 0x23b202cc2f50d49) (w 0xa842a2823508f2 0x5c02c88cf03be 0x152431f401783be 0x17632782f500b3))) (q (q (w 0x12e420183fb002e 0x360068029009a 0x207200bc1c90c3d 0x4443314029810a) (w 0x1f6c285404d8d62 0xd8402b82b903d6 0x93c003408581e6 0x77c00c8812812f)) (q (w 0x26e11580068033 0x1a053c2f7044d 0x70c00340e5851e 0x3ae146800681d3) (w 0x1a079c28b000d 0x73c003411183a2 0x5b60df800682af 0x1a0d8c1b9000d)))))) (q (q (q (q (q (w 0x13ec00341b9838a 0x70e27a8006837f 0x1a0e2c259000d 0x13f400341c984a2) (w 0x19e0338006839f 0x1a036c06d000d 0x94c00341d184aa 0x1c611f807083f3)) (q (w 0x1a103c289000d 0x1a40034211845a 0x85611f84fe80d3 0x1a115c231000d) (w 0xa04003422d84fe 0x8d614980068463 0x1a122c245000d 0x18400342298452))) (q (q (w 0x18e031800680c3 0x1a127c783000d 0x1eb400342518f42 0x956427800684a7) (w 0x1a0d3c1a7000d 0x2a400342599056 0x83e10780068153 0x1a13fc881000d)) (q (w 0x1f8400342398472 0x8ee11d80068503 0x1a141c665000d 0x176c00342898ebe) (w 0xa363da80068517 0x1a0e0c1c1000d 0x23c00342338466 0x2ce0598006811f)))) (q (q (q (w 0x302147c3f5000d 0xac400340c1847e 0xa8611f85908527 0x1a069c0d3000d) (w 0x1d3400342b1879a 0xae64a88006856f 0x1a181c45b000d 0x124003419b8336)) (q (w 0xc1e11f85b08093 0x1a11fc23f05c1 0x1fc00342e18b76 0xc6e261800680ff) (w 0x1a1aac4af000d 0xc003435d899a 0xdc626580068007 0x1a1bbc4c9000d))) (q (q (w 0x124c00341b7836e 0xdee271800686f3 0x1a09fc13f000d 0xb0400342138426) (w 0x95e12b80068583 0x1a13ac275000d 0x9a400340df81be 0x6ae0d5800684d3)) (q (w 0x1a03cc079000d 0x41c003413d827a 0xa161428006820f 0x1a148c291000d) (w 0x4d400342ab8556 0x4d610e8626800f 0x1ca21c3c0110012 0x4c1c3439984c2))))) (q (q (q (q (w 0xe7601486ac870f 0xefe314840b0e05 0x7220bbc1770655 0x123c356432b8136) (w 0x62419343cd8052 0xf462fb820e879f 0xae0e8802b0391 0x21ac17f82530a21)) (q (w 0xfa6129809287cf 0xa41ff83ef0ca1 0x92c2c381b30053 0xf9c0c480b9065a) (w 0x161c01440b985fe 0x111c0998163065a 0x2e417f83e70312 0x2f437b864e8053))) (q (q (w 0x12fc4098003122e 0x83c28488350c76 0x1954274831907ce 0x37a05cc2ff0576) (w 0x94c1ef80930a2a 0x17d4001864f01aa 0x1064098828b0172 0xbfc1f38029025e)) (q (w 0xbac435402990d6 0x2e643680298052 0x1ec31d872311c1 0x182a03dc0b90c7e) (w 0xcb40c7845d071a 0x1ee10f807b0312 0x1ea06ac40f0c31 0x190a03dc6590806)))) (q (q (q (w 0x18b432083d9050a 0xab431d816d0bea 0x18fc109807b0166 0x100c18f412f8172) (w 0x5b40e482290a22 0x62409780c50bea 0x151c32a84f10426 0x21b427480b90c7e)) (q (w 0x157c3b0817a818b 0x99a03dc0c500f6 0xb5443640c58496 0x1ee05c807b0c7e) (w 0x120402981bb0cb1 0xbec31f88e107a6 0x1944201807b0c8a 0xa4048407b87f2))) (q (q (w 0x4be20586190173 0x136c1d783290c99 0xdc404482b50af6 0x1e1c04487d48267) (w 0x1ec1e980530cb2 0x4bc31f86450a8e 0x7f4018835682c7 0x19c29683ab038a)) (q (w 0xc60df82350786 0xba40b2809b0125 0x1934018858305d6 0xdc4099843b02c6) (w 0x196404482fd0f0e 0xf4c322854700a6 0x4bc31f803180f6 0x186420486488267))))))))) (q (q (q (q (q (q (q (q (w 0x5ec19682d5065e 0x18fc03d81910312 0x100c12584bf025e 0xcbc19641638266) (w 0x92c03d84070c92 0xe1404a80b482cb 0xb5432083a10242 0x742db864907b6)) (q (w 0x1d64245817b117a 0x150429f8209073e 0x13c40c7815305ee 0x5ac47a81ad1196) (w 0x5941398189050e 0x12fc240807b07a6 0x58c21184290496 0x4cc097863f0806))) (q (q (w 0x76097863f11c2 0x7431d807b0599 0xfb404d8270812b 0x71404e85268243) (w 0x13c407482510942 0x1ec17185470caa 0x18ec16984e9052e 0x1bc321409d803a)) (q (w 0x1d84014863f013a 0x157c00e863b05c6 0x186403d80950c82 0x186416c815d0816) (w 0x7431d82970816 0x742638658803b 0x18fa00ec03100f6 0x102c30c801d0172)))) (q (q (q (w 0x1e1038006803b 0xa62d2801d0349 0x8ec09f80670389 0x26c098812b0126) (w 0x172018c2e905d6 0xbfc02c405d803a 0xa2202cc01d0c9e 0x352033c24b031e)) (q (w 0x94c31f80670172 0x17432180590a92 0x76014801d0c9e 0xc6416c87770cb9) (w 0x1661e686388053 0x69c049809b012d 0x17ac034815703ee 0x1f4147828b0f6e))) (q (q (w 0x18e417986d7003a 0xbf42a4872d0816 0x62416e863880bb 0x72033c01d079a) (w 0x19c375406f830e 0x1d84161805880cf 0x13c43a9853b0dd6 0x2ec33b8067097e)) (q (w 0x7402e873f0dbe 0x17606e801c80b3 0x1b7c02c84070e19 0x26202cc39d0a8e) (w 0x5e408d811500a2 0x19e0c0801c80a3 0x7203dc27d0039 0x6f40f3407d81a2))))) (q (q (q (q (w 0x107c03e83de812b 0x2661c185c6812f 0x57204ec0cf0039 0x102c36540b982d6) (w 0x6e40cd40bb8c36 0x34604f8662819f 0x1a6206ac8f10d31 0x3dc00e40dd85fe)) (q (w 0x22ac0ff804281ef 0x4c0048011070e 0x456205866c8013 0x46e23d84ed0909) (w 0x72095c1750039 0x88400e412f830a 0x4ce18784708263 0xbec00bc549002d))) (q (q (w 0x10c20a9c1050776 0xcd41b5824b00de 0x1b6a0aec3bb081e 0x720a9c15d02a6) (w 0x151438440db81b6 0xd5414985cc82bb 0x1b1c0c386f30516 0x1b6c17a82ff003a)) (q (w 0x54c1dd840f05f6 0x1ec08283bb002e 0x2e200bc40f0776 0x1c141fd818d0232) (w 0x18a401782cf0ace 0x634001402f802e 0x2e600b86290806 0xbba08cc1af02b9)))) (q (q (q (w 0x173412a86f3017e 0x740bf828b06f6 0x1b1c08c83a9017a 0x18a405c870305ea) (w 0xbfc01786b5002e 0xbfc03f801c805f 0x5c314802f0cce 0x1fe0bf801c805f)) (q (w 0x72017c02f0d39 0x157c47c40b9885e 0x4660368298817f 0x720a9c4a30369) (w 0x1bcc00e415d8856 0x4661a2811882c7 0x1a6406e83710771 0x7437983b882cb))) (q (q (w 0xaec00e8119113e 0x59406a869901ba 0x596163817a8233 0x720b5c2d502ed) (w 0xaac00e415182a2 0x5de125834082eb 0x9dc47283170ae5 0x157c0ba417b8702)) (q (w 0x161c0a141758632 0xe3402c414380b2 0x60615a805882ff 0x10ac17c8255070d) (w 0x1a8c082801d00f2 0x11415a805902b6 0x8ac273415b8d46 0x115c0ad8734830b)))))) (q (q (q (q (q (w 0xbf418c856b008a 0x48c158415b85f6 0x215417585fd0872 0x1b3414580790f6e) (w 0x16415a801d05e6 0xbec02286a302b6 0x56e15b801c80f3 0x16203cc2fd00f1)) (q (w 0x36400e40898112 0x61e01c81f881b3 0x720c8c40300f1 0x150c02c419b8f6e) (w 0x1840dc81c4834b 0x15ca041c083027e 0x15942a688e70622 0x3f41d983ee8367))) (q (q (w 0x6d61d7805881fb 0x502065c0cb0039 0x1e437040418082 0x14e02980788283) (w 0xaca00bc411002d 0x18402441bb839a 0x6f607582e08093 0x142013c035004d)) (q (w 0x92c14a405185a2 0x79e1258468839b 0x2420fbc54d0ae1 0x11e400540918522) (w 0x29e05382248017 0x162104c58700b1 0x144c02c42138a1a 0x8a61b380588443)))) (q (q (q (w 0x16210fc21f00b1 0x160402c423b8762 0x99e2be805884a3 0xea02cc57f00b1) (w 0x15ac229403b8ad6 0x9de2b5845484e3 0x7213ec56b08ad 0x4e400e4127824e)) (q (w 0x48e091801c8273 0x72094c1290039 0x1b400e4285886e 0x326064801c80db) (w 0x72061c0c30039 0x60c00e417d82fa 0x336066801c8307 0x72034c0690039))) (q (q (w 0x5cc00e406380c6 0x5c60b8801c82e7 0x72147c2f90039 0x53c00e414b8296) (w 0x5260a4801c829f 0x720a6c14d0039 0x884133401d828e 0x67e126819e828f)) (q (w 0x93606680c30c19 0x32606c80c90c19 0x24c09783c50155 0x183206cc069019e) (w 0x3620dcc1b10372 0x4fc145860d009e 0x13e1758123024e 0x52a06cc0630155))))) (q (q (q (q (w 0x49c15c413f8252 0xa4e093860c8523 0xfc40b3c16704ed 0x1f403d83de84ef) (w 0x32c06d860c852b 0xaae13581508533 0x69a151c1fd0545 0xac6299844f0256)) (q (w 0x326064806302a1 0x15d2159c0630299 0x2c62b282e50162 0x59e2218167092d) (w 0x58415ac1830125 0x4409680ee82c3 0x224104826681df 0x7ee1fc81fa825b))) (q (q (w 0xcc215bc387113d 0x85407442c380de 0x63c18f41cb8396 0x85604e82ac831f) (w 0xb3627083a50396 0x514167c85b0111 0x516274841f059a 0x227c00084950111)) (q (w 0x5420b88a71156 0x138428d8501074a 0x862166c33d0a3a 0x51416681cb8396) (w 0x138428c83a502f2 0x216c11041458a3e 0x13a420f8145059b 0x186c0848088828b)))) (q (q (q (w 0x426280840b00a6 0x4243318001059d 0xf2c00789670732 0x107c166818f056e) (w 0x146c28083a509d2 0x4260a282bb09c2 0x63c15bc15d056d 0x51408481cb04de)) (q (w 0x147c2708519074a 0x13841d282b68213 0xf2c0fd800e828b 0x146c1d2889f082e) (w 0x63e084814509c2 0x5420b84ab05dd 0x14c1108179080e 0x146c28c83a5001e))) (q (q (w 0x51428e851f09c2 0x5942a4818f0576 0xbf444f41098212 0xe94270810902ba) (w 0x42628f851b0586 0x596274841f059d 0x57445380011155 0x138428083a502ca)) (q (w 0x51416b82cb02cb 0xb1c0b241458212 0x426084814505a6 0x99a0a2c24b0591) (w 0x426125810909ba 0x9420b2c17f07d5 0x1474128418f82fe 0x5040c6817f002a))))))) (q (q (q (q (q (q (w 0xff4203862f0e4a 0x63603d8181002e 0x6341d2815d05dd 0x63408487668397) (w 0x1a72084c1cb0386 0x72c0e1810905fe 0x2241334109831a 0x72e0c08266831b)) (q (w 0x12aa0fdc2fd0cc5 0x146408483c10302 0x4260ae81cb0a3e 0x5bc03cc40b00f1) (w 0x42626e810884a3 0x1b3a137c2e30949 0xbec34b42b787f6 0xaae15582948587))) (q (q (w 0x542163c7dd02a1 0x37a164c069019a 0x71206fc111039e 0x1841d2839b0a0a) (w 0x22c0c7836280c3 0x73e0bf80588117 0x175c48185b301d9 0x92c09240ed8ba6)) (q (w 0xb3609182ea824b 0xb3e0e181bf1141 0xbd417f83710d85 0x18c04942dd85f6) (w 0x3b6076835e85c3 0x10f42f8822b0055 0xe62015c129024e 0xd42172c09d00ba)))) (q (q (q (w 0x55c023803300c2 0x5441e481270be2 0x24c031817d003a 0xb9414582cd034e) (w 0xe6417986d304a6 0x152019c2fd0a92 0x1ebc15a404781fa 0x92c373405584a6)) (q (w 0xbac091809281fb 0x54e0fe815282af 0xad62a4840b0e51 0x542172c0690be1) (w 0x55a174c28500da 0x1bc0bb832d050e 0x48c037820c82ef 0x14040008088841b))) (q (q (w 0x82417cc26705df 0xc5e037832c8623 0xca60c4831f8496 0x1b4a0b5c20902d5) (w 0xa1c14d82f702ae 0xa1e01986e70312 0xa1c16a807f064d 0xad431a80330dce)) (q (w 0x39411681568067 0x17c2072c6e7065a 0xa22116c0db0516 0xad6373828780de) (w 0xaae03d807d0555 0xcc6369803311d9 0x1b0219ec3c71065 0x49c17243418066))))) (q (q (q (q (w 0xad2172c14b02a2 0x36c2f842b58682 0xad2172c2e50196 0x98207ec34101fa) (w 0x1b9c39480e500fe 0x98617a86d281cb 0x82401986a901ca 0x84410240e58dce)) (q (w 0x3340618204856b 0x844122801d029a 0xc9c11c812305da 0x18415a420580fe) (w 0x4a4093843904fe 0x1860318151003a 0xcc354817504c1 0x1b9c07e872901ca))) (q (q (w 0x10f409182b881cb 0xb9405c82850472 0x15407286e7065a 0x3f619886e70516) (w 0x33e06782590be1 0x70c145802b05d9 0xae0c4843d0456 0xba401580b9027d)) (q (w 0x8b2015c0e50dce 0xae072802b0196 0x49c09c80cf0465 0x24c04d82ed0252) (w 0xac192818302e6 0x98407e86e70066 0x9fa015c0330d52 0x48c21c80930136)))) (q (q (q (w 0x5c41f440cf8252 0xbec01540e582fa 0x1aa417f80330d52 0xdb4228402b8066) (w 0x3f603781a88067 0x71a091c3230555 0x42423b413f8476 0x71e1e081fd0546)) (q (w 0xa7a116c321053d 0x19c116814100f6 0x3c40b6860c848b 0xb2c2f982c1055a) (w 0x8ec17781aa81e3 0x10c400a86b10212 0x6042d083c101e2 0x1a6404e85490282))) (q (q (w 0x3c63318067048a 0x227c10987550545 0x10c40ae828f0212 0x60412386db0782) (w 0x5b601584f100ce 0x6d444f821304cd 0x19c0c08217086a 0xc1c0b6814100f6)) (q (w 0x542078c66301e2 0x5b6166825305c2 0x1822122c25302ad 0x72a123c28b024e) (w 0xbcc36341cb8112 0x9863eb81ca84b3 0x8bc1e382350a65 0x8be0c081cb048a)))))) (q (q (q (q (q (w 0x13a4117840704b1 0x8d60158261045f 0x72a12cc18105f1 0xac12c86b50966) (w 0x68415682cb045e 0x8be189809d046a 0x3661f280d90125 0x8ec0d381ab0442)) (q (w 0xf0421880150212 0x3c40338181045e 0x88420386668443 0x2410981aa845f) (w 0x8ec0da828f0212 0x6041e080150862 0x3c40338221045e 0x19c0c081228013))) (q (q (w 0xbf4004814100f6 0x15240a0400981e2 0xa2c0648244802b 0x8ec0a380928193) (w 0x6042188435078e 0x4ac09783e881e3 0x1ec17a86c301e2 0x24312840b0282)) (q (w 0x1a64448801481e3 0x3c600480f10213 0xe1c109818f1119 0x48e0c0815d051e) (w 0x54405b80250269 0x18c1e382b30156 0xa2c1668245034e 0x94c33740258b8a)))) (q (q (q (w 0x94095812f0126 0x961e9840b0246 0xacc0a880db048d 0xb340498063025e) (w 0x2422055c69704a6 0x52c0a88069048e 0x48e145890a816f 0x2dc06580db043a)) (q (w 0xbec30f814100f6 0x94c48540b7804a 0x2dc095812f0126 0x3c401281410a92) (w 0x6b413040258012 0x96015802509e2 0x186c17d85250229 0x2600480250cc6))) (q (q (w 0x211a012c08d027d 0x804033809d0eee 0x2de033829e811b 0x50434c80d51122) (w 0x2743bb82ac81e3 0x8040748891022b 0x3c600480f10282 0x542095c19b0c19)) (q (w 0x18c097860d01b6 0xb341758093024e 0xee4145807b04a6 0x3c2097c0f10d32) (w 0x1a62078c12f0a92 0x101c36d808d04b6 0x2360c081410012 0x234097c0670555))))) (q (q (q (q (w 0x19c0198294826b 0x1b8c0bf816500f6 0x10c2019c135011a 0x52403880a30302) (w 0xc0408983430206 0x1ec033807d052a 0x940cf407180ae 0x1c2012c3c10112)) (q (w 0x3c409a803307c2 0x142019c08d0012 0x234019807d021a 0x102c0a040338012) (w 0xce019862500a3 0xcc07882ff0d01 0x19c031833c8067 0x91434b407181d6))) (q (q (w 0x56c03882fb05e6 0x9241fc814080e3 0x6040e7407180e2 0x26004803300e2) (w 0xca038c2ff03c1 0x604012408d85fa 0x19c04e8846804b 0x2604680088147)) (q (w 0x47a046c54903c1 0x2aa078c08903e2 0xbec03d854905e6 0x2401982fb011a) (w 0xce10f81768013 0x1ec24583370141 0x1a8a046c4f1035a 0x87c14440a1872a)))) (q (q (q (w 0x85a055c00900de 0xbfc32e4103866a 0x44e10f8316821b 0x13c410f87550319) (w 0x4d6055802b0012 0x2401982f70cc1 0x44a019c0ab026a 0x260198009052e)) (q (w 0x342019c207062d 0x44e00480ab8322 0x77c452818b01d9 0x34400440ed88f2) (w 0xba409488a0826b 0x1f4072825505d6 0xf7417d82a11216 0x44c2a481350226))) (q (q (w 0x32c06d821c8227 0x36e20780088197 0x3940b641138226 0x4fe1148184826b) (w 0x1a6405480e50771 0x34c2d041498f0a 0x1f409a41498292 0xa0c0e181a482cb)) (q (w 0x59414280b9113e 0x18940a481410772 0x36c312815b0d32 0x100c0a040db8226) (w 0x71403182448293 0x124123801c82cb 0x242c12280e500c6 0x7648c833705f6)))))))) (q (q (q (q (q (q (q (w 0x18e03e81350d2d 0x1f400e841f05f6 0x40200ec15b05e6 0x761e9801d05f6) (w 0x2e445082130309 0xbcc34b8063050a 0x56c00e84e905f6 0x228200ec19105ce)) (q (w 0x1a5c14280b906e2 0x56c17d82f300c6 0x64400e82e70962 0x36c08980090056) (w 0x7617180f08013 0x2284123834f0091 0x58c065825505d6 0x242c17d828b048a))) (q (q (w 0x102c0a081130a92 0x12004c0db0012 0xb440f880730372 0x5f40b88092800b) (w 0x18e06e80088093 0x8fc156819b0df5 0x18c1008777013a 0x422031c1130012)) (q (w 0xbf400480630182 0x1f442340098012 0x1c8c0a1810c80c7 0x240b580090056) (w 0xcb40b0805880e7 0xa5c02cc209028e 0xbfc05681ad0cba 0xeb2056c0090056)))) (q (q (q (w 0x2410480bb05a6 0xac39180ad00e6 0x1cc096800880e7 0x2b617a827880e7) (w 0x6bc25f83050031 0x1660c480588033 0x2205dc13905d9 0x1b2a004c07300b2)) (q (w 0x174059405982b6 0x16602c861b0c5e 0x1ce05c841b0295 0x125a059c4a108d5) (w 0x1972039c16700e6 0x1c5a065c07f106a 0x6b425f885b083e 0x1d84351807d0196))) (q (q (w 0x242af802b09e2 0x187a065c2ff03c2 0x32e17f80cb081e 0x17c11181ad0481) (w 0x9cc0a682ed0cba 0x92c18b820d0352 0x1a5c17e869900de 0xbfc42d82f7083e)) (q (w 0x32c004802b09e2 0x36e15781528197 0x242af887f0055 0x5042a480ca81cb) (w 0x18ba080c0e501e3 0x20d2084c09d00ba 0x4362a4862f00fe 0x80c12081db044d))))) (q (q (q (q (w 0xe0c0bd805f0b8e 0x109c08d88b102a2 0x1f5c42d841f0842 0x157c278854d05ee) (w 0x17e01581ad0012 0xc9a089c3a70cd9 0x1424089827b0536 0x19b416a807f00be)) (q (w 0xc6401588ef0c5e 0x394080810d0212 0x103c06585490196 0x3960a280ca80bf) (w 0x32c16b805f0145 0x14c25986da8147 0x54015800907a6 0xac27880cb0146))) (q (q (w 0xbf418387d68203 0x40601584f10202 0xcec24581a10229 0xf4c02986db097a) (w 0x2401584f10196 0x32c10080a3002a 0x232c1a384508147 0x107c211842900ce)) (q (w 0x157c278805f10b6 0xac25f80090a9a 0x241e980530cc6 0x17c1e080a30202) (w 0x42625f81fa8203 0x5606581010029 0x1b6c2da808d0281 0xbf41838663002a)))) (q (q (q (w 0x241a480a30212 0xac278805f0196 0x23602f80e5002b 0x17c00a830b0195) (w 0x28c391861a8147 0x15e2072c02b011a 0x10a40f384411196 0x157c11e841f0846)) (q (w 0x186c25f80090a9a 0xf04015808d0146 0x17c00a80e503fa 0xf2c1b284888203) (w 0x11419181c70206 0x32c153832f0202 0x28c02f80150496 0x152402240e581ca))) (q (q (w 0x12fc07286290b6a 0x234051861b035a 0x54125802b09e2 0x5606582a700be) (w 0x3a022c0f10816 0x5406581310816 0x5c02f80450496 0x1fc031400f802a)) (q (w 0x1764371401585b2 0x9b401d40458d62 0x210413b83ea80bf 0x236195804880c7) (w 0x3c17a82050d99 0x1a8a051c14105b2 0x19b408280a300b2 0x28e00784030282)))))) (q (q (q (q (q (w 0xce125800f0065 0x1524065c90b0d31 0x2400b834881cb 0x10b41ba40f18066) (w 0x7fa080c3eb06e6 0xb1404780fb0516 0x4041ad849b03ae 0xbd4361810184aa)) (q (w 0x3c075869900f6 0x13541e080090a9a 0xac1da84b108f2 0x1ec08080ca8207) (w 0x3c075810305f6 0x13541e080090a9a 0xac1da84b108f2 0x40407480468203))) (q (q (w 0x45c07f4047801e 0x12642b881950892 0x13bc29685010b96 0x1e7424184e909d6) (w 0x12c40408373066e 0x15342af802b08f2 0x23c09540818012 0x1a641dc837700f6)) (q (w 0x1b8c040827503e2 0x13541e0800f01d6 0xcc0788047055e 0x3fe0cd821c81d3) (w 0x1a5c03d8377011e 0x1a9404081f105e6 0x11c07482fb0a92 0xd2400780eb055e)))) (q (q (q (w 0x13541e080090066 0x13c361404781e2 0x1a04040c00f05ea 0x104c1cb8076811f) (w 0x13a42b484830016 0x172c28085030a5a 0x157c2d388fb0612 0xac25884790a9a)) (q (w 0xed404785490012 0xda400780eb07a6 0x13a005c4d50782 0x1ac402d86c3001e) (w 0x67202dc6e30012 0x16c2a4834905f6 0xd2407880470016 0x4bc005c0090066))) (q (q (w 0x34c0408698808f 0x1fdc10d405b801e 0x11e4258879d0342 0xdc428788a080ef) (w 0x6dc1a182f30d2e 0xcdc02d80d300ee 0xcc2a6804306b6 0x3ac26a802b0012)) (q (w 0x15c1ac834b001e 0x36202dc00b008e 0xb7425080ef02f2 0x6dc19980c700b6) (w 0xcdc1a1834b00ee 0x15c021835906b6 0x2c02383c109aa 0xac07580330a9a))))) (q (q (q (q (w 0xa1a005c00f0012 0x198a019c24b001e 0x2e00580330e9e 0x5440a580690525) (w 0x1a40938332808f 0xa2c0a883df0296 0x13a409c81d080b7 0x245c118809b05d6)) (q (w 0xf7c023833701ee 0x1ec25f828b0532 0x152434c82f50d86 0x3c019802b0016) (w 0xf7c1a580fe80ef 0x152403d828b02be 0x3c145815e8103 0x26c0948232811f))) (q (q (w 0x9ac07b814f0462 0x20404783df058e 0x241a4807b01ca 0x2c03b820105f6) (w 0x2e019800f0a92 0x16c16182f10195 0x152403e806700ee 0xcc007807b0016)) (q (w 0x1de20583488017 0x2c029866302b6 0x1ee0048033001e 0x1b0a040c24d008d) (w 0x2a407b82f504a6 0x1a64331800f0f0a 0x1ec00580530066 0x554058407b8012)))) (q (q (q (w 0x22ca047c7cb061e 0x2c625f891707b6 0x1de004803300ed 0x2ee04d80bb03a1) (w 0x74c22f81d91189 0xafc20a800f0012 0xc341ec800908be 0x11f436183f9008a)) (q (w 0x13ac2af854d00f6 0x2c02986990056 0x31e03b80330012 0x36c23c810b01d9) (w 0xfe436d86e3008a 0x80434c80c7080e 0x1dc0828053097e 0x242a6807b0abe))) (q (q (w 0x8b400580330056 0x19c00580530066 0x29a022c00900ee 0x117c46284df0132) (w 0x85416586b1061a 0x266004855f0342 0x8404787d703c9 0x171c2e0837d044a)) (q (w 0x2d41c1837f02aa 0xf6c1eb847b0742 0x122c2428893067e 0x11f400780990366) (w 0x1a6421188b10abe 0x153425f885b0162 0x324361802b0012 0x1a6404e814b023a))))))) (q (q (q (q (q (w 0x11442d841f0162 0x1ec0058053001e 0x1dc03380330056 0x1a40d140218012) (w 0x502022c1510296 0x2e00580210066 0xfec00540218806 0x18406782ea8067)) (q (w 0x4a029c00f0016 0x52c022806d0252 0x6241b8805302a2 0x28405e800f0042) (w 0x8415381af0752 0xb541e740538056 0x3c01080530d46 0x18c1c7405380fe))) (q (q (w 0x2c05c837104c6 0x1fc03e82e90012 0x1fc03e805b001e 0x2e41c7406d801e) (w 0x1cc1db837100b6 0x24153840d005e 0x1fc03e82e90016 0x1a92017c053001e)) (q (w 0x10342a4869d00e6 0x24029807d005e 0xc64284807f0016 0xa1415e402f8066) (w 0x1de094848880a7 0x188c0c48055064d 0x3c15382f505be 0xbc31786470402)))) (q (q (q (w 0x28c005402f8042 0xb640f7846a80f7 0x98c1b8866104de 0xb1c05c806305ea) (w 0xba4005800900e6 0x1ce007807f00fa 0x1ec039806d076d 0x1a92036c00b07f6)) (q (w 0x1fc32e80290166 0xfec036807b00fa 0x3c01080590016 0x1dc0a54029805e) (w 0x24a029c05305d2 0x14c0b981830242 0x18bc17a862306e2 0x2b400782070042))) (q (q (w 0xa4317861b0c3e 0x3c010802f00b2 0xbe03f820e8053 0xa400780210c5e) (w 0x1ce007802e80db 0x188c12a805500a5 0x3c2a4861f05ea 0x17446b827880ab)) (q (w 0x1cc02ac00f00aa 0x812014c02900da 0x3435186cd05aa 0x18bc35c807b0032) (w 0x3c010800b0056 0x8cc03481d480bb 0x1b6115828b0392 0xc6401580190a11))))) (q (q (q (q (w 0x1a5c031805a8033 0x3c00580090d4a 0xd6c2a4807d00fe 0x1ac1fd800d114a) (w 0xa4015800b0032 0x22aa035c02900ba 0xa04007866100da 0x107c05c885b09d2)) (q (w 0x2403f807d05d2 0x1982036c00f0312 0x1f403f801500b6 0x1f417a806d058e) (w 0xb1a036c00f00fe 0x1a9400a803700c6 0x1fc00580090cba 0x1641fd806d00fa))) (q (q (w 0x3c010800b00d6 0x191a00ac02900ba 0x54014805d0032 0xbb409c828c8033) (w 0x5cc0c180930136 0x188c13c825500a6 0x186c30f820705ea 0x54258801900b2)) (q (w 0x11e4007802100ba 0x3c01780290056 0x5402a862e802b 0x2ec04940158042) (w 0x660b981830472 0x54014c40f0015 0x542928140802b 0x1e8c34a402f8042)))) (q (q (w 0xd740ad85010d32 0x9f42a6800f005e 0xde00a80090016 0xd7402383ed0091) (w 0xee40688377010e 0xd2403e803705f6 0x50400784e90052 0x24005827d0042)) (q (w 0x97418e4037802a 0xcdc23185cb03c6 0x1084213809711f6 0x1a9404281f310b6) (w 0x1a6434a830907f6 0x504007802f02b6 0x2c2a6802b0042 0x14e00480150abe))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052191273),(1,869282694717415468),(2,497709930984333896144040493100),(3,8449514115398290841644),(4,1867902),(5,1867872),(6,56628808704041),(7,1867821),(8,128657491853459),(9,128657491853475),(10,1867969),(11,1638425),(12,1062955627482193964),(13,468400752277372933),(14,100616656371814),(15,7121262966551390388320),(16,1867861),(17,1044904939383906359),(18,7416352310089361440864),(19,1153050712592744550),(20,1867801),(21,1867876),(23,125355600281640),(24,8707705468840966250540),(25,1867863),(26,15638241382),(27,1026920777914302504),(28,100067035111527),(29,1076488965479981159),(30,257510872681758054504749842456),(31,100067035119783),(32,31435871668058053327265809),(33,905332388095271008),(34,544757697253818850979743432748),(35,544751652624720777833869738028),(36,11678261401),(38,7084238822330750910504),(39,60755606827625465990610988),(40,14228652057),(41,68915487021986816696156200),(45,8117526761967908454444),(47,1076488965278654567),(48,524943100433042791730879668268),(50,117661972045908),(51,10805780576),(52,9463439404),(55,12953329760),(56,12886376493),(58,77380034168475377247715372),(60,14227611673),(62,14295441557),(63,12953329817),(64,544751652624720777834205282348),(65,1062942430523858988),(67,8154420252865918189621),(68,16040050790),(69,77380034150460426097049696),(70,71333523232270393856434220),(72,58034084639716687175131180),(74,70126146939164004134969480),(75,117111142948957),(77,102816082649132),(79,105559626350633),(84,6493974536619681030188),(85,116561118822497),(87,954878033189175392),(91,8117432167679740346421),(95,69826371133527),(96,12885336109),(97,10268876947),(98,990902431893364832),(102,10268876933),(104,105564391350336),(106,995412078767800384),(107,4353931536691911606319),(110,105565196386349),(111,8449532129795189547052),(113,127556637737062),(115,9445795941158921568352),(117,11879653420),(121,97318121644076),(122,100616656674969),(123,11678261344),(126,12953395296),(131,70124486732194070666453036),(136,125905155432492),(140,69218825497753863399981120),(143,130857454321766),(145,98966985777196),(146,106115154255968),(147,12550627475),(150,12953043046),(153,118206023295031),(155,1071965574308085862),(156,10805797005),(157,8052366703741283899272020667547652),(158,7416419872882415575084),(159,8707921651516134178860),(160,14228652116),(164,14228652129),(165,120957017735316),(171,12550783120),(173,99517144965164),(174,14832853088),(177,1794235),(178,1062952328209137708),(180,125904282460184),(183,83571407069208),(185,12953329823),(186,58337570450699909746565164),(187,140750441898080),(190,10805780625),(191,122609975935072),(192,17248010336),(195,584362711161498060632718368812),(196,12953460780),(200,14227873857),(201,4705994452035039537439940606623880),(203,98966247743540),(204,1044961020786016300),(211,11879563308),(216,92919806844972),(221,1062975419631083653),(222,1153047412648255532),(223,15906480172),(224,1058471818325942316),(225,15906725932),(226,1062946280089681964),(228,1062946280492531756),(229,8456552544),(230,70125778116882415158607968),(232,1062946280492335148),(238,4685941425712683933737),(240,105565196288045),(244,8560181062994285076582),(245,968384432145981542),(246,118210990227558),(248,100616656707686),(250,60480052568134),(251,69827176546398),(252,8707655929794820931628),(254,15638012006),(259,106114751733804),(261,125905424130092),(263,869295344135118892),(264,102815814148140),(277,129205167022124),(283,116561655931021),(284,106114751643692),(285,122606217838688),(289,8523595838),(290,12550537260),(293,17248559200),(294,864780199165861952),(295,69218419556781605782618156),(296,116558434132033),(297,12550791212),(298,15772114988),(299,8671001141773501300780),(308,72242025639121463295442988),(312,1004420375252033633),(318,141300130111585),(325,12550692908),(327,14832738400),(328,129205166825516),(335,8117432171531856248885),(337,9445804952206466400352),(344,633896635297761134148405952556),(347,117660227215418),(349,15906676780),(356,990879889220476972),(358,1532063),(359,1067472970534256684),(369,15637749862),(385,125907236102188),(392,106111328247849),(394,217710416576588),(397,1031434277172854828),(399,12953452640),(400,121501739647029),(404,12952797228),(409,108312768168068),(412,105564390989864),(420,105563317854232),(425,954875284611965060),(430,9445804952204318916652),(432,118210990497894),(433,14362935495),(440,129205166456876),(443,842266049990410284),(444,8707894634869057962028),(456,120407396073604),(458,116560715481141),(465,66497819971824075770593324),(476,12886425653),(479,116561655562312),(480,14027399264),(487,106115221422124),(488,869295343664939052),(490,4095654622005155168302),(497,14228324449),(502,16040452198),(505,572022030372397118),(512,71335183583371458252169318),(543,105565599039541),(552,999920077515260000),(587,122060220735590),(592,11745435750),(596,69218936178212807294337126),(608,15905841244),(610,109963243167796),(619,968384433085423718),(633,100616656568422),(644,12214337590),(645,8560194562796574277764),(667,100616656592998),(691,118210453495961),(711,810737003167514689),(720,109964048375872),(738,116560716103832),(741,69826908110910),(746,38387305919409498479984711),(759,828750302635261975),(766,954852191243370580),(772,810737003167514676),(774,864780198695960640),(832,117110873784372),(845,1053962173800874068),(887,117110202613812),(908,117659824562228),(965,968374536876777616),(1003,59380540940324),(1017,128655344099495),(1025,118210789040281),(1036,12282150951),(1066,14832853179),(1067,117660629770304),(1069,8523710556),(1072,463904850171043881),(1074,69826236915797),(1094,14362542165),(1104,1053962173263806516),(1105,38387305919409498479771664),(1106,463926291654434857),(1138,4095654622005155168305),(1149,572024229194113079),(1157,12483723329),(1160,887268507200036962),(1185,69826908110942),(1196,463901001746030614),(1198,4685936917165052977193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x21c02d84a10091 0x50403e800f0772 0xa41a480530042 0xce401b8009002a) (w 0xdc014834900a6 0x4ea01bc0150012 0x76c12f82a50036 0x23941ea831501ae)) (q (w 0x12fc18485cb07e6 0x13ac004854d0016 0xbec377802b09de 0xdc04f80210282) (w 0x90a00dc00b002a 0x152434a830908c2 0x27c00d885b05f6 0x2c0108141006e))) (q (q (w 0x50200dc009002a 0xde00a80210d02 0x140429584d50989 0x3ac34a83090b96) (w 0x3c017803702b6 0x13a4005827d0a9a 0x2400a80290692 0x7d42ea8942805f)) (q (w 0x3c36d80750a02 0x13a4004854d0016 0xde01584ef09d6 0xbc17d80d1081a) (w 0x6c004800b04fa 0x1042ea402f802a 0xc24452895d1146 0x240ee800b0056)))) (q (q (q (w 0xbc04f82fb0dde 0x840a084eb09de 0x6c25880150016 0x244404b402f8056) (w 0x504014834910b6 0x11e400480150042 0xbc015801b0962 0x1a9426b84c48037)) (q (w 0xa41a485490066 0x6c00580210282 0x126a017c0150012 0x3e4401835b1032) (w 0xd242a483fb0d4a 0xbc23c84b10052 0x153401081410056 0x5400d800b0012))) (q (q (w 0x3ec041860c8043 0xee41bb84f30f16 0x2400780bf0dc6 0xfb400a800b01a2) (w 0x2413e835d0a02 0x3c00a800b01a2 0xd241fe804c805f 0x9f415780370052)) (q (w 0x2c068809f0012 0x13a40108015005e 0xa601082fb0036 0x2c004840f0691) (w 0x4da019c015005f 0x11141b181f70a02 0xcc026800507c2 0x6c157800f03e2))))) (q (q (q (q (w 0x34404f80090abe 0x1b6a002c0150016 0x13416883fd027a 0x143eb81a1005e) (w 0xac007809f01a2 0x5400d82af0016 0x1601082fb0052 0x2610881b10391)) (q (w 0x12005c5450009 0x134c002400f8a8e 0x6e1a28004802b 0x12010c4d10009) (w 0x124400240298576 0xbe1a680048057 0x12019c4cf0009 0x93c0024037891a))) (q (q (w 0x1260cc80048083 0x12026c1c10009 0xc0c002405382d2 0x1660de800480ab) (w 0x1202dc1bb0009 0xd4002405d8636 0x18e2548004806b 0x12035c2570009)) (q (w 0x39c0024027804e 0x1ce1bc800480db 0x12003c0070009 0x44400240758416) (w 0x1ee04a800480ef 0x1203ec1190009 0xbd4311400581be 0x4cc34b4017802e)))) (q (q (q (w 0x1d401840838d2a 0x7b40f587f30722 0x7140e48237005a 0x2c03a820700e6) (w 0x6240e440318726 0xd840f681e9007e 0x8dc0e2408583fa 0x5c04140498092)) (q (w 0x5e0188163010a 0x1fcc071836f0081 0x7140e4823702c6 0xb8c03a820700e6) (w 0x47a018c3930016 0x9a40e8803f006e 0x9c420e8139038a 0x58c2e281730472))) (q (q (w 0x2c1c980170062 0xde17b86968063 0xc40b1803f85fe 0x1a8a020c0290063) (w 0x13a402082ff10ca 0xf3a018c00b0062 0x81c0b2404185be 0x10600c804100ea)) (q (w 0x5c38c83210729 0xc400583190082 0xfc42a8030802f 0xc420f84c1002e) (w 0x1a5401a8022802f 0xc1ca40238d2e 0xe011800b00fe 0x91415480bd00c1)))))) (q (q (q (q (q (w 0xd40c480490342 0xa018c29d0016 0xada00bc01702c6 0x1c6403282f502ea) (w 0x58c17f8022807f 0x8ac0084017802e 0x16c0e4801b0666 0x18c03a820700e6)) (q (w 0x2c1f140118516 0x216c212869a8047 0x10627481bf0386 0x19600584030d45) (w 0x5d435c807f0061 0x5c008800b00ca 0xfc01180030046 0xe00b800b0082))) (q (q (w 0x3c00182ff00c9 0x4600581488007 0xaa001c12d0006 0x2940c940178036) (w 0x91407980a902fa 0xb8c03a82f50d86 0x1a640a080d105fe 0x3c001800b0322)) (q (w 0x6e14580628007 0x86a018c00301f9 0xf0402180eb0802 0x5bc03a802900ae) (w 0xb8c34c81e10816 0x13a01fc00b0282 0x106005825105fe 0x19c06e83770101)))) (q (q (q (w 0xfc17d80d50082 0xfc17d843f0016 0x4b401fc0030062 0x22340bf84968083) (w 0x104012800b0282 0x172012c003007e 0x96012803100e2 0xc604481810115)) (q (w 0xf040c480290a65 0x7f4001803f8496 0x94001801e8083 0x10e14788a0803f) (w 0x3141e081cd004e 0xc00f81fd0496 0x7c17f8040803f 0x9e0ae8042803f))) (q (q (w 0xdc447d844108a2 0x242c2af80670782 0x1a640f08695032e 0x215a020c00b0282) (w 0xbec17f83b90036 0xc00f81410082 0x5da00dc0250016 0x9601b801f8496)) (q (w 0x10600180378652 0x10417f80030651 0x504203869c8083 0xbec2d040438016) (w 0x6c02081410086 0xa4151401b8016 0xc2021c0890302 0x30c3044031806a))))) (q (q (q (q (w 0xd614583a30592 0xa3c167813f1141 0xbcc34b803502ba 0x1a640f0819700ce) (w 0xc00586a3025a 0x10c018404f8036 0x6c02780410182 0xa402440038006)) (q (w 0xe00780028037 0xae01780770055 0x1bc00f800b0b89 0x94403e401f8046) (w 0x104436d40238016 0x94400f83490046 0x8e096801f8016 0xc0c8801d01a1))) (q (q (w 0x72c0058023003e 0x159c352401d803e 0xc00586a307ee 0x740018125003a) (w 0xbfc1e88002803f 0xd200fc01f003a 0xbf40338371004e 0x4634c80111216)) (q (w 0x35414f80d100cd 0x7c005801105f6 0x3c001801d0a6e 0x18400280e08007) (w 0xb340ab81270472 0x5a002c25305d6 0x4603a8015037e 0x1a6c0df80190009)))) (q (q (q (w 0x1a8c17f816304aa 0x2c35183950016 0x112002c403001e 0xa2c20f85fd0186) (w 0xef401e856f08ca 0x1404366852d0622 0x4006826502b2 0x12e4430895903be)) (q (w 0xac00586a30cda 0xa40c480330a12 0x1c03f81050632 0x603f820f0006) (w 0x417f800b0d45 0x600780050806 0x94002c033007d 0x400282ff0002))) (q (q (w 0xe410c4001801e 0xc01480750392 0x1d4010801a800b 0x2c2068702800f) (w 0x13400940018002 0x620180008027 0x5617f8189063e 0x3c00a8001006d)) (q (w 0x8407580048003 0x5600080dc800b 0x2a40e4809b01ed 0x5e014807501d6) (w 0x41a4800b00a1 0xee420180168033 0x2c0a0800f0d32 0x8ec0d340178002))))))) (q (q (q (q (q (w 0xcc1e0806d0562 0xefa00dc1810052 0x3c06a801b0812 0x2c0a0801701a2) (w 0x5e00080190c4a 0x5600b800f0029 0x54005807900a5 0x43c02d850a802b)) (q (w 0xa7c00380050012 0x64406a86990772 0x5407580210052 0x86a002c0010016) (w 0x1d4025802d030e 0x1ea003c0150006 0xe4c1a9803b00ae 0x2c00180150712))) (q (q (w 0x7e41c5805e8013 0x2c001823706a6 0x5c0088012802f 0x16429681810012) (w 0x140038333015e 0x8403a80eb00aa 0x2aa003c00b0052 0x11a004c00b0002)) (q (w 0x1ac400686c300ce 0x400480d50cc6 0x360058003002a 0x1a4164806b004d) (w 0x242c304801180ce 0x1c004800d05f6 0x163c306400d802a 0x36000800d00ee)))) (q (q (q (w 0x1ac44ac80670bdd 0x5416d86990cc6 0x2409180010006 0xcca001c007001a) (w 0x15416880f5020e 0x1e00a802101d6 0x24400a80670591 0x1c00480d50d32)) (q (w 0x2c00a80010006 0x242a009c58f001b 0x5403b82fb0022 0x1c00480130023) (w 0x34091800d0006 0x12001c00100e2 0x4004869905fe 0x1407a824c800b))) (q (q (w 0x400a80030012 0x1a640668090800b 0xc17f8001002a 0xe00080050d32) (w 0x1600080b70029 0x64400881230c11 0xc17d800b0006 0x232001c00100e2)) (q (w 0xa7c014807501d6 0x1a6406a82ff0772 0x1e0058001002a 0x1a6400380090009) (w 0x16005800101aa 0x19c06180270295 0xbec48581270522 0xc0028191002a))))) (w 0x3c00080710016 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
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
  intro h3 h14 h28 h30 h33 h44 h56 h58 h60 h62 h64 h94 h95 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2223 44)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z970,(R u44 Z2234 44),Z3906⟩,⟨(R u71 Z319 71),(R u120 Z1212 120),Z2541,Z4004⟩,⟨Z541,(R u30 (R Z1521 u14 14) 30),Z2806,Z4104⟩,⟨Z797,(R u37 Z1880 37),(R (R Z3262 u95 95) u123 123),Z797⟩⟩,⟨⟨(R u1 Z45 1),Z1022,(R u62 Z2332 62),Z3943⟩,⟨(R u71 Z363 71),(R u57 Z1248 57),Z2639,Z4024⟩,⟨(R (R Z623 u5 5) u14 14),Z1650,(R u120 Z2895 120),Z4130⟩,⟨Z864,(R u101 Z1937 101),Z3382,Z864⟩⟩,⟨⟨Z160,(R Z1099 u150 150),Z2382,(R Z3963 u14 14)⟩,⟨(R Z462 u14 14),(R (R Z1391 u89 89) u123 123),(R u60 Z2667 60),Z4049⟩,⟨Z689,(R Z1734 u33 33),(R u57 Z2927 57),Z4161⟩,⟨Z897,(R u120 Z2051 120),Z3505,Z897⟩⟩,⟨⟨Z285,(R u7 Z1146 7),(R u44 Z2436 44),Z3983⟩,⟨Z490,(R Z1445 u124 124),(R u101 Z2729 101),Z4070⟩,⟨(R u71 Z740 71),Z1799,(R u62 (R u57 Z3112 57) 62),(R u71 Z740 71)⟩,⟨(R Z938 u3 3),Z2170,Z3668,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z996 u28 28) u148 148),(R u44 Z2238 44),Z3919⟩,⟨(R u71 Z327 71),Z1219,(R (R Z2566 u58 58) u178 178),Z4008⟩,⟨Z578,Z1560,(R Z2829 u56 56),Z4108⟩,⟨Z801,(R u101 Z1891 101),Z3300,Z801⟩⟩,⟨⟨(R u65 Z65 65),Z1050,(R u62 Z2346 62),Z3948⟩,⟨(R u71 Z368 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2644 u113 113) u123 123),Z4028⟩,⟨Z635,(R (R Z1654 u94 94) u95 95),(R u120 Z2906 120),Z4134⟩,⟨Z875,(R u101 Z1941 101),Z3390,Z875⟩⟩,⟨⟨Z179,Z1108,Z2394,(R Z3968 u14 14)⟩,⟨Z472,Z1422,(R u120 Z2679 120),Z4054⟩,⟨Z700,Z1752,(R u122 (R u121 Z2982 121) 122),Z700⟩,⟨Z904,(R u120 Z2056 120),Z3545,Z904⟩⟩,⟨⟨Z290,(R u71 Z1165 71),Z2465,Z3988⟩,⟨Z499,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2753,Z4074⟩,⟨Z758,Z1818,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z758⟩,⟨Z945,Z2214,Z3754,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1004,(R u60 (R u44 Z2243 44) 60),Z3926⟩,⟨(R u71 Z332 71),(R u120 Z1223 120),(R Z2590 u113 113),Z4012⟩,⟨Z593,Z1568,(R u120 Z2839 120),Z4115⟩,⟨Z806,(R u101 Z1898 101),Z3318,Z806⟩⟩,⟨⟨(R u65 Z71 65),Z1058,Z2366,Z3952⟩,⟨(R u1 Z398 1),(R (R Z1362 u28 28) u155 155),(R u60 Z2649 60),Z4035⟩,⟨Z644,(R Z1658 u94 94),(R u120 Z2910 120),Z4141⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z3427,Z880⟩⟩,⟨⟨Z184,(R Z1124 u94 94),Z2411,(R Z3972 u14 14)⟩,⟨Z479,Z1428,(R u120 Z2686 120),Z4058⟩,⟨(R Z704 u94 94),Z1759,(R u60 (R u57 Z3002 57) 60),(R Z704 u94 94)⟩,⟨Z909,(R Z2086 u33 33),Z3635,Z909⟩⟩,⟨⟨(R Z296 u69 69),(R Z1177 u95 95),(R Z2484 u108 108),Z3992⟩,⟨Z522,(R u30 Z1501 30),(R u62 Z2771 62),Z4084⟩,⟨Z785,Z1857,(R (R Z3232 u64 64) u191 191),Z785⟩,⟨Z952,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3854,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,(R u101 Z2311 101),(R Z3939 u14 14)⟩,⟨(R u7 Z340 7),(R u120 Z1227 120),(R Z2616 u179 179),Z4019⟩,⟨(R Z597 u108 108),Z1606,(R u120 Z2886 120),Z4119⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),Z3324,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1072 u69 69),(R Z2376 u126 126),Z3959⟩,⟨(R u65 Z424 65),(R (R Z1366 u28 28) u155 155),(R u60 Z2656 60),Z4041⟩,⟨Z680,Z1724,(R u57 Z2922 57),Z4148⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),Z3469,Z891⟩⟩,⟨⟨Z188,(R Z1128 u94 94),Z2420,(R Z3979 u14 14)⟩,⟨Z483,Z1437,Z2700,Z4066⟩,⟨(R u7 Z722 7),Z1763,(R u57 Z3012 57),(R u7 Z722 7)⟩,⟨Z919,(R u44 Z2128 44),Z3661,Z919⟩⟩,⟨⟨(R u7 Z314 7),Z1199,(R u57 Z2490 57),Z3999⟩,⟨Z529,(R u30 Z1511 30),(R u120 Z2792 120),Z4092⟩,⟨Z791,(R Z1869 u108 108),(R (R Z3236 u64 64) u191 191),Z791⟩,⟨Z964,(R u60 (R u44 Z2226 44) 60),(R Z3898 u14 14),Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z992 u28 28) u148 148),(R u60 (R u44 Z2235 44) 60),Z3908⟩,⟨(R u71 Z320 71),Z1213,(R (R Z2562 u58 58) u178 178),Z4005⟩,⟨Z545,Z1554,Z2817,Z4105⟩,⟨Z798,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z798⟩⟩,⟨⟨(R u65 Z62 65),Z1023,(R u62 Z2335 62),Z3944⟩,⟨(R u71 Z364 71),(R u57 Z1250 57),(R (R Z2641 u113 113) u123 123),Z4025⟩,⟨Z628,Z1651,(R u120 Z2896 120),Z4131⟩,⟨Z865,(R u101 Z1938 101),Z3384,Z865⟩⟩,⟨⟨Z161,Z1103,Z2385,(R Z3964 u14 14)⟩,⟨Z467,(R (R Z1392 u95 95) u123 123),(R u120 Z2674 120),Z4050⟩,⟨Z691,Z1749,(R (R (R u57 Z2929 57) u58 58) u185 185),Z691⟩,⟨Z901,(R u120 Z2053 120),Z3506,Z901⟩⟩,⟨⟨Z287,(R u7 Z1148 7),Z2439,Z3984⟩,⟨Z491,Z1447,(R u101 Z2736 101),Z4071⟩,⟨(R u71 Z742 71),Z1813,(R u57 Z3117 57),(R u71 Z742 71)⟩,⟨(R Z940 u3 3),Z2183,Z3670,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z999,(R u60 (R u44 Z2239 44) 60),Z3920⟩,⟨(R u71 Z328 71),Z1220,(R (R Z2567 u58 58) u178 178),Z4009⟩,⟨Z580,Z1562,(R u120 Z2833 120),Z4109⟩,⟨Z802,(R u101 Z1892 101),(R u120 Z3310 120),Z802⟩⟩,⟨⟨(R u65 Z67 65),Z1051,Z2356,Z3949⟩,⟨Z386,Z1328,(R Z2645 u123 123),Z4029⟩,⟨Z637,(R (R Z1655 u94 94) u95 95),(R u120 Z2907 120),Z4135⟩,⟨Z876,Z1957,Z3412,Z876⟩⟩,⟨⟨Z181,Z1109,Z2401,(R Z3969 u14 14)⟩,⟨Z473,Z1423,(R u120 Z2680 120),Z4055⟩,⟨(R Z701 u94 94),Z1753,(R (R (R u122 Z2998 122) u124 124) u126 126),(R Z701 u94 94)⟩,⟨Z905,(R u120 Z2057 120),Z3604,Z905⟩⟩,⟨⟨Z291,(R u71 Z1167 71),Z2477,Z3989⟩,⟨Z503,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u62 Z2758 62),Z4078⟩,⟨Z775,Z1822,Z3211,Z775⟩,⟨Z947,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3756,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1005,(R u37 Z2278 37),Z3928⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1224 120),Z2594,Z4016⟩,⟨(R Z594 u108 108),Z1569,(R u120 Z2841 120),Z4116⟩,⟨Z809,(R u101 Z1901 101),Z3319,Z809⟩⟩,⟨⟨Z87,Z1060,Z2368,Z3953⟩,⟨(R u1 Z402 1),(R (R Z1363 u28 28) u155 155),Z2650,Z4037⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),(R u120 Z2911 120),Z4142⟩,⟨Z882,(R u37 (R u7 Z1974 7) 37),Z3430,Z882⟩⟩,⟨⟨Z185,Z1125,Z2414,(R Z3973 u14 14)⟩,⟨Z480,Z1431,Z2689,Z4059⟩,⟨Z705,Z1760,(R u60 (R u57 Z3003 57) 60),Z705⟩,⟨Z910,Z2117,Z3644,Z910⟩⟩,⟨⟨(R u7 Z304 7),Z1182,Z2485,Z3993⟩,⟨Z523,(R u62 (R u30 Z1504 30) 62),(R u120 Z2780 120),Z4086⟩,⟨Z787,(R Z1865 u108 108),(R (R Z3233 u64 64) u191 191),Z787⟩,⟨Z954,(R (R Z2221 u108 108) u123 123),Z3866,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1019,(R u101 Z2317 101),Z3940⟩,⟨(R u7 Z342 7),(R u120 Z1228 120),(R Z2618 u179 179),Z4021⟩,⟨(R Z598 u108 108),(R u30 Z1608 30),(R u120 Z2887 120),Z4120⟩,⟨(R u65 Z843 65),(R u101 Z1933 101),Z3327,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1073 u69 69),(R Z2378 u126 126),(R Z3960 u14 14)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1388 u89 89) u95 95),Z2657,Z4043⟩,⟨Z682,Z1726,(R u57 Z2923 57),Z4152⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),Z3472,Z892⟩⟩,⟨⟨Z189,(R u7 Z1137 7),Z2432,Z3980⟩,⟨Z484,(R Z1442 u124 124),(R u37 Z2703 37),Z4067⟩,⟨(R u7 Z723 7),Z1765,(R u57 Z3014 57),(R u7 Z723 7)⟩,⟨Z922,Z2135,Z3663,Z922⟩⟩,⟨⟨(R u7 Z315 7),(R Z1205 u56 56),(R u57 Z2493 57),Z4000⟩,⟨Z535,(R u62 (R u30 Z1513 30) 62),(R u120 Z2795 120),Z4094⟩,⟨Z794,(R Z1870 u108 108),(R (R Z3258 u123 123) u125 125),Z794⟩,⟨Z966,(R u60 (R u44 Z2229 44) 60),Z3900,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z994 u28 28) u148 148),(R u44 Z2236 44),Z3910⟩,⟨(R u71 Z321 71),(R u120 Z1215 120),(R (R Z2563 u58 58) u178 178),Z4006⟩,⟨Z546,Z1557,Z2821,Z4106⟩,⟨Z799,(R u101 Z1889 101),(R u120 Z3298 120),Z799⟩⟩,⟨⟨(R u65 Z63 65),(R Z1046 u5 5),(R u62 Z2341 62),Z3945⟩,⟨(R u71 Z365 71),(R u57 Z1251 57),(R (R Z2642 u113 113) u123 123),Z4026⟩,⟨Z629,Z1652,(R u120 Z2898 120),Z4132⟩,⟨Z868,(R u101 Z1939 101),Z3385,Z868⟩⟩,⟨⟨(R Z163 u3 3),Z1105,Z2388,(R Z3965 u14 14)⟩,⟨Z469,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2676,Z4052⟩,⟨Z696,Z1750,(R u122 (R u121 Z2980 121) 122),Z696⟩,⟨Z902,(R u120 Z2054 120),Z3519,Z902⟩⟩,⟨⟨Z288,(R u7 Z1149 7),(R (R Z2459 u64 64) u176 176),Z3986⟩,⟨Z493,(R Z1473 u157 157),(R u101 Z2742 101),Z4072⟩,⟨(R u71 Z746 71),Z1814,(R u57 Z3118 57),(R u71 Z746 71)⟩,⟨(R Z943 u3 3),Z2185,Z3703,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1000,(R u60 (R u44 Z2240 44) 60),Z3922⟩,⟨(R u71 Z330 71),(R u120 Z1221 120),(R u122 Z2582 122),Z4010⟩,⟨Z583,Z1564,(R u120 Z2834 120),Z4113⟩,⟨Z803,(R u101 Z1895 101),(R (R Z3313 u124 124) u126 126),Z803⟩⟩,⟨⟨(R u65 Z68 65),Z1054,Z2359,Z3950⟩,⟨Z387,(R (R Z1335 u89 89) u94 94),(R (R Z2646 u113 113) u123 123),Z4033⟩,⟨Z638,(R (R Z1656 u94 94) u95 95),(R u120 Z2908 120),Z4139⟩,⟨Z877,Z1958,Z3413,Z877⟩⟩,⟨⟨Z182,Z1112,Z2404,(R Z3970 u14 14)⟩,⟨Z477,Z1425,Z2683,Z4056⟩,⟨(R Z702 u94 94),Z1754,(R u60 (R u57 Z3000 57) 60),(R Z702 u94 94)⟩,⟨Z906,(R u57 Z2067 57),Z3613,Z906⟩⟩,⟨⟨Z293,(R u71 Z1171 71),(R Z2482 u108 108),Z3990⟩,⟨(R Z515 u3 3),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2760,Z4080⟩,⟨(R Z779 u14 14),Z1845,Z3225,(R Z779 u14 14)⟩,⟨Z948,(R (R Z2218 u105 105) u108 108),Z3820,Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1008,(R u37 Z2291 37),Z3930⟩,⟨Z334,Z1225,Z2607,Z4017⟩,⟨(R Z595 u108 108),Z1571,Z2843,Z4117⟩,⟨(R u1 Z814 1),(R u101 (R Z1904 u69 69) 101),Z3321,(R u1 Z814 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1064,Z2370,Z3954⟩,⟨(R Z410 u137 137),(R (R Z1364 u28 28) u155 155),Z2651,Z4038⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z4146⟩,⟨Z884,(R u101 (R u71 Z1988 71) 101),Z3445,Z884⟩⟩,⟨⟨Z186,(R Z1126 u94 94),Z2415,(R Z3974 u14 14)⟩,⟨Z481,Z1432,(R u120 Z2692 120),Z4060⟩,⟨(R u7 Z713 7),Z1761,(R u57 Z3010 57),(R u7 Z713 7)⟩,⟨Z914,(R u44 Z2121 44),Z3645,Z914⟩⟩,⟨⟨(R u7 Z305 7),Z1183,(R Z2486 u108 108),Z3994⟩,⟨Z525,(R u62 (R u30 Z1507 30) 62),(R u120 Z2783 120),Z4088⟩,⟨Z788,Z1867,(R (R Z3234 u64 64) u191 191),Z788⟩,⟨Z958,(R (R Z2222 u105 105) u123 123),Z3868,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1020,(R (R Z2325 u105 105) u125 125),Z3941⟩,⟨(R u71 Z361 71),(R u57 Z1239 57),(R Z2619 u179 179),Z4022⟩,⟨Z599,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2888 120),Z4121⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z3328,(R u65 Z849 65)⟩⟩,⟨⟨Z141,(R Z1075 u69 69),(R Z2380 u126 126),(R Z3961 u14 14)⟩,⟨Z440,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u60 Z2661 60),Z4044⟩,⟨Z683,Z1728,(R u57 Z2925 57),Z4153⟩,⟨Z894,Z2011,Z3488,Z894⟩⟩,⟨⟨Z190,(R u7 Z1139 7),Z2433,Z3981⟩,⟨Z485,(R Z1443 u124 124),(R u37 Z2712 37),Z4068⟩,⟨(R u71 Z733 71),Z1773,(R u57 Z3015 57),(R u71 Z733 71)⟩,⟨Z924,(R u122 Z2162 122),Z3665,Z924⟩⟩,⟨⟨(R u7 Z316 7),Z1209,(R u57 Z2497 57),Z4001⟩,⟨Z538,(R u62 (R u30 Z1515 30) 62),Z2798,Z4102⟩,⟨Z795,(R u37 Z1873 37),(R (R (R Z3259 u95 95) u123 123) u125 125),Z795⟩,⟨Z968,(R u60 (R u44 Z2231 44) 60),Z3902,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z995 u28 28) u148 148),(R u60 (R u44 Z2237 44) 60),Z3916⟩,⟨(R u71 Z322 71),(R u120 Z1217 120),(R (R Z2565 u58 58) u178 178),Z4007⟩,⟨Z577,Z1558,Z2824,Z4107⟩,⟨Z800,(R u101 Z1890 101),(R u120 Z3299 120),Z800⟩⟩,⟨⟨(R u65 Z64 65),(R Z1049 u5 5),(R u62 Z2343 62),Z3947⟩,⟨(R u71 Z367 71),Z1288,(R Z2643 u113 113),Z4027⟩,⟨Z631,(R (R Z1653 u94 94) u95 95),(R u120 Z2903 120),Z4133⟩,⟨Z873,(R u101 Z1940 101),Z3386,Z873⟩⟩,⟨⟨Z178,Z1106,Z2392,(R Z3967 u14 14)⟩,⟨Z470,Z1421,Z2677,Z4053⟩,⟨(R Z699 u94 94),Z1751,(R u122 (R u121 Z2981 121) 122),(R Z699 u94 94)⟩,⟨Z903,Z2055,Z3524,Z903⟩⟩,⟨⟨Z289,(R u71 Z1158 71),Z2463,Z3987⟩,⟨Z496,(R (R (R Z1494 u89 89) u94 94) u95 95),(R (R Z2748 u113 113) u125 125),Z4073⟩,⟨(R u71 Z749 71),Z1817,(R u62 (R u30 Z3178 30) 62),(R u71 Z749 71)⟩,⟨Z944,Z2188,Z3706,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1001,(R u60 (R u44 Z2242 44) 60),Z3924⟩,⟨(R u71 Z331 71),Z1222,Z2586,Z4011⟩,⟨Z589,Z1566,(R u120 Z2837 120),Z4114⟩,⟨Z804,(R u101 Z1896 101),Z3317,Z804⟩⟩,⟨⟨(R u65 Z69 65),Z1056,Z2362,Z3951⟩,⟨(R u1 Z389 1),Z1341,Z2647,Z4034⟩,⟨Z641,(R Z1657 u95 95),(R u120 Z2909 120),Z4140⟩,⟨Z879,(R u37 (R u7 Z1971 7) 37),Z3424,Z879⟩⟩,⟨⟨Z183,(R Z1123 u94 94),Z2409,(R Z3971 u14 14)⟩,⟨Z478,Z1426,(R u120 Z2685 120),Z4057⟩,⟨(R Z703 u94 94),Z1756,(R u60 (R u57 Z3001 57) 60),(R Z703 u94 94)⟩,⟨Z907,(R u57 Z2074 57),Z3632,Z907⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1174 71),(R Z2483 u108 108),Z3991⟩,⟨Z520,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u62 Z2770 62),Z4083⟩,⟨(R Z780 u14 14),Z1848,Z3231,(R Z780 u14 14)⟩,⟨Z950,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3823,Z950⟩⟩⟩,⟨⟨⟨Z35,Z1017,(R u101 Z2304 101),Z3938⟩,⟨(R u7 Z339 7),(R u120 Z1226 120),(R Z2615 u179 179),Z4018⟩,⟨(R Z596 u108 108),Z1572,Z2858,Z4118⟩,⟨(R Z833 u145 145),(R u37 Z1910 37),Z3322,(R Z833 u145 145)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1067,Z2373,Z3955⟩,⟨(R u65 Z418 65),(R (R Z1365 u28 28) u155 155),(R u60 Z2655 60),Z4040⟩,⟨Z679,Z1712,(R u57 Z2920 57),Z4147⟩,⟨Z887,(R u101 (R u71 Z1997 71) 101),Z3446,Z887⟩⟩,⟨⟨Z187,(R Z1127 u94 94),Z2418,(R Z3975 u14 14)⟩,⟨Z482,Z1434,(R Z2697 u124 124),Z4064⟩,⟨(R u7 Z714 7),Z1762,(R u57 Z3011 57),(R u7 Z714 7)⟩,⟨Z917,Z2122,Z3651,Z917⟩⟩,⟨⟨(R u7 Z306 7),Z1194,(R Z2487 u108 108),Z3998⟩,⟨Z526,(R u62 (R u30 Z1509 30) 62),Z2786,Z4090⟩,⟨Z790,(R Z1868 u108 108),(R (R Z3235 u64 64) u191 191),Z790⟩,⟨Z961,(R u44 Z2224 44),Z3896,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1021,Z2329,Z3942⟩,⟨(R u71 Z362 71),(R u57 Z1245 57),(R Z2620 u179 179),Z4023⟩,⟨(R (R Z621 u5 5) u14 14),Z1649,(R u120 Z2889 120),Z4123⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1936 101),Z3353,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z157,Z1076,(R Z2381 u126 126),(R Z3962 u14 14)⟩,⟨Z443,(R (R (R Z1390 u89 89) u95 95) u123 123),(R u60 Z2662 60),Z4045⟩,⟨Z685,Z1732,(R u57 Z2926 57),Z4157⟩,⟨Z895,(R u120 Z2049 120),Z3500,Z895⟩⟩,⟨⟨Z247,(R u7 Z1145 7),Z2435,Z3982⟩,⟨Z488,(R Z1444 u124 124),(R u37 Z2716 37),Z4069⟩,⟨(R u71 Z736 71),(R (R Z1787 u3 3) u33 33),(R u62 (R u57 Z3106 57) 62),(R u71 Z736 71)⟩,⟨Z926,(R (R Z2165 u105 105) u108 108),Z3666,Z926⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1210,(R u57 Z2503 57),Z4002⟩,⟨Z540,(R u62 (R u30 Z1518 30) 62),(R Z2804 u126 126),Z4103⟩,⟨Z796,(R u37 Z1879 37),(R (R (R Z3260 u95 95) u123 123) u125 125),Z796⟩,⟨Z969,(R u60 (R u44 Z2233 44) 60),Z3904,Z969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
