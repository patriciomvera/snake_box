import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1936597 : Store4 := (node (node (node (node (node (lf 286739) (lf 1630403) (lf 8121147495) (lf 1695916)) (node (lf 14295441541) (lf 5436448841) (lf 3211543) (lf 136354743648356)) (node (lf 11208532131) (lf 139103322218701) (lf 3342673) (lf 11208532131)) (node (lf 12819243183) (lf 7047274537) (lf 3441023) (lf 12819243183))) (node (node (lf 1351813) (lf 56630687899719) (lf 141303956054201) (lf 1597626)) (node (lf 6715326495144419672198) (lf 1531274456545771588) (lf 3309863) (lf 6715326495144419672198)) (node (lf 125905692565637) (lf 1008928926708908190) (lf 3277151) (lf 125905692565637)) (node (lf 417827) (lf 128108608430249) (lf 14362001415) (lf 417827))) (node (node (lf 40134926016521) (lf 8560262142083443769540) (lf 7986733119) (lf 15033983072)) (node (lf 102815008792731) (lf 136903762043093) (lf 3408183) (lf 102815008792731)) (node (lf 127005875298467) (lf 59930162520133) (lf 3359079) (lf 127005875298467)) (node (lf 855785096552431766) (lf 139104127639781) (lf 136349643374616) (lf 855785096552431766))) (node (node (lf 5435957257) (lf 14027432133) (lf 3293443) (lf 117661971955796)) (node (lf 1318945) (lf 8265118743802991411352) (lf 3227975) (lf 1318945)) (node (lf 8560118009301034107016) (lf 108203214755541699262988326) (lf 3359091) (lf 8560118009301034107016)) (node (lf 516127) (lf 7449944145) (lf 11544100904) (lf 516127)))) (node (node (node (lf 1335431) (lf 55531042054213) (lf 974935) (lf 16644407416)) (node (lf 17044108140563) (lf 5436416017) (lf 3375385) (lf 16913465464)) (node (lf 2751766563) (lf 121510330736797) (lf 3490133) (lf 2751766563)) (node (lf 16040583343) (lf 7047258185) (lf 10200743943) (lf 16040583343))) (node (node (lf 188423) (lf 127008023060679) (lf 140754200232120) (lf 14228602964)) (node (lf 153933775577110) (lf 1761367) (lf 3457321) (lf 153933775577110)) (node (lf 56627600613411) (lf 1585320401457348688) (lf 3408225) (lf 56627600613411)) (node (lf 417829) (lf 136904835670185) (lf 15301640199) (lf 417829))) (node (node (lf 95118293082253) (lf 8560262142083443753096) (lf 210014640521278) (lf 2064451)) (node (lf 990879889489084556) (lf 136903762043081) (lf 3522871) (lf 990879889489084556)) (node (lf 1384489) (lf 13134568226422340206660) (lf 3506535) (lf 1384489)) (node (lf 136901614297241) (lf 139104127590573) (lf 12215091254) (lf 136901614297241))) (node (node (lf 10805715081) (lf 15906611405) (lf 3482023) (lf 136353669906516)) (node (lf 53328528744465) (lf 12765570287955625000986) (lf 3408201) (lf 53328528744465)) (node (lf 1053944579064422562) (lf 130857454854310) (lf 3408249) (lf 1053944579064422562)) (node (lf 105015911309471) (lf 1657385143260479568) (lf 109962437656616) (lf 105015911309471)))) (node (node (node (lf 873787397950718084) (lf 117111747322053) (lf 2039929) (lf 109963377180726)) (node (lf 47830836387863) (lf 5839167571) (lf 3522841) (lf 47830836387863)) (node (lf 6778331173) (lf 53332690034775) (lf 3424599) (lf 6778331173)) (node (lf 401455) (lf 57731139051561) (lf 12214919222) (lf 401455))) (node (node (lf 1237127) (lf 1646665) (lf 2072795) (lf 15436562534)) (node (lf 12416393367) (lf 12618104422856248573974) (lf 3457327) (lf 12416393367)) (node (lf 30239724199971) (lf 141302345490653) (lf 3514795) (lf 30239724199971)) (node (lf 11437512784544503578662) (lf 7449960547) (lf 16643981319) (lf 11437512784544503578662))) (node (node (lf 9961593105864873607174) (lf 1925325) (lf 17249009888) (lf 123158724870216)) (node (lf 6375596055) (lf 136903762026697) (lf 3440961) (lf 6375596055)) (node (lf 10920940892388331929636) (lf 129757943210180) (lf 3285391) (lf 10920940892388331929636)) (node (lf 136351858360472) (lf 909419) (lf 1278031) (lf 136351858360472))) (node (node (lf 3422740499) (lf 663631) (lf 3211529) (lf 126458199326806)) (node (lf 123705863954589) (lf 53332555817045) (lf 3539273) (lf 123705863954589)) (node (lf 1062946280693907596) (lf 130857387475110) (lf 3506553) (lf 1062946280693907596)) (node (lf 516129) (lf 974947) (lf 123156577386536) (lf 516129)))) (node (node (node (lf 4630814725) (lf 125908377182341) (lf 206716307161192) (lf 126456051843126)) (node (lf 84023517546408279781031942) (lf 1744981) (lf 3227941) (lf 84023517546408279781031942)) (node (lf 95119098552483) (lf 6376087639) (lf 3359067) (lf 95119098552483)) (node (lf 97318524526761) (lf 136904835916005) (lf 13422362631) (lf 97318524526761))) (node (node (lf 22541666164741) (lf 12101532530700077023240) (lf 17249050861) (lf 14227767363)) (node (lf 14563942553) (lf 122060287959190) (lf 3473717) (lf 14563942553)) (node (lf 100616656707747) (lf 7181475939) (lf 3424613) (lf 100616656707747)) (node (lf 855785096552431766) (lf 1941613) (lf 12483493912) (lf 855785096552431766))) (node (node (lf 927837191354318982) (lf 5436448837) (lf 3227907) (lf 16913072200)) (node (lf 14966579355) (lf 123709622395033) (lf 3547567) (lf 14966579355)) (node (lf 101716705222823) (lf 1062977070777794724) (lf 3457393) (lf 101716705222823)) (node (lf 104466155389082) (lf 7449960551) (lf 15302099044) (lf 104466155389082))) (node (node (lf 14295441555) (lf 1695943) (lf 3244303) (lf 126458870415456)) (node (lf 1335331) (lf 139103322218715) (lf 3260747) (lf 1335331)) (node (lf 7449468967) (lf 57731273498697) (lf 3416479) (lf 7449468967)) (node (lf 581699) (lf 811059) (lf 16912810024) (lf 581699))))) (node (node (node (node (lf 9518817198302440767492) (lf 1613893) (lf 8121147479) (lf 14228488276)) (node (lf 14295474309) (lf 6510223437) (lf 3227927) (lf 16913301604)) (node (lf 11476983971) (lf 123709890863261) (lf 3375445) (lf 11476983971)) (node (lf 16040468655) (lf 66527500755017) (lf 3473791) (lf 16040468655))) (node (node (lf 1613957) (lf 98530627489893313900199942) (lf 136904835801273) (lf 13423296584)) (node (lf 7895918115861830975622) (lf 186923151433796) (lf 3375401) (lf 7895918115861830975622)) (node (lf 1368103) (lf 1004422578034032798) (lf 3318163) (lf 1368103)) (node (lf 417811) (lf 136904835899593) (lf 14362402902) (lf 417811))) (node (node (lf 40134926082057) (lf 7969930299079227113608) (lf 7449862207) (lf 15302418532)) (node (lf 102814874558611) (lf 119311441764505) (lf 3424567) (lf 102814874558611)) (node (lf 127005875364007) (lf 59930162520101) (lf 3408231) (lf 127005875364007)) (node (lf 104465886920854) (lf 130307900350637) (lf 16912678936) (lf 104465886920854))) (node (node (lf 5436088337) (lf 15906513101) (lf 3326211) (lf 123159530176596)) (node (lf 2214846489) (lf 1794139) (lf 3260743) (lf 2214846489)) (node (lf 163830319898658) (lf 108203214782563847118569510) (lf 3391859) (lf 163830319898658)) (node (lf 4228309039) (lf 7449944113) (lf 100066832859176) (lf 4228309039)))) (node (node (node (lf 1335443) (lf 55531042086981) (lf 974903) (lf 2064556)) (node (lf 30238247673875) (lf 6510223377) (lf 3424537) (lf 30238247673875)) (node (lf 55528088969251) (lf 139103053717661) (lf 3539285) (lf 55528088969251)) (node (lf 1450033) (lf 7047258153) (lf 11275395112) (lf 1450033))) (node (node (lf 319495) (lf 7896134315035445444742) (lf 136904768684216) (lf 14362820694)) (node (lf 153933305790472) (lf 12618104422856248672326) (lf 3506473) (lf 153933305790472)) (node (lf 30239724216359) (lf 1585320401457348640) (lf 3440993) (lf 30239724216359)) (node (lf 20669939748) (lf 1049465172316979368) (lf 15301927012) (lf 20669939748))) (node (node (lf 112711552966797) (lf 12175328519692063703106) (lf 210014103650366) (lf 2064579)) (node (lf 2214846487) (lf 119311441666201) (lf 3350935) (lf 2214846487)) (node (lf 22542605918217) (lf 13134568226422340206628) (lf 3539303) (lf 22542605918217)) (node (lf 136901614182553) (lf 130307497500845) (lf 1523868) (lf 136901614182553))) (node (node (lf 11879587985) (lf 14832738445) (lf 3514795) (lf 16913170516)) (node (lf 6509830169) (lf 14967087323) (lf 3424585) (lf 6509830169)) (node (lf 130304007577765) (lf 1071984270166769830) (lf 3424633) (lf 130304007577765)) (node (lf 105015844126878) (lf 1657385143260479536) (lf 13892911144) (lf 105015844126878)))) (node (node (node (lf 1089541) (lf 125907840344261) (lf 206716307161192) (lf 116560447045686)) (node (lf 47832447000599) (lf 6107603027) (lf 3195163) (lf 47832447000599)) (node (lf 55528088969221) (lf 6510338139) (lf 3473751) (lf 55528088969221)) (node (lf 3288670225) (lf 8121032777) (lf 1523719) (lf 3288670225))) (node (node (lf 1368199) (lf 40136939708425) (lf 2072763) (lf 16644522104)) (node (lf 14563877015) (lf 119311441649815) (lf 3375413) (lf 14563877015)) (node (lf 56628540137507) (lf 141302345441489) (lf 3539297) (lf 56628540137507)) (node (lf 11437512784544503578646) (lf 13355938164705535475754) (lf 16644104312) (lf 11437512784544503578646))) (node (node (lf 1302673) (lf 1794243) (lf 3162371) (lf 125357748158536)) (node (lf 12819112095) (lf 119311307448473) (lf 3473729) (lf 12819112095)) (node (lf 10920940892388331929608) (lf 129757943210148) (lf 3375473) (lf 10920940892388331929608)) (node (lf 12819325099) (lf 7449960495) (lf 14228357204) (lf 12819325099))) (node (node (lf 1237139) (lf 647239) (lf 3260681) (lf 136353804124246)) (node (lf 123705863938201) (lf 53332555767885) (lf 3162443) (lf 123705863938201)) (node (lf 1062944631225090188) (lf 1908841) (lf 3539321) (lf 1062944631225090188)) (node (lf 4228259873) (lf 974931) (lf 125355600674856) (lf 4228259873)))) (node (node (node (lf 1122437) (lf 7822338331541218279556) (lf 25233924200) (lf 136351656640566)) (node (lf 100615582834835) (lf 1531274456545771588) (lf 3309861) (lf 100615582834835)) (node (lf 125905692565667) (lf 6376054815) (lf 3178845) (lf 125905692565667)) (node (lf 97318390276241) (lf 128108608659657) (lf 13422878792) (lf 97318390276241))) (node (node (lf 40134925950981) (lf 12101532530700077006856) (lf 140754468831452) (lf 14228676692)) (node (lf 14564139161) (lf 118761685827734) (lf 3506485) (lf 14564139161)) (node (lf 127004935774371) (lf 6778806307) (lf 3457381) (lf 127004935774371)) (node (lf 104465954168998) (lf 7315742821) (lf 117657945423896) (lf 104465954168998))) (node (node (lf 1187857) (lf 6241787981) (lf 3252619) (lf 16644694136)) (node (lf 12819095703) (lf 136904298930329) (lf 3178821) (lf 12819095703)) (node (lf 6789194545579406164104) (lf 1892455) (lf 3482023) (lf 6789194545579406164104)) (node (lf 1564735) (lf 7449960495) (lf 15436316774) (lf 1564735))) (node (node (lf 14295474323) (lf 1827023) (lf 3260687) (lf 136354475212896)) (node (lf 2617548835) (lf 139103053766869) (lf 3342667) (lf 2617548835)) (node (lf 91277957943850287122169894) (lf 57731273498665) (lf 3359103) (lf 91277957943850287122169894)) (node (lf 680003) (lf 679987) (lf 12215222326) (lf 680003))))) (node (node (node (node (lf 1335429) (lf 46734412161093) (lf 8121147447) (lf 14362706006)) (node (lf 116558434287748) (lf 6510223433) (lf 3277079) (lf 136354877866086)) (node (lf 93469629776035) (lf 139103322218653) (lf 3391829) (lf 93469629776035)) (node (lf 12819226791) (lf 66527500754985) (lf 3506559) (lf 12819226791))) (node (node (lf 13221798021) (lf 98531217785703672605851654) (lf 140754200363224) (lf 1523791)) (node (lf 1253401) (lf 14564368581) (lf 3408169) (lf 1253401)) (node (lf 25841275035683) (lf 1843297) (lf 3342687) (lf 25841275035683)) (node (lf 3691405347) (lf 136904835899561) (lf 15033171975) (lf 3691405347))) (node (node (lf 79791760605864921497911300) (lf 8560262138234951729288) (lf 210014640652382) (lf 15436636262)) (node (lf 981886983952621714) (lf 136904298930391) (lf 3473719) (lf 981886983952621714)) (node (lf 6715398561535624495238) (lf 55531981545509) (lf 3424615) (lf 6715398561535624495238)) (node (lf 101717107875993) (lf 139104127639725) (lf 11275567144) (lf 101717107875993))) (node (node (lf 5436219409) (lf 15906480325) (lf 3350935) (lf 125358553464916)) (node (lf 6509830175) (lf 6376104027) (lf 3342663) (lf 6509830175)) (node (lf 102816082665643) (lf 128108608413863) (lf 3252619) (lf 102816082665643)) (node (lf 4228309023) (lf 7449747505) (lf 12483625000) (lf 4228309023)))) (node (node (node (lf 1597587) (lf 55531042021381) (lf 7986798647) (lf 12483739702)) (node (lf 47830433718291) (lf 101553310987325458780586000) (lf 3473689) (lf 47830433718291)) (node (lf 6778298403) (lf 139103053652125) (lf 3359063) (lf 6778298403)) (node (lf 3288719401) (lf 66527500738633) (lf 1409159) (lf 3288719401))) (node (node (lf 581639) (lf 8486430125394151096454) (lf 1153058409375531192) (lf 15033909344)) (node (lf 1261025489527685128) (lf 12618104422856248672278) (lf 3522857) (lf 1261025489527685128)) (node (lf 56628003282983) (lf 1585320401457250336) (lf 3473761) (lf 56628003282983)) (node (lf 1499191) (lf 7449976939) (lf 15435874311) (lf 1499191))) (node (node (lf 253969) (lf 1679555) (lf 141304224751841) (lf 116561655005256)) (node (lf 4228128799) (lf 136903762043033) (lf 3375425) (lf 4228128799)) (node (lf 26940786647049) (lf 13134550210374361710628) (lf 3359083) (lf 26940786647049)) (node (lf 101717040758936) (lf 139104127393965) (lf 1278019) (lf 101717040758936))) (node (node (lf 1204243) (lf 15906480269) (lf 3547567) (lf 123159664394326)) (node (lf 6509830161) (lf 14967070875) (lf 3457353) (lf 6509830161)) (node (lf 792728653582860428) (lf 127558852591782) (lf 3449251) (lf 792728653582860428)) (node (lf 105015575691422) (lf 1657385142991847472) (lf 116559507521576) (lf 105015575691422)))) (node (node (node (lf 2483101701) (lf 125908377215173) (lf 206716307161192) (lf 117659958689846)) (node (lf 84022336846697872777953286) (lf 5704933395) (lf 3178785) (lf 84022336846697872777953286)) (node (lf 6778298373) (lf 6510338135) (lf 3490135) (lf 6778298373)) (node (lf 401449) (lf 8121032745) (lf 1523847) (lf 401449))) (node (node (lf 1630343) (lf 44535120437257) (lf 1925307) (lf 2064570)) (node (lf 119307280507017) (lf 122060287959238) (lf 3391797) (lf 119307280507017)) (node (lf 88859811084653856798556166) (lf 8302034753247350751392) (lf 3375461) (lf 88859811084653856798556166)) (node (lf 11437512784544503480342) (lf 16040960235) (lf 2064391) (lf 11437512784544503480342))) (node (node (lf 1433745) (lf 1053962173398220994) (lf 3187075) (lf 126457259802696)) (node (lf 10671579287) (lf 136903762026649) (lf 3506497) (lf 10671579287)) (node (lf 10920940892388331913224) (lf 127558718357668) (lf 3408241) (lf 10920940892388331913224)) (node (lf 12819325083) (lf 909415) (lf 14362574934) (lf 12819325083))) (node (node (lf 10403111059) (lf 778319) (lf 3162383) (lf 16913186902)) (node (lf 123705863938193) (lf 1567305453124927564) (lf 3195211) (lf 123705863938193)) (node (lf 1062946280693858444) (lf 7047274597) (lf 3187075) (lf 1062946280693858444)) (node (lf 175926021586976) (lf 974899) (lf 126455112319016) (lf 175926021586976)))) (node (node (node (lf 13221568645) (lf 8412634141899923931268) (lf 141303956185305) (lf 16912924726)) (node (lf 118209782161559) (lf 186923151433810) (lf 3211559) (lf 118209782161559)) (node (lf 125905692598437) (lf 105784551419033653416149022) (lf 3195229) (lf 125905692598437)) (node (lf 97318457376912) (lf 136904835915977) (lf 1695879) (lf 97318457376912))) (node (node (lf 22541666230281) (lf 119310502125765) (lf 7986864223) (lf 14362894422)) (node (lf 7969822190145161576584) (lf 122060220711062) (lf 3522869) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 7181492323) (lf 3506533) (lf 100617059377319)) (node (lf 104465954168982) (lf 7315693645) (lf 125354526933016) (lf 104465954168982))) (node (node (lf 2214731785) (lf 7315529805) (lf 3260675) (lf 2064463)) (node (lf 14966579351) (lf 136903761928345) (lf 3227973) (lf 14966579351)) (node (lf 8560118009301034123428) (lf 108203214782563847118798918) (lf 3506545) (lf 8560118009301034123428)) (node (lf 516151) (lf 7449927727) (lf 16644276344) (lf 516151))) (node (node (lf 10537345157) (lf 1958095) (lf 3293455) (lf 16913268832)) (node (lf 6644080675) (lf 139103053766813) (lf 3178833) (lf 6644080675)) (node (lf 11879702699) (lf 8121032807) (lf 3383707) (lf 11879702699)) (node (lf 811075) (lf 1666396739890462770) (lf 1523884) (lf 811075))))) (node (node (node (node (lf 1597573) (lf 55530505183301) (lf 974951) (lf 15033794656)) (node (lf 1237015) (lf 53331750363153) (lf 3326231) (lf 16913317990)) (node (lf 1351717) (lf 139103053717709) (lf 3424597) (lf 1351717)) (node (lf 16040452263) (lf 8121032805) (lf 3539327) (lf 16040452263))) (node (node (lf 73735) (lf 98531217821735768159698950) (lf 140754200363192) (lf 1695930)) (node (lf 1261025489527685128) (lf 120960776315076) (lf 3424553) (lf 1261025489527685128)) (node (lf 30239321546787) (lf 53332689952801) (lf 3375457) (lf 30239321546787)) (node (lf 3691405331) (lf 128108474212521) (lf 15033491552) (lf 3691405331))) (node (node (lf 6198790635083801870468) (lf 8560262142083443769480) (lf 210014640652350) (lf 16644595832)) (node (lf 10805813403) (lf 123709622509721) (lf 3506487) (lf 10805813403)) (node (lf 8486285992611741450374) (lf 59930162274341) (lf 3457383) (lf 8486285992611741450374)) (node (lf 136901614297257) (lf 139104127590605) (lf 1409180) (lf 136901614297257))) (node (node (lf 11879456909) (lf 13758931085) (lf 3449251) (lf 126458065109076)) (node (lf 2214797329) (lf 6241869907) (lf 3375433) (lf 2214797329)) (node (lf 102815948431523) (lf 130857454854342) (lf 3375481) (lf 102815948431523)) (node (lf 105015911309487) (lf 7047094321) (lf 13087604776) (lf 105015911309487)))) (node (node (node (lf 1597603) (lf 97926681079912863791333380) (lf 7986667575) (lf 13087719478)) (node (lf 30238650343447) (lf 123709085556937) (lf 3490073) (lf 30238650343447)) (node (lf 2751766533) (lf 1826911) (lf 3408215) (lf 2751766533)) (node (lf 3288719401) (lf 66527500738601) (lf 12214255623) (lf 3288719401))) (node (node (lf 1122439) (lf 8486466157489704943750) (lf 2072811) (lf 15302344804)) (node (lf 153933775577096) (lf 12618104419007622332438) (lf 3195179) (lf 153933775577096)) (node (lf 56628540153895) (lf 1585320401323032608) (lf 3490145) (lf 56628540153895)) (node (lf 11437260579116744491030) (lf 7315742763) (lf 15436144742) (lf 11437260579116744491030))) (node (node (lf 385041) (lf 1794253) (lf 17249042656) (lf 117661166649416)) (node (lf 6375612447) (lf 136904298930389) (lf 3408193) (lf 6375612447)) (node (lf 57727112224777) (lf 13134568226422339960868) (lf 3195245) (lf 57727112224777)) (node (lf 136351858475160) (lf 1957999) (lf 13423050824) (lf 136351858475160))) (node (node (lf 1812127763) (lf 8707854109071898083468) (lf 3178761) (lf 125358687682646)) (node (lf 10625756950164884619280) (lf 1810525) (lf 3490121) (lf 10625756950164884619280)) (node (lf 1062946280693907620) (lf 1071984270166769830) (lf 3473785) (lf 1062946280693907620)) (node (lf 516145) (lf 1657384043480219696) (lf 117659019165736) (lf 516145)))) (node (node (node (lf 4630585349) (lf 125908377247941) (lf 25233924214) (lf 123157516910646)) (node (lf 84023517438318590189256710) (lf 6107619411) (lf 3244321) (lf 84023517438318590189256710)) (node (lf 10773348921001831055364) (lf 6510338079) (lf 3539287) (lf 10773348921001831055364)) (node (lf 401425) (lf 7047028777) (lf 1597575) (lf 401425))) (node (node (lf 1122313) (lf 12101532530700077023300) (lf 1794235) (lf 13423370312)) (node (lf 12416458905) (lf 999917878962077846) (lf 3424565) (lf 12416458905)) (node (lf 88859811120685952352403462) (lf 6913040483) (lf 3391845) (lf 88859811120685952352403462)) (node (lf 101717107859607) (lf 1958123) (lf 2064519) (lf 101717107859607))) (node (node (lf 1433759) (lf 1679437) (lf 3195139) (lf 136352864600136)) (node (lf 12819095707) (lf 136904298930377) (lf 3522881) (lf 12819095707)) (node (lf 101716168335525) (lf 129757741613220) (lf 3441009) (lf 101716168335525)) (node (lf 12550758555) (lf 909359) (lf 15033663584) (lf 12550758555))) (node (node (lf 10537345171) (lf 909391) (lf 3211535) (lf 125359358771296)) (node (lf 1008894837821472912) (lf 1567303803656110156) (lf 3244363) (lf 1008894837821472912)) (node (lf 3288719399) (lf 66527500755045) (lf 3219847) (lf 3288719399)) (node (lf 565315) (lf 811091) (lf 136350717116456) (lf 565315)))) (node (node (node (lf 1155205) (lf 1630279) (lf 141303956185273) (lf 1523779)) (node (lf 118209782210711) (lf 186922681647172) (lf 3227943) (lf 118209782210711)) (node (lf 125905424130181) (lf 123710025195735) (lf 3277149) (lf 125905424130181)) (node (lf 450611) (lf 136904835915945) (lf 14228185172) (lf 450611))) (node (node (lf 40133852274697) (lf 119310502125705) (lf 7986864191) (lf 15033172035)) (node (lf 155033153003538) (lf 123709622509781) (lf 3359031) (lf 155033153003538)) (node (lf 127005875314855) (lf 1876069) (lf 3539301) (lf 127005875314855)) (node (lf 101167352037526) (lf 1639370194860933196) (lf 126454038577176) (lf 101167352037526))) (node (node (lf 3288473609) (lf 6241755205) (lf 3285391) (lf 2064591)) (node (lf 14966841503) (lf 9150593986187843240136) (lf 3211591) (lf 14966841503)) (node (lf 8560118009301034123400) (lf 108203214782563847118798886) (lf 3539313) (lf 8560118009301034123400)) (node (lf 516143) (lf 131407344681134) (lf 2064540) (lf 516143))) (node (node (lf 14295474329) (lf 1712209) (lf 3326223) (lf 126459138850916)) (node (lf 6644097059) (lf 139103322218709) (lf 3211601) (lf 6644097059)) (node (lf 11879702695) (lf 7047274569) (lf 3408255) (lf 11879702695)) (node (lf 1614019) (lf 991351) (lf 1597612) (lf 1614019))))))
set_option maxRecDepth 524288 in
private def p1936597 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11622b2c0c103d207622b1c5c5022217622adc19f036515660cf81b0881f103c3b740118b4e00422a8c5b70aa1153e2d9854e8a9b16442a645478b3e18ea298c5a30a8d148e2d785308a3b16ac29145198b161472265c58d0a3109e62cd84ca840309e410042558b3a0952117c279045d08ae13c822a845b09e4116422784e6089a112c2730449088e1398222844f07e4113422583f20892111c1f9044509562cb8254801f003c12a4007800e0952006c00d04a9004632080108aa3192c008454f8c8e00422a6c60f0021151e31e80108a63191400845238c86004228ec5e7002114662ff8010899718dc008425384a60042126c24d002107fe0ff801088c7132c23144878996121a028c52300a1000e291800288bb154422e44738aa211ca24fc565093d12662b284988907159424144e18aca138227ac57709e9115e2bb84568a2b15dc2a744d98aee147223ac57508e912b626c84ac89d715b427543fd8af20ff2277c5310a2913b629884ee82f7156c0bd44b18ab6156223ec55b0a8d11e62ad84ec876715f41d942e98afa0ba21fec56307f90ece2a683b285d31464174417b896205ea028c47d00a111d623a805088c311e4028400388c2000a22ec45d0005118e231800288df0e5c39b43df80521d1a1d0c3970e690c86013846e863b0b2436b420184020e8209bc02b026d02560148094826b00ac09a420f83ee083a146c275063901160138044844f00b41134225805a0892111c02d0445086e138828c813300a404c40978052025a023c1ff043500be0178046814700c405140a1806202820a3c033028d0516019814484f709ec190421d83fe087213ec27d07bd0c8e13d8322845f0804117422b840208aa116c20104591dce1ea833706bd1dc608e862e8edf0a4404982ac88f711ec028470980061c24240445788ae000a366c06b0d991db61fc81aa8ac315f42b0476b877205ca3b4c6b10acd1d9e18782b484d709a41358170858f0b1c15c44fb813a0ada25ac4b50af215a420b83f507e613ec0d546c388021b0a3b2c31b06321ae224ac05108ea15d424a4763823a0d623b0c3d50c6111ee2a8847a8ebf067c389475d8c5a0c54315475b835612a40a8475985220a723abc3cf088d1d562868566855f0a441574753810e1d4618782b88e9f04640b3816c8e9b059c0824311852e0c4415544538aea114c00144dd8aca1372353c1770361104e1c3841289f71a9c14e424b89f6092a3a5c44f08511d26088838b02a91cbe19b837b0e221cbc1a54287850e08e23a3c08f0116116a3a2c1110da11cb609181be8a0b082439644b5896a1414349c1ab07f60a72254c69309511d0e16284288e83024c20781b2892308841b0448b8ada122a236c46d092111de23b80508e7f088439ec33706b9036606c80c48e77012c0b9446988d212a227ec05109fa15d423a4739827e06ea363c40305221064363829c894f15b4253426784ce0d5a34cc28501d608ec0fa869909d513de27b824a8e6f03ac39ac19500860554399c0af0e6312a42ad848c8e5f1b24252472d866e0d22386c42f0e191cae07580a88e3701d438d4729869a1c9e1fb829e8e4b08241514723813a06f2390c3a308491c7e02180ae89f3085c1ab445f8496117c27c471d809605d238dc0d50189123e298848e8e330e5c14282388e2f02740df471584520e6c1b64713881a04bc0d8471186f604bc0a8450d8afa1432387c21507360d52386c36706da061c1ef431f863e0ad22bdc57b0afa12ca279c3ff0829115622a84f304951c2e1ea831508951c262bb8456874308bc1d0822a8e0f102c0ee83d507021a32382c05f00ba07d2381c29105591c0619b840706bd1bfe1fa84488dfb0ffc20b45078ada141a37dc5f90df310cc2f246f787aa0fa227ac4f504951bd621985b88d23101434846f388661872378c5b708661652348c6d10d22105a377c3d507d91bb618a84488dd7076c0fa46e98bbe1b9e21985ca8dcb066402c46e38806105a35dc15f020205822a0c6bb0a811b86353829e8dbf1a2421986328dbb101420a86db8d221b4236cc3c906a5138e2a884e28daf08a415d46d5827206fa369c4bd03551b460cf81aa8d2f06ac34b834c8d9f04e40dc46cd8302034c02c469388d212e229bc6930a6d1b2e2aa86c98af214da352c291053d135e1c384d68d371a6c0fa44d783ea1a9426b44938aee124a35ac6b50a0912be2bb84ae8d8f12dc2b4463b8c760042362c2dd05a619a2361c37d082914e62b685388c4318842ca80108d830e6421246bf8d3a128a35ec2c108511aee2be8552897f02a425f857d09111ae6028824b08ee15dc27a46b78732109a297c5310a5d1ad62bc85288d671ac42a945458ada1512264c46d09911ac62be857a8d5f15142b685808ad715b42b546ad87aa0faa261c56d09851aae2c085118ada1442354c0eb03e912f623684bc8d4f11ac25d45618ac20ff2237c051008a11d42ba846e88ff1394232c05108ca11fa352c41908da15ca284c203053d11ae23585088d47072416a84288d4315f42a0469f899a1a762be84be8d3715ac34cc56d09a1116e001805108ae15dc23b44598006116c22c4697897214ee2ad853a8d2b11b426b44b78af21412233c467096d1a4e2bc85688d2315a4347c579096903d607a80f100b11a36097835f07f206c2345c215054d) (q (ReplayFast.packedGroup 6 0x1f9e21787dc8fcb03ac0ca8043050a0e5c057848d091612c4268852b07da07d4221832c8fbb189c17d87dc8d3f1c4c34f81f48a9313bc2a4478b87020654075878a8f9b0f543e647e388f214b23f0c1950c811f7e31383c1078e165a3eec3070b2d1f6e25884d28fb30b0415a47d7822a06aa3eac0eb0116115c23887d503ea134426a848b0a5e02bc1968061050a01123eac177032e0f7a3e9c7410f8a103a3e3c7c706591f460cf81dd0365090e10182428dc307d423e84d28a7b044429e83f907ee1b840d5453d822214f23e7c35f06ba04b423f82228f9b04bc389836308fa131210ec2a70046087222dc039015d0236048808d08b506960d281a708ad1f2e22287c98d660fa23e3c48b0a55061e2048315088905161b68367030e05123e2c4ef098d1f0e35983ec8e4f1c9c1a447158c5e1c5431147698ed21122068c0cb01a20caa3e0c33906910f4e1fb8360831f063c1e947b7824606ea0f1c4f503c61e9c35c47af83f607dc14d479d8f6e083a085c33b02150e6e1cd835280cf179403386348f0f039c230469b8072044c0aa43d387a60faa105c79d04160ef427a424b877a0eec1a3824b08c60a5414f417987d60fbc0bc84fd89fa086a201c65f001e001c006855080cf18a4033863683cb021c396412988061c0a033c0670251078e0f281e308ed042e085834a80cf16e437e857308da1ecc2b484b70ace1ac41ff86250b261044228832500ce106c0718449088e0f5c2904067832a0e5437e857308da1ecc2b784b10ad212dc25685670d6218942c981db03ba077c0f0860d0d36189c1dc8431085e165c2c98625072a0ffc2e58521088a0f5431885fd00ce012c3c381c28d37077c0ca83ef07d61a6c1ea81e103ba06543778465093e140410d80430c82054c07d813688bf1ebc14e825f08bd1efe0a8801502a51ef6178832a815b00a401380ac8f7709c413b83ec8d37096c12c82a288370e540ca869b08351ee6138827506591ede01c801902a9147e14182f30651097e14e825f053d117e22f851f05e914863d7847508f6146c290828d05221a9414e825f05e91ed60fd81f7053d1ece01e80e7015d1ec607180d101511ebe14982e505391eb619284508f570c5404c42e985260bc418982e88e130a4414a87090131033e23a847709b6115c14a829d053e097c10740cd819a033c22447a787ae111a105c79d069e082c27a4129825217922f5c5eb0f4d1ea61de84f68f4f001c007800d0a3104a609486348eff1dfc1f647a5893e04da094c1290c651e8e1ea840708891e86196879f87ca112a3cec3bb06720d2a3cdc08701511e6614982f105391e5e1f68327089505be1e883bb07d5050e109839b06a1019e0918143028205440b4810702de05cc033819c8f2b0544091836880af015c029819c8f1b1acc1f545e7806e02ba094c6290bce04a42dc453d869a14fc29e84bd08d606ac1fd829e8f130acc0df47818246021c0e1475b8052009c0554129825218da18ec781057504a622681950b26187c312862d01d617f418e875d0c5610243c18291011a0244094862f0f1a1e22094c40901d60654088838b0e6611bc01c803d02521bbc23081f507ae1334358844a825313842b6845903561d6c25981290a1a0894155431d81d6189430f8593032a0aa418e83730f1a18bc088873308de00e401e8623073a18c419b83d5080e1e3c377879383ea13343c8c6b10c8d1e3e270856d044606ac1ae847d09711e361b983a30732188c318878b87aa1c7a18ec5fd063a11763c4862e863b0aa407586250c3e164c0ca8733007200f418e83f50342068c2b6845d090a1bbc0fa84cd09a21ac424584490e561ca618b80988ddf077c0f08460863b06540758733006e0444237862305920e2c0d584bb0972123c235853b09621cac394808704060c74124863104fe1bba399c7330e911e2631383c9085e10c41a883530b2e041c109846f0c450dee19b837b06951e1e38d80c88f0b01cc0514779832a03ac3bc81f48f070a4439582ad0a1a122238fc28507da157c236871e8f03027c13d82b48eff14bc2ae477d830a051a3bdc39906a51de6268848b0b5506de1b681b70575192e32582c90e2a06dc36b47778dda18523bac36706da061c13e476f82a2048c1b6474784521c541b3818704fa05141da810106a51aae22286ab05551cde17882f304951ab636485550d591cd623c84b107de0fb41dc83cf06a20d9c101821f046d1bb620486ec8c970b241ce842a8c8f101c1ea84468c8b0b2439045af872208243944597800e165a2c8c0070b21167e32d85af0b3d190e18983170d7103a601e80e9015d1906021839702a918f605780a9007a0f7a265c007099518ee14a829c8bcf18cc31a85b90bce18de2fe859b8c4e166a307c1f509a217fe24580ae8b3716bc2cd45e7889a18b4075840b03ba06540fa84cd09a21a7435086b109161c1c38f86310c46168c1ce86ff088e1d741e785a68b670a0c35c45af887610bc21883cd000d16ae075871e8997003400784ca8b4f08a41b345a38e8206cc2be862a8b3f10ec2178431079a16422cec6bf02a1166e21d842f08620f342cbc00f001a18822c8c00f001a153a139c27308fe089a2c6c3990b170d541a98265008d15f6043831c8af3102c0d84049809205b22bbc167023204e40824575886a003a2b6c1a10346) (ReplayFast.packedGroup 6 0xc54318809f09a614b419782f3021609cc321823709d6155c1f683e9032a0ee41dd85e50bfa18bc0b1c11d0ef5042e0ef819103e9027e23c84b1046e0fb40c88272812b0a1418b831507aa0f5c1e882730c860bcc102832f0fc608da02dc28501d6065c01f87f707da0f54221863103ea1a6426982090e6a18ba01dc2f90c5a164c30f862508560dcc01d805b0c460e8c1ce83a90c5e18c42f2833707aa101c0ca8095062a0c4c04f828b0a820fb411187f909c20eec3d4409f832a101c1ea833703be078437787cf09c21a8411185530a8205bc1bd40958856016c311839d0c620f541d1862f066e00ec0ed81e30c1a0dcc20384450b0611f43db835e80b700ec17c842b06e618b4142805b0c620e641cf862f0bca065404f809501da010419685330a5614b425684eb0962055411d834707dd025617c862d08560dcc01d805b0c620e64317839f0bca027c08583d1032a0a140ef81e10b26187c31280950a521554196832907de0ef435c82f10ff618a204ac5930076189437782f90c5a10ac1b9805b0c620e64317839f0bca078c306809f021610fc1e88195050a077c0f081db0c3e1b2404a83ef077a1ae40b181f3065a149c299850d095a04441a6864102aa05442dc823302460c440e0809d0c5507ce0f8803a82c7127c27083f706760d041a1813702a2128c255850d09da14bc11b823b065a089c01b804301c20ab42dc8087017902562c9803b0c4a1bbc24f848309c20be4316842b06e6016c31883990c5e0e7c2f281e3013e042c21f83d1032a0a140ef81e10aa6157c2ab855d0a1a12b4275852f065a0ca407080eb0b72172c2d98227012a0fdc19d82ad026e021c0a980370179025636485930c3e18943f883bd0d720b9c1fe82ad00e301c404a410b832a0a142c986250ffa07cc11c85570aba1bbc275852f09c20cb407585b90b9616cc0c38226813f06540ef81e10b26187c31284430ffa154c2af85550aae12b436484eb013e01043a4409f850a11dc12184af06720eec1d9810b02c5016e118803b03be076c0f1860d05f210ac1b9862d0c4e16542c9861f0c4a0d6c1ea8407045a0d24187875d0fb20adc314809d013e16e40dd878b024617941d2813d0c5e016410383370412016c321835f0776150c36487c08693101c1ea828506e607cc222423981da065c3bf832c83e716142c1852f09620cb40f983ec80770be421583730c5a164c30f8625007617941cf83a9074a18c4311862f07aa101c19b82850472065c0c882070c8e16142c1852f08fa12c41af83e902460eec403864304060824194862905de0a9a103c285066e0ef410386f70d960d2211cc623050a0f541f687910aa500ee0f1860d05f210ac1b9862d0b2a065401d862f07320e8c318822d0c460f5420388030ffa154c2af86b10d2a112c354830f09f616e201dc19503c6183417c842b06e618b42c9861f0c4a00ec11c83d507ae0f44318839d0c460a1427881f509a2134c26a84eb096214bc1f7832f065a0ef41728315062e1c6412144f18c4a0be431680e50856078c306803b04720f5c2c980ed0b9603ac2dc83d50c620e74311828507a206541b9861f0dc20fbc1de864302221bfc37682730b661b4c27846e185f218b407285930c4a03b423084e10b9603ac2dc82850aae13ac2d986ed044d16ce11b820900fe18a2121c3150c8609cc1038236847306541b9862d08960c3c3ae82430c460a143fe855f0aae1a5427586a903ea16e4070809d056e02f410f80370471090e18b8315032a0dcc2c9862504620e743188407066e090c1f685530abe1a8434a87cf01da07d2121c19505160c9c37087ce807706541b985870afe160c34a84bd095a1b2423e84b103ea0394076803b07da1ff413f8623073a18c420383370b6604443a4834d006e090a01dc5930c3e18941ea83d70c6211841ce862302221d2401d88018ada06aa0f1c2f908560dcc400835b07320e741cf862f0bca078c404858683c718b4311862f100a0f440ca81dd0816164c30f862508921bb418b831310120a1420584f10abe0fbc1de81e30e3313dc02084e1044e1c62404c4bd0e8920160ee840b088d20060ee840b08560dcc31883d5100a20041d485e5025e20341af48018c620f540ee840b05f210ac1b9862d0b2a188c1168803101a2004404480d8a8a202e2c08646901318a43118285100a0f540ee840b06e60d7c091812f0bca0e9431782090c8e201e2bf85850b061b2427684b1069a08ec1f68107006e056e0c5815a900b077419b86470c5e161c2c183a5099211f438385e490070f54316862b0eba1c2c11085850b0613bc23e82ab07ee0d72400c40b05761f64043830f0896161c264855a8b6718c41b98595043e08b41ae83a3066e18ba1bdc28b0b65011e088837a804b009402347ff873e109a1c8c5fd0b961fac1e283908a8315041f647fd850a0e5c1f647fb81d616e403f85ca8723189c2cd83cd07211fe62aa86c90fe11fde2af846d015d15062a0835c8feb0d742a287f38b02061a3f8c11106951fae313843b05fa0c343f545c78b8e18ba3f7c6290fdb0b542dc45c7820e1dec1e485fc87230bf42cb43018722082429e42f985f2113431b42f98fda189c180830505f2165c1e285c68fdb1134313843b086210bc18085968fd710bc2cb47e984421aaa3eec7e90b360f143ee47e98876))) (q (q (ReplayFast.packedGroup 6 0x188c00e805b032a00ec20f82f90c5a019c0e485b90d52133426886b1094e07040b7c391032a00ec20f822902de1dba033c1950292188c306840b033e07cc11180670aae160432386310e8e18bc0888797079e0dac091859d0361088e205821f04521f3431841f3833e102c0ca869f03ea18c4268822900cd016e1c8803b08420be431685930c3e18942f281cb038e16e430680eb081607740cf805b099a133c268869d0d621a3c24585590ab607cc0d580af010e03ec00a82b7061e1f5202dc1dd01d607d4085819700b5037615d87d90143037403980a083e708a40e0c6470c61016e20585930c3e189403485330b0e1e84187806f065e111c1ea83d10c62190c11482f300b501be1f2844680d3067c30f8625097a11b426485590ab6168c318813307be06ac00a80ae803b188c01d82f90c561d74204801d043e01a40ca85e50396071c2dc860d012607742ad87c5056101a62ca8623003a08bc1ad821f0c56102417c875d007618b42c9861f0c4a01a431482910556145c287850d0a2212b425b85270b0200bc28f81dd03c2077c30681c7039205bc2f285b902aa00f43cc820680d318ac17c83910eba165400e822f043e102401d841f0c5a164c30f8625053201a40ee81e103be18340e381c90bca16e4075806f0a560cb4195828b050611d428d82f706220a5c3558517079e12b43ca816f8076071c2f281110b8d01be075840908ce144415882ab07f617fc01e8039011a04240d5406988120be431684490b0e1a543fd81f4803b0e44315840905f21d7401d8421083e18b400e81cb0392179430681dd005e019e0ee84c30a8a1564383812306da18c200ec62d0b7200740ca85e5038e18340cf81dd0e82130c017c5810dd9007631685b901d601bc0fa81dd0c1a071c2f2816f006e17fc295832d065609fc1778241003a00bc0348067042a1ccc317416f8c5a091c13f832d0a5a12c41f683cf07aa0d9c318406f8b72134426a848b0a5e0cb413f85e7048d016e3ec8628804b1dec012835080770be4316803b00b6088c03781f303c20c5c072816f065a0f9c11c84cd03e905be29385330d621a5422583e303e901be02d803b05f201bc3ae82c90382188a037c2f90c5a0a0c01d806f0a3e0cb431480eb0fd901be02d8391007610742ca85270d3a1ac4037862905820b44311822b06fe0e5c31885e502de0db2037c529096e149c358805b072200ec20e82f90c5a01bc315829104bd01be164862306fe0e5c0ae86310bca0fcc03784488447016c1c8803b083a0be431682e30626088c15685270a52090c25b862b05920b04311862907120bc4149862f05361f7c1018350855b0cb419480eb05e21fba121c29708120c4c28686b1055a1bb404381db03ba06f4306422386260a1411c86230a4e0b7416885b90c5203ac3de41f380b600ec17c862d0446188c16e82c905a216e4315875d0c5203ac20481f307aa061c2c385850d2a13bc2978703081e0cb4043860d07ce1bac0de41f38c460b4431482c90c560a4416e85b901d6164c30f8625048613dc270822503e6145c28686950a4e042c1bd832c848710241e881870d56161c2c282250d2a14bc270810b065a0a2c230422380b607061c4837f072e18bc31881638bca17f404ac3c902c502460758197007e183a037c1db03ba183409f81c105660db202dc3910076107417c862d0b26187c312805b0122039407580ed0b720b7416682d50c4618ac31482850522057410284770926025403784f4840b077c1eb81910f86112a0aec2f3040a147c05fc6b5053501be20482f10652149c28682e90e0601bc05f409585220a141e881870afe160c25b84b1012a0a7a048c5930c3e18940ae828505160a0c31182dd05920b442dc862b0c520a4411c84cd0a4e042c19582f1044602442888581040e07843cf81f4840f102410386b9044a0f4435540918c460b24315840905a218a416e85b90b2618940f98703044a024423f42238812164c30f862507aa088c2c2858309de11f420787030c1a021c04886b9067a1cb41af4239850a188c164862b08120b4431482dd0b720a2c2c986250a1a1ac40f987030122081c112822387aa061a103c4e509c2119437783d70895057619685270a6614b434e86b1095a12c40ae83cf07aa18c41b4812302de17940ca815107de041c1dc877b022218ba0f9c2c905a218ac314840903c70a44155416f824604fc306840b03ba1bfc0d8415d865a14cc29684b10a5613ac23685270d621a8422583ed03ba062c0ca860d0bca17f40ae803702de188c16e80af0b7105be11d80950c520b040c3862a82bb057c0b08123027e047431887010c5d02561f681950bca080c10480950c5d016e1c8803b083a0be43ae82c90582188c314805b04060824317843906a102561f483b90ec617f202dc6250c3e164c17c862d072200ec3ae82c90c460b0431482cd0b7203ac20e805b012a0a141898317013e1e2c2f2815d08f214ec258823b07da00dc0c5819102c217f423b8107023a082c317415d8bca101c14280eb0b26187c31284d30a5a160c085832f08ee0bcc27a8647067a076c0ee860d02ba08ec01b81e306be1a842a983ed07d2062c1dd816f02c1078e24681230f3607020aec33d09ce13ac350855706be0fb41f4812303160eec0ae816f8ee217f204fc6250c3e164c04a8285062e) (ReplayFast.packedGroup 6 0x59c00481cd0aca079c02c80490202113c21282c104560db420ec675083a19f21e6c6b10e15073621981cd08410f161e683c5001d10862278426883f0f2c007441d8d0e0c4432c44198be217a42f783110be9084621b840d042215d21a7c34f0a6a14fc35884bd0e8a1ddc30b440f861215d2206c167086e15d4219830900fe0a9c13282170e76041c08c85f90b86196434184010fc2129434786c905d110061c583970ca50e862fc85c308de1962108c21106120a9a181c2cd05ba08aa173c2d10d15099e17381aa84971f5c12581aa83af035c06241218c96199207ac49501dd030e06183010d05030e3f2867d01ea041c090811b07421544070820101860c0c02580c881eb16dc32f820104ce0c0c1e5873b0e3a05f40eb80f501910fde08c874c87cf102c3e84179805605e21e9c7b507cd07ee0fd83d2819f1ed406741798f7605e21f4c2750a410f9e13a845e87cb0e5c38f41c184ee07021f1c40d0d190236014808c87c309d43b243d380521c22034c37500d10de61bc850484e7071c190402d805a09ca1dec60109950eee313859685f3196c2c84201886a0be201ac035040108b601a822c876f007431943b5870206540a843b389a207d21c9c3150fa50e46041854e86d71f24225425187ee14241aa424b821a092a127c18906d500961b3877504a20ed4012422b806a08aa09ec13d03ce06ea10ec28305820e941cf822d0fb20c7412782eb04390c461bf83d50621056e1bc83370921036e0df80db03750356083815a806700c401981be80eb01d406a437b880e077c1ee844686df076c385423f875210ac09f815f047e0cea1a4c6c9036d0d1e18b8448836f0cdc0db4343866e0dd41af40d581aa028a05ec141037d006e00d80bc831306ec0c483b704f90d063c4833b827e0e7c1b643298876107438640bf817e0ca219cc399086a1dd2190c39f08550c4e2a2858108121112188c22108120c543fa83f70d550bfe1ff86fd03ba1da215fc2bf05fe087217cc43304db10dc201426784da099a17bc111034606aa125c34704960a4c14f42e787ea0fe4173841885d30a9c101876d06990b9e29b834a85c704441a742b5803a18cc1ca82b5027e179215bc01d0c660adc1c3862e8567189c17e82b2856f18d400e8633056e0e542f242b7803a18cc1c9837d0c4618c42fe83c9023a0e6a15ac01d0c660e4c1c3871485670c342cb42ad80c20174196429b88020e1420a429787a60aaa141c2c10855091e11082b0848b080c01b824484871e3422342418c8e0f543c64239874a10aa117c1c7074a109a111c1c70ffd03761c580dc842b0a5c18c840907aa1fa2103c3a903e70b4421541c187ae0f4435c41b786ea0d2a0c8c39f06dd058e16483a908550376088815081430dd420383d50e7902461ba877280d310241ea873e803b007431a405b82360484310403b8282070a011c2850659007601d80230b7202c400e83910076008c2dc81cb0bca0e5c0ca80690c1a077417c841f00b618b4142842101221304262868f09621ff41ea86310e6a1d143174091833e102c31685590e26048c318875100ce0f3c1b4402380d218341c881dd08160be401d841f003a016c3168421014a03ac0e685fd004618a40488095010e0aea04ac4bf0ab50246034860d03ba007411882f90c5a165410f822d06b6025431782090712024204fc2bb01420ad2048c0eb050a024411b809f09d614ac196402385f218b41c8803b00d218340ee85cb0bfa02940e6801d0816107c02d8285046210842ca80dd043e08b43f382a70406008c04a862f00f60e2431082370276139c1b486b10ead01a617c803b003a18b40e381c90bca1f942dc405b8c5a0a14315875d00b61794034860d039216e40758043065a024e2ff852a80d318b4142862b0eba016c2f28397032a10241188595045607740178803098618c42ac812306d60f3c033c44b0d661ff202dc4090396071c2dc860d01d6024c0ee832d0ab61324299401d8076016c2f281c70c1a067c0ee840b05f218b40e585b901d60074311862500ce18bc1ba86310b461304263869d09861a3c247852f099a16040fa810b032e1e843eb80af062e0c82033c03b00b617940e3860d03ba102c17c862d039616e4075862300ce18c40b18197032201a42c3864682c700ec0e3860d03ba0be431681cb0b7203ac3c9406782c6016e00e8623072200ec20f814907020e2c318862f00b6019c325874680cf0be4316862b0fe6141c1c8803b083e17f41e4835104060854352862880b70e4400e83810c620e2c31786230076107c17c862d0b26187c31283cf07ae0f841b3821f045218ac3ae84090bfa0f241a88203042a18a414882ab0a1e143428884b70a4e160414d832d0a3e0bc407280ed040d007600e8623072200ec210841f00ce0774306805b0c6205be11481b680b7188c00e805b032a00ec17c862d00ce077430681c90b7205bc2fe85810aae077c0f082a90b26187c31283d5080e0fb414581c108c2152c25e84ad03e6088c0aa80390f1d088e2fe83910076107c17c862d022211720b7c623003a016c03381dd0c1a129c0b78631080e0f542a2846705f218b401d81c90b7203ac0f082a90b2618942fe81f30f9e00f42ff41f3872200ec20f83f9066e18bc1e48353020e06aa0e0c40707aa0a2c14187cf067a190c22240678722)) (q (ReplayFast.packedGroup 6 0x6dc07583f305de048414e850b0a0e1a54236852b015e0cac0a681cc824306dc08881490812102c20383ff035e07543f281b502420c2c2ea85db0ac6192c2e741d58c3a184c18585c88243199c090866083a30cac0e6c44103e9048632681210c2506de075819502921024205840707fe02941fa81ab076e12ec25c8467091e14bc23484d1015a16ac05480e90f7207d404381db03be07843778483093e0264000813701ba06dc0e881bd0c3506de21981b58cea1a1c30e86590c961a0a0d7c6690bba0c2c344419d8656096c196418384120a7a0c0c1c7085505060a081f482ff11342144171882205b609d844e82d71ac43d1409381d6010c04980228237046c32f4167882204ea07bc58101ed05063ed83ec827710cc1db411b8866189a08cc12f016d04160cf81dd0af1035e219865f0012182a063c28303e608aa060c2d7058a08aa05cc1110cfd02de0da83f5035d02c60b6810502fe0672042c4b70d921c9a03ac04302a61cc405540518f6a18e2024c2d7073a0922023c57f088d00ee1c586ad008d0026002843701460f140b381cd001205b403a86830e9e17e41c58101020e0144344803b0cd60ee4005820104d6098c05b80c10172021406380d70cfa113c02482cd01760b741818675084e0eac32c837108120c5414283cf0f9501262fc86830716109421481c90162187402482b903ba0e741a782090cb1035e16d8334818f0c3c19180f90c3a077420587450af6112205cc1cd007610dc05183c500a21a240b38009040209ac06380b7800a002c064808501e602e405b874a8013002421b8167039a01d405183c5077205ac06b85f9023603040ec86cd040209a406440d78316035c34140e187f20fc40d840d78716059c08880e101ae044425184a50d3a1b24023834b0d0e0fc408281230282156430e40e18222059c08281dd0246187406e8141094a0d2434340a380a200ec21b8167039a01d4005817302e2041c0808119031610cc33585b50cba192434186890bf20e2c09d868707aa038430e85650302076c0dd81c30392170c051830105521964164818309461a8435880a10f46087c3b34183880e0cdc0aa869b007a1e3c3774181886e059c0e681730402041c0b8818b00ea1a0c08c85f907aa0cdc1c5803b0cd61e4425985030a6a154c1a683ed040609fc13782ef0d2503860ee80e0827707340b38173086601443448171020204ec1ce8369030610d413e41798d3a1ac41f38753089104ee21981cd02ce05cc08c85f9086e01d4341803b0cd60c0432c40f983921c5a07bc4d10aae1e5c0fa40e18e221afc3af40d782a2048c0824051886e059c0e6807501f201443a7817102da0ee41e281070b6a197434185f9070e0ffc27981950ace15cc2b4856f0d621a5425686c9096205540a881b705c60fbc1f5817900c20f5c0ee87a50ddd014621b8167039a01d402884330d05032e219866a80a3062c06581190202104402881db03ba10cc30e81bb038602c40e8405181ae0e540c580cb020e13cc2b984ad02aa009c2b784b10f76054434a85670d620ffc07c84d70e0a03841eb83d500a21b7409b40518942033402840e189e6159c35883ff088d035e0c580cb02320602065c43702ce073403a817307720f14341838707fe032c2fc811b01ee030434381d907aa076c12140cb87fe0e1c324865d0b6a10542b385730ade1a7425684b107de0fac1eb83d50d0e0414091814102a61efc30e806103ba06c40da84d7034a032c23b403b886e059c0e68075007610cc06b80f7030204ec0ed81d5020a041c070817107721a0c344838f07fe13cc2b385730ad215bc3588695095a1b2425882e302f311240ca81f501ba05541f78063019a08d412c832702f1038609d81cd00121b3407041d58276076c06b80f7039a0604219803b086e059c03a8123020205040b6818b0d061a2430e840501ba1afc2ac413b81ae03dc0e68181086600ec21b816700ea04ec0a086830d121874088838f0db904ee0b3843701ae03dc0e68181086600ec03a8105020e1a0c344838f00fe1b740e881bb0c3903de09d83f681af10dc06b85750096059c0ec80c1023603dc0c0c4330bf1046e004874f03361b9207bc0d7086e15d4184804b086600ec07b807f02ce1a0c343811106ee05240e8829b0dba15a430e86c90376011c080876a81ef00ec219868881af10cc0e680d701c3075407b40d7801200ec36681e701c2076c2fc841b0d1100ee01d82d1042101260ca804881a719fc3a28618807700ec167840c80eb046c0698172807701fc01d40498bf21874341872f0d0d00ee02482c102ce076403a843301ae00ec0c0430982360f2c27c41818cfa06040ee861c8303015426686b10dda19d201dc03b0839035e2198167086e15d4025818b0e9e05b408383a1032a17c2024c1cd02ce0c240b981070092002436680f701ae060402c819b08660e8433e4309801210dc06983b90092073436680f701ae060402c819b0316076c21983090cf90b0616082108613015426984b10cb20a140f683ee80ab01540fa41ed88020e242f940f7886e103c06440d38786107a02ac0eb0b8501260e68167086e01240b68101086a003c18480d300aa014c10881ed0582108c3c281be81a7075406480d301ed073621b81cc83cf10dc0f34049886e01240f3c74f039b012c2ba40498866) (ReplayFast.packedGroup 6 0x19c0bf819c808f0cf41ec83fd008d067633d83b70392175c3038009016606ba0bfc0bb00ce05fc0ce41af837e1df40de419d8d120b743438659059a0c4433a417f817604ea0bdc67305aa198205dc0bb0bbe05ec05dc0b3017602e202ec05d01e902ee05d843300ce06740ed817e833b105c2b386b10c560c543b0844a830b0f342b340df8012178205dc0bb037e019c0de8185059608b421981eb01be0af20c7c44b031b0c5433a406780ce061e05c867c82ff02ec0de40678dd2019c0bdc1710c6902f618a81e280cf02f4169806702a318a430180718012058a033c067082e15c429785670d621434165823106b606b405284330c56187c312875d052204a4155822509be139424381510656067417884f5030e1bb41d881e100e2158205ec0bd0bbe02f4373415d88c21bbc0c681f482a307c437640bd82a202f403f866a82a3019c21980bd082218a42fe84510fb9053e20b85690bca188c317814b8d9212dc08885ae817b019c208829905be027405d807700fa02f4310843302dd04de228843a81ff0394195406780ce071409f80b3037d019e0a7814b02f6175c16a830305ba05042e982dd0b9e06b416e85c50bb20444200835b041205fc0ed85d50b9a174418a8291032a0a14033802f02ba081405f83d1094e14e417884f702a20d3424f80ff026d05fe0e480b3037900961b9802503d905ee00e843302e3182c004816f80ee01f42a8416d80ee01f4298416380ee01f42a3414b8bba02ec059814a829f027416680bb0bba052e03b807d017a153a00dc3ff0035050e08e86d8827b084c1aa40f9873a0b3421240db80fa01dc2a7401b8036036c205861a81b7102c018c1670c39006e018801b01b617042038409038a1a14339813f0e2d036e0e3803101f2036c166809d057610ac1cf83a90459036e01880f90286036c01881c70642050a07cc14b073e04fc09e827306060db200dc6df01f2058c0a7816f05b600742ef860b081203cc0048675013a006c03b8550829f058c018814e82c703e4018844d02c61d0c0bf82db027b10242dd40f982e204f40b6816f080e10243438675059a027407c842d06ca0aea0b7c0310b8505b6018813d029f07242e1413d82e2058c214813d059a052c35b86a30812053a0b1c03103921bd20a7c3f107ea19842f7866f02220e2c0b182dd029d058e1c5811107e20fd4215839d029f193c10486968297101c20486708287101c2df413d80621bd201ac371006a0da2090c07b0721046e17e830d05f1031e1e581428187086410b8255001a003c0ff40ad8d060c0433540a3823a0d5204fc11b0145002608d80088127046c19440078236001a006c11b0019003e08d800e80b3046c02c40898bf219ac061865880630ffc36f840b0126101c01880ad0d0d00c601880890812027c16280c1067617ba04fc0c7013e071c22787fe818f027c04485f8813f00c404f80c701b704fc0e38340818f046c1ff84090062027c0e3839f014a04fc06382e1047e0edc302813d033600cc06d8058818f031c127409f81121be2018c40b0062024e056861c8063022420380930bea071c018817f0d0d00c620380930cf200c433380890bea071c0a784090ce20fcc0b18655045a060c15d850b010e11b43954093811209cc37d40318126102c018829903a9024e0188407081610240448093029608c404f85f5045a071c3ec86bd05d60cc418e409f84e600c404485f905f60c1c21785ea8063101c2058089006218642f1839f084a027c226861c813f0ffc0b64031880e102c2048089012600c404f85f5038e1af42268686813f00c40528407081602242048093013e08c40bd833f024205bc1cf85f882430a9c226812082f700c4044817b02df10940c0844d0bf100c60528407081602242048093013e08c40b785f5045a071c15d8031043905be044816f073e1bea0bdc39f073217ca0b7c089084a060437c844e813f052c30c86110452027a0a5c14b0bea19540e382068297052c141818102de17a20a7c5f50cfe071c11c414b873e0e742f440938bde19c4139861481130224204840707fe0fc41fa80ad0d1219d43438093032a053c0d5814b09721964234853b04520edc0bd839d0d060e2c3a48245069905ee1148338829f1a2408381110d06182c3bd83c30796100c21b83b682970fd40d584a90fc105061cc802482430afc132843a817310cc31640ad87fe04ea049c6890cfa0b1433a4089815a065404481b70222041c075840707fe1a1433486810e1e195c0498397050a110421e8140815b022409081b7080e02b405c866705ce1f9432a40ad836e0444204840b080e0ffc056813b0d0502b6088810707321dec1aa8265015a0f241e08431077902b63f281b48113065407581b70212043c08883f3035e0bcc17881cd099e134426984d5096e122c258852f0f6a0a7c05685ab015202bc07487b9041e053c0a584db09ba115422986ef0112033c1ed817b075e063a0e6c0eb036e0424087811103ea077c0f081cd0a6614a4296846d096e12c405685ab015e03a40a787bb019d073607581f5088207840ef843f07fe0edc0db8109021e0444204840b080e1ee419681d10a1611b40e641d18812102c20383ff07ca0a2c06785b10b5a163c2d085990c9616a20e6c5ab086606d434441af81d60fcc14e850b0a0e1a5429581d08243)))) (q (q (ReplayFast.packedGroup 6 0x10cc04085fc806704ec0018417086615c429780190ad212dc2b9846d0b7200cc314402980521cac2c44065871e04441334033896a1cac14e810f021207ea018c3a306a5000e06f80030166026c00140238bbe05c400e4003816a059c00180ba80330c5c07f401383ea01bc19740038062000c03380330c55000e01886fd0ace07740018178800b03b40fa8065065d000e03c80030c5201c42e9400380f20014001803100f2019c2ea81290c55000e0018079000b17741db800901b5000e16582a9006201e400280a500321a4400980030b9e01a431140038dfa159c34e810507ce15a425b8149014a1ed4001806d052a0a7c10485d9012618ba009c013022a1764317800900ee1472001c0fb03ba1bf42b386b1012e1a74012802300060e3424d8116812f09dc13a844a8047077437e85670d3a00942b8852f09da15cc34a8097062e03940114097812e1204242848308ae138c0988133044e1184382828680331bf42b3869d020a0f9c0ee83c90db603ec2b3869d004a15c42978569096e04dc177863b01a20a8c04b801902721202016c1dd0059001600280de80cf0c5417f4005800a02cc04d8004805f13042ad8087057100460e08446800b001400885c4805715f41f3401180ce001605f866b017e00440178005005500b61ea83810c8e038435783e2800b0c5433a8315062e00140ca80d3089e1a1c360868301f200b432c402b817e00440178005089e00ac07b86870d821a0c05b867481ef00ac15480f70d0e03e408984cf0d06052c32c4113832a07740fa86830cb2039401640f780561b0434340e18986202a069c19503ba1d7c1ea8381098603da05fc167005d00ae0ee802a8127002404940b783ba047a049c07d0a3901a6004807700fa09e2020c68f0e8900ae034875e802300bc008802b0b9100b61c5814b04120a14274855504760fb411b804107ae0f54016402b802217ec015801c805f00bc2ef802f0dcd01fe089815a80d3130c2c0819c805f00c40ee8069005e17dc09785ee805f1b7c05a803100d2057c0ee84170ae612f42b58745005e19ba034c0b500ce04ec018815f055200440ee8005014a105c2b3857301c21a74358806900fe08a404980870dad024e05b8123088e0f3c1b8407f897a034a034c03102be105c0a78573097a1d14332403180221724008860d0bf600ae004807700fa1532002c0050bbe00143734025805200ac05b400580fe01a408d830305ba0b3400880050bc610642f485ed0bde07742fc81410be608240128285062a0a4405f82ef01260ee41b583cf06e21bb4091858709921562002c11b00220c0c16e82cd0062059c33a866b03ba19640a28687000a1a0c0a5857f0dd900161cc8004823f00bc23387448237046c008811903ba1bca08dc11b05961b7c097811f0ce9046e0a881610d121824217811b08a2167a0b0c0b5029f057c219814e82bf114403c83c908661faa07ac4330c19018e03180f4828b08843af87c5017900160a2836d000a04042c6412f825e1bf20adc20d069904e62b484b70f5e18ec22b412f8ad600ba070c38503ba038208cc1dd0c1903862b984ad0ace1ac4350869d025e1c4c08c83e301c20d840d386ff005209dc1ee81f9062e025c2408485034a11ec0c987be825300240b6411f886618aa03cc4330bf900460088079023e07243a5411f82ce01e206fc5d700d301a431640bb8bba01f403b854f0c1200241db406780ce179203cc079016b18d404ec1710bbd026e03f86e680f310cc03c85ca810311442cd40798bfa10bc22882b30b3501a603c80090c0d00ce01985d480cf01f403b80df0a3100ce0b680090c09004605d81c5006605fc033867900220b3433682dd0ca208841bf83d5037e06f409181db06c615142c0844680230b3433682dd0ca2088416a86630b4a18fc0e28087013602d415785130a2211f4258858100d200440c5837f07aa0d741f6833d05120a041bd83e10f45004635d815f02c20044091811f02b619da034c3a500d219da019c033017618b404085770c0d02062eb807980fa01dc0084033806601e433482c302f6019c34286c50622195a03cc03300ce01e40948081010e02740c68687082e159c28686750562088432c412985a619aa040c079006602ec04082df016701fc2ef4081816604e203cc03300ce01e4043809d01020b4c3308667062a1b0c0b58566810310cc3ae8631082e159c2868623048e18aa03cc0330176019c03c82cb05a6198433384170ace1ac42e981c502c60dbc3674079806601e4040831502721752040c079006602ec05984330eb901e60338079086618c203cc033017604a409c82df082e159c35886a10a1a071403c8081033a076c36781b904f214c4091822107060a5a09cc2c30ba504a601980bb016601fc16f40b3838a0b0c36a8162806700cc344803300ce1a1c01980b30596177c33a83150272021c09487550d8504e605d82cb038a05bc36781db0d86159c35883d5031d02ce05d829905be00cc04e81c5037e04e40b785de806702cc05d8033030a17740e281bf0272036a0c2c0bb00ce06120cec3d50895061616581c5037a06fc0ed8139033a17540c285da833b06f40ed82cb00ee01f42988523030b061420b403380ce02ec373829905be027411681c500ee01f401981bd037e04e41298621057a07a413d40bb8176) (q (ReplayFast.packedGroup 6 0x15fc25e84b70d92060c0148726806f197432485b5002e00040ed81dd0c3a071c0dd8123027e1a1c048854b0a8612f425b86c9004619640c1837900530fec125402385ae00a200fc1cb0b85007604e85c2802f059c14c801f0bf2008401c860b003a0e6431a8023002e084c10040238c6a02242ef401d832a197432485b500020a6434180ad0716196400e803d0e9200dc01d8022807b04441c581950946129425386b10d1e1b2417b81ab07f20684223807f08b20f5c1d980e30f0d00ee1478200807300842fc801f0532007401c860b0bbe02240638200807300740ca800105321a0c056838b0cb207c4100828f004600dc39940238092080c29e4021816a170a00fc01f0bf216d4324865d0d0e00b430e81c90b860074010802304ae0802011c3d50702065400083250c8e09042c385830d2a12b425881f507da038c07380230222043c08481a9007213fc23b821b025a010c0a940398a2a115c1df8295008d008600f85f90d0e00b430e81c90b8600742ef860b053202241008257046216d432e802d0c3a065400e81f103c2077c0ed83d5070200041928039007a080401d802102aa1a3c25184ab03561a8424783f906be1e04053403b820e044434183a3027900e60f081df07aa0e040ca8001064a1bbc23b846509ba1364292850104360fb42a9855f0aaa1a8435884ad096e1e8c01c82e505260c6415087cf066e1e7201cc2f50eb20a32011c381032a0ed40aa812d007a010c27e4021894a1554320815507da00f427e401f8bf2007c343802d0c39007e2fc8687004600040ca8381003a007c01c86590086177c3058009035e021c03a80ab024612240dd86b103b6191a00fc195003a1a0c01d860b0772177c04f81af00e6154400f802102e605940a381d3037500e616b83a30855008e01185c2800b06ec0438123000900ce16d8238803304fc13980c103120642009c22107aa0dfc10a83ed07d60d7412e8289067a1ae2002c3d506fe0884157854906c5000614c8000800710cc31b4001800200543354001802a18d400a867d000a077400a800103b607840ef80030c3a113c2ef860b03de004c11781c704461a0c0de81bb0d0e021c09183d50e560d0c23e848c8027197432480eb0bf2022400981090222043c34186450cea0c543c1808d05161f1c07440138cba16d432480eb00261a0c1c58733007200f423b84610ada06ac25d84b908d614ec3cc820a802719141d187210cea0c543c180870386048c0098687067208f400bc03306a1004e1da816b0945000e00185c2800b005433e8003000200542e1844f01d6192432e860b002e00fc30e819f012a00142c38695097a11b426480190da100160cf83930cea03ac04a808f011619742da864900261b4408380410d061f5c086845708c612743238687000a1334267869d096e06c401581350cb201a439b8724800b1274075810b000a11da020c6470d0e1dec019c3cb0401004e0758095011e12ec233846b0a5e13443cc801305e600ca01fc003089e170c00b85f9045e071c34182230d0e0f541ba83370c8e161c2c1846d08fa1cac0f2835e802f19742da864901d606543bc80550cb2133426784d10d621a3c25b848b0e5602bc0748039002e042408886830c8a19d40c783d7011900a61d48180800b013c0758705015e1224245806d0a561cdc0024019821607d405781b100be019a00bc79903561a4c37f82f3088e0c5c0e0401582ce000600c866b0032000c2e185df0c1618d433e86490b6a197434480eb082e159c2b9869d0d2a11b439580af002e06a400a800103ba06c402a87050051000607584170ae611b405786490b6a197400b80150352041c2b484b70e56159c02081e103be01142fc804d0d06000401f865904020e9c09e400183c21bbc2418499022e000407e809905221582022c015022200f40218109019d0106083841701d615cc23680af0d2a16d4324805503160534026868304020f2c38e401381d6004a00bc4170ad212dc3cc80eb0ae611b4057872b0ae214bc25e85670d62143436884b503560bcc00b804500ca00f401c856d0dde0102036c69d0d6206c422383d9026901a60ee83db088e161c34a84c90d4e07d2019c1dd096612ec23386b1091e134405787050021006609d8019017100a607d817707bd00660198003082e15a425b80510ae611b4014801900d210cc314406985de105c2b9846d0d2a159c34e8003086616e42f282b70bfa03ac057803700d218bc02681ad03ba041436e81cf03ea048c06a4069879204da033c01501f60f7a00bc3fb0342068c14f801708ae114c24084db041e08d4119832d017a1ca2026c4170ae214bc075857308da1cac0578569096e12f42b380450fae06ac086806703c207ec0264067882e15cc25e81ab021a1f5c236872b0ad212dc2b386b1009a0d1c0fd404d853e0d142b0404587f606840d18183053e083422b84710902011402687ab0559006600184170ae615c429786950ace1ac400c81dd002603ac37a40198006105c2b8852f003200cc2b484b70ae611b421985b90c520adc07580af0e5618ec25a86c7065e005403082a3013208d42428473008900ce01986e68083111c1d684f68067000c20b85690ae611b42b386b10d3a00cc07a81dd020a025c095812702be12dc02880410b7a03ac05780390c7900ce0d6803305de) (ReplayFast.packedGroup 5 0xe635887a6805f0edc1b98387028618ba014c01300560edc01485670d6200dc01786470c62111c1e7813f038a1c5c01a402f805600dc00080190b9617f40798305085e10c41dd802f0096032403b81d6806f00ac2dc4027804e0112019c27100c500c600d855a803b044400e81f703fa0d3200ec19503ea025c0008325022203743a4870503560fe40d180cd00fe0072009c01903ba03d401081db003200c401585b9038a004c1be87390c61004e2dc85cb005215bc25885670d621a8400080f3060a07840ef81ef038a164c30f862503b61ce439186310c560f541f6801304fe1e8c311830f05b20cd2018c019000200ac2dc85cb060a03cc2fe81db005f10bc21883bb0096032438d807700fa070c062862100a6040408180b0805710cc00c4029882a1b8c1be862b056a18c2010c13b003300140008325003216d43448021082e159c2b985690d621a5423684b70052007c00bc4490f62005a014c0050d12105c31a856f0962076c0ee861d0bbe008c043860b03de08040de81c3027e05640ab86870e3a0f541be83b907d5008e20b857308da07c4054401f81ce065c0fa4019800a000419285f90b6a1a240ca8395082a159c2b985690d621a5425b8635003207d401080e301ce005a00ec01101de049422c8496803316d432e864908da12f40ef81e1003a1ecc0f886ef08b602bc2b680450355005e223844907ae0fa2008c02700b900160b38005002e00641d286870c1618d408e80a30ef609941e1826c800b059c0028019002e19643058635023a10dc01883cb0786100a002c017003e00140e3835b046208b400b8019074a000414c861d03ba0044162831f0052182a002c01f002e00641d2800100460014008c01700320e9414c83d506fe19d41488221042a1e4424485030aa61d6c14f805104be080c305811d06b209441dc835d07d6151418981970b020c6c00840058002006400b83a50046077433a80050c39007e00b801f0002006400b80330b8500a608e83530b160f2c1e1800680470b142154005802e071c0ed8005037900660b386350d06005c000801d006e008c34380190c3a067c00b839f000200a432c802f0b0e13243a0802b0ce900be0cf8001064a111c22483cf07a2169c33a82910e82130425b83d28053067c32e86490b6a08c410483890052111c22483cf061e00e401d803d098200bc3a08674807b1a3c25b824a807703041b3403986ce03041158085005d00660e38018804700dc00b8001004618740cf83750cba19242da86470b0e160c01484c908fa19640d9874101420b5c0438675043e0aea011c3750cba19242da80230cb2191c014c2090b0e))) (q (q (ReplayFast.packedGroup 4 0xd5c1e38007801a003c003801880430cd40c3401f81e2061a00dc333030d0026004801b00d6032200ec19b0332006e378805880331884378824d0401004e17680d88023006c2094009886610c40624005801200142ee860900260eda004c011000b059c00d80050cd618d430585df0012005e041807b0aa1005621980010c51004e0048120802319a4000c0110002005c1db4011802e004c008829903b607840ef8119076e164c00d8015082e008c19281ef03e20adc2b385730ad215bc04386b108da12dc25880af003218c400f801d0bc9007e00b83b703c2077c0f880110036105c2b9846d015e15a425b84bd0d2a18942c9861f0f66009c22d880102b9007609f81c280330f543d183ed00c20fa200bc433002500061ff8011082e15cc236875b00220ffc20b85730d2a007c2b386b10ad212dc2368001064a005a009c01b0031004600d802b00320044009802f0bf9004e0028013000200ac01b8011005218cc27985670d3a04140918031010e1ac43238449088e0c3c1e78631058e00d2008c01100561792008c001064a004c0ca802b005200b4010839509e6159c2b985690ae215bc34e86b100721a5425e84ad0d9213b42588025012e07d4066803300220fbc0aa83b9020e0074318862f07360d5c3118203047500a601580290c19) (ReplayFast.packedGroup 2 0x41c13080150012007400f80130041002e374863501ae005c00740018002002a007c0010cd50026004800e803b007400740198096003a00ac175001d004e00980c8801f01e4305400b819618a2004c42f0866172c0ba817300ae05f40b4800b0011003600a8431085e030c00684330bfa172c03d805a801b)) (q (ReplayFast.packedGroup 1 0x10cc002841100161ba4000830b00061eb4006842f0c5e0e1c00885730ad212f436484310872001c00c800900360a94137400980320c2c17482a700f6) (ReplayFast.packedGroup 0 0x16)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936597 : (runProg 6 (evenMask 217) (s1936597,get4 s1936597 0) p1936597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h44 h56 h58 h63 h74 h89 h90 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936597 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z3001 57),(R Z4007 u22 22)⟩,⟨(R u74 Z481 74),(R u56 Z2023 56),Z3424,Z4155⟩,⟨(R u65 Z840 65),Z2369,Z3696,(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),(R u56 Z2654 56),Z3883,(R u71 Z1163 71)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1773,Z3097,(R Z4052 u29 29)⟩,⟨Z540,(R (R Z2142 u10 10) u58 58),Z3505,Z540⟩,⟨Z909,(R Z2432 u127 127),Z3754,Z909⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2683,Z3923,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨Z160,Z1865,(R u63 Z3230 63),Z4090⟩,⟨Z628,Z2252,Z3574,Z628⟩,⟨Z958,Z2547,Z3784,Z958⟩,⟨(R Z1392 u123 123),Z2784,Z3957,(R Z1392 u123 123)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1932 101),Z3325,Z4132⟩,⟨Z758,Z2271,Z3645,Z758⟩,⟨Z1022,Z2618,Z3833,Z1022⟩,⟨(R u63 (R u32 Z1563 32) 63),(R u56 Z2865 56),(R Z3980 u22 22),(R u63 (R u32 Z1563 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1726,(R u63 (R u57 Z3011 57) 63),(R Z4014 u22 22)⟩,⟨Z494,(R u56 Z2030 56),Z3432,(R Z4165 u62 62)⟩,⟨(R u26 Z866 26),Z2373,Z3713,(R u26 Z866 26)⟩,⟨(R u71 Z1175 71),(R u56 Z2659 56),Z3895,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1799,(R (R Z3101 u122 122) u123 123),(R Z4056 u29 29)⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z2170,Z3512,(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z921,(R (R Z2456 u44 44) u64 64),Z3759,Z921⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2693,Z3927,(R u30 (R u26 Z1293 26) 30)⟩⟩,⟨⟨Z287,Z1870,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4099 u62 62)⟩,⟨(R Z702 u94 94),Z2257,Z3579,(R Z702 u94 94)⟩,⟨Z970,(R Z2562 u58 58),Z3791,Z970⟩,⟨Z1430,Z2797,(R Z3963 u14 14),Z1430⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1939 101),Z3335,Z4137⟩,⟨Z776,(R Z2299 u61 61),Z3653,Z776⟩,⟨(R Z1075 u69 69),(R (R Z2642 u113 113) u123 123),Z3859,(R Z1075 u69 69)⟩,⟨Z1591,(R (R u56 Z2880 56) u64 64),Z3987,Z1591⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1749,Z3052,Z4038⟩,⟨Z500,(R u57 Z2067 57),Z3439,Z500⟩,⟨(R u26 Z879 26),Z2383,Z3719,(R u26 Z879 26)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2663,Z3906,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1818,(R u125 (R u121 Z3137 121) 125),(R Z4060 u29 29)⟩,⟨(R u74 Z575 74),(R Z2195 u44 44),Z3540,(R u74 Z575 74)⟩,⟨Z928,Z2464,Z3763,Z928⟩,⟨(R Z1363 u28 28),(R u37 Z2712 37),Z3933,(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1892 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4107⟩,⟨(R u7 Z723 7),Z2263,Z3616,(R u7 Z723 7)⟩,⟨(R Z992 u28 28),(R (R Z2588 u113 113) u122 122),Z3823,(R Z992 u28 28)⟩,⟨(R (R Z1446 u90 90) u96 96),(R u63 (R u56 Z2808 56) 63),(R Z3969 u14 14),(R (R Z1446 u90 90) u96 96)⟩⟩,⟨⟨(R u1 Z401 1),(R u37 (R u7 Z1962 7) 37),Z3352,Z4142⟩,⟨Z788,Z2330,Z3660,Z788⟩,⟨(R Z1126 u94 94),(R (R Z2646 u113 113) u123 123),Z3863,(R Z1126 u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R u57 Z2920 57),Z3992,(R u32 (R u30 Z1609 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1758,(R (R (R Z3076 u28 28) u44 44) u58 58),Z4045⟩,⟨Z519,Z2117,Z3491,Z519⟩,⟨Z891,(R u63 Z2394 63),Z3733,Z891⟩,⟨Z1209,Z2675,Z3915,Z1209⟩⟩,⟨⟨Z155,(R Z1843 u44 44),(R u125 Z3186 125),Z4085⟩,⟨(R u74 Z585 74),(R (R Z2219 u105 105) u123 123),Z3568,(R u74 Z585 74)⟩,⟨Z945,(R u57 Z2493 57),Z3778,Z945⟩,⟨(R Z1388 u89 89),Z2753,(R Z3944 u29 29),(R Z1388 u89 89)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1906 37),Z3321,(R Z4112 u62 62)⟩,⟨(R u71 Z746 71),Z2267,Z3620,(R u71 Z746 71)⟩,⟨Z1001,(R Z2593 u122 122),Z3829,Z1001⟩,⟨(R (R Z1494 u89 89) u94 94),(R u63 Z2817 63),(R Z3974 u14 14),(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u74 Z470 74),(R u101 (R u71 Z1997 71) 101),Z3385,Z4148⟩,⟨Z811,Z2358,Z3666,Z811⟩,⟨(R u7 Z1148 7),Z2650,Z3875,(R u7 Z1148 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),(R Z3997 u62 62),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1712,(R u57 Z3002 57),(R Z4008 u22 22)⟩,⟨(R u74 Z484 74),(R u56 Z2025 56),Z3425,(R Z4156 u62 62)⟩,⟨(R u65 Z849 65),Z2370,Z3707,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),Z2655,Z3884,(R u71 Z1165 71)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1787,Z3098,(R Z4053 u29 29)⟩,⟨Z541,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3508,Z541⟩,⟨Z917,(R Z2434 u127 127),Z3756,Z917⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2687,Z3924,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z161,Z1866,(R u63 Z3231 63),Z4092⟩,⟨Z631,Z2253,Z3575,Z631⟩,⟨Z961,Z2548,Z3786,Z961⟩,⟨(R (R Z1393 u89 89) u123 123),Z2786,(R Z3958 u62 62),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1934 101),Z3327,Z4133⟩,⟨(R u32 Z764 32),Z2276,Z3647,(R u32 Z764 32)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2619,Z3835,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩,⟨(R u63 Z1571 63),(R u56 Z2866 56),Z3982,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1729,(R u63 (R u57 Z3012 57) 63),(R (R Z4015 u22 22) u62 62)⟩,⟨Z496,(R u56 Z2031 56),Z3434,Z496⟩,⟨Z868,Z2374,Z3715,Z868⟩,⟨Z1182,(R u56 Z2660 56),Z3900,Z1182⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1813,(R (R Z3102 u122 122) u123 123),(R Z4057 u29 29)⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z2191 u44 44),Z3514,(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z922,(R (R Z2458 u44 44) u64 64),Z3760,Z922⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z2696 u120 120),Z3928,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩⟩,⟨⟨Z293,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4100 u62 62)⟩,⟨(R u7 Z710 7),Z2258,Z3613,(R u7 Z710 7)⟩,⟨Z973,(R Z2563 u58 58),Z3792,Z973⟩,⟨Z1440,Z2798,(R (R Z3964 u14 14) u29 29),Z1440⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1940 101),Z3337,(R Z4138 u62 62)⟩,⟨(R u32 Z777 32),(R u101 Z2304 101),Z3654,(R u32 Z777 32)⟩,⟨Z1115,(R Z2643 u113 113),Z3860,Z1115⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R u56 Z2881 56) u64 64),Z3989,(R (R Z1603 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z1750,(R (R (R Z3073 u44 44) u58 58) u64 64),Z4041⟩,⟨Z503,(R u57 Z2070 57),Z3443,Z503⟩,⟨Z880,(R u63 Z2385 63),Z3721,Z880⟩,⟨(R u32 Z1199 32),(R u56 Z2664 56),(R Z3907 u29 29),(R u32 Z1199 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1822,(R u125 (R u121 Z3138 121) 125),(R Z4062 u29 29)⟩,⟨(R u74 Z576 74),Z2205,Z3563,(R u74 Z576 74)⟩,⟨Z932,Z2478,Z3764,Z932⟩,⟨(R Z1364 u28 28),(R Z2722 u61 61),Z3934,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1898 101),Z3317,Z4108⟩,⟨(R u71 Z739 71),Z2264,Z3617,(R u71 Z739 71)⟩,⟨(R Z995 u28 28),(R (R Z2589 u113 113) u122 122),Z3826,(R Z995 u28 28)⟩,⟨(R u125 Z1488 125),(R u56 Z2810 56),(R Z3971 u14 14),(R u125 Z1488 125)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u37 (R u7 Z1971 7) 37),Z3355,Z4144⟩,⟨Z797,Z2340,Z3661,Z797⟩,⟨(R Z1127 u94 94),Z2647,Z3864,(R Z1127 u94 94)⟩,⟨(R u32 Z1614 32),(R u57 Z2921 57),Z3993,(R u32 Z1614 32)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1760,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4047⟩,⟨Z522,(R (R Z2138 u44 44) u58 58),Z3495,Z522⟩,⟨Z897,(R u63 Z2401 63),Z3742,Z897⟩,⟨Z1220,Z2676,Z3916,Z1220⟩⟩,⟨⟨Z157,(R Z1844 u44 44),(R (R Z3210 u94 94) u122 122),Z4086⟩,⟨(R u74 Z588 74),(R (R Z2220 u105 105) u123 123),Z3569,(R u74 Z588 74)⟩,⟨Z947,(R u57 Z2497 57),Z3780,Z947⟩,⟨(R (R Z1389 u89 89) u123 123),(R u56 Z2754 56),Z3952,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z334,(R u37 Z1907 37),Z3322,Z4127⟩,⟨(R u71 Z748 71),Z2268,Z3632,(R u71 Z748 71)⟩,⟨Z1017,Z2594,Z3830,Z1017⟩,⟨Z1553,(R u63 Z2821 63),(R Z3975 u14 14),Z1553⟩⟩,⟨⟨(R u74 Z473 74),(R u101 (R u71 Z1999 71) 101),Z3386,Z4150⟩,⟨(R u1 Z814 1),Z2361,Z3670,(R u1 Z814 1)⟩,⟨Z1151,Z2651,Z3880,Z1151⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),(R Z4000 u22 22),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1723,(R u57 Z3003 57),(R Z4009 u22 22)⟩,⟨(R (R u74 Z490 74) u90 90),(R u56 Z2028 56),Z3427,Z4159⟩,⟨(R (R Z859 u89 89) u113 113),Z2371,Z3708,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1172 71),Z2656,Z3885,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1788,(R (R Z3099 u122 122) u123 123),(R Z4054 u29 29)⟩,⟨Z546,(R u74 Z2158 74),Z3509,Z546⟩,⟨Z918,Z2435,Z3757,Z918⟩,⟨(R u57 Z1250 57),Z2688,Z3925,(R u57 Z1250 57)⟩⟩,⟨⟨Z164,Z1868,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4094⟩,⟨(R Z651 u69 69),Z2255,Z3577,(R Z651 u69 69)⟩,⟨Z964,Z2551,Z3787,Z964⟩,⟨Z1428,Z2788,(R Z3960 u14 14),Z1428⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1937 101),Z3328,Z4134⟩,⟨(R u32 Z768 32),(R u37 Z2278 37),Z3651,(R u32 Z768 32)⟩,⟨Z1051,Z2630,Z3854,Z1051⟩,⟨(R u63 Z1572 63),(R u56 Z2869 56),(R Z3983 u29 29),(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1732,(R u57 Z3014 57),(R Z4034 u29 29)⟩,⟨Z497,Z2033,Z3436,Z497⟩,⟨(R u26 Z873 26),Z2375,Z3716,(R u26 Z873 26)⟩,⟨(R u32 Z1187 32),Z2661,(R Z3902 u22 22),(R u32 Z1187 32)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1814,(R Z3104 u122 122),(R Z4058 u29 29)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2193 u44 44),Z3515,(R (R Z571 u28 28) u44 44)⟩,⟨Z924,(R (R Z2460 u44 44) u64 64),Z3761,Z924⟩,⟨Z1341,(R u37 Z2703 37),Z3929,Z1341⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1890 101),Z3302,Z4105⟩,⟨(R u7 Z713 7),Z2259,Z3614,(R u7 Z713 7)⟩,⟨Z982,(R Z2565 u58 58),Z3801,Z982⟩,⟨(R (R Z1441 u90 90) u96 96),Z2799,(R Z3966 u14 14),(R (R Z1441 u90 90) u96 96)⟩⟩,⟨⟨Z387,(R u101 Z1941 101),Z3339,Z4140⟩,⟨(R u32 Z778 32),(R u101 Z2317 101),Z3656,(R u32 Z778 32)⟩,⟨(R Z1123 u94 94),(R (R Z2644 u113 113) u123 123),Z3861,(R Z1123 u94 94)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R u56 Z2884 56) u64 64),Z3990,(R (R Z1604 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1752,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4042⟩,⟨Z514,(R u57 Z2074 57),Z3469,Z514⟩,⟨(R u26 Z884 26),(R u63 Z2388 63),Z3722,(R u26 Z884 26)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u56 Z2665 56),(R Z3908 u29 29),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1831,(R u125 (R u121 Z3149 121) 125),(R (R Z4063 u29 29) u62 62)⟩,⟨Z581,(R (R Z2217 u105 105) u123 123),Z3564,Z581⟩,⟨Z940,Z2483,Z3775,Z940⟩,⟨(R Z1366 u28 28),(R u101 Z2729 101),(R Z3935 u62 62),(R Z1366 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R Z1904 u69 69) 101),Z3318,Z4109⟩,⟨(R u71 Z742 71),Z2265,Z3618,(R u71 Z742 71)⟩,⟨(R Z996 u28 28),(R (R Z2591 u113 113) u122 122),Z3827,(R Z996 u28 28)⟩,⟨(R u125 Z1489 125),(R u63 (R u56 Z2811 56) 63),(R Z3972 u14 14),(R u125 Z1489 125)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 (R u7 Z1973 7) 37),Z3382,(R Z4145 u62 62)⟩,⟨Z799,(R (R Z2353 u14 14) u62 62),Z3663,Z799⟩,⟨(R Z1128 u94 94),(R u56 Z2648 56),Z3866,(R Z1128 u94 94)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2922 57),Z3994,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1761,Z3095,(R Z4048 u62 62)⟩,⟨Z529,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3500,Z529⟩,⟨Z903,Z2404,Z3743,Z903⟩,⟨(R (R Z1233 u96 96) u120 120),Z2681,Z3920,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z158,Z1846,(R u63 Z3228 63),Z4088⟩,⟨Z597,(R (R Z2222 u105 105) u123 123),Z3570,Z597⟩,⟨Z948,(R u57 Z2499 57),Z3782,Z948⟩,⟨(R (R Z1390 u89 89) u123 123),(R u56 Z2765 56),Z3954,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1908 37),Z3323,(R Z4128 u62 62)⟩,⟨(R u71 Z749 71),Z2269,Z3635,(R u71 Z749 71)⟩,⟨Z1018,Z2615,Z3831,Z1018⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u63 Z2824 63),(R Z3977 u14 14),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u74 Z477 74),(R u101 (R u71 Z2000 71) 101),Z3388,(R Z4151 u62 62)⟩,⟨(R u1 Z821 1),Z2365,Z3689,(R u1 Z821 1)⟩,⟨(R u71 Z1158 71),(R u56 Z2652 56),Z3881,(R u71 Z1158 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z4001 u22 22) u29 29),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1724,(R u63 (R u57 Z3010 57) 63),(R Z4010 u22 22)⟩,⟨Z493,Z2029,Z3430,(R Z4160 u62 62)⟩,⟨Z864,Z2372,Z3710,Z864⟩,⟨(R u71 Z1174 71),(R u56 Z2658 56),Z3886,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1791,(R (R Z3100 u122 122) u123 123),(R Z4055 u29 29)⟩,⟨(R (R Z567 u10 10) u28 28),(R (R Z2164 u105 105) u122 122),Z3510,(R (R Z567 u10 10) u28 28)⟩,⟨Z919,Z2444,Z3758,Z919⟩,⟨(R u57 Z1251 57),Z2689,Z3926,(R u57 Z1251 57)⟩⟩,⟨⟨Z188,Z1869,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4098⟩,⟨(R u74 Z679 74),Z2256,Z3578,(R u74 Z679 74)⟩,⟨Z966,Z2560,Z3789,Z966⟩,⟨Z1429,Z2796,(R (R Z3961 u14 14) u22 22),Z1429⟩⟩,⟨⟨(R u71 Z363 71),(R u101 Z1938 101),Z3333,Z4135⟩,⟨(R u32 Z775 32),(R u37 Z2281 37),Z3652,(R u32 Z775 32)⟩,⟨Z1054,(R (R Z2641 u113 113) u123 123),Z3858,Z1054⟩,⟨Z1590,(R u56 Z2878 56),Z3986,Z1590⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1735,(R u57 Z3015 57),Z4037⟩,⟨Z499,Z2048,Z3437,Z499⟩,⟨(R u26 Z878 26),Z2382,Z3718,(R u26 Z878 26)⟩,⟨(R u56 Z1189 56),Z2662,Z3905,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1817,(R u125 (R u121 Z3136 121) 125),(R Z4059 u29 29)⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z2194 u44 44),Z3519,(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z926,(R (R Z2461 u44 44) u64 64),Z3762,Z926⟩,⟨(R Z1362 u28 28),(R u37 Z2710 37),Z3930,(R Z1362 u28 28)⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1891 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4106⟩,⟨(R u7 Z714 7),Z2261,Z3615,(R u7 Z714 7)⟩,⟨Z986,(R Z2567 u58 58),Z3811,Z986⟩,⟨(R (R Z1443 u90 90) u96 96),Z2806,(R Z3968 u14 14),(R (R Z1443 u90 90) u96 96)⟩⟩,⟨⟨(R u1 Z398 1),Z1957,Z3351,Z4141⟩,⟨(R Z780 u14 14),Z2329,Z3658,(R Z780 u14 14)⟩,⟨(R Z1124 u94 94),(R Z2645 u123 123),Z3862,(R Z1124 u94 94)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R u56 Z2885 56) u64 64),Z3991,(R u32 (R u30 Z1608 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1755,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4043⟩,⟨Z515,(R u57 Z2076 57),Z3471,Z515⟩,⟨(R Z887 u22 22),(R u63 Z2392 63),Z3724,(R Z887 u22 22)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u56 Z2666 56),Z3914,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z141,(R Z1839 u44 44),(R u125 (R u121 Z3150 121) 125),Z4080⟩,⟨(R u74 Z584 74),(R Z2218 u105 105),Z3566,(R u74 Z584 74)⟩,⟨Z943,(R u57 Z2490 57),Z3776,Z943⟩,⟨Z1375,(R u125 (R u101 Z2740 101) 125),(R Z3936 u62 62),Z1375⟩⟩,⟨⟨(R u71 Z330 71),Z1905,Z3319,Z4111⟩,⟨(R u71 Z745 71),Z2266,Z3619,(R u71 Z745 71)⟩,⟨Z998,(R (R Z2592 u113 113) u122 122),Z3828,Z998⟩,⟨(R u125 Z1493 125),(R u63 (R u56 Z2815 56) 63),(R Z3973 u14 14),(R u125 Z1493 125)⟩⟩,⟨⟨(R u74 Z467 74),(R u37 (R u7 Z1974 7) 37),Z3384,Z4147⟩,⟨(R Z809 u96 96),(R (R Z2354 u14 14) u62 62),Z3665,(R Z809 u96 96)⟩,⟨(R u7 Z1135 7),Z2649,Z3868,(R u7 Z1135 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3996,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1765,Z3096,(R Z4051 u29 29)⟩,⟨Z538,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3501,Z538⟩,⟨Z906,Z2409,Z3746,Z906⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2682,Z3922,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z159,Z1853,(R u63 Z3229 63),Z4089⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z2250,Z3572,(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨Z952,Z2541,Z3783,Z952⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z2778 u22 22) u62 62),Z3955,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1910 37),Z3324,(R Z4129 u62 62)⟩,⟨(R u71 Z751 71),Z2270,Z3644,(R u71 Z751 71)⟩,⟨Z1021,Z2616,Z3832,Z1021⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z2856 u120 120) u127 127),(R (R Z3978 u14 14) u62 62),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u74 Z479 74),Z2011,Z3390,Z4153⟩,⟨(R u1 Z827 1),Z2367,Z3690,(R u1 Z827 1)⟩,⟨(R u71 Z1161 71),(R u56 Z2653 56),Z3882,(R u71 Z1161 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u63 (R u57 Z3000 57) 63),(R Z4004 u22 22),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1936597 ok1936597)
