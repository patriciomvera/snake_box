import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2480165 : Store4 := (node (node (node (node (node (lf 286739) (lf 1062946280693858444) (lf 68725718605853) (lf 3195173)) (node (lf 1187857) (lf 531458844581576726) (lf 125909316706469) (lf 1106004)) (node (lf 1286173) (lf 4362567728) (lf 139104127639725) (lf 17047060606)) (node (lf 125905424130211) (lf 13758931085) (lf 8389615723) (lf 13422420040))) (node (node (lf 2483200005) (lf 1450033) (lf 1008927827197264028) (lf 3350935)) (node (lf 12013707411) (lf 106115288703145) (lf 9076843046387410583718) (lf 11544002588)) (node (lf 423372451913875478) (lf 112713432342661) (lf 110621361574202983892762670) (lf 105565330604086)) (node (lf 30239321546787) (lf 62128917192777) (lf 140754468831452) (lf 15436734566))) (node (node (lf 1630343) (lf 1466419) (lf 140202833862815) (lf 3277151)) (node (lf 99516339626131) (lf 1423205656265465884) (lf 57731139051561) (lf 139648446742556)) (node (lf 1286289) (lf 44535120453641) (lf 974899) (lf 109964048269376)) (node (lf 6715398561535624495238) (lf 6241820693) (lf 1148553160883421374) (lf 126458199326806))) (node (node (lf 112710479093893) (lf 33538661720085) (lf 6913024035) (lf 11275395112)) (node (lf 118209782145171) (lf 140200686117047) (lf 16040943843) (lf 139649252048936)) (node (lf 11476983971) (lf 1794253) (lf 974951) (lf 688195)) (node (lf 163830319898658) (lf 794709) (lf 3350935) (lf 16912449648)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 68725718556749) (lf 3227943)) (node (lf 1187981) (lf 105015642841255) (lf 1044961022799544484) (lf 15033491552)) (node (lf 10537361549) (lf 581699) (lf 139104127393965) (lf 13087703092)) (node (lf 99517413531813) (lf 1695823) (lf 2072701) (lf 13422690376))) (node (node (lf 13221601413) (lf 62126769446953) (lf 1826911) (lf 3293511)) (node (lf 7748434236364146507923) (lf 12819259563) (lf 62129454243941) (lf 10469531676)) (node (lf 1826975) (lf 918844288368394372) (lf 140203773452463) (lf 12214460470)) (node (lf 56628540203047) (lf 123709085556881) (lf 572024230804963390) (lf 16913129596))) (node (node (lf 11342520453) (lf 3691405347) (lf 9371954918371161129118) (lf 3244397)) (node (lf 99516339626117) (lf 69823350956087) (lf 128108608659657) (lf 105564391079976)) (node (lf 15100780689) (lf 8560226109437932765320) (lf 811059) (lf 117660629778496)) (node (lf 1384489) (lf 6376054855) (lf 141304224555201) (lf 125359358771296))) (node (node (lf 647185) (lf 32988905898004) (lf 15369789603) (lf 12080701492)) (node (lf 1515671) (lf 12819292319) (lf 1941613) (lf 1409091)) (node (lf 29139809902627) (lf 1794243) (lf 8523800663) (lf 15033172035)) (node (lf 15772000427) (lf 6376104027) (lf 3162383) (lf 15772000427)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 1450129) (lf 9076626847213796245654) (lf 4353927054535982596166) (lf 15436144742)) (node (lf 14832345229) (lf 1728707) (lf 1957999) (lf 12080283700)) (node (lf 125906229469349) (lf 909391) (lf 68727664902204) (lf 1695828))) (node (node (lf 7231862348606289805445) (lf 97318524526761) (lf 69825364451415) (lf 3260747)) (node (lf 46732801122323) (lf 12752076954) (lf 7584161895) (lf 13892812828)) (node (lf 12819095703) (lf 56630687899719) (lf 1144045712428351662) (lf 123157516910646)) (node (lf 100616656707747) (lf 6107603027) (lf 141304358953151) (lf 15033172052))) (node (node (lf 13490069641) (lf 12148170915) (lf 141302345490641) (lf 3309935)) (node (lf 47832446984211) (lf 69823216672799) (lf 128108541542600) (lf 13892911144)) (node (lf 15101075601) (lf 647245) (lf 2023635) (lf 12885819456)) (node (lf 468400752277372936) (lf 999917328870719638) (lf 141304157438144) (lf 139653010145376))) (node (node (lf 9961593105864873607174) (lf 828761849185206420) (lf 8634112179769926238370) (lf 12886007872)) (node (lf 101165137297544) (lf 140200551833775) (lf 68727060930661) (lf 1695916)) (node (lf 55528894308389) (lf 1679437) (lf 17114783975) (lf 15435874371)) (node (lf 97318390292645) (lf 14967070931) (lf 3293455) (lf 97318390292645)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 139103322218701) (lf 3244349)) (node (lf 1543675923) (lf 101717107974313) (lf 131407143297191) (lf 16912539772)) (node (lf 4228112411) (lf 55531042086981) (lf 69826572574767) (lf 126455917625396)) (node (lf 125905692565637) (lf 1958095) (lf 140754468831452) (lf 15034081376))) (node (node (lf 581639) (lf 97318390276241) (lf 123710025195735) (lf 3260753)) (node (lf 46732801122309) (lf 68723839311925) (lf 57731273269289) (lf 125354795368476)) (node (lf 15100797085) (lf 8486430125394151096454) (lf 508967238012370992) (lf 138550679928886)) (node (lf 127005875314855) (lf 14698569875) (lf 1153061708850118878) (lf 16912449620))) (node (node (lf 86321394720901) (lf 12282388627) (lf 1859683) (lf 3219847)) (node (lf 14429642899) (lf 12953575583) (lf 4501501009324950700074) (lf 125355600674856)) (node (lf 3615787041520735256611) (lf 745539) (lf 1728691) (lf 647235)) (node (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 3252619) (lf 139653278580836))) (node (node (lf 1433759) (lf 30239992635415) (lf 486445941139456068) (lf 1695751)) (node (lf 10671579283) (lf 35738356260913) (lf 13429788193594314408012) (lf 15302230116)) (node (lf 10773348921001831055364) (lf 14832771277) (lf 16577781943) (lf 16912449603)) (node (lf 792728653582860428) (lf 1810525) (lf 3227927) (lf 792728653582860428))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 68725987057749) (lf 3227941)) (node (lf 3288473609) (lf 531454995955236886) (lf 1062977070778040516) (lf 14362001415)) (node (lf 51131384569883) (lf 17248559281) (lf 139104127590605) (lf 100067638165556)) (node (lf 99517413499043) (lf 15906611405) (lf 8389615707) (lf 13422461000))) (node (node (lf 4630814725) (lf 62125695688745) (lf 1135030266232520860) (lf 3227973)) (node (lf 14161191059) (lf 12953526453) (lf 9076870068535266164902) (lf 98966515908636)) (node (lf 1302683) (lf 125907571875973) (lf 140203773485287) (lf 12214362166)) (node (lf 30239724216359) (lf 62128917192721) (lf 2089087) (lf 917583))) (node (node (lf 9740205138888510980100) (lf 3691421747) (lf 140202699612375) (lf 3318163)) (node (lf 10537312389) (lf 1564735) (lf 7584161865) (lf 11544100904)) (node (lf 1581213) (lf 114912455614661) (lf 1007715) (lf 12885549120)) (node (lf 8486285992611741450374) (lf 51132995510293) (lf 141304359002337) (lf 14362214486))) (node (node (lf 112711552966797) (lf 32988906012708) (lf 106993846205060452603936802) (lf 1409031)) (node (lf 118209782210711) (lf 140200686117039) (lf 16040943787) (lf 12081004596)) (node (lf 15235113123) (lf 1925325) (lf 974935) (lf 1597524)) (node (lf 163834346455083) (lf 696393) (lf 3227913) (lf 17046683760)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 51132995575837) (lf 3309863)) (node (lf 11879456909) (lf 7010591510958326464662) (lf 1062975421309026468) (lf 15301640199)) (node (lf 14832345243) (lf 811075) (lf 1135037413930598604) (lf 109963242962996)) (node (lf 95119098552453) (lf 663631) (lf 68727732019293) (lf 138551887888456))) (node (node (lf 11074183301) (lf 62125695639569) (lf 69825498701915) (lf 3342663)) (node (lf 1220629) (lf 12819194011) (lf 7047274597) (lf 13087506460)) (node (lf 10671579287) (lf 1026930679425286276) (lf 1144045712696983758) (lf 13893025846)) (node (lf 88858040197222780681601030) (lf 123709085524113) (lf 572024230268092478) (lf 17046683727))) (node (node (lf 13490004101) (lf 3691405331) (lf 1843297) (lf 3309933)) (node (lf 810733704834072708) (lf 69823350956079) (lf 128108608659625) (lf 11274838056)) (node (lf 1581201) (lf 1044945627757707400) (lf 679987) (lf 123158187999296)) (node (lf 26940786663461) (lf 52232641470487) (lf 141304291885280) (lf 126458870415456))) (node (node (lf 253959) (lf 101716973625493) (lf 15772475619) (lf 12214255623)) (node (lf 12416376969) (lf 17114325175) (lf 62129722712165) (lf 1597612)) (node (lf 55528088969251) (lf 1925315) (lf 8523800631) (lf 15033983072)) (node (lf 15772016811) (lf 14967087323) (lf 3211535) (lf 15772016811)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 139103322218715) (lf 3178801)) (node (lf 1712273) (lf 9076653869361651826838) (lf 4353927054535982596134) (lf 917511)) (node (lf 990878240020267148) (lf 1859779) (lf 69826572574827) (lf 117659824472116)) (node (lf 125905424130181) (lf 1712335) (lf 68727664771132) (lf 14362001487))) (node (node (lf 73735) (lf 106114751783085) (lf 69825364451359) (lf 3293515)) (node (lf 29139004465157) (lf 11946770586) (lf 62129454243913) (lf 10469670940)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 62129856946225) (lf 125356540198966)) (node (lf 127004935774371) (lf 5704933395) (lf 141304358887647) (lf 15301640276))) (node (node (lf 110512261177481) (lf 12148170899) (lf 141302345474257) (lf 3342703)) (node (lf 47832447049751) (lf 11732696719620923834398) (lf 128108541313192) (lf 11274977320)) (node (lf 1335331) (lf 630851) (lf 2023603) (lf 138551351017536)) (node (lf 468400752277356552) (lf 1108007568553951382) (lf 3162371) (lf 126459138850916))) (node (node (lf 1302673) (lf 99517749035156) (lf 1876069) (lf 1597575)) (node (lf 10671595675) (lf 140200551833759) (lf 62129722662989) (lf 1409108)) (node (lf 55528088969221) (lf 7315529805) (lf 17114783959) (lf 15436636262)) (node (lf 95119232770189) (lf 14967070875) (lf 3326223) (lf 95119232770189)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 123709890863261) (lf 3277117)) (node (lf 3025491222364862709779) (lf 12416639157) (lf 9076870068535266394310) (lf 17046683655)) (node (lf 6375596059) (lf 55531042021381) (lf 69826438324327) (lf 12080513076)) (node (lf 125906229436549) (lf 1712209) (lf 17181941996) (lf 15301640271))) (node (node (lf 1122439) (lf 106114751766673) (lf 140202833862875) (lf 3342673)) (node (lf 10182981046450943836164) (lf 68723839311901) (lf 7584161893) (lf 126454307012636)) (node (lf 1581215) (lf 8486466157489704943750) (lf 508966138500743216) (lf 139650191573046)) (node (lf 100617059360931) (lf 981902380672499858) (lf 1153061708850118846) (lf 17046683732))) (node (node (lf 95118293082253) (lf 1466531) (lf 6913040483) (lf 10469212167)) (node (lf 12282224791) (lf 17114341567) (lf 16040960235) (lf 126455112319016)) (node (lf 11208532131) (lf 876611) (lf 135255098540210) (lf 1695811)) (node (lf 8560118005452542083208) (lf 712789) (lf 3285391) (lf 15435956326))) (node (node (lf 1695903) (lf 34638307581975) (lf 486445941139456036) (lf 1105999)) (node (lf 14698143899) (lf 35738289143856) (lf 13429788191944845590604) (lf 15436447846)) (node (lf 10773348927598900822020) (lf 15906513101) (lf 16577650871) (lf 16913031292)) (node (lf 1062946280693907620) (lf 68725987057755) (lf 3277079) (lf 1062946280693907620))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 68725987057741) (lf 3309861)) (node (lf 5435957257) (lf 531458844581478422) (lf 1062977070778040484) (lf 14362402902)) (node (lf 51131384569877) (lf 1153027620231119024) (lf 139104127590573) (lf 105565196386356)) (node (lf 125905692565667) (lf 15906480269) (lf 8523833451) (lf 117661166649416))) (node (node (lf 11074084997) (lf 62126769446959) (lf 1135028616763637916) (lf 3211591)) (node (lf 10403111059) (lf 12416622761) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 1302679) (lf 125907840311429) (lf 131407411994799) (lf 13087719478)) (node (lf 56628540153895) (lf 101553310987325458780586000) (lf 572024230805094494) (lf 1695856))) (node (node (lf 92918464454789) (lf 3557187619) (lf 140202699579551) (lf 3342687)) (node (lf 12147990677) (lf 35738356211759) (lf 7584161833) (lf 98967321215016)) (node (lf 1843357) (lf 128106595147973) (lf 1007667) (lf 13893107776)) (node (lf 8486322024707362447494) (lf 414377900465750036) (lf 141304359002305) (lf 138552827412566))) (node (node (lf 918820095555379332) (lf 32988906012692) (lf 15504023779) (lf 1409159)) (node (lf 1237141) (lf 140200686117023) (lf 15772442795) (lf 12215222326)) (node (lf 8338730055520019054755) (lf 1794255) (lf 974903) (lf 14362001475)) (node (lf 11745468587) (lf 794697) (lf 3326217) (lf 139654889193596)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 68725718556701) (lf 3326247)) (node (lf 1187977) (lf 9076653869361651925158) (lf 1062977070777794724) (lf 15301927012)) (node (lf 121506572230805) (lf 1614019) (lf 1067481769849749676) (lf 12080242740)) (node (lf 125905692598437) (lf 647239) (lf 68726792364093) (lf 139651399532616))) (node (node (lf 13221666949) (lf 62126769446929) (lf 69825498701911) (lf 3195211)) (node (lf 29139004465171) (lf 12752142506) (lf 57731273498697) (lf 109961632350236)) (node (lf 12819095707) (lf 1026932878448541828) (lf 1076488969238724782) (lf 12214501430)) (node (lf 88859811084653856798556166) (lf 1008921229322190992) (lf 572022031244836926) (lf 17047347326))) (node (node (lf 110512261111941) (lf 12282405043) (lf 53332622934096) (lf 3211631)) (node (lf 1237015) (lf 69823350956063) (lf 128108608430249) (lf 13087604776)) (node (lf 1843345) (lf 1044949476249747592) (lf 549504032302579762) (lf 125357211287616)) (node (lf 468400752277372964) (lf 52232641372183) (lf 141304291885248) (lf 15033303136))) (node (node (lf 647199) (lf 101167217918116) (lf 15504007331) (lf 12214919222)) (node (lf 1515669) (lf 17114325167) (lf 68727060930667) (lf 13423181896)) (node (lf 55528894275619) (lf 1925339) (lf 7986798647) (lf 15301640259)) (node (lf 15771984035) (lf 14832853203) (lf 3244303) (lf 15771984035)))) (node (node (node (lf 1597603) (lf 12819226795) (lf 123709890977949) (lf 3326257)) (node (lf 14027202705) (lf 9076653868811560468630) (lf 4353900032388126785574) (lf 1106032)) (node (lf 1302559) (lf 1613893) (lf 69826572574823) (lf 123157382692916)) (node (lf 99517413499013) (lf 1695943) (lf 68726725247036) (lf 14362992726))) (node (node (lf 188423) (lf 106114751783081) (lf 69825364418591) (lf 3342667)) (node (lf 46731190509573) (lf 104465551409306) (lf 62129454243881) (lf 117658213859356)) (node (lf 1302685) (lf 127008023060679) (lf 508967238281003088) (lf 126456051843126)) (node (lf 100617059377319) (lf 14698602707) (lf 141304358756543) (lf 15435874388))) (node (node (lf 13490266249) (lf 1499315) (lf 17248821469) (lf 3252619)) (node (lf 10256777031044682629126) (lf 12953575607) (lf 128108407095464) (lf 117659019165736)) (node (lf 2617548835) (lf 745551) (lf 1859795) (lf 139650862661696)) (node (lf 6789194545579406164104) (lf 1108003719927611542) (lf 3195139) (lf 15301738596))) (node (node (lf 1433745) (lf 101167217803412) (lf 55531981545509) (lf 13422878792)) (node (lf 10537361555) (lf 9371810785588483047582) (lf 68727060930637) (lf 14362706006)) (node (lf 55528894275589) (lf 7315628109) (lf 17114783927) (lf 917571)) (node (lf 130303739125925) (lf 14698569883) (lf 3178773) (lf 130303739125925)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 139103322218653) (lf 3309885)) (node (lf 10134659219) (lf 12953526455) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 69826438291503) (lf 138550545711156)) (node (lf 8412490009117514285188) (lf 62128917192781) (lf 17181941980) (lf 15302516836))) (node (node (lf 1237127) (lf 864788446912544912) (lf 140202833862871) (lf 3293533)) (node (lf 10537312403) (lf 68723570810909) (lf 62129454227497) (lf 10469900316)) (node (lf 1843359) (lf 1646665) (lf 1007735) (lf 12885450816)) (node (lf 127005875298467) (lf 51132995624981) (lf 1153061708849987774) (lf 123159664394326))) (node (node (lf 112711552868493) (lf 1466515) (lf 7181475939) (lf 10470088732)) (node (lf 14429708439) (lf 106115691372719) (lf 15906726115) (lf 11275206696)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 2023543) (lf 1597519)) (node (lf 8560118009301034123400) (lf 794711) (lf 3293443) (lf 138553901154406))) (node (node (lf 1695919) (lf 279253416822489110) (lf 468429893160960036) (lf 1695879)) (node (lf 14698111123) (lf 4362584124) (lf 139104127639781) (lf 1409136)) (node (lf 95119098552483) (lf 14832738501) (lf 1144050110474928310) (lf 17046683715)) (node (lf 1062946280693907596) (lf 68725718605909) (lf 3326231) (lf 1062946280693907596))))) (node (node (node (node (lf 1204357) (lf 7449485359) (lf 68725987057693) (lf 3211559)) (node (lf 5436219409) (lf 135802505339063) (lf 8707908163813707907236) (lf 15033171975)) (node (lf 414364153013288972) (lf 565315) (lf 130307497500845) (lf 12080144436)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 8523833435) (lf 123158724870216))) (node (node (lf 13221568645) (lf 35737416572945) (lf 1135030266232406172) (lf 3227975)) (node (lf 14161240211) (lf 12953526441) (lf 1908841) (lf 105563585773596)) (node (lf 1564831) (lf 1026932878649893058) (lf 140203773485231) (lf 109963377180726)) (node (lf 56628540137507) (lf 114912724066449) (lf 572024230805094462) (lf 16912449615))) (node (node (lf 110510650499205) (lf 3557187603) (lf 8265145767599913156766) (lf 3342691)) (node (lf 12147925125) (lf 35738356211743) (lf 62129453998121) (lf 100066832859176)) (node (lf 12953297041) (lf 936859236700815496) (lf 811091) (lf 12885590080)) (node (lf 8486322024707295297670) (lf 1761367) (lf 141304358772929) (lf 139652339056726))) (node (node (lf 918828891648401540) (lf 29140413874196) (lf 15772459235) (lf 12080021511)) (node (lf 12416376981) (lf 12819292335) (lf 1071986469458690218) (lf 12886310976)) (node (lf 1351717) (lf 1925327) (lf 8523800679) (lf 14362894422)) (node (lf 11611234467) (lf 1794139) (lf 3326221) (lf 11611234467)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 68725718491165) (lf 3195179)) (node (lf 11879456905) (lf 9076653869361651925142) (lf 1892455) (lf 15435874311)) (node (lf 121506572230797) (lf 1630403) (lf 1135037413930401964) (lf 13893009460)) (node (lf 99517145063557) (lf 778319) (lf 68727664902236) (lf 688207))) (node (node (lf 13221798021) (lf 11215908654132681310224) (lf 69825498701855) (lf 3244363)) (node (lf 46731190509587) (lf 12752142490) (lf 57731273498665) (lf 10469629980)) (node (lf 14966579355) (lf 1630279) (lf 1144045712696787118) (lf 117659958689846)) (node (lf 88859811120685952352403462) (lf 1728595) (lf 141304358953183) (lf 14362001492))) (node (node (lf 11342585993) (lf 1482931) (lf 141302345490653) (lf 3285391)) (node (lf 30238650327059) (lf 69823216672815) (lf 128108474212521) (lf 11274936360)) (node (lf 1843393) (lf 1044949476249731208) (lf 2023651) (lf 126456722931776)) (node (lf 468396903785332744) (lf 1108007568553951430) (lf 141304291655872) (lf 138553498501216))) (node (node (lf 647215) (lf 101167217918100) (lf 15772442787) (lf 12885426183)) (node (lf 12416360585) (lf 17114325151) (lf 68726792478821) (lf 1409103)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 7986667575) (lf 15302418532)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3260687) (lf 1053937981860438178)))) (node (node (node (lf 873787397950718084) (lf 16040452267) (lf 139103053766813) (lf 3195197)) (node (lf 1204243) (lf 106115288719541) (lf 4353927054535982366758) (lf 16912449543)) (node (lf 2080595991) (lf 55531042054213) (lf 62129856897071) (lf 125356405981236)) (node (lf 125906229502117) (lf 1827023) (lf 141304224653533) (lf 15033172047))) (node (node (lf 319495) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3211601)) (node (lf 46732801187861) (lf 35738221977629) (lf 7047274537) (lf 123155772080156)) (node (lf 12953313437) (lf 7896134315035445444742) (lf 508967238281003056) (lf 12214730806)) (node (lf 127005338443943) (lf 14430134419) (lf 140203773386943) (lf 917588))) (node (node (lf 1207006482650996740) (lf 12282388643) (lf 1153045214564942032) (lf 3187075)) (node (lf 12282159251) (lf 12953575599) (lf 7449976939) (lf 123156577386536)) (node (lf 6644080675) (lf 876623) (lf 1859763) (lf 13423370312)) (node (lf 8560118009301034123428) (lf 1108007568553853078) (lf 3227907) (lf 138553766936676))) (node (node (lf 1695889) (lf 1499191) (lf 59930162274341) (lf 647175)) (node (lf 14698127515) (lf 1581121) (lf 68726792429645) (lf 15033794656)) (node (lf 10773132748219717271556) (lf 14027432133) (lf 16577781975) (lf 1597552)) (node (lf 130303739076749) (lf 999920078253867162) (lf 3211543) (lf 130303739076749)))) (node (node (node (lf 4630585349) (lf 8781505959783715651750) (lf 139103053652125) (lf 3277119)) (node (lf 10403094675) (lf 12416639145) (lf 8781695141208057757862) (lf 92369446043676)) (node (lf 6375596055) (lf 125907840344261) (lf 110620845065368920025317422) (lf 139650057355316)) (node (lf 1368103) (lf 62127843418129) (lf 16980476124) (lf 15435874383))) (node (node (lf 1368199) (lf 864788446912512144) (lf 123710025162911) (lf 3211615)) (node (lf 12147925139) (lf 1423172670715232284) (lf 7047258153) (lf 138548935098396)) (node (lf 15101075615) (lf 40136939708425) (lf 974947) (lf 13087801408)) (node (lf 127005875364007) (lf 6241820741) (lf 1153061708313116862) (lf 125358687682646))) (node (node (lf 95118293049477) (lf 1482805) (lf 6778806307) (lf 11274616839)) (node (lf 14429905047) (lf 106115691372703) (lf 15906726059) (lf 138549740404776)) (node (lf 15235063971) (lf 1695949) (lf 1040503) (lf 1695939)) (node (lf 8560118009301034107016) (lf 712777) (lf 3326211) (lf 139653412798566))) (node (node (lf 927837191354318982) (lf 531458844581576742) (lf 486445941139210276) (lf 688135)) (node (lf 981871590655615122) (lf 4362584112) (lf 130307900350637) (lf 16912842876)) (node (lf 99517145063587) (lf 15906480325) (lf 8523849851) (lf 17047249022)) (node (lf 1062944631225090188) (lf 51133398294557) (lf 3178789) (lf 1062944631225090188))))))
set_option maxRecDepth 524288 in
private def p2480165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6be01b81ae835700dc0d541ad806e06b2231c30b08c5147e1c8851e8a430e442904437871e10da18ec3070639010e0198042866700e419943a587160e9206ac03501a922461758960909f0e6444843ad84a2213a194c30d06510e4e1c983ac9013084c40441c5807e07120e1c03f038514b61cc852c838300fc0e041c7807e071a3f3c91f0fcd11261cb844887770c441dd4327861a0c9a195c30d065514ae1cc852a8a5f0e642974531873214c2238c31308e1111e1cb844686770c3c19d4339861e0ce2086c10d114516b61cb85ac92db14544b5c45b092525a61ec879492cf0af44b2c40d1201258e2bb83350935237e19a88de8bdf17bc03849618aea17024afc247048a05bc2eb495d876615322eac5d50005256e02281d492b30f8439849578afe253a4aac5150b4d254e2bc855a92a312fc26287d4929f100c2c7483792620f0c23f4091812220da440c255110125362018592929711a40b249498a9211ea4a3c2bd081a23ea24cc4990529251615e892b881a24aa4a1c0cd033e0a0a4a0c1e7055918b61ae851f0c5a196432640e38af6038c147493f87d616f249ec2bd0b2524ee01e803f0d3a15d414a493981be0f4249bc255007a00fc145493584aa24ce0f482ac926315fc2c74137826e01fa497c1710fa924b60478030925702dc47d4929886a10c440c492787c61d022a8c5730b810f5e1f183e10f0d0f461e8855107ad180632c8600924b15dc19a83d68c3f132424142d3844608ac169861f00e117be32785ee92470f3424a48cb8abe232a490c243100d247e1f083db0f790fbe1f782ae923b158c2b2872e9237090c13f491987b61bd248bc1711119245615e8913816e1fe2488c2431001243e2328484921b05c4133490b81b20f4a484c3e10e95230615e8612890f0634232848690cb0a3c14680db10c90b7e2af88c085bb0b7c16e807e920f0e641cb872b0da21e842df82c3100d0bc617882f300fd241612a82ae920706dc294849c884f220c1314423884e0d8421149018afe164a47fc17d03ce07e247ec1e702c923ee44182648caf15fc2d445d38cae174c00146238caa188a2f1c6550bc523e62b8846d0ab52296188859d0b360fb445248f787aa0f5c1da844891eb08dc18248f3816e1eea478c4070b2523be15c87548c6b18d41ae48ed82e212f40e948eb89d2167a474c2430505239e3e888e587c21eea41ac291051e086441a48e3849e09ca470c5550949237e02a834a91bb05c43fb48db828e0b6246cc23b046601fa2f4c22f0bd201c22f5c5eb00e1235e22d849091ab06e414648d383061c02468c19704e5233e1c0848a919b038414848cb8aca1cea317c62f06b9232606f83d4918f067c0e648c581be0a3a461c2c3051923062b087de917f037c14f828e8c6306c414645db86ba176c31847f580c608022ccc4670fea166245ec323091122ee2a1847a917307a40ff480b827a202a45bc0df052122d62328577066a132425048078ada201a459c035006e0a0a458c5790af622be3da88ad87b61f02455c47b0a861642454c4af034a0732095c12b01fd12e60d284b9039d229e12a82d5055d22961c184df06dd228e04f83ef01fd2286151880c8c3f17bc327861e8beb13c42c840bb800602ec2e986570be9227e21c889d876a0f3a44dc0db00fd226616482fa912f1ad444ac3db0d65224e1f186ac91230244108807e911f037c19a83d4911b116c23d43378676133419b488b855e0fcc2e048898afe16423f6c56b0592145425a87ec8b5b04bc1f984488b5716b429e85aa910f15042a285a8910b050c0a2874a910715142c9488190ea01fc43fc0f305d20aba43ac1e510e921f628a853490f717142cd487988d2121243bc62d06b921d617382ac90e7062440647f185da1fc2438c5c310df10f42b985bc90db079c15942d985ae0b6242ec2af0566049c42e486b846201fa434c2eb051d0b9617182e500fd219e16a828e90cb06d403f486383ce07ea430c2b90dfd217e16182ae90bb085403f485b8302076a42cc4650905215e15b826890ab060c1394853832e21462828484909f060c136484d8aea0bcc147484b8372076a424c3350aee0f5224cc4990b81211e0c4826c908b06c412b829090870b842ba85ba9083116c255847c907f005c41ec30d061e0d2a41dc24d04d90b6616c807e906720cc16e82938aa60a4a41cc1b104ae0a2a41bc20f106b049c03f483385ba0a2a418c17f04d920be16d82ae905b0944136432d869a0d2c1bb832c90570aec2ca48298ae60f4a413c253104b02fc13748238a0a166a307c6590c1d1d8e3b1801690431a043c8807e903f170c3a5481d899e0a940c881da903704bc07f481980e20d742f586590c59205e23284cb0939205628a853690270694249481183222032407c40d0b252036127826c9017053403f45f38ada124c2a482828bc301c42f085f2901305840e34807834a09fa402c16704c5200e2b687ec900305c413147ff818a09ba3fec2a106091fee1dc855a8bb3000c03885d50cb217aa2ebc0030bb2175a3fcc24304c91fde12182668feb104c20c836e8fe7000c1ae85d70caa18ba3f8c2ef00fd184e05b82648bd317a432b86128fdf05740f7836b86d6005a3f6c1a50926152413f45178352145c24947eb8fd60f741f287848fd71ef43f4c3df0f0d1f9e3d783dd0f61) (ReplayFast.packedGroup 6 0x15244004613856e184a0a3c16d02ea1dcc0a34a4f815a0992526c16d0bad051e13280ad0ba904de0a38136909f119445a89ff12c504a61708575060a04a44274a3d947a1642525c1a5092d29261218262920708b427a89028bb3068c0d085d8930b0cd44c24a4789e214da522c2c90ad6246a51fc243147e0bea521c3fb1483160c2c94a3f84fe072c1314a3d8a8611e24a4c94904c5245e2788916825304a42de4a2d945a11e251dc4ef0c5d28e60b8847e946f12f40b881cc946b0b2c1668818946313b45184a33844a240c40c8a318b021642517c5190a2620624afc26912be099243ec3a1096621f246bc4a90ace145446b496d895225b2516c5430b1d28ae18a84789453095c2bc81bd0529289e4aa85430921038e1e883d511ee156409980e2944b0cc424b49a989d626a2511c0cd07a12886235855a943f161c2d24981874626024ccc1711331131e1d084c70a712876164895494370df42464a19830a06641b54a17858e0bf250ac0f10282032a507c213141d284e0ba82669283096c4a04a1184ba03d41574a0d8ad62832507c16103dd283612182c90501219e12a8866913715142d342dd853a0b74146828f037e226a505c24d05360a42504c25704b20c32503c24904961752502c58f0b02160c31a4a038a4e16ea500c57f059215ac2d449ff843607024fec3fd0b2527ee35089830c8527c635d80c913e127e635280c90d1927de07083b7109127d6060827293e71e1c19a87bc93e31aec060865c93df03240608664840f082410381cc8c5b081c316445d88ba11e24f6c1cd033e0a324f5c403120110d63178617103210d419949e982ce11fa4f3c1570a99279628985a693c7102427a858e93c3094c34649df87160e4429a416b88be05aa4eec465099212124edc79b0eda1a2c40c49d985860bf24ebc3b50ab5275602f803093a7074c0aa81d093a309b40cb86fe935b06bc0e8464d934226b427985f08a43193429049cf8f52005400580130d551c963c88724939b14244e449cb8a0627263d280150016004c00b49b993721bf24e3c5650e05271611486e693870b4416785ea82d705ac23d401d839a00740e849c1849a0a5c13749bf8b8a17243e8481f903e1d524dec7e30b861f324ddc38b072214e24dcc5050fa926de18883130ab51876001861c936b17243e6498f8aee13244c749b38a0a167a4d8c63f086d26be1c8838f0b4926b64d0847f063217c24d3c6d1134d26ae0ca8274935313cc31749a7801600540098646934b18240d749a38a2a159c2d249a189d6117423d499f8a2613ac29b461f863e187a4cec4fd0b3d1c960058724930f1d144c34973801625ca4cdc2cb059a17724ccc45b095e11ea4c4c70f1311265e26d852c932b1cac00a800b00261a324c9c219038526460cb826c931f0cd423288b50936086c29781c109b6056c242498d862e11f24aac56712a9262e2b681a5095e116c24a48e191c20f624bcc00b12f1262600a8013001619d24c3c0150026002c340498587a20f542d985550935260e12980c104dd26061ce881892ff0f441e98041076a0edc00a831092fb10a44bdc32f07a125e600980150c8525de2aa83ce92eb08a417f4973802a004c32c4725802a1c924b8c489090a0dfc194496f8ae2148c24d49618f9212fc36b491f8d9e1b2c2ec4903844a13b440c48778a4611ac273486584aa079c0be81b102ca153c148828d01b60b9c03f804f04720752404c25505160a3c2bc82ad03ce070a3bfc25d1266004a3bdc79907ba1e5215ac25505d60ad23bbc25d04b60da23b9c245048e175a3b5c0f305d20ac211dc25505d60ab2119c23304761daa3b7c553055d1dae16c807f01e60ac23b3c5950b22100420785810c5d1d8e12d82b28ebf1a7c0b886b88ebb090c140449f893e153c251475781fa0da239fc79103ce07a4005872580261992384c1e503ce18e403f406580520192375c5d30bae17fc31784f702f1005e34a80168d9b1a243ab46ab8d321cfa346c66d0e491a0633887088ceb19a437546658d021d8a330c6850d99197634886aa8cb3197432c46558d1a1952327c69d0c9d191e33086468c871994321463d8cea18f233dc02d06510cde1ca833686df19f41b746218cf61882187c041061d19ce01f880886770e5419d4339872a0ce231cc67d0c710cce1c6830906650dbe339836e802b00541b7400b80160dba009c01306dd005e3bb80168eaf1dac00b473f8ef6005a392c725002d1c2639f80168dd71c2400b46cd8ece005a355c773002d196635580168cab1dbc00b464f8efe005a323c6cd002d190e37580168c7b1d5c00b46398ebe005a310c75d002d0da61b48016861f0c3c00b43118622005a186c30d002d0c4e18980168bbf18842ef46158c421852306c6210c1917f631085fc8bcf18842f345e58c4217921aec64306b901c632180708007190c00146338c8618f2314c6430c51189e32786388c13195430446038caa180a2fcc6550bf1185e32a86268be3196443b45d58cb217522f6c6590c2d118e323846286bb18cc1ae40718be201c22eec5ed00e1000e2ee80028bbf177c00142d384520b4a41ec29f10c918b61c8862c865b20f419645998626166228bc56d0a2d22e62b88902890f132c24348a38a0222e2446c4ab11190cde187833690eb095443a485584a2215240ec0551039)) (q (ReplayFast.packedGroup 6 0x24436801503ee079c3b180f310d625042378adb0c3a22ec5398521161f1b14586c183161702440fc4b09818a09d2539c6d90db62c240b38a7296130b0c0f3825b02ca275c0e2823b15b92c1e5838a5d14fe1c7a583c7d302e21c62582c2f715c6297438c4acb87c21f4245dc941058625d2142c4bd02e60c6c565427d850a150413e480583060314471452182861874007800910da079c0fb8adb100a14840b381710e9a0ae45808b048a43079c007800910da07dc56d861d1452201429088378572292439b8733057213c445d85908a4320140a18a29001e002443681e703ee2b6c30e825b0e9a1d1c3908751106e1d5415681410fe1081e29b85d51342081c2904837897a13c441b87f6900b050c5768a2903ee187436486c704860ae40f3825b055a0b0c4028b0583f2088417d4b0385720c0257cc2b913d528a612d81e70ed6003c51482e7028201fa514c579037a28a4074828c95eb1b4c25f87b295a72c0452e4acd83ce07dc0fe800f001221b400a894110ee2b3245dc4bd09e222ea4d2c5490a7e09fa30ec00f001221b430e89a515a61f824d2c1e7001e07dc57c81fc8c3b003c30e825b03ce0ab40fb82ef10d60b0c560800910da2bd43a989750dbd1876007800910da079c0fb8adb02a6187457d88ff03fa07e42748ad302ce1a5c3d387d70fca1b7c25d822903a60734538853b0a6e25d40428519059226944cd46378baa18dc1d24b018586250257fc0df15fb0f6c3e24afb801e079c57cc25b01220ab257bc2c905fd187630e800f001221b40f381f704b61d4c1568af595a602440fe461d801e002443681e703ee2b6c0a9810105ee08cc47f81fd03f2060c56981f902ce07f427487b90d2e1de438e87d70dbe12fc5758a390a92294418d8267058202c430e4af18e360b0c3f188db04761d44578873695e725d43824ad595aa1c6a578c2b90aca28fa577c2b90e4107de0fb894095db06cc557486b801e23fc11c886a95d707f40fc84e902ce11ea574c2c315d21b1436f8ad50d912ba61618ae905fe1c12574c17115d21f5a497c6dd125e1c6a574ca5d0e992b9e57387d5111a1f6a573cae30e3229743a74ae394fe2b8a572c2b911112b8e3aa8a5d0e3d2b864ba87e095bf1b6436f86dd14e61b6a48bc74f0e0a245c3a64add8dba1b8453f86da95b7061456881fe95b31c6c11486c495af1b5c11487cc95a313fc5684ad585720bea0fbc1e7001e0024436825b00c6016c00a82d90fe211bc3b1812d11020bd44eb821d03ee139a569c5090a020052568c50700292b361078acc895312a456787d3096a1f52567c4af097a1f6a254c6d90dba12a436d4acd84660bd2565c4f108fd2b262cd83830b39019e089808900cd2b1e127826e958b0adc18082fd04d2098c113899b158702cc3b9486d81ee1ddc4364ac185b60ab216bc2d705612afe02f8200957b0f8439649e184a2278255dc1e503f12ae607b82ae92170edc4854ab78fb20b243994ab58a8a098a202c4050b292ace0b781690bad2ac64438806955f096c236817d11f90fde07b83f6890715542414aad897614e221ac309086921960078864911f15ec447449f807e010424f4a33845a28ca21ac38f08692a4615b8300945f0e445174981871626022ecc0370bb124a61c789288727064c1c94917896a245a4c2c5711309219614f8864923f197c48f4835951220d20c0c4cb0301213e264884e93fb160c4fe495b8472256a026c4cf00992a062678a80919315ec46449f584a627d230fc4650c3d23362bd88cc939b15ec54849cb8a0227324dfc4fd1395207e4df881e92df11ac4b749798de225e2032c38100c90cde02083368677010419d433980820ce254ec7ad00162a72555c16103852aa625a8aa784520732256c45b095a2632552c0c71547063c1384aa183d20aca54fc5010b3506760ce8272953b1eb400a80130c9d2a6e28085a0826704cc1f8844895330b5c159815d03dd0e4e2678323009a0e4c2464a9785aa0954146495b8316256a515c4e914552a5627e859a952709540da82e7051912ce2ac83ce885b12cc28a842c95230edc07083d8951f03d40894131852204c41464a8d85d616ea53cc36314f1009e01381d4951705fc0c78310951300f401f8290950f075c01281dc808b08e40228a858316077a318c2570c610136026832306912a0e2b382cb0a3a169a540c04d0326077a1c9c37b072529fe2bf895494fb05fc0c7864e94f71984418c251106129e61b6842094ef13c44444a75858616a210fc21f026d29ce2788a7188b612a423d4a6f8ace25b2536c4f1129d29ae1cc83970b7129a621d85bc927b15fc203893c94cf095c0de829094cb095c1874a6383ae023c0ed4a61857a0adc3a948f18afe23c2466c25911990606232819303020c3c2504a5f849e0aba4b9c6b112e5297615c829384520bea145c293051510b61988569085a12442a185a4894715dc26683350945275e10a821902c9233e2b989d6870b0e14467482d830e20b2412c2530546209252dc58109de16422a3c54708f1296628a849294af13c42ca4a4191f605b40ba80ad0dd50b8e2b882e2880310045204a3b857a09a413180ad0166151412288830bae1644200840f14750b762bc82dc884f0af421342e38a520b8c2dd484b853e212a092c12501e129563b98a4e94a70a442ac882894a3) (q (ReplayFast.packedGroup 6 0x13dc1cf853a8383043c3d2850f0e5615940f784c503920e541cb82af0ede15640e0886b0f421eb40d285150afe0a0c2d28497019a0f344b4450f80ce07bc087858903920d9403e807706ce0d7c2878745047e1e6415d82b912e61bc4387824f0b191e663cc870f0f4a143c3cec745045207bc17d82c314bd1e663d2850f0e8a043c0f7825510be29722c6c2b30c721c22287c1ef114d019e1b3836506be043c3cc806705721d1415e814312e5019e38780bf00ce1c3c04b858d0f3a143c3c8458d84a62012287c7a5021e13143ad8679071213c40b582850b1e177c2a18a05077f0c6423c40678e1e094c3cc810f0f4a025c00381ef098a1d6c33c838906ca0d9c1af83f90b1a02fc287897300ce23443ce816b0f220ff420482850bae18bc1df845c8a1f143c0874799821e1e940f7836506ce0d7c4e684f10f3a1bc454c874504ba20bc3d689010f321c3c46880c1106e1e423ccc1ef04ba217c08787a50f322a643a281ef04ba20bc3d689010afe273427a8a31012e13143ad8679071216a42d383e90a6618bc559826304d2074c00d877295331e9411482fb058607bc12e82ae939b043c3d281ef11121eb412e82af105e0b0c14987448f5313d420785948f330e541cb85650e56158c4e641ef86ca01ec0f780ff04ba027c3cc870f0f5220143ce47a9821e07bc3cc870f00f60d9407f809706be0d9c4b987a9057620943a2486b872e0e6416d85c08f531e94262810f09e205ac3ad8679071228f445587670046175a3ccc07b06ca03fc04b835f06ce25cc3d2810f0eb619e41c4839707320af451884010f321eb4448872b0486098c559876709ea18ba3ccc10f1202143e206879083df07bc387810f0f4a050c3a282ab84522c0a0f7c1ef021e03141b3835f049e03d42c482ab04e61e6431c850f039201f403b823f0f5107be062824f01ea09cc0f782ac900b234437841ef80fa0d9c0ae863903dd1c2633e807b00ee0d9c1af870900be03241008ad30a151ea6378863903f51e66127836500f60d9c15188250ffe203407f863915320aba087c10f0e8a1486290814f0f311dee5618268821f043c3958af3072a0e5c49c454f81620992087c10f15ee1eb2087c10f0e1e1e9411484c506ca01ec2a7886b0aa615c43d081a510be07340b38273018a02fc07f454f92ea1e92087c2770f520724121810f0f322bdc3d685c31009043e2b282430896043c3d682c90ed61dea087c7a9160e1e743d284c500ee072403e82f7047e08a4585886b0a9e154c2b887a1034a07340b386f10a0a217c2cf82010916043c0324b0b848615941ca8399124209fc3d0819f08ca15c42524b078f4a08a40b888a90f422bdc3d6857110d625d257bc7a504522bda582c16b035d2c06063827482b3117c0ac41c1872a01f41cc855704b607042524afb82c20702579c79515e30f6c3c8486b872e0e644354ae981ae0a42571c24d157d2b7e38482b2918b15ec4624add883a168256dc2b705f92b5602185e30bb927364e68794920f1dcc1314805900a241a569c19711c525de4bb84a4959b05143cc4abf853609ba554c1a504f929fe127829b0ffd29ce0c58abe8ed70e541cb8399100e09fc14087a1033e03343b546398306065431c4a6b853a15ec433c0df10cd23fe0b881ce91c3093c15948db853221ca45dc2a1101921b604c828290d70b0c2e04837881a25ca402c57114d51dae2bb88e08a57107c20b80148a430f843c8446f82622a4c03f41f7843e148400781e703ee096c156846f161a1c6a237c25b03ce07dc10f8aed02861484156846f05862bcc12d800f03ce07dc58682ac88df003c587423392a21b7210fcb0103ee079c119876b10d608ec23783630c3a003c004886d15b614ac10f8805030607e411082ff11b520162c4883715be201427481fd044222ec46dc74f0eaa29fc3a848bb960a2b5241bc92f15ba2c1c58848058b122b7c4028b050faa1f6c4cc871a843f0b5410f48058e9e2b8c3a8423388de0d8c00781e704b62014560852b11b6087e0f381f7001e08cc0fc815b043d201630e800f001221b40f381f715b620144a0809103ce23fc0fc815f14e61b72402cafb100a1874007800910da079c0fb8adb03f2059c0c18751106e1c6a402c8051175245e10681c49177003c004886d03ce07dc56d88bb04b6187458881c90452162457482ac9177003c004886d03ce07dc56d861d122e08a45698acc8ec70694554446f8c3a003c004886d03ce07dc56d8015128211bc16188bb03fe07f4273816703060884119820f15e21d8c298823b16262c2c48b4b138fb61cdc45487d496172974566c7170e3222a438147639176079c3b180f314522b32578c1e7001e002443680150ec603cc0fb88bb03fe060c435846f1282187456d86dd14e6148436248bb83ee079c3b180f310d622ec57881430d912bc60f3800f15e2060c4a081f716152c460b381f904661d340b8870495e32bc445d800f001221b430e81e703ee2b6c58887050a42245a588c00f11b62502578c8bb15cf050c3a848bb801e0024436801509d207dc0f3876301e621ac237894115b6096c17b88bb0dba2c444a88ae7030607e40b28221118d2b9e007800910da079c0fb8adb0586187438d8af10a42168c5734b1184b6079c0fb800f001221b43b180f310d6059c56d88bb125e031413948bb801e) (ReplayFast.packedGroup 6 0x111429081c90ebe1b94241872707c61cb2241c335109e120c44f879c890710f419a84c9113e0f3c4b78483063e26523afc55d1196148439fc43d01be20a41e8855905d612622a0c73f0d6114862b187c50ac614f42a087af05721d943c98683159a05bc0b487c304ca02c42eb8ad0893f1114465855d0b86127c21e85b90a52148401e870e8a4310f41e880410e1d127e222849f0ac614843af87be8a43232c2e1856310461bd224fc8cb0b8615942ae82b7093e10f42dc852910ba19b4387449f8b86158c2ae891d0d6a1bd420e8a9b05d62b74534850906f511162228747121211162b2849f0a42111439886b11069111629084450e7e20de29588368e7f0ae458c4521893e256422288cb0aca14fc2908733097e05c428780b70d4a11ec27486e515ee23bc2cf45218e7e14823afc171158514860e488cb0abe1504132826302e202dc290875e906f072412f8541125e098a39fc0df1196157c2ae873f07c220dc37b473f856e072435c875f110212fc0cf8aa70d79148641b86f8893f111424f88f70a41127e222849f0a43150441e449f92b211142b287b10e5a0adc465849f0d7a037c2ae873f007e220224fc55d0abe159446582b70a421e0c06f81c904522a1c26a8511093e1cfc35c8b15146d1cfe51486f28a4316244478559076a1cfc35986f30b3e0bac30e8509127614824acc4451196158c2af891d0f7e1ebc28780b70d6a1bd441bc2eb04aa24ec5144445906e242441b8565088a256241acaf10e71111641b88351635011e06f8335111e27dc26488b5124a25bc1da803f037e06f4222831100fe011c0054b1b87c214ac3e64835906e0ae441a8b198cf20e9c34c8a28906b232c2ae83e110692c560cf8880906f20dc3d885650e5a232c58a8b1787ca1e0a58ac335111e132445a896f037a0092589c229152129762e188229197158c2af855d11961a743e380df14ba1b8414f81b916222334148809104ae193c02481d503161c0252ec55f11961a742b187c701be2974419c29d13aa06fc4194a5d8abe1d5434e88cb0fc608a45488a5d0d8121be12c886e96230a7c0dc828a909b036c4264b0f8332122a4eac14b027601fa4c2c0c313a921460c6885088c7132c19a8055116a26141a581b301b2118a568c59307fa2b42586c2c5044a0bea585c14100fd2c1e0058013002a195257bc1e910ed2bce37b850106912bc629e894c95df06e414f8a9900fe155c56fc52913992b4629e8a3113c618ba566c2b9158715041314a9995120bc43b5485b8362216a02cc19300b200c2028c05100fd2a1e11484c68fe31ccc35887390fe21cda532c29f03720a2c1488091114918b602480f1012200ac0ea44d789ae18b2260c53f062e130423e4a5d8e0228a60a086f0940b170c2dc49cd894a0cdc24e497f8a4611ac25249698b8a04a2486c00d000a197247bc74705721ee2477c417083e2652470c0cd12f9236627e848a917f15842b187c0914b155c0dc84a1150e21aa440c2eb04aa0a52437c3b70ab521ae12c8a6486f7002c00980150cc10d26009800b002a1b32012c8b5007e0cd42648465076a0edc18887250646187c1bd8489004a0d22434c013002a002c32e485d8b862172432c25510d12176175886e908726cc372483d90021eca41bc5630f5d20d615b86b70dee26cc0fb825505d6107c49a858c8e7f1cb435986f3083e105c39f823a902309542ad41298252210a405c7d1083a1b02402c59d0a02105c39247f18a7a17d23d6c25d0d991e9627484848a5708a4180406780ce14aa237c06708dd07de03381f6843f019c10f47a180ce28a23cec06715a11876033861c81c7019c071413780ce04da16ec06705b9002e033800a8027019c009477f80ce1dfa3ccc06711b11e5603388648f23019c4bf401580ce0052048c06701210bc603382f08edf019c3f842e580ce0b923b5c06710791d6e03388348e8b019c47b472b80ce22922ccc0670b311c3e033880a8e13019c42e46f180ce220216cc06705b101fe033807e8da31f7415c874e8d632bbc39c467d8b5a0f4a1d3c8610dcd011e0238321074e0d3a33cca610d7e0ae4353463991de1f922c6c06707de004c005836f136d148603389350efe002c4db450f8a8224321c2c029070a0ca225ec4bd08f5118e191830c880b26e43f043cb8b9e16821cfc041107d0e6637989b30f650e5e3df85050de90e264dc859e83df0954148406787121c3c0f78066871314843a2806715e21e541c482c3072e1eb416483950e550e5e1cb83990aa10e562bd8255117d0e261c4852105fa1d121c4c5210e8a0adc358879107c22b321b3c0850a710d96116830086bf063c58042a1849e264211fc2a1102105de001860502ed07be37882a510e5019e03386d0821f0a6403ec19104d901ee27a840480ef13d42ca40678f4a043c03d87450452019c581870e80cf1bc403b81c900fa01ec11f874500ce07bc087858906ca0d9c1af863907120aec4b9870911c10e263d2879d00f71bc403d870f00ce18e403d88a10e1d070602f811280f7143c3958243021e1e942b2806703de19f41ca807b00ee0e6437881c105860b6c403827f0ed61d743d687a10f2a034c2bf85a90b4e034421883cb0a26153422c8389033e129400c855315bd0e26287872b0342043c3d284c50eb619e41c485d70bbe1764317822b08c6)))) (q (q (ReplayFast.packedGroup 6 0xa7c02a80df04aa0e543ad809101262a040ef834f01961204051855a867305bc14f80678672038c3f5405982de0a7c01f806700aa10b402c83bb073f0a7c06f886b01c62114061830e80b30a7c02a842d099e216c41f839f01860cec02c403f807a00fc0f7442d81ae02f4078439f90d6038c06180bd073d019e0b7829f0672038c03383bb87ba1efa033c29d02de0a7c19c80e30dea1bec2e7855d1592166c20b84fd137e019c0058013085a18f2173c00b06510b86173807e81c7037c071416f82de28140b787150e961fc436b42df853609342bc80df011a038c2a081ed817e06f6063830e82df05bc4ac41bb87ea0eea0b7c2e303da06ec0b780bf018e0a6c3a28a55037905be0f682df02de0b8406180bd0f421c4433a81f713d51e863d0844503ee1bca3d0c0bd15f2293c30e86fe8e8b0f843da42df8b1207b41f0871105be1acc222861d0de507b61718ae30e8a07b20b7cac5056e05ba3a2c2df0a7f0f8438842df87c21e3c33f8761106507b61ee81ed05bd0b8653386b2826704cc15742df87c21aca14ec5cf104507b60dd82e10e321c4c2bc80df053a07b438e857f05be253438842df84aa0b7c29f87a10cea1a660028a5285c306ec170869914d21eba34cc25501be1d1416f869915f227da528ca5108f927de0a0813510411a6612a82df0d32294a3a2c0df15dd0b860f687c10dea0b8401e8a2885c31e8412a87450cc20034170474584aa0014170c14105c107b612a887f0af6037c0f6874505be010458541bb83761d2c55f86d715f61c5414d89f695f71a1c3b48797091e20cc35b8aab043e1bda55fc6d704aa1fc455f87148fe31a2434387690f2e20cc35b8a290ded1dee3bd87f0942b230c3a4495987c21d1a435c57b01be038c04680f110d60ce233ec3dd0e9106ee247867d0fce09542bd80df01c62a244ac81ef051e0ce400880090376056c174807f00a209b450a486b809621aa046c57b01be03c4046875a8cfb0f8433e874691e319e4478467d87c20a6c33e8710958b1cfc38e467d8cfa295606f87e682df0bf4180822711e21e9c3bc8697158a266c0b78a550fe119f657d83e10fce123c2bd8161058619f417e4afb8fce123c577c57b02c215ec1748aef00821d120f6c25510fe15ec3a281ed00822bba4f5c71d0a7e27aa578c2270bb9058612a816095df0ba41738b0a95bb156443588c895a3116c2558494959b05f40ea8231047201fa561c713056e1ad2557c1b503a90e4e13a817f031e1b3202cc32300b20e4a555c0c3017a1b32553c17f031e199254dc0bf018e1982543c2fd05860e52534c71315f21f12533c6a315f21afa529c1351615293e26080c315f219d2505ca9300fd1e563ca86f49327264c505498d88b62632502c29b15c627de05f80c70d9a0eb437b49cd85362b8c05f80c7132b19941d686f292ff19841d686f492d3107c1a44965882e0d224acc25503de264c147421384262aaa0f6c25503d924ee1f086b3127a1ee2461c3db0e8d20ce15b877b0fe220ca0f6c1ed1185247620f8a9c82c30584461490987c21eba0f6c2ad03da019c2ae48ef801a00143234051807601420b0c29502c20ab2465c6e3056e1a82461c295055a084c0e148bf843a273244ec0bf018e1a02447c1950d9921de15d896490cf0a6c1268a8915c6218605f80c7136d20f636681950ded20de14f81b90af20adc350825503de2abc544846f01ae256c32c4835853e06e42bc8055099a212c0ee81670442098c17d8241118520ce18082fd044e266a3f8cab30da91dee1238a4e8c5318a4305475f8e3a1a8c39fc4070576240236ac77b04c519f615b86b28abb173c2ce45418af2299a0dec57904aa07bc54481bd136d14fe43086e28a7b1b1415c86de8a1f15e412a8a890de1130605e80c30d55111605e80c30cc90c96192803085c30b7c43f807e85bf15e40df82e705290a7612c83b701c219f40544129825222fc2b085650e6a157414e8129117e15842b2873501be0b7c2ae82e1053e2192170c56102521d3c3ed81290ac21b6c11488bf0aca1cd406f82df0abe157454886bb05d60954440893b0df6087c3788075038504a6222814f0aca0b842ae88cb123a111421e866d02521fc450285290e1d04a62b282e1119604a436384450cda119426588b90e1d0b8622288cb0aba13040dc82e1087a037c14f8a528983111409488cb0ac6157439f86d4893f03d4054429d853a219a222c4450aca1574465891d02521b1c24f872707ca1cc224fc33500aa133446f896f069a0ddc4ca84431139111646582eb05c2037c0948b110dae04a406f8b1105c70f8436942e191960bac2b181290daa06e414f88cb0aba2c4449b863101ae036c3308aef12b61bd2094c445029e04a42b282e10e621ce424f84450aca0af40a186a485c3111446582e1053a24dc17180df10650b8e2b181290f8a1ef4171853d129a1eba171c563088a04a414e82e30aba219a171c7c5057a050c35a402d805a1222094c129119611142e282e30392159429f855d0a42150439984bf02e21cb428780b70d4a130423d872709d20cd42d088ef10ee2bec4bf454190461b92290c2e1053a24dc4b44129919611142e2891d05c20a7449b8128893f2bc4396448387f226ca222c8cb0aca158c2ae844509061d2439f87208907159424f8541106e15742b288cb093e) (ReplayFast.packedGroup 6 0x27fc0c5836a93ff07dc34483491136228c02f836a93ef14040f481fa93e7119c24249ed883e27ae284859e8a9f091c2a749d78b0e10ac2d448e785860be44f644b3854a20c44138a7d1602193a093c0bf018e193a054c3010ef62bc201dc8e70966049c3a5803b0e6202a44eb87b0937f0a943e782bb137e031435b49d78f9e21dc35b89ab0e2a0a9406289bf8b5a1bda4d5c2c90e7f0ae417e43cb8a2a289a093c4b30152049c38a82a50e7d049e25983cb00761cc412187b10e96049c309c6130d6d049e259803b01521bdc02a812703ee2aac366818b00be228c0188321069203dc20b8112879700ec25987310e960b2405482fd056e1adc37b812703ee2aac3668049031621ac02f8031064e0dfc20f83ca92ef094c05f827091b3209c366488f88ce236239fc24f1062209c55286cc873f0a941cf41478bd617740a386d4896702a401d84b307c21cb43a387b90e7e1acc4bb82b90e22157437942f5818a0504092807e825b250415989d7025a0bd23ffc2a5018a09d40c486f48b5b062413a455d854a0624584451b81ee105c06144b3815212cc1f0874707ba14743d782c90b121c4456d86b300ce1bcc30e8665000a062c02f8141026a0bfc03f82211575136628d84d886bf0a94413883106f20d7c32c45418e2214761528831104e19945538b00873f20c4413835f0d010de612782a50ffd01f6152807c853b0e441c785aa838304cc381416f84622aea099c2a5049e20c41378aa5017e1a32077c88f04e902a60b7874b0dae00ec39880ef02661ec43e785410e2a21dc35b80c50dee147412781f711c6065436680f501d202a2099c7b10f9e150438a88770d6e031437b86890ab209cc0ca81830d9a029c0a0870881df05bc3cb87690d0e00ec39886d70e961ec407887cb01de1f9c3a582c903820f5a077c16f0f2e1da4343803b0e621b5c3a587b101e21f2c1d781330e2a0e7c05580bf018a031c366829d0f921bdc1d6855d01de0fe41f68421078a0f6c1be8379062e0f5c4f98346873f05bc09987150fce15641db86f710aa0e7a078c2c9096e1204078413382de00ec39886d70e960b243d889210f961da43cb89ab0f9205c43fb80b9141a16b406687bd02660f5a4d5c16f053b0a7437b48f1855a23c4159498592f2267437c498385760bf20e0c849066a07024bbc2c905f925ae191848c837b14540de415f82be00443d0494d8b5616a42c38a2e9277012c01847eb875a1fac1364923817e031c00b415f849e1e84136815f02ba156c15682b3076a23c609680fe91a3031c4d548cd8306196245fc0dd07a11fee12e87fa8a830b242a0412784ba03d450882b303ca049a44dc25d01ea2a84009486b9366105c20f805f0332228c005416f82de2562431c1a5096e125c2f98861865e288a42dc1a512d5214e44d827e9097093c28288d1107a02fc0638646907b060c431483984e602fc063868c865b0f743d7416f8fce05bc17141ef865a00bc1a5417382e607ba0b7c4b307c20f1c0b782c9107210a43f88b169073221c14080cd02662c5a0b7c16f0f6920d600e80428fe30cd449281c1819a07023f5c1950cb91fa60c3819b0cb916b612182c9141a034c3af82de838315dc13e8281033e151444385a7085214444bb4133924a21242d685590265030e06181c080b3012c02c44b380762af205ec5530965019e05e80668f43093c430826e8ebf089c17f467d8992119442945f7806a00dc13e4541857228fa28ec275130609bc128883c80cf097406c8066893f03145634127824e0bd2249c4a10936056c4ff4481834a12dc5588aa9134a248a1ddc24f069e09cc22c816708f90e7e17086cc869f093c2ad40f1859206944038ab11552200c124824b023e147406a85f70bf603c42ea42e1832a09ca16fc27f050203442ec41ef863611f20b7c4b7059206944038aa91006269424a824b110e00d41c8851d061210bc06a85f70bf6281c078c5ef044e0072071c24f11a21b0a033c3b7093d00ee01d87bb00762b2a02cc3230332261201dc059049a05bc14f80e30076013c0338579037211ba033c1ef02de0a7c071805500cd038e02c80e305be1f9a071c1ef02de0a7c02c80f101c61f9a0dec4930a86268a071c29f01be21ac07188450379043e126810e81e302fc06b80f080b305bc02c8715069e1a241cf84810f7a1d2c1708837106a1fa2170c1b90af21a2414f82e10cfa036c1dd8aaa890306e42bc8689053e0124027854101ae036c366807f090218c22a0c5790a820a4412c86cc8cfb1a2414f81250fd50d3e02c87150e9605bc1a786b7056e2a1c3f3434f82de0d3c3f343bb959a1bda170c689053e03c45558141026a0b8441c405982de01641dd86710f421d4c382867d11e21a9a33ec16f0cfa0d3e2bd834e877705bc14f83bb00b21d7c3f347eb8282282a3afc16f0af60d3c49d875e8f430e7c33e463d837215e426581811095120623688be80b305bc02c829f077715e401f87e7073f06e42bc829f01be038c4668b11108a18b4187434f853e21ac05e839e86732234198c4e90b35016602c81ef8af61f9a065c3310f0501663f3816f053e037c0f7819f00b2038c1978ad10e8901660b7829f007e016419c80cb06760eec049c055053e133c42d834d06960c8c41f8a0901ae024c3ad40cb853e21ac06583e10f65032e14f803f099e)) (q (ReplayFast.packedGroup 6 0xd6c1b98ab9090624d44d989ed160d120e4c2863b0df10dce35c89b30d410d6e17c82cb059228dc475899916090ca616180c10c0d09ae01f82c3008609aa155c4c509761a7c36c841d055e18ec4ce832884d7095429581338d3e0abc07b86c3126a27b44d340c194fe0aaa021c2c9007e010c13581330e060adc1b282b7016e09942a582c90cd61c8c39482cd0596168c4cd814701822adc1e283f9108509ae164866b0e461ca41618a0d0d8e20cc38186e5049e0ab452f8941107207a4336819503ea1a343ab859f0832004a021c043056e0b0c12a826b072a0dcc1b2835a86e70f6c341435b85860a7c46a82b7016e09942a289af048a072416582c9133618240d5835b096222b21adc0b704ca15241ed8a590f8109ae05b82b7007e09942a289af00660d941354033806600dc32f822906b313140e8426b856e02dc132854b04d20b34165899b04d61b2c0a380c10db20f1424186c284d702dc4198171060e0d4c1ac835b0dd2276c24183c48087010c161839504d60a561ed871281f714dc29c83730749010e08082c3007e283412a82ab0cd22b6402180810dc624d443a8941055e01fc07c80fb0cea002c20c89ea80870b0c08082ab0e1a199c16582c9133618242f1810105560f6c12a86c5098a1c4c06f857b02c20a54247819f135a00741f180428557095452f829b15c60ab44138937101a031c0ae836901fe01e406d88090fdd06be43a870e81831b543b98264807f03040d78a0d05ee00fc38e82ab028a19e2155c2ab05f900fe0d780c10fc20aac01f87390a1e145425883cb0b4e16ac2a2842905020f3426f87c4807f06bc06082a5007e2bf231fc9550b560f2c2a2858705020f3421b450f8fba1bfc0c482a515da09d424fc0c7017e1aaa155c2c305921ce41ca8afc84d70a7c0e4849e818309ac060871b05720bf413581af055611fe1ed87c285570b0c16483950e6d0306060826b85560ae423f82cd05920aac15c81af0b4609ac572850f09d213c43728735156e0634306c4cb121d09ae15c82cd058609ac287c90107fa28c42bf89e3141a112c28a84b1144e26bc4d185f10c7e12a61ed8436855706bc15584a888ff15fc23f85a68953283443b86070afe169c23f81c9054a093c4fd447f88fe1642155c1af059221dc50682ab03920a7c303849f919220ea155c703054a143a135c3db04aa22c414f8395051a06e43e041af835e09ac36f8a0d0d2e1e9c3bc8833028a1afa135c1af04d61e8c3ba86dd0d2620cc35e8145141909ae39f82ab0d9e1b2c32f82cd05722c0c2bf859112060ff448041af835e1b7c3f0871d095209ac4ba43f787c61e2a135c7dd05860b2439c824f053615e457f828e835f06bc38d80c190ee1af40608a0c835f15fc50681af0d8a09ac43b85a908520fda135c2c90d8e0a6c24f88770d3d06be5068229035e0bfc2bf880f059214ac30388cd04d61b920d7c2290afe12a4506880f102a181c2bf89e3045225444d782ff0452168c306899f035d18363e98ab7049a15e414d883b02ce239a0d7c2cb059208a42788931061605ac29d83fd0c6a18340d781d10066021448648158afe164444c84f10e661c5c3e986b90df20a6c0f640c181821bf2254c4a9102a1b7c3f0871d0fda1ce4126829b13a12056254857f102a1b7434987a30eea1c6c0788737101e218240ac57f102a25b450e86c692db15fc50687ed0e061b94407826b8d4a093c1358990902b2054362824d0536264436148158afe2834114880f06022334303c1450d4512a630384a90dbe28fc3f044a9891e12a44b688150dba1a4c3d1877501e21cda40ac57f0a2a29dc40a82f90b4d2056278881492db1b64345876d0f3603c439946078c0e1f5c3f0871d049a0a6c4b6819f07b61f1445bc57b116d181e303848f095227c42bf851513ea23345238716919b0a6c46649f585f22552466c24d05762b8c53f882704da031c46686a08c0f15fc4f886070b2221dc2788a7f0d7127c638d887710c329fc35e46078bea1c5a2ccc5050b32214226fc3cb10c20a020cec5f10c0e06b2003c50d09be093c15988f1000e004404f819c93a7140c4bc445f883214242d043f78d3e117c4e98a23082a0ee41fb49d38d3e1b0c22f8a0b13a6288a135c66d049e09ac07b81490e1109ae35286e503ee27d40ca826b0d1a274e4fc8063951e018c44d421f849e1aec10f86fa935b274c4d6491f88ea0f12060c24f03ee030223fc53305f5117e50588e28637059c511847b08fe025c22f831b123d0c2e183830b08f12436114899f14691dce0118772818303044718195002e0034527421f843e24344f888e3032a1974527c0f513f22a3c02dc05b0e1127e620a841b113527d635289f513f2238a51fc7ed0e71151e2a383c49193209c511450f8afe1b940c48b09101e1a920f6c1410a1d00fe126857b01be023401f884503d900fe126857b01be0234464803f108a031c05f8310901f0aec4074a2f830e066c00b4a2786120c2c24848d58af22352511ca23031205fc0c7864294471b0c0ca81830c8d21e60c38878865303dc4d3402980520ca2506c5a305ee00ea4fdc2bb158e09b4505802b10e620c44fd40e1876e03841e944ef89de163a31dc41f0c75030606080c9002d282e062869e940f14244c3463b8a06167a311c5e50c750c76311831c940b07dc34483491136) (q (ReplayFast.packedGroup 6 0x6bc15580030066047c15b86dd03470c6c38d411f835e0bf2078c0c7158d01c615b871c8007098401f85890abe12fc14e803308961d7c18485f701e2000c2d385ab0a8a150c2c28587050209fc0b9811f034617bc03886410c9610dc16f835309f20c2a001c3730abe12fc2fb875f053a00cc2a285430b0a0a0413f81730346068428f86530ca2178406782ff0006072c183847c86e7157c1f180330b5210a41ed87db035a159c3e1430980661cda078c55f01e20c244c5436b816e215a155c1af04c200cc155827d00662b6c38d42ab806606ee126829b0dfa09b40ca8827037506be16481af0e5a0aac35986f30e1e21d40a08820855706bc16182c90e5a048438887b30ec219fc3c782cb059a1edc15b8365028d06be16480330e6e09840d7803304f906be01982c305561dd434987a310661b7414f86fd126e06ba155c2c302420a46019871a84fb051435e426b87c606b2090c29b126e29fc5638a5f01821cfc41880c70eae048406d80fe84c3157c506424982e229420e0c24d053623120ddc01703061bf20d6c78300661e220d5c501000d0676444890106ea0fa426b417783ee27bc569416393de238a0afc227060100be017830c825b13940b184708243093c1568a5f05320484136826f106224dc015809f06d5048646d8299141e0a2a08dc0a70375034e0058015136d00fe2af803e8067157c019406b80a20d1a019ca0d028a00fc03581210d3e1a8401984b109761aec0f686b88067046c506803f006601ac090869f06361a8c522861d0d42112c2bc8221045a089406983730d721064209818d13ee25ca069c19f0d3e196c357812d023e034c2d485ab0d6a150c28885150a661aec23c84a3062e1ab2096c0710bc217bc30586450bf609840d6800107b60352090c2290af1046e035815f04d6283208bc0b7056e1fe205ac5190346214a057c11b022e221c140406b80d600cc56d406b8792057c01982ff007e28342d182f70442089411481c1035601ac1488121015602bc05a812d0e061c1c0ce88870b5216ac13f85430a6611ec0aa8176833b047c0ce828109e60c642a48478825b093c096827309e60c644f44121941a00fc110822905220bdc2d181ab03820894080827d0816040c09687030d8a1c1c0ce88870b56048413f85110a2a034c0cf871907c60924561429185220c6c15586e284fb0bdc2d1803f045206ac1ed822506b604b438186c50e0e2b0c0ce88870b5609fc2888515033e0f8c38c824989461c2a096c5a306361b1c36586c3033a16a42d585430a2a14cc36d847b02ce04b20cec29d0866047c140827d0a8a09242d389550a2606720d5c4b109760efc0d586c4877f0c6c36186db0db2065c096435b863213cc2a341ab83561b8a148c6c50d86212c36c41c1807e08941168a0d0522070418d86e303561c1c14e844b0bee178432282610e3207b438b835b0b5216ac4a685430a660efa1adc42908960a742fb85e10c8a098438c835b08621c4c2b382f886b70a742f0864509510c6e12782a50d1a21cc41388310c850a4614e803f045208941168221141a112c2d182f70d8e1b1432f86cb0d8617ac2f0884b0c8a1b6425d82610db604b40b3831b0c9a14cc2c385a6825b093c47180bf018e191c0f3846d0259098628a863e83db132c1ad41ab894e12c425d848282bf283401f803302be137c14f81c90b4609841e4842d0af208b411281ab052221d4287870f03da12b2287c8370d7506ae13b85a30a2a0f2c2d5832f035610a449c850f123115e601982fe885b0a7c25884bb0986143c37c86ed0d421bec02a842d0c7912b63488b0a8523095414f86fb0af206e4148843581be24621e4c03305f909860af84df0392010c37186a30cd228a20d5c51508b625541e58a6f0b5616142c381ab04c211ec25684f3086906ae2a2826702da0f241f181ab0c520cca404c26105f915b62b688628fe315e441c446f84aa11ba257c56d095d15be2ba88088ad3133446f40a9856e02a216fc56f05bd159e2b587f0890315a424044998aea126221ac039086906f62b381bc8797159c1e5462d800a18b241cc4cb14c911be544846e902b0a6c41d44af895e216a408c00f1599202614f8a988ee7154c452475d825223a239fc29b104d1c3e12a887e8d1b0a9455246798aea2042336c41713651876094875c8c1304a448d40e18af60382303c5751101152e2ba8864880b11cc2024531849a278226fc15f007e00cc2c484df12ea1a7c30e88ef1451143e2c48531083a18744d98a29001a143a298c87504aa0dcc35c8419082614144b981e908ce0acc47884e7014e254c29844df941a057c0a286a089071c5c38c835b88ca21420afc03302bd0ca602781d485f30f8c38542ab8e2e26cc0c68419082627dc4c4415f941a0bf415b815f10ea0aac334870e85570a6c5718827075a031c433857b07b625fa0afc2b702021b8c14d8ae3104e031c1ed86430dea003c2bd815e80870a6c464880c806728341648043006609ae0a286a4806700cc02182c3141a051414f8937035e1a82099c3db0d6900ce02182c3007e09541358133141a0b0c12a82ab00660ca426f835b01020be41b98ab91422120c4a089b30de2143e002865485f30be4476808511d614ea1adca0d0586137c17c89bb133618241ad44df883a106420986a1126a25ca1adc2550586) (ReplayFast.packedGroup 6 0xb5a33ec00514a500be002802e860b0014182405b800a016a17ac00505e9024e00280928cf300143d04463800a118a339c005145119c600289d48bef00142fb4137800a04da334c0051411197e0028a1885bb001416e465d800a1d5a329c0050eed19460028798861b00141864313800a0c4a1b4c00506d11936002883e862300141884091800a0242178c00505e1192e002876e85cb00141724647800a1daa322c0050e11190e00286f085b3001416c407f800a01fa251c35309a510c621887b6891f19940198016825b123c0964353891e0d4a001c4a30005129e25380028c1b183400141db83b6000a320ca21000518fe24789968c7b235400141ed83da000a31ac63d0005058624781608927124c00146298cfa000a231c4630005011e02380028c3f205c001461d95ee000a305c773000517ee5888002804b009400144998932000a2b4c569000517de3f880028bdf123c48b45e7924a000a2d6c48f159d16a657680028303060400145a792c6000a2ccc859000515f6427800285bb0b7400145798c3e000a2bbc9dd000515c64b780028acf263c00145479172000a243c487000514b647c80028a5322d400145259092000a0dfc1bf000506de0db8002836706cc0014335866a000a291c52900051436291800289ef1494001446d88da000a0dcc1b90005134e2b8800289a315dc00144cb8996000a266c4cd000513262648002894b123c33941c5891e07120e1c48f03851286247852c838f123c0e3449d894a000a24dc49d000511ae250800288cb126c001445f88d6000a207c46500050cee247833a87f7123c26842cf891e134a085c48f0af90106127882e807b042c158400f839a020c0e7400d85462b1a002c041001e001401e800d0cca0f6c1f086850d120f4421e869d059e053c33842cf801e0014006866500661a52001c7450f96000c0a7874e80071d143e5814500050a5e52d84010ff2292405980ad0a8e05b420787f280071aec14b87dd00061c6417b86d112561ed214bc0030e320b3c35d82b7052d0b3e3a281450f950a5e3da80c10fbe1d143e5869107b61f04438814d0edd087e43a89d48427160c31741b5874608ac29d418f831605ba0bfc055054e077a0afc2a70609027609b82d703ca04240fe4057818e09ca001c4f700061f7402b874f0df61f6c3da80330fbe170c04e40038fb6015c3a787450f96000c39a879f0ee21a3c10f815d8576143208cc58307f6163a05ac2cf0169041e1278ac080af0a8c02b409d88be16742cd84130a0221a202bc6fb104a0eb40838118805715cc2dd400380060b541268691114e0ab40158057036a0a5c40689c111b6063c04f87ee80af00ac00182d5052e093414580d70af22052015c24d00060b54156829704260a2c40689c1013a0574015865c8007000c2cc87cb00ae217445740578536000c2ba824d00ae0314138815f02fe159a02bc7dd0d761d3c14d824d104e09b42bc87e900ae1b6a001c73f0fbe1d3c12687b500060a6c3f4826c8b331d3c22582610fbe1664126829b0aea05fc3f586fa8b33236c37d417f8536093400880d713260a3a0afc15f02fe063c32e45798d1a05fc32e4567820e1bea27bc7450f950ca6175812085fb0a7c12b81b1065215ba0afc259028215ba08cc275018e1972083c1950306197202bc2bb0fa6100452d84bf0f3e1dc434787b5081a203c2ca854309ee18d42f3815f06020bf40b9820500ae206408c810685c3153c17041db80aa13340ed45478b2a164c2c084011481147e09483b5079e227c221803a87ab039c1ea4519899e25aa06cc3b701b20f52182c30502960b62287c28304fe047406a450d942e13e620087a914660c02277c19f0c11138627086e689cb141c27f8986875f0ebc1ea44e18a02281a111c22b0446206217dc58109dd06762bf855f0cae169c17d88890a660672146c57505190b5e09b81e505ad137e28384ff0025135e55a85908143027c0508aa0896b0d841b6850c895b14540d284b5095a06f44708496895b145425a81a50be512a60d88810894f06dc56f44a38ae2124a241c24d05322a8a238c14d13aa00ea229c9ed100a166a21bc5590aaa23f2219c4ff13e510c627887b2885b0634447441b82ea29321f4c2990b59044e23488cf0f3902260448112842f0bb415682170b810f260c48a8b001a00140078642877f272c37e43818a8612f21bac7f90e610a36175828c86e716ec2ce893f1592166c26d80d286df27b4069435389c6085c29640d386de004c069430f8d7e106c3e74307825e0fcc22342b589c6138415a811b0cf10b864fe87f283c71e4c0f142df87e6206a064c0c905c10aae2ba88911116206a13ec19b04e5078e3b28683103105660f1815880ef102403b426b935e15fc3d341af8afe26ba02dc05b022501c615d807081c7093c03e869f018a038a014c38100510306019811f08e600fc0d7826b03921dd434987a310661c6c06082fb044226e437e8ad3107a248a060c2c30592030439b426b84d600cc130811f007e1b7402a84cf08e626e437e859910a206342cf845308d2119c246841908260d340098323061d06be08f803f006611cc13086bd083a0e2208fc2610006047c0a286b2823f000c0d7811f0da6147456d871083971bcc36982a510e61b4a08fc003035e25d43db400380661f54019826104fa))))) (q (q (q (ReplayFast.packedGroup 6 0x52c00787cd0f6200cc3a5840d12020af415187148297003c3d887cd0b4616242e586f700660c143a54137816e251c0074123847208c403f4109846e1ff201dc03b0e961bdc0848715031222ea084c03b0e961bdc08482d5026e048c43a807e8247048c48241378076052c3a541098e62003c08486b7057a244c3d8410980761d2c37b81f7026e0b5c07a8109031e1b32044c0890c8900ee3d884a50e2a04a417b803b001e0ae43e681c90dee1e5c3b486870a9e28c44fe80770c5e180c25687c9031a098416c840d077a1ada16cc6870ed2003c3e684a50e2a0ae42a78797146227f403b862f0bf204a417b803b11f6220c05c82630fe605541ed87bd0a1e0b621dec6f70252003c15c858b0ce61cc412187f9149202e41de89e702f109863d886f7001e098435b81f70282192c50886cd00be05bc33e44ad89e2106c26b44a5801e1f3437b85890aba0a944df87b10d6e0a842068a570f91102614f83d685c3090c524880904c90a5e15c8a4902da008452d82970176165420482e087af035c2a5439384b22ba218ec1e909fe07fa011c4bb0b22150c23c847b0b2a1ea43b38023081a0c721bac4cf11790b760a582dc852711a4189428d881e156a13fc65101e60b5a130c2bd01df10342ca400f801e1c54130874b0546209437b83ad04fe03ba130c7b104c20f5a02bc19500ad098600787150dee0dd442a82930e6209843e887cd051a1b5c4718167032a1d8c36684d30fce036619a80d886eb1bdc007871504c21f4406280c7017e1b3412883ad01ce079c00882b305be0fd441487e68527003c38a829b15c60eb413f427d818e09f2146c00f0e2a0a94418882704fe0e4a112c225058a0bfa141c24f0e2909fe0078715018e2362013c02f004d08ee2ba8a8c840f18f432e82ae801f04a43e7827f001e1d2c50687d1040e1b5c1418293047609941ba8241053e15d41468a93151a18fc0dc423b8f9e09fc00782070dae0a0c149874b056e08ec35b42938f621d2c2d083db0f7a129415b86b705261bda252c1290e9628343e8826504860b6639882c185d60e52149c1f7082e107c033829313fd0a0e10386d70f621f3c13f80b70d6e0a0c37b85a1082e107c502429383161b32141c7b1016e1adc13f823b8dee1f3c28085090525081e3e7827f001e1ec411d80b9016e02c435b8207152a0b02103c1c902521d2c50687c912c205c42cd84e903921a1c3b487cd15ae22340b5820684771f3c13f82830f6204a4007874b141a1f443e7827f0fee099c1b5873104821adc2ba82eb04762a3437b8ab909c625a4342400f84fe003c36b869502bd003e3e6827f0f9e003c141c1710f92208c37b400f8f621f3c00782830fa10b0631d829392ca1672141c2f70a421634398400f85ee003c3d8427f8f9e0a4c40f82830e9626d42e287b105b2003e25280b7016202e4262874b02521a1c3b487970d1e1cc41218a49058218642f685d7034209fc00789c2894b1fdc347873085b3072409481710f921bdc002873107b61ef41eb84ad0acd0a0e36b87cf05261d2c4da881f0f6213bc348873105061a543a58613009e012416c863d055a19c40f286f6850704a43988243033e1294537827f0f920b0c14182ac8d2b08dc37b46138c261d2a348c2930e961a3e00286f68607036c14542838ab2154c1208515096204a412d825d0d9a0c0c0cf81bd0506125c21483cd019a0cbc1ec87bc8607064c02482a70606075231ec25b0f59184e153861303a913be3a584ef036e19c2277c74b054e1ec427787310c26076c1eb461382ce16363fb80b7110a1ada277c2a711622a5a183c2c309dd0a4e3d881290f9e28344de83070d1e1f2414986f686df0a7c31e4293825228343e884d30a0a184c14986b70cda0dba149c12903da1b5c282840f141a1f4426982b706d60a4c0b382c3091626cc30e894106fa1632309c2410c2604a450687d113da1a52347c7b1060e1f3c0948a0d0fa21a3c35b86f713da1a4434ac6f703ee0974366851b00162bcc30e46918f9e04a450686f70d1e1adc3e884d30d0a165c20b836f8c3a0dba347c2b706d6244c1f1816702e21cc43c386d7053e06e40ed468583ee2aac0a0805b0c9603cc1a4c2ad03ca01fa183c7cf0f6204a450689bd06920c1c37b45b181b601fa183c7cf025228343e885b10e6215d412a82eb04760abc49a8353025a222c2e0855b06de0c1c1db82aa8b631f3c08b86b713da07dc55585b10d9a03d412e889b082e016a2d8c05f0a36002c451816703161d8c36b43498f6204a450689bd0fa21a142a985b10aea1cc408b86b7157218ec15686f703d20d22342c6850ded1a36387823b03d6050403f46858f6204a450687d10d0a1b5c0c6868f053e1a3435b80b7056e099412089b315260bac2a582af14f2128406b82aa8d1b0634346468f8e62045c34746858d0e1da43cb86850e6224843b182c7058a059c054868f8d6e1a364f6866d13fd1a160e48129141a1f4434280df0d130bac0b04685825228343e882eb10ea095449a84a1055e0c1c44845ad84be11cc49787f70dba16b412f8473125e263405c86dd0b5a097c239892f0f461a4c041c1a5048604a41418921023a22a447f820501062b52182c3050276194210fc0c7104a005a008c01103ce07dc4784005800a087a0afc00502bd0276002809c88e3001423842d7800a) (ReplayFast.packedGroup 6 0x3e1fa855a80071e3c1f0878f0b86012c2b080eb035e1e3c00183e30f01000e025856106ae0d541a8806f00da01a41c8838d01ba1ca419089db01ca03843a180e30f56012c16c870d0d9e0a9402a80dd017a000c0758191099e20740ef820d038e0bd41288469119e122418f8343084a003a071c04b05b21c3407587a70922047c15d80e281c30374394804b0ac203ac0a880e90d9e0384172829c81d3012c2b08391071a039625b8a4a81c3000c02582d90e1a042437740dd81c2012c16c870d102a012c16c870d0dde060c0ca8620817b02f402582d90e1a1584075826b0f5615cc1e783b707920374367879b097e098205ec0bd07a2012c16c80e50e19012e02583210f35039607480e504e103760cd818680970cfc3c785c30f1e132419a8529081e169c10d804b07c2014621f807f00a20eac1a6404b866a1e3c2f380dd00fe01441a683e10755000e3c7835706aa0d44037806d00d20f6c1f083e303c61e04198843d0642276c025870d05b2011c001404b8f1e1e8c189874307c61e04377804b099e132414186ce80971e3c3d1835700d201bc036835106aa0f6c0f183e30f020e441c5819702260c8c025848d069613a4142853482270d5c034806f00da0d441aa878f07b6078c198857307c210f448582530c42044c43c4331862603ac2e643138f1e0f841f18781062603ac271829c800715cc19a84630992103c2b883cf000615f42428489076a0dfc00a43138ac20d5c034806f00da0d441aa856303c60cd42b28729062624e2190c3210f45094e12982510c410c8607587a707220e2c190426188b609820d7c7a7087a06bc3d5431386ae0d541a8806f00da01a42af856306261eaa0c3c1870c410c86278846a853b09ac3d542858962130c19a878081d71e8c075828506420a743d5857309de10f42de85b9043a18fc2cd429d853a0cc43a1429d850a03ac16c870d09ae0a743d143bd88321682190c3210f250cc6019878e86430f6c3c74313887a078a075c0eb067d0a76198858c81d715743a1878f064203ac386855d0f1e0d5c034806f00da0d441aa83db03c6134419a851f0f560a744ed84c9094a15c423c429d8aba1d0c075870d077a1b3c1c8838b09721e8a075c55d0e860e441c5829d01d6133426483130f450a762ae874309a622c414e87aa81d703ac3c7855d0e860c8601987a281d703ac3c787ab017e031c31082510a5a0c842e1c3db0f250c86236855d0e860e441c58335076a10442b8847903661e8c25283138d9e08a4556879a81d71e3c3d5835706aa0d44037806d00d2170c075825304a2188402583db03c60cd41e785710696110c190847881d71eac3c785c306ae0d541a8806f00da01a4320855b0a5a09bc1ed81e3066a149406c83cf01d60c4c221834d06960ddc00545c38aba1d0c1ab835506a201bc03680690ab20f6c0f18335076a15c423c87a3094a1e6c1c8838b09721b3c37782a5108d164e21e85b88b1b0d5c1aa835100de01b403489df098a12ec367823f13b5162e1f084d68abb1e3c290c3e1029d008e278802285570bac15540b58ad602d2057c56b015d11c603a84708897112c2e544218896108227dc44b0b9d115e22585d08893112c22444478896111a211c44b0845003e22b800e829b0534007415182a2003a09cc139001d04f609e800e827f04fc00744398872003a20ac415001d104e209800e88ab1154007414f829e003a1d4c3a9001d0eae1d5800e887f10fc007445188a2003a220c441001d10ee21d800e887b10f4007444f889e003a20cc419001d05160a2800e82930524007441d883a003a277c5c3001d138e2e3800e89af172400744bd8706286a25cc229155912962818578892303043c743bd85b20ef40f686ee88f30054009800b0c410ef61de8285001d11ae25d8534877b053c3a1811f07790a7614e87288823134419a846a877b1e3c1ed87930f5621c40a6864a8703063430642d98f1e0b641f0800e85b30b643d1433f8f020f8c3c742d988960e043d5833f08b61e6c23085430a920e441c584b1029e1d0c16c85350dde0ef415c8a5d0f4d0ef63ac835706aa0d4433b826304ca00840bc85ff0c0a180c2e986330c9202c405684110b2613ea1c7c7f904c600840bc4381867e150c1c783910252169219fc1290f4612c4130429d85920a7216cc2830f450a161f0878e850712dc1c8838b045214e2130c38d0722124211bc5010c39084e42084b9067e262a0c7c1711475052e1c0858e826f13c40b884d68077257c55980b9120d003e3d8818f0e9600ec56b800f02961f4437b8137081a1adc0a0864b026a01fc0f28301055a0ae4141413780761b5c3e684c5026e1adc11b87c9001e1f3427887b10dee07dc555803b0dae1e5c3b486870b1e150c25e847902ce0c5418b83190f0e084c04b86cd00be24ea11bc18f0e961bdc09b86b703ee2aac01d8ad7001e2b4c5818714826f1f343d8818f0e96003c37b87970ed21a1c41584f10f92057439881370e2a081e14d82a0831f052c3e887cd0f6200ec36b86f7001e1e5c3b4868705b625040c786b7081a098431e86cd040e20bc04b877f013e0dc411b871515a61f24262821389e205ac14282fb0b1e175c10942618dee098416bc2a311a1098638a8237801e1ec40c789450d6d063e17b888482971ec43e680330e96052c0a186b68297)) (q (ReplayFast.packedGroup 6 0x95c33082970ade155c0b0829f0372151c0ed860b031608f2160c055053e0b0413ec1b904fa0772160c055052f0cec1a5427d84721bd20d6c1ad0d690256087857502c21d2414f825505d610242b7836f0c620cec33082970e2609f435a81ad009b2a0404a804c84fb043c2ba829f152619f2087c1610e921f1c08786b505821c4c16987bf04fa1d2415c86f50f8a208c4d984fb08390b4e0b087490f8e0b36239811e8583043c3ff86b4821f05843a487c705821c4c087811e858305843a487c7056e09f606087ae835b0a7c13e81ad05820adc13280b70f5d0b06120856f07ca0532141c049009e0a0c33042a9853e053403f82870de90a760d68259053a15bc1f187ba853b15842048470852f031c241428784622aba0d6c783035a1e3416083db0f090a161a988908507095c2b741ad82c206b43a0427d81be152a11ac049150905862908005800a1bca09ec3db0f6d005e00b87b681af053409e807e80df0cec06b4017802e01bc01f87e307b60f8421e87c2802f058400b873701be11fa0b0c0170e6e01bc01f87e308fe152c14f825505d615d449c8161093101be037823507c226f211ac2f70b46047c06084fb08e60adc35e841d071101be11a83e100dd09e61758ab8846b047c239820d9372166a037c7e30b3a107435e82b707b61f0c0ec806f05860b8439b41758832104c4e4406f829a0bc40ec40178f6e045c35e806f0dfa07dc0ba803f0fc6081c00b805907c61e220bac1f710d627b4336889b002d01be3ba86930faa08343f087b704860ae4131817502da24443fc8a5b13fa153c037420d8faa1bf410686bd03ee1edc08f87e3040e005c28d805f046a27b40054235846e228c0c585ac841b045c3db420784f228420f9c46d036610420f8c0cd0eb9078e11a86708327064c1ba41cb857a050c36041bf8632066a0cac3db0f75060e41388d1075a193a0bbc417123901be03781e280cf019c3274163869a0ddc1a5415185761acc0a5c1770de5035e2fb80d70c6905260a4807e827f104c20c8724825f0934426404180821bca015c02b088d04b62078577070a122a085c8250cc9024619a84d480c70d841b6850a808301043a382a30609010609787bb00821ee4411811e8083010409787bb023e19fc3b081770d661edc15d819d059a06ba020c12f0f76042c020851d0122018c36981bf0abe093c3968481100e2aa43d78069019a0cbc1ec83b5076e004402b866482171edc09787bb02161ebc2bd872d0fda072a085c12f049e0f1c085812d055e250440a87b702ce06540cb865d0f6609f42188a70825b04bc3dd8287025904be3db824f008204bc16d874705860bfc11481ca825f16f415684a30b7d0246164872d00c7081c08f4041812201043a38063049e0acc52f81e5058619f44c186b2825b0a8408f404180c6093c0488041055d027e09f815100fd02463dc827d07d61672020c06300821eec16a872d0ad60b0c21486570f75018e048814b025a027c325806281230fcc13e84290f7602442bf855f14e9024609783f3089202440b1807f02a21d1c08f87ba82c7093c0f282ac825b04bc127812d0296027c3258348829716dc0b1412d8306065433280f50d660624369816701221ecc12785b5055a07d4096874710f6138c3dc84070f6e10c40a5412d825e093c2da82ad03ca01fc0fa81f303d2060c0ca866507e61dfc2d780a701ea02440f887b9069e0834096844707ca03643c141f18d6616240f882bb01020dc43d9867f0ec20a1439f82830e590a163d9876107521edc1c3832b067a008a0f8c423089d058e12782af07e60ab40f48725025e079403f805d012225042d9827d02c61d1c03181f1050a1acc15d829680c7093c15783f3055a07a4392812f03ca01fc02e8941053a03fc332806313de0a141be892c853b093c15783f30f6e09f40b187470cfe1d8407a86b302ba205439642978f66059c0c48af5086222aa142c06314220e0c332819504010a0e20382bb1306285c20082fb058a04220b1c24f15820794338409f81220fcc13e87b3049e0044097823b0e5a027c2dd802b09a6111c3db843102c605443a341638cfe1d84446815d02ce058c359409f84761cb41f9827d049e004416d8747013e0324359427d8f72166c56485010e49032633f876102ba1eda04fc24f01ea0322048c17715a6027c16f405b8de60bdc13e871111ee07dc222805b04ba0aa4229866500be030c2cb809103f9016e550805b082e107c392427d82ee047c3dd82798282192a106c4ef0b3a2b241064271849e0a8c413827d105a1992135c43b0e4907662b9843d0b79014e02981d884a3093c52f894100ae03e4332406383ee093c4f7825100c60322130c1b11295094e1f7842084a303dc044422388261064009420d88261c920dfc4c50f6d014606f8529066a0f440df8050831f05343ad40c981921992001c003031d078e00182968047000c01140838006020a0aec00302b9077e00189a88387000c11141af800613e20cdc0030fe5051e00181468153000c0544191800620ca0c3c0030bd1056e00185d88227000c4e1410980062062075c00306b903a600185da81cb000c2f840e380061782070c0030bd50376001862e817b000c2ee406f80061baa036c00305a500560ad81c28027261c00980150016123a034c54904f21252025c3f10ab5) (q (ReplayFast.packedGroup 6 0x1d420fccae7002e07e2104c0170e3507e61bc871a83cb079400341d783aa075c02a83fa83a3082410586088037090c09488b3034a006c46e41cb83f2001a0d4c811000d062e0c5800682f71c8402186c8827b145400e411d8b0a279207dc589039618e2071cad3000d035641286aa80db0a8c087401d80da000400e8565048215b42a18429087a16943f1406d834a12dc2b2806d01c60b1c06a849680db000400e81a90ada10f40a787548073208c003401d80020074257813d096e069401c806d03a100e609e8001034a12dc2b2811d092e00e429c834104da188c07d411d895e007409e800100db08a4042806d118502163e28749072e135c2cd406d8002053a01cc22b06cd0076000814f096e069409e80e30aca125c2f9811d01aa00e412084610a86289c0008749144a03441e685a5003a01b40e8401d80da14dc29c801d09ea021431b40d580720b14114853903a202141a080d504d904f609e87c281330b043e2408380821c4200dc1710036020a000c3e1095e1ecc1f080010e8e09c41208565034a12dc2f983dd0a920f9424b83330c5617f4287809901c6047401c845907c21c443fb8167060a1eda071c4b71005000625b8803034a12dc2b28001092d03562f180bc8003069425b85f307ca0f74199862b0bfa0b1c06a800100720b14071822707ca0f740d284b7003a073425782d506661894300801702f50c1625b81c905aa081411580e30c560ccc19e83a1059e1e9429a42d5898e14e419983a30c561794136424b8cba03fa05dc01b049602ea04ec09d000d0a86150800683d307a4003422f88b614542b588d70a2e0a0c199862b0c2e18540ef85350a6e0e8c117412185aa0482181c8f5000d0bd6280800685e32a7c00342cb8942222a0cec57f15060b2c0ce42e98a12001a172c3ad000d09fe4d9800683db07b40034045808a1c0a0c6c4cf031a05fa04ec94f04fe13a404e409188be134426d849d0122126a16fc413160d0b660cb800684eb18a4003421f854620944168a2f043e09d2169c415052d0b061ed87b8855319b40034185830a001a14ec18d000d0a5e14b8419061d0a5e4e7841d12e50a464998006851f24d4003428b961e001a144c2ed05590a1617685bb0a2212bc29142838856287a015c02b0b7d0a0620e89b282930db41b1899d152a108440f413982720522128c65f000d073e2828006804f0f7438940098012009a0dec559076a0edc39588f082bf078c0af41a9898a14540d441ad896214542b289550a8a0f2c14088e10b5506a60d281bc800f1bcc00385210dcd060e27884bb1479001e00386ff04a21bf40d686e50dd2198c0a281ce829b053432540078de60f840034127858e0bfa003c1ad0dca1bcc14186fd00661c040d480070dc6045c09386a0800f13bc0c184b50636049c00341a98de61bf4019870109de2b220c1c183082616720acc51703520b144d240e184861d74304811d01c202f430785d508360562141c6f30dfa00cc380827d8b3609e61f084ee84db20d41ac4147856e2b6c1b28b0d058e051a12cc41d0b39049e20e8126837b06f4214856c84a30f8437941cf82ba1a82010c5810b06037200dc01b0042073a125c24b10d9061e29b81870a6909062b284b7102508f6125895c835b1bcc29081ac830f021c0c34219857a07ce3d482bd08021dec51880dc835b1bf40d681f3074e097c37388cb04321be431d82550de600cc38082790d1a25e20f9c6e70a5607ca10cc1f3035a1b9c37e89c5146e067c23986f3023e1c0421a860683030a7c45884cb03720e4c237818114c507ce361804307b61bca0d6c1ad0de5076e26681f2835b1b8c1f0824d05360f6c37a818f8086005646288b7002a04920c1c4fd13a5049e277859c81b7036c40a41258432053403f40db95c6234c093407984a21bca00ac29b01b601e412682e905160a3c458801504d9043e0c18700811b06e44588043078e0a7c2b782f10aae0a2c25385b080fb0f6c021404580860f6c3884043811a010c03e804513b102ae021857b01be0a7c0558add031d02ae021808d0af6037c14f862d029a0a243ad408d872a010a03ec04304aa058406f829f00fa1c14094857b0eb6152c238407d853e15ec06f884502c2093444e808c808b0a7c2bd80df108a0584022807d113a0fa4373407d808a15ec06f8161053e1c1409483950a962a4c174847100fd011606f829f008a093403e811f0a9612ca022c29f01be152c02282b70e3e0a4438840458af60a7c06f839505d22a4c03f854b008a04a4238404582821a8a021c1610e9201140e486f5008619cc56140458f2a043c14f83d70dea0114087829f050600bc18680ab03aa256c09182f1060502ae37a810f05060a7c14380ab0cfa1ad2055c10f0372040404ac2eb04aa0ab415782df0509011637a810f0aea0a7c02281b9072602542ab8257094e19844ad82f100fe036c2fd4095821e0a7c2ba8393050615bc098895b09521982022c045012a043c14f83fb00aa02ac389812f09522a6c1f440ab9212025402283fb00aa0cdc087829f068e0eac2b7824104ca098c0558167024a0aa2022c10f0b460a7c0ed81ad0ade01cc027823d0dea12a4022829d0cc108f6087856f009e0a7c13e41ad84b2095c330824d0e26076c08781610e920a7c37a823504621a640d641db821e0154160856f04b2) (ReplayFast.packedGroup 6 0x1b406d873a80db024407487e500da1d543be869b02ba1f8a048c01d018a038c04840e981d201b404880fd89f600e2076c28100390246048806d0ea9024625986e10fb212fc17b87bb01b61cec3f1822901da007407e87e509e214ec3be869b09e205140488127023208944c040fd81fa167427d814481fb10740bb84fb05e103b63f184b30dc2036c39d82f70efa1a6c080815d0fca093c07684fb12ea167456482c304a503b606d873b0fc61df434d815d0fca03a6087824f00ae02ec074859f05ea2a74076824f043e238c32e81f5056503a605d8413153a115417840bb88320d72052c1d10a6e080c102860880eb0a3c12a857504620abc34482cb014a04aa034c4b70ac21fe452481a502d202ea02ec3650211011e12e82ad055e079407e80f900fe0b54091805d0331007600e86b2800f078c003401d80ea011c35e801d007e1a9c35186bf0d52048403486b905b22282034c57f13c613c453b8a6d0b1e0afc1fe861b0c4e03a422e8513133e0c5c29a8087074900761f086c100ea041c353812f00ea1a8c352824f003a134c034821701ad01a602386bf00d204ca083c0750d46041c0f283e1013d048603a86a30d7a12ec26286b9047e1a7a075c4cd00aa076c06c864c80eb01d429086a681231604276894e8077153c4fe8077146200ec06e4075808e1afc35e82b90a56011c35f86bd05721aa42a7865b13fa28c403b80dd095a1ae430185f90252007434f81810d4a090c524838f02aa0f6c287404780ea1a9402381610d4d011e04886a300ea1a9412a801d01d61b0417586bd008e0dbc35c869f045228dc0cf860701be04ca023c01d00ea1a940c0869f01d61b0417586bd045222c412a828d06e613bc157811b014e0aac0238511098e1ab2075c0330d79024600e80750d4a22c4048829b105a19e2048c0750d4a024409086a6812301d4352811f06521b0203ac01d012201d435e409189a2225a03ac13302ca03ac351807502c611cc0e4801d07c2224c0de8589066a14941e780cd08721d740cf859b0b3a024414b40eb80ea07242c4816507c203aa0b2c3e109ae13bc35380330d81058e35c816300ea072413b801d112a1ad42b3889282c71ae413c803880eb007434f807503da1ae203ac0750d3e0d7c35182f7003a11cc08f86c109a608dc1ed83e30d6a1ab42668055066a147c0b1897280eb1a7c0fc86a6803b1484353801d0d7e1af401986c102ca01d413e863f07b60f8435a84ef04b1059629086a7003a1afc35e80330d82192c1f083db09de0e020a9c4ef007103ae35f859d0b362b242098297152a06aa00ec5210d4e03ac00e82b90b2a16442a283c104c900761f081330a421a9c1e386a302a61a94034801d06be1a7a034c429087a2804360401d803a144425b856100d20b0c16485510d81054e126829b031d03ae29086a707b61ad40b280c10d8215cc1f0843d12160f8c35684e90d52092c35c86bd09ea13b41a589fd01d61814295869f053a010c28c86a50cb2090c0a9838e869715cc48586a3025e0d7c12782a101c60b6410b805701ce071432c834b07a5059627485210d4e0ae4351824f06be092c35c82d90542038c02b829b017e196423481e7058217bc0b2424b89e21af2097c2eb0d460a6c52f873f062603c4097824a8703076435a4379899e12f428c84210ca60fba1bbc21d01ad0b7612a82dc84df0b9444e826e86d303dc10381f701860da21bac1970cc90dc600b86dc86cf140c1de4361843e0034340824f00ad085616c81cf0915083e1f08664831b0b640c486d88147085410781ca805b1554051802d0621001e0c68006846b08d40034287850e001a140c281000d0d764f58006863b0c740034237846e001a02bc057000d0b5e16b80068023004400341238246001a1acc381000d0d5e2d4800686ab187400340a18142001a1a9c4e5000d0d462548006869f137c003416f82de001a1a6c42d000d0d2e21b8006869310cc00343479542001a1a1ca73000d0d064f68006867f27dc00343378a36001a02cc059000d030e0618006866321ac003432f9136001a195c673000d0c86428800683ef07dc003431f95d6001a189c941000d0c3e4ad8006860b264400342d58efe001a138c7f5000d08e64518006846321d4003421f90aa001a106c643000d0806118800683ff13fc00341f583ea001a02fc05f000d079e0f3800683fb07fc00341fb83fa001a02ec05d000d06ee2838006834707ec00341998402001a0bec17d000d065e0cc8006829b08e400340158f6e0f8400a814f0ea101a64038aa9019a25ec03440158f6e065c1f083db0f86005439b803f0fc605342b9843d0346170429180d68347005c36e801d0a22170200ac017049a0a6c00a41978f6e0f840bac1bb0b12068c3a8820d0fc6047c202859f02ea001c0cb812d0639083627782708347135c2cd821f002e16740d18ac902ea104c0d541bb844e09c40dd8473044e135c4de811f0ea106ee2b080170dba12dc3db87d5043e1d440dd8737041a0f844de82c9100e2aa42408887019a01a44be87c284b315cc2c941a389ae096200bc017034507e62c5815e802f005c3a881f90fc2057c11384d683f3068c00b875102c21cdc0fc86bd122a1eda160c83d000d09c62cd859d08260efa136c487000d090610e84a083130624003422787c21eda105c71b002e)))) (q (q (ReplayFast.packedGroup 6 0x1940a980588093019402c8001162e012402dc1530f71012602486d305ee00040a280930a55013e2ad811b055d012603280590002132c2078547162e035a018c1bb0af10006000801d00ca0164030801f8cfa00260f282888003000436982f7028a2bd43d9822900122a44388400980ca01641148761139a093c02b872d024e0bfc161885f055a0c4c03c81e50cca01fc04b80bf014e02041398167115207340e984d302b6007c1dd400185ee05143d98001009e019402c80090e5a01240188065012a0162024c575053e05f412b81b105fa04c40914031853e1994024818b050e1a62004c04f08b612ac3b0867f00120a943888147003a07dc33284450092062c02f8135006228ac0b5400984ee013c3b0867f00b61c440a3801d03ee199422280490316017c09581350062071c091800880b703c44ca404f85ee051402d872d011a013a02dc06508120162027c711054a03e2000c7b300ca016417b804f0e5a0004152871100b602340a2405b85ee05143d98001054a1c440328059009e1cb405087610cfe051c1ab801d0cca111402f8049031604d4018816b06fe0c9a000c001009201cc17b80fa80030bdc00081b300b6199407dc14500ca0164027872d011a1c4407cc18912ed016e00081b700ca0164027872d0ec219fc17b80f10e2205140a386990039000602d800100e70d5c332400180ca0164027872d0ec219fc17b818b03aa048c0a280f10e22051c00e82ef01e60004157405b80ca0164027872d00e60bdc02d8201028a023407c8710811b019402c87610cfe051c0b2405b80b60752039c073029a0c3c0d481d50cca016e0b381890e22292415b805b0039013e269829f037202341c98073009e0c3c1a886648143019402c8055099a0284396829f037202340a681dc8143150417b814500ca01643b0867f028e00741ab82070cca017c095867c80b7284407a805a81270ae40a8871080cb0bdc0a280650afe16242d1876105ee173404182b90b2203ec0ce872d0602019427a84ed0afe157c3b0867f045208b429986d30b4a24a40214065831e1ee407e80930da60bdc16687b307320a740508223029a0d34032831c831f1ee407e8281023d03f608f82f70b4603f43dc40a18b4600e413f829d067e13ec1114093823e168c3dc87610cfe0bdc05087110322024a050c7b90b460bdc02084fb0142093c13f814b0446104c0f488f08143010417b85a309f61ee413f80e30142088a0bbc43d00b105ae0918342813b15fc04e40f98c9601fc07c8a5e8117079c18982c103fa022c325416983ce0aca0b2c2070039058e15182e482bf065c244414987ba1f1204ec967013a00720a2c015041504fe385813f0e4e090c3c188c107c2046209fca6b0f0a0f740a7413781ee0072099c323051504be08f874c818704fc1ed80c2820f104c20c89868187104c20c837a80c3051412e825b0002083a01ec10105a500ae091818b0395000633e812f0001002e03083248003000401583370682002a015c143028a256401580010cfa041c02c803f007a017c0f28197018607f407b811183761c9201ec11103ca065c051803c820f050433e864b020e079401e41078056000433e805f03ca065c1b481fd0376002a015c1410cfa04cc32581e5007a0da40a181450cfa04d40a081330c960004005806103ca115c083802b042207ea099c11f00b104a609489c6825f017c095410789d2017c12a824f020e115c4ac812f15b21c5c09b8300825f25640978133026f093c2a982090a7a08a414282ff05920162099c74d05721f5a097c12f0e9a1f5429586d8825f24441b886df0d9212ec0c188ab060211d4110831e820f1c0c39b87390d621ccc09b86c6800319f40f585570002139c17a867d0282041c02c864b028a154c501814308ad04ae0c5816e820f19f40f585570002139c0a2814305ea13a408381ff023d041e3a989570e8d000633e81eb028a050c28884db043a084427b8527007a016427d859d049e09540908001020e0dc438880330e09048639083090e59041e000837101f60d0c36440fb806626ac3dc40b18b3a104c270859a81230bc405d82df0b3901b60d782c7130501663dd83e100da1c7c04880b10f7601643f2881f0173045c08c40b180b21f9405c87d905e202c205cc05900721f92058c7bb00da1c7c058801d016e041c37088dd012102c602c87e5007205dc3f187d90b4213a41748a9d07ce041c370806d0e3e05c407d87bb01221df434d87f7017202c44d0816b037e28e207dc1070dc213143f1405980da1c7c08386e101f6024448887d90f76244c00e83e300b21e32083c1c9020e0dc2087c3230ad1041e08387e511ca02443be869b028a053c00e815d0ea9041e0e48371020e1f64472809100da1c7c3be869b021e051c08cc1450039043e4728755103e057a084c1f70039041e0e781070b3d03ae26880ea820f2394048806d0e3e1074405841308321eec54e8117029102464728090812703a400e409181221b8439d8195015501be05583c700aa01bc04940e9807213ec14040918e760244033c32b0039016602c87bb07b607dc03387c681b712fc12440918fc61cec036871f01220adc0b08754812301b438f80910fb205c44798268812302443aa806d16261c7a048c0910fca00e447284d6812301b438f877d0d360af40f987e280db) (ReplayFast.packedGroup 6 0x82011c0230161014603181a28047008c382839f0019008e01a81190ea20af439e80230001003600680690dbe004c2cd80bb00a21672034c00d0d92046401a800106e20aec36580238122008a028c41305ea269a006c00d00be035a006c001006a014408c8069002601fc0098071001a00d2034c06900f7014c044400d801a1c1c1f18023028901a60288001023201a403d802b0e3901ee03d803480ff1c7403dc17106d501a601a800d0529014605880010232014401a875109e20f8c3a083db00d20e6c1d584f1081a12fc39e866f00be28b42c782fb0a7601fc18c8583022a070a034c74900f61c84126829b116e0704034812480f71d243a0840d097e1cf4127806f145a163c18a83190042185c199898b066a01ec035405181861d4c3828035016e2374390805107b61d24009808982ee022c1bb808880e701cc06b40c38e0a1cf433782190ea100360b8800c81230c5c0c1400d8012098c13480db0786220a000c0010e2e00343eb8091128a1eca048c091014f002c08c4091803a1d32006c00d0e9a002c006874d023e004c048409389ba136c2d3400d8a421eca000c00d018e02fc32a800102c61d32006c001001a1d3202fc24f00dd00063ea82f7025e0004399829b00be03c4189873f0ca901be03780c28003093c000876d0d16015c0538655017e238c0c6822902ba024c06582ae814f093c000876d0d16057405340018faa000406380bf0caa0b9415286d904520c4c065c2c305fd00063eb821f0002093c471805701960ba417a81f5160e197415940cb8fae047c2cd83e1002501ee03d88be8193097412d8674818b0f943c540c383ca0ab204cc6df0f1602643eb810f01d502a605486c881830aec01b408b82ee014c045408180b60202058c753103e02c2054c751015200d405b80af823202ae1f08034815309a439e866f015602a43a940ab82e21d340b381cf0aee1d041f18034815300ec01a40a783ce004409b82b28147022c1208088814304042104097820203fa00ec14300390256062801c812703d400e408f8b46112a046c5a30a5d01662e08058811716e402c40898b7a0162040c5bb00b101ee220805880f3138c02c40758a1a0162039c52700b101be176805880d30bcc02c406788860162032c52300b1018616d805880bf0bac02c405d8b8a016202dc4d300b1014e2b9805880a315d402c404d89920142025c2d1015d004612d80108093134406c403d802e08ca01bc0c1000100d60008746805f05d438d402b8b3a166c17a80c2803f2924004c2b7003a0504004401389de0162004c01f056e007417b8061001200ac1484009856e0074030801f05ee00bc07b80f300fe002402c8341002500be15b801d00c2007c17b82af0057192c02c80e9023d007e15b801d057207dc2608061005e019c39c801f006e05040158035011100ae0fb80f501e61aac03f805f03ca00aa00fc0610592007c02c403784be14f415c8ae0806b002c01e402f856e00740a082b7003a07dc15c836306da0cbc3558061068e03cc02f829100fe192c0518059032e047a016c0b3015a066a00cc035006e1d74335400b87c20006005802f00820bdc22b82f700ca01640178145049e000400c800b005a0b640718009039e09fc04581c707ca1e0c0248a5f00f20432024c00100ca0164161864b05fe088411486d3099e014a017c00105ee1c440178145009207dc19882a90c760cbc332404980321cb4005802d096205643b0867f05ee1ee447b807b1462290c50b805c805f0064396800b0e22007415b8a4902ce2b6c161867f0ec200b401786d3000201243dc81cf04fe0de458b404980320324396403182ba0512017c921058e0b140544019805a0004032805900320bac03a82550061006603280590aea00b4000825505d610243238395053e010c19d86310cca0f7c02687828017012c39682f7009200040a2800b053a09540f38260801700bc04087b905ee23dc0168a310cfe1d84258806500b2012c396857500920004005801d0f52100406e86d500b60064204866480b7180c0e4856108e605e40aa8157092a02ac03780ca8017019402c804b0e5a09540058000809702043dc802f05ee23dc02480010ec219fc14e814502ba0b8400e82c303ee2844332805f02de04e2024c02f0002019402c86d300921cb402d802d00021d8433f809312420b1c16280a900d10126369806500b2000402580490f71012e175857509de0d9c11d81d90b7a0ad4135404985ee051412a802f00ca016400087610cfe086400e803183ee002e222800a805f00b4000806500b21d8433f82f70e22020c27781450f72024c0a582a1003a01b439682eb053201d2005c2eb03ee002c508837480170bac0fb8ab90522083450887250cca06ec005808f04e100b6000806500b201240178711081e134c127855b09920b640718031005a003e0078168805f0bdc0a280490002019402c802f006300c40cb81850cca0d3c2bc83550e4900c6264857706920442017c00100921324207802f0ca60c8c0af402f80ca01642698001081e1fec01886d3098a08a402484c9009601cc288853709d215dc2cc8185005d01ce269889109361704183872c806300c404680730e490236000804909920a741a44031800200c4024407380ca016426980010092103c0c986530ab60ee403940818002)) (q (ReplayFast.packedGroup 6 0x1843dc83f703920cf40014061806200dc0328061006a24543904061800e078c066808f010e0a9c11a806a8063019400b87030e0e199c38e807b003e00c4382401f80f2018400f809e80f70194388871d00f60be4388840d126213a406d829480f7019438e80c10e0a1c442068007126213a405c406987b60212032c017023100de004803680b30fb4050404f918e01a2013c08701a20324058837d0cf60012012c0950009005e0558017004e0092025c0ad01e214c2012c04b07c2016c043824f00c20ab42ad804f03ce07a4012404b87c22c5a00bc02700ba00f41f08b17002e1b4c29f87b70cfe1d8410c83dd0f5e042403e4017957a0f8400b402b80b6019404440178e2204a4013832d002e090c02d80b509d2008c020872500ce00ac3c184c3074214d4288806100b100ae03d89430055009e01383e1018e0cb405e80db162d009e01380aa807f00fc3a9402787c2009c12f804a804f02340628027013a026401e40c589d2008c02080d91262100c39240b9819a078c06e80b8813b02d406d408d811a009e013832d013a0522046c36d011a0384062801c81c30db404682f90e210086043807f004103760148198811b021c03f85a700f6086c04640c5927a0312046c08700fe02342d340db89a2021c03f833509260202044c1b7011103660118041139d017602e803881330f9409f400185260002001c0030131035e076800081ab04cc00040d1842a0002067c1970001033614e8000800f001c000408580060212065c2510001032613a8000818f073c00040c385b2000205ec1ed000102e61368000816b0d6400040b3830a0002058c27f000102b61828000814b0604000409b851a0002026c04d0001025e0968000807300e40004093863a0002048c4a50001023e26580008113187c0004087881e0002041c599000102062bb800080ff1324000407d8afa0002012c025000101ee294800080ef252c000407586a60002037c349000101ae4b8800080ab223c000405186420002020c1ff000100b61918000804706ec000401b8916000200cc48d000100562338000801b133c000400581c60002001c4730003008c00187610001000e08f800c8003008c01a8001000a1cb2000c0230cfe00d4001800d0abe000403783dd00ea0054255801b06e21b4c5378515045e078c153819f034e0a0c43e81d709d613cc0b3802d0fed005601180750486003400183dd0f5e19fc2af800100de1edc00c801502e2200405a88dd134202cc056810500d61e0c19a8041089a0e741d180e10342056c02882d113ad0106001800d085210ac21783d1008207c200ac02300060f743d786d3162e008c01a8055002a0cd426681ee80eb008c01a871105460b5c172810a80df008c00e803480d70f94001404b811e020a020c1a1000600040ad85d703be06d2011c3e1000704640a78002802b078c03a4003801a047c337873d006a157c00080030d92005438280b70ea212ec01182430fee284c03583db06b61d2403e8077076601ec1e2806f08ee012c020407d801a157c00085870762247c2a6407b87660f141f183150ad21d02035c00d023e000401a8003002a1c140358751097602dc011824314261fe43fb87530d9219bc39e855f07f20ffc205810300de01dc1d9809b019a033c068874909a223ac1f180a50e82061c2668525066a14442aa846480ef00040b6800d083617540cd81df0a2604744cf8535010e044a037c243000212ec006811f0cde1cf401a855f08b61454537851700de0ecc11e809b0b0a033c13d80d101ca26c42d5406f8002116c0b6800d0836066c30881df0b0a078426c4023801a047c011803480d72454011c3db02f500561cf86c88007003408f866f0e7a00d400084bf002a1c1405b800302e20f8c3a887530e821fdc390823104ce1524122824702e611ec23e85df09d20c5431583db0e920ccc06f88d70bce0cd42cd8451087e01aa00ac035001a047c00a8023024204f41f183db0e821d24268833500920d84127889d04de00441da83d480a30034000819b0baa04744cf822b02250106006800108b6145428b81868043169c049841104360232006c0210082003416b83e100c20c4c085404180a20004006804100ee101c29f8171084d006e0b884bf0035014603b80410b120084006800100f61b140f180610ce204ec03781e501920974158818b00a2025a03dc407057a295c1b84077803a0082031c2d705460b9406a4041801a018c01e8021001a01741f0804080eb13340bf406980b6117c03a849a8037084c00d4063801a00f4006853f00c6008402e806900c2007c3384069800205c4010805d0671018e010806305c60032031c2a700ba0184181403d87c21ee2015c05b076a019c19a83d88047093414d826e804302ac006401f80ca0202006c14f0019006600084bb007900360068019003e010c1e3802a803f006400f801300f5007e0068023006a007c1ed80208057004c01540218e260a94078882714f5007e1ed80b90e5d0066000800d004600641e380350086018c34b87790e72005c01087390ef21a5c1af871d0012153c00f82e1161a106c16383650179018e01a801709e2046415d80ee803300d403e801915f900860a3831b0e39006600c82bb081a295c00b401986be005c14a84f109760c2c00480190a9e25242fa80770836) (q (ReplayFast.packedGroup 5 0x1c24f81e700ed001e00a8006802f009c006800b0012030c00e8029049e0014406801100ae0a6c07384e90062008c0208015000e24c403380530f210046061824f000a203401a829b0582079c0168076801b0c6c004400b804a0026004800d0016009c017801e801300340088009004e008400b8019005500860068011002e00640198739002a010a003c007004100664a28018806b001c44e4033822e0062001c1c5000500c60038074805f00cc00c402d8bde000a014c40d0031007600387528023004400bc0a70019004600886c5001a009c038852a80230034013800b0392004408c400d800e003450a401587b60062006c0070052006c0068705004e000c00a801302ee014c045807301450056003800300321b2406b80b7027a1c8406f857b01620fe40838015003a032c02a806f062a0b3c1a283af0789003601480270036031c00680130b35003600c8003000e033406381c907b60f8c3a4817b0e8206b400680170586014402380008053001c3a98705003600644a28118804f001c0a2401b87c200660038034802301c438386670e3a01b402286c4800f053c1f08b17003200440b0801900ba089c00383e1003500762bd886e8037000c369813d0e5900660a7803d00320a8c41282e505ae083a00cc01d000e0f8403087108007006c01380190006006c014802d0156007c0a280350066249a016c0c7014a22c4043807f0122020406a808302ce02cc334830d013601241dc80d3005a00bc50a8037003d00be02c80b0805b00d438286c5001600bc56c8033098a013a00dc00300360a6c13b804a8037000c00c8035014a00a400d8a61015205144a2802b8a561b7a00dc0350e0a002c00d82f880530064057401b809a0a5200cc2dd0005005e01680cf0031000e00b80030036032404380c70186034405880bb012e024c20982e68037005c001801b003f004c01c401b802e000c04380c701ae004401a8121028a00cc38280b70fee059c05880810036088c01482388023135c01c40038006007c02d8087001f030c12788e30ab6015c05f8311001e0042010c7490e5e1d94341815c803f000c00f87b900c600fa00fc003003e008401a840d0182030c49884e911c6025c0fe81e71139008600180c31141007e0128003802e01940188003004200ac39c87b91226007c530402b857a0184015866b0e461b1c01d873680570af448980608043000c0188065002e008439c87b90056045c04f87528043005c01089450e59008615e8913006a00ac04f40038062019400b800300d61ee41fb806b0f7200dc03c802100d101e606d806880d72514030c7610cfe1b4c10c87b68007) (ReplayFast.packedGroup 1 0x240008039018e009c0068011005e006c0094001804e005c017800d00160024061824f000a017c40a8057017e000c000800f00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480165 : (runProg 6 (evenMask 217) (s2480165,get4 s2480165 0) p2480165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h76 h80 h93 h94 h106 h120 h122 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480165 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1128 u94 94),Z2339,Z3489⟩,⟨Z334,(R (R Z1364 u28 28) u155 155),Z2577,(R Z3922 u106 106)⟩,⟨Z652,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2788,(R Z4016 u22 22)⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z3110 57),Z4103⟩⟩,⟨⟨(R u1 Z43 1),Z1182,(R Z2377 u106 106),Z3613⟩,⟨(R u65 Z421 65),Z1431,Z2644,(R Z3961 u22 22)⟩,⟨(R (R Z728 u16 16) u143 143),Z1751,Z2832,Z4035⟩,⟨Z919,Z2028,(R (R Z3210 u94 94) u122 122),Z4123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1235,Z2418,Z3754⟩,⟨Z472,(R (R Z1524 u22 22) u29 29),Z2663,Z3979⟩,⟨(R u80 (R u76 Z795 76) 80),Z1825,(R u57 Z2922 57),Z4067⟩,⟨Z964,(R u44 Z2130 44),(R Z3263 u125 125),Z4142⟩⟩,⟨⟨Z291,Z1305,(R u57 Z2503 57),Z3900⟩,⟨Z535,Z1586,(R u101 Z2738 101),Z3998⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),(R u60 (R u57 Z3001 57) 60),(R Z4085 u106 106)⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R u60 (R u44 Z2235 44) 60),Z3328,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1148 7),Z2346,Z3501⟩,⟨(R u80 (R u71 Z362 71) 80),Z1378,(R Z2591 u122 122),Z3926⟩,⟨(R u80 Z680 80),(R u37 (R u1 Z1672 1) 37),Z2799,Z4021⟩,⟨Z901,Z1958,Z3158,(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z68 65),Z1200,Z2382,Z3649⟩,⟨Z436,(R u93 Z1484 93),Z2648,Z3966⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z1760 u106 106),Z2850,Z4039⟩,⟨Z935,Z2052,(R (R Z3234 u64 64) u191 191),Z4129⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1250 57),Z2432,Z3813⟩,⟨Z483,Z1560,Z2676,Z3984⟩,⟨(R u80 Z799 80),Z1867,(R u57 Z2927 57),Z4071⟩,⟨Z970,(R u44 Z2175 44),Z3306,Z4147⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2523 121),Z3904⟩,⟨(R u80 (R u76 Z578 76) 80),(R u93 Z1591 93),Z2753,(R Z4003 u22 22)⟩,⟨Z866,(R u101 Z1898 101),(R u57 Z3011 57),Z4089⟩,⟨(R u93 Z1058 93),(R u37 Z2278 37),Z3382,(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),Z2351,Z3521⟩,⟨(R u80 (R u71 Z368 71) 80),Z1391,(R Z2615 u179 179),Z3930⟩,⟨(R u80 Z693 80),(R u101 (R u65 Z1703 65) 101),Z2806,(R Z4025 u106 106)⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4115 u106 106)⟩⟩,⟨⟨Z87,Z1209,Z2394,Z3666⟩,⟨Z450,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u60 Z2652 60),Z3970⟩,⟨(R u71 Z748 71),Z1773,(R Z2857 u120 120),Z4043⟩,⟨Z945,(R u57 Z2070 57),Z3244,(R Z4133 u106 106)⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z1270 121),Z2469,Z3824⟩,⟨Z509,Z1572,(R (R Z2694 u120 120) u124 124),Z3989⟩,⟨(R u80 Z804 80),(R u37 Z1873 37),(R u121 Z2937 121),(R Z4075 u120 120)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2218 u108 108),(R (R Z3316 u120 120) u124 124),Z4152⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1338 u122 122),Z2537,Z3910⟩,⟨(R (R u76 Z596 76) u108 108),Z1597,Z2764,(R Z4007 u22 22)⟩,⟨Z879,Z1905,(R u121 Z3036 121),Z4093⟩,⟨Z1103,(R u101 Z2313 101),Z3388,Z1103⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1172 71),Z2369,Z3601⟩,⟨(R u1 Z389 1),Z1422,Z2639,Z3936⟩,⟨(R u7 Z719 7),Z1729,Z2815,Z4029⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),(R (R Z3205 u122 122) u125 125),Z4119⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1220,Z2409,Z3692⟩,⟨Z460,Z1513,Z2657,Z3974⟩,⟨(R u80 Z788 80),Z1814,(R (R Z2884 u64 64) u184 184),Z4048⟩,⟨Z952,(R u121 Z2109 121),(R Z3258 u125 125),(R Z4138 u106 106)⟩⟩,⟨⟨Z284,(R u121 Z1277 121),Z2488,Z3868⟩,⟨(R u76 Z523 76),(R u93 Z1582 93),(R Z2722 u181 181),Z3993⟩,⟨(R Z833 u145 145),(R u37 Z1882 37),(R u121 Z2944 121),Z4081⟩,⟨Z1019,Z2222,Z3322,Z4157⟩⟩,⟨⟨(R u71 Z330 71),Z1355,(R (R Z2562 u58 58) u178 178),Z3918⟩,⟨(R u93 Z637 93),Z1608,(R Z2777 u22 22),(R Z4011 u22 22)⟩,⟨(R Z887 u22 22),(R u101 Z1933 101),(R u121 Z3040 121),Z4099⟩,⟨(R Z1123 u94 94),Z2329,Z3425,(R Z1123 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1135 7),Z2341,Z3491⟩,⟨(R u7 Z340 7),(R (R Z1365 u28 28) u155 155),(R Z2588 u122 122),Z3923⟩,⟨Z662,(R u80 Z1652 80),Z2796,Z4017⟩,⟨Z895,(R u101 Z1939 101),(R u57 Z3111 57),(R Z4105 u106 106)⟩⟩,⟨⟨(R u1 Z45 1),Z1189,(R Z2378 u106 106),Z3635⟩,⟨(R u65 Z422 65),(R u76 Z1432 76),Z2645,Z3962⟩,⟨(R u80 (R u71 Z733 71) 80),Z1754,Z2843,Z4036⟩,⟨Z922,Z2031,Z3211,(R Z4124 u120 120)⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z1239 57),Z2420,Z3756⟩,⟨(R u76 Z477 76),Z1553,(R u60 Z2664 60),(R Z3980 u22 22)⟩,⟨(R u80 (R u76 Z796 76) 80),Z1845,(R u57 Z2923 57),Z4068⟩,⟨Z966,Z2135,Z3293,(R Z4143 u120 120)⟩⟩,⟨⟨Z293,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2511,(R Z3901 u22 22)⟩,⟨Z538,Z1588,(R u101 Z2742 101),(R Z3999 u22 22)⟩,⟨(R u65 Z856 65),(R u101 Z1892 101),(R u60 (R u57 Z3002 57) 60),(R Z4086 u106 106)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R u60 (R u44 Z2237 44) 60),Z3353,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1149 7),Z2347,Z3505⟩,⟨(R u71 Z363 71),Z1388,(R Z2592 u122 122),Z3927⟩,⟨(R u80 Z682 80),(R u37 (R u1 Z1678 1) 37),(R Z2800 u120 120),Z4022⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),Z3166,Z4112⟩⟩,⟨⟨(R u65 Z69 65),Z1201,Z2385,Z3651⟩,⟨Z440,(R u93 Z1487 93),(R u60 Z2649 60),Z3967⟩,⟨(R u71 Z742 71),(R Z1762 u106 106),(R Z2853 u120 120),Z4040⟩,⟨Z938,Z2055,(R (R Z3235 u64 64) u191 191),Z4130⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1251 57),Z2435,Z3816⟩,⟨(R Z491 u106 106),Z1562,Z2677,Z3985⟩,⟨(R u80 (R u76 Z801 76) 80),(R Z1868 u108 108),(R u57 Z2928 57),Z4072⟩,⟨Z971,Z2183,(R (R Z3311 u120 120) u124 124),Z4148⟩⟩,⟨⟨(R u7 Z311 7),Z1328,(R u121 Z2525 121),Z3905⟩,⟨(R u76 Z580 76),(R u93 Z1592 93),Z2754,(R Z4004 u22 22)⟩,⟨Z868,(R u101 Z1899 101),(R u57 Z3012 57),Z4090⟩,⟨(R u93 Z1064 93),(R u101 Z2304 101),Z3384,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1167 71),Z2358,Z3545⟩,⟨(R u80 (R u71 Z369 71) 80),Z1392,(R Z2616 u179 179),(R Z3931 u120 120)⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1704 65) 101),Z2808,Z4026⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4116⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1210,Z2398,Z3668⟩,⟨Z457,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2653,(R Z3971 u106 106)⟩,⟨(R u71 Z751 71),Z1787,Z2863,Z4044⟩,⟨Z947,(R u57 Z2074 57),Z3245,(R Z4134 u106 106)⟩⟩,⟨⟨Z186,(R u121 Z1271 121),Z2475,Z3825⟩,⟨Z512,(R Z1577 u29 29),(R (R Z2698 u120 120) u124 124),(R Z3990 u106 106)⟩,⟨Z811,(R u37 Z1874 37),(R u121 Z2938 121),Z4077⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2219 u108 108),Z3317,Z4153⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1339 u94 94) u122 122),Z2541,Z3914⟩,⟨(R u93 Z628 93),Z1598,Z2765,(R (R Z4008 u22 22) u106 106)⟩,⟨Z880,(R u37 Z1908 37),(R u121 Z3037 121),Z4094⟩,⟨Z1108,(R u101 Z2317 101),Z3390,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1174 71),Z2370,Z3602⟩,⟨(R Z410 u137 137),(R u76 Z1423 76),Z2641,Z3937⟩,⟨(R u7 Z720 7),Z1732,Z2817,(R Z4030 u120 120)⟩,⟨Z910,Z2011,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1222,Z2411,Z3696⟩,⟨(R Z462 u12 12),Z1516,(R u60 Z2658 60),Z3975⟩,⟨(R u80 (R u76 Z790 76) 80),Z1817,(R (R Z2885 u64 64) u184 184),Z4049⟩,⟨Z954,(R Z2112 u106 106),(R Z3259 u125 125),(R Z4139 u106 106)⟩⟩,⟨⟨Z287,(R u121 (R u93 Z1279 93) 121),(R u57 Z2490 57),Z3897⟩,⟨(R u76 Z525 76),(R u93 Z1583 93),(R u101 Z2729 101),Z3994⟩,⟨(R u65 Z840 65),(R u37 Z1883 37),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4082⟩,⟨Z1020,(R u60 (R u44 Z2226 44) 60),Z3324,(R Z4158 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1358,(R (R Z2563 u58 58) u178 178),Z3919⟩,⟨(R u93 Z641 93),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2778 u22 22),(R Z4012 u22 22)⟩,⟨(R Z889 u22 22),(R u101 Z1934 101),(R u121 Z3041 121),Z4100⟩,⟨(R Z1124 u94 94),Z2332,Z3427,(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1137 7),Z2343,Z3495⟩,⟨(R u7 Z341 7),(R (R Z1366 u28 28) u155 155),(R Z2589 u122 122),Z3924⟩,⟨Z671,(R Z1654 u94 94),Z2797,Z4019⟩,⟨Z897,(R u101 Z1941 101),(R u57 Z3116 57),Z4106⟩⟩,⟨⟨(R u65 Z64 65),Z1191,(R Z2380 u106 106),Z3644⟩,⟨(R u65 Z424 65),(R u76 Z1434 76),Z2646,Z3963⟩,⟨(R u80 (R u71 Z736 71) 80),Z1757,Z2845,Z4037⟩,⟨Z926,Z2033,(R (R Z3232 u64 64) u191 191),(R Z4125 u120 120)⟩⟩,⟨⟨Z179,(R u57 Z1244 57),Z2427,Z3757⟩,⟨(R u76 Z478 76),Z1558,(R u60 Z2665 60),Z3981⟩,⟨(R u80 (R u76 Z797 76) 80),Z1847,(R u57 Z2925 57),Z4069⟩,⟨Z968,(R (R Z2142 u58 58) u170 170),Z3294,Z4145⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2516 121),(R Z3902 u22 22)⟩,⟨(R u80 (R u76 Z573 76) 80),Z1589,(R u101 Z2745 101),(R Z4000 u22 22)⟩,⟨Z859,(R u101 Z1895 101),(R u60 (R u57 Z3003 57) 60),Z4087⟩,⟨(R u93 Z1051 93),(R u60 (R u44 Z2240 44) 60),Z3359,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1161 71),Z2348,Z3506⟩,⟨(R u80 (R u71 Z365 71) 80),Z1389,(R Z2593 u122 122),Z3928⟩,⟨Z685,(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z4023⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),Z3178,Z4113⟩⟩,⟨⟨(R u65 Z70 65),Z1202,Z2388,Z3663⟩,⟨Z446,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2650,Z3968⟩,⟨(R u71 Z745 71),(R Z1763 u106 106),(R Z2855 u120 120),(R Z4041 u106 106)⟩,⟨Z940,(R Z2061 u120 120),(R (R Z3236 u64 64) u191 191),Z4131⟩⟩,⟨⟨Z183,(R u121 Z1265 121),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3820⟩,⟨Z493,Z1563,Z2683,Z3986⟩,⟨(R u80 (R u76 Z802 76) 80),(R Z1869 u108 108),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4073⟩,⟨(R (R Z992 u28 28) u148 148),Z2188,(R (R Z3312 u120 120) u124 124),(R Z4149 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1336 u94 94) u122 122),(R u121 Z2529 121),Z3906⟩,⟨(R u80 (R u76 Z584 76) 80),(R u93 Z1594 93),Z2755,(R Z4005 u22 22)⟩,⟨Z873,(R u101 Z1901 101),(R u57 Z3014 57),Z4091⟩,⟨(R u93 Z1067 93),(R u101 Z2307 101),Z3385,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1169 71),Z2359,Z3551⟩,⟨(R u71 Z370 71),Z1393,(R Z2618 u179 179),(R Z3932 u120 120)⟩,⟨Z705,Z1712,Z2811,Z4027⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4117⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1213,Z2401,Z3670⟩,⟨Z458,(R (R u93 Z1499 93) u125 125),Z2654,Z3972⟩,⟨(R u80 (R u76 Z785 76) 80),Z1799,(R (R Z2880 u64 64) u184 184),Z4045⟩,⟨Z948,(R u121 Z2102 121),Z3247,(R Z4135 u106 106)⟩⟩,⟨⟨(R u76 Z187 76),(R u121 (R u93 Z1274 93) 121),(R u80 Z2477 80),Z3854⟩,⟨(R Z515 u12 12),(R u93 Z1580 93),(R (R Z2699 u120 120) u124 124),Z3991⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),(R u121 Z2942 121),Z4078⟩,⟨Z1017,(R Z2220 u108 108),Z3319,(R Z4154 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1340 u94 94) u122 122),Z2551,Z3916⟩,⟨(R u93 Z631 93),Z1604,Z2767,(R Z4009 u22 22)⟩,⟨Z884,(R u37 Z1913 37),(R u121 Z3038 121),(R Z4095 u120 120)⟩,⟨Z1109,(R u101 Z2320 101),Z3412,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1175 71),Z2371,Z3603⟩,⟨(R u65 Z415 65),(R u76 Z1426 76),Z2642,Z3938⟩,⟨(R u7 Z722 7),Z1734,Z2824,Z4032⟩,⟨Z913,Z2025,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4121⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1232 u120 120),Z2414,Z3747⟩,⟨(R u76 Z467 76),Z1519,Z2660,(R Z3976 u120 120)⟩,⟨(R u80 (R u76 Z791 76) 80),Z1818,(R u57 Z2919 57),Z4065⟩,⟨Z958,Z2124,(R Z3260 u125 125),Z4140⟩⟩,⟨⟨Z289,(R u121 (R u93 Z1280 93) 121),(R u57 Z2493 57),Z3898⟩,⟨(R u76 Z526 76),Z1584,(R u101 Z2732 101),(R Z3995 u120 120)⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2999,Z4083⟩,⟨Z1021,(R u60 (R u44 Z2229 44) 60),Z3325,Z4160⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1362 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨(R u93 Z644 93),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2784,(R (R Z4013 u22 22) u120 120)⟩,⟨Z891,(R u101 Z1936 101),(R Z3050 u124 124),Z4101⟩,⟨(R Z1126 u94 94),Z2335,Z3430,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1139 7),Z2345,Z3500⟩,⟨(R u7 Z344 7),Z1374,Z2590,Z3925⟩,⟨(R (R Z676 u16 16) u142 142),(R u37 (R u1 Z1666 1) 37),Z2798,Z4020⟩,⟨Z899,Z1957,(R u57 Z3117 57),Z4107⟩⟩,⟨⟨(R u65 Z65 65),Z1199,(R Z2381 u106 106),Z3645⟩,⟨(R u65 Z431 65),(R u76 Z1437 76),Z2647,Z3965⟩,⟨(R u80 (R u71 Z739 71) 80),(R Z1759 u106 106),Z2847,Z4038⟩,⟨Z932,Z2050,(R (R Z3233 u64 64) u191 191),Z4128⟩⟩,⟨⟨Z180,(R u57 Z1245 57),Z2430,Z3774⟩,⟨(R u76 Z480 76),Z1559,Z2666,Z3982⟩,⟨(R u80 Z798 80),(R Z1866 u108 108),(R u57 Z2926 57),(R Z4070 u106 106)⟩,⟨Z969,Z2170,Z3300,Z4146⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2519 121),Z3903⟩,⟨(R u76 Z575 76),(R u93 Z1590 93),(R Z2748 u125 125),(R Z4002 u22 22)⟩,⟨Z864,(R u101 Z1896 101),(R u57 Z3010 57),Z4088⟩,⟨(R u93 Z1054 93),Z2276,Z3380,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1163 71),Z2349,Z3519⟩,⟨(R u71 Z366 71),Z1390,Z2594,Z3929⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z4024⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1203 u22 22),Z2392,Z3665⟩,⟨Z447,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2651,Z3969⟩,⟨(R u71 Z746 71),Z1765,(R Z2856 u120 120),Z4042⟩,⟨Z943,Z2064,Z3243,(R Z4132 u106 106)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 (R u93 Z1268 93) 121),Z2464,Z3823⟩,⟨Z505,Z1571,Z2689,Z3988⟩,⟨(R u80 (R u76 Z803 76) 80),(R Z1870 u108 108),(R u121 Z2936 121),Z4074⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2217 u108 108),(R (R Z3315 u120 120) u124 124),Z4151⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1337 u94 94) u122 122),(R u121 Z2532 121),Z3909⟩,⟨(R u76 Z586 76),(R u93 Z1595 93),Z2758,(R Z4006 u22 22)⟩,⟨Z878,(R u101 (R Z1904 u69 69) 101),(R u57 Z3015 57),Z4092⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3386,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1171 71),Z2365,Z3599⟩,⟨Z387,Z1421,(R Z2619 u179 179),Z3935⟩,⟨(R u7 Z716 7),Z1726,Z2813,Z4028⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),Z3198,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1219,Z2404,Z3690⟩,⟨Z459,Z1512,(R u60 Z2656 60),Z3973⟩,⟨(R u80 Z787 80),Z1813,(R (R Z2881 u64 64) u184 184),(R Z4046 u120 120)⟩,⟨Z950,(R u121 Z2106 121),Z3257,(R (R Z4136 u106 106) u120 120)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u121 Z1276 121),(R Z2482 u108 108),Z3866⟩,⟨(R u76 Z522 76),(R u93 Z1581 93),(R u37 Z2703 37),Z3992⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),(R u121 Z2943 121),Z4080⟩,⟨Z1018,(R Z2221 u108 108),Z3321,Z4156⟩⟩,⟨⟨(R u71 Z322 71),Z1341,Z2560,Z3917⟩,⟨(R u93 Z635 93),Z1606,Z2770,(R Z4010 u22 22)⟩,⟨(R Z885 u22 22),(R u101 Z1932 101),(R u121 Z3039 121),(R Z4096 u120 120)⟩,⟨Z1121,(R Z2325 u125 125),Z3424,Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1177,Z2375,Z3610⟩,⟨(R u65 Z418 65),(R u76 Z1428 76),Z2643,Z3960⟩,⟨(R u7 Z723 7),Z1750,Z2829,Z4033⟩,⟨Z917,Z2027,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4122⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1233 u120 120),Z2415,Z3752⟩,⟨(R u76 Z469 76),(R (R Z1521 u22 22) u29 29),(R u60 Z2662 60),Z3978⟩,⟨(R u80 Z794 80),Z1822,(R u57 Z2920 57),Z4066⟩,⟨Z961,(R u44 Z2128 44),(R Z3261 u125 125),Z4141⟩⟩,⟨⟨Z290,Z1288,(R u57 Z2497 57),Z3899⟩,⟨(R u76 Z529 76),Z1585,(R u101 Z2736 101),Z3997⟩,⟨(R u65 Z847 65),(R u101 Z1889 101),(R u60 (R u57 Z3000 57) 60),Z4084⟩,⟨Z1022,(R u60 (R u44 Z2231 44) 60),Z3327,Z4161⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1363 u28 28) u155 155),(R (R Z2567 u58 58) u178 178),(R Z3921 u106 106)⟩,⟨(R Z647 u69 69),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2786,(R Z4015 u22 22)⟩,⟨Z892,(R u101 Z1937 101),(R u57 Z3106 57),Z4102⟩,⟨(R Z1127 u94 94),Z2336,Z3488,(R Z1127 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480165 ok2480165)
