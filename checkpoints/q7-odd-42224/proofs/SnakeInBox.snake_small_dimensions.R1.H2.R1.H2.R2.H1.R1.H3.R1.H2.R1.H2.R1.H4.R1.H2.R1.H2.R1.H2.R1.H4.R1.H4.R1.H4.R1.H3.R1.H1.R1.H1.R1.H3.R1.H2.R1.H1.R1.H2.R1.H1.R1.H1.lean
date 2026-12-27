import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2455742 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220161190) (lf 1957999) (lf 9518817198302440767492)) (node (lf 12147990677) (lf 175926223028256) (lf 17114816699) (lf 12147990677)) (node (lf 8338730055520019054755) (lf 1720468) (lf 3522875) (lf 8338730055520019054755)) (node (lf 7449600047) (lf 1062975421309026468) (lf 15301927012) (lf 7449600047))) (node (node (lf 13221666949) (lf 139101174472891) (lf 62129856946225) (lf 13221666949)) (node (lf 120409073885339) (lf 1728707) (lf 1720444884832075838) (lf 120409073885339)) (node (lf 15369347237) (lf 6241869907) (lf 3211615) (lf 15369347237)) (node (lf 11879702701) (lf 7047274569) (lf 15301640216) (lf 11879702701))) (node (node (lf 1302673) (lf 9298023808194401632412) (lf 2056439) (lf 1302673)) (node (lf 2080595991) (lf 1794243) (lf 141304224555201) (lf 2080595991)) (node (lf 127005338427555) (lf 140202833862871) (lf 3359091) (lf 127005338427555)) (node (lf 3691421747) (lf 15772442795) (lf 12482838586) (lf 3691421747))) (node (node (lf 1812127763) (lf 106115691372719) (lf 16577650871) (lf 1812127763)) (node (lf 35736342732825) (lf 778319) (lf 3178785) (lf 35736342732825)) (node (lf 1053944579064422562) (lf 15369789603) (lf 3359103) (lf 1053944579064422562)) (node (lf 169328347856916) (lf 132507057873125) (lf 15435874376) (lf 169328347856916)))) (node (node (node (lf 1335443) (lf 9076653868811560468630) (lf 132507192090855) (lf 1335443)) (node (lf 118209782145171) (lf 141300197744829) (lf 2072701) (lf 118209782145171)) (node (lf 29140078338053) (lf 122609976533143) (lf 3440961) (lf 29140078338053)) (node (lf 12819226795) (lf 13208337187768711561254) (lf 11543085080) (lf 12819226795))) (node (node (lf 581639) (lf 139100906021037) (lf 13577312604388730732592) (lf 581639)) (node (lf 1286173) (lf 15369609413) (lf 9445881521099734106334) (lf 1286173)) (node (lf 99517413499013) (lf 16846119067) (lf 3342687) (lf 99517413499013)) (node (lf 132504104607919) (lf 132506789404901) (lf 17046683672) (lf 132504104607919))) (node (node (lf 927837191354318982) (lf 69823350956091) (lf 2056419) (lf 927837191354318982)) (node (lf 10805829787) (lf 7315529805) (lf 3227907) (lf 10805829787)) (node (lf 127555161342116) (lf 1843297) (lf 3408249) (lf 127555161342116)) (node (lf 3959873587) (lf 68727060930667) (lf 1597512) (lf 3959873587))) (node (node (lf 10403111059) (lf 105015911309487) (lf 8389615723) (lf 10403111059)) (node (lf 106113677910173) (lf 1827023) (lf 3178801) (lf 106113677910173)) (node (lf 130303739076749) (lf 8634112179769926238370) (lf 3539327) (lf 130303739076749)) (node (lf 103366241173668) (lf 139104127639725) (lf 15302516836) (lf 103366241173668)))) (node (node (node (lf 2483200005) (lf 9224227824150620029098) (lf 132507192058031) (lf 2483200005)) (node (lf 963870386419851398) (lf 9445602264933595480224) (lf 139105067180221) (lf 963870386419851398)) (node (lf 11611185315) (lf 1108003719927611542) (lf 3211591) (lf 11611185315)) (node (lf 1450033) (lf 9076870068535266394278) (lf 12885426200) (lf 1450033))) (node (node (lf 1630343) (lf 139101174472885) (lf 8892402629997261095088) (lf 1630343)) (node (lf 846764701413228692) (lf 1630279) (lf 9445881518900173848766) (lf 846764701413228692)) (node (lf 10846928735012479320070) (lf 68725718491165) (lf 3359079) (lf 10846928735012479320070)) (node (lf 106114751766673) (lf 1925227) (lf 11543314476) (lf 106114751766673))) (node (node (lf 14026940557) (lf 69823350956079) (lf 1859763) (lf 14026940557)) (node (lf 10671579287) (lf 14027432133) (lf 3416479) (lf 10671579287)) (node (lf 127555161325704) (lf 123709957996704) (lf 3539321) (lf 127555161325704)) (node (lf 12148170899) (lf 68727060930661) (lf 15302418532) (lf 12148170899))) (node (node (lf 29138736029715) (lf 140200551866527) (lf 8523833435) (lf 29138736029715)) (node (lf 123705863938193) (lf 132506252353681) (lf 3473717) (lf 123705863938193)) (node (lf 8707709974640019669132) (lf 59930162274341) (lf 12214255623) (lf 8707709974640019669132)) (node (lf 103366241058964) (lf 139104396091597) (lf 131956697071716) (lf 103366241058964)))) (node (node (node (lf 11074084997) (lf 9224227823600260169882) (lf 9372026984762365821102) (lf 11074084997)) (node (lf 10404368998033204142098) (lf 581699) (lf 139105000063164) (lf 10404368998033204142098)) (node (lf 125905692565667) (lf 794697) (lf 3260747) (lf 125905692565667)) (node (lf 62126769446957) (lf 1908841) (lf 647192) (lf 62126769446957))) (node (node (lf 95118293049477) (lf 103915996946589) (lf 1007715) (lf 95118293049477)) (node (lf 2214846491) (lf 12175328519692063703106) (lf 141304358904033) (lf 2214846491)) (node (lf 12282355879) (lf 69825364418591) (lf 3408241) (lf 12282355879)) (node (lf 16174817457) (lf 15906726115) (lf 12214403126) (lf 16174817457))) (node (node (lf 11879587985) (lf 69823216705567) (lf 17114783959) (lf 11879587985)) (node (lf 14966579351) (lf 15906480269) (lf 3211535) (lf 14966579351)) (node (lf 129204227498147) (lf 6913040483) (lf 3391869) (lf 129204227498147)) (node (lf 12550824099) (lf 62129722466349) (lf 1695816) (lf 12550824099))) (node (node (lf 29139004465157) (lf 9371810785588751483038) (lf 16980599003) (lf 29139004465157)) (node (lf 2617548835) (lf 1728659) (lf 3424567) (lf 2617548835)) (node (lf 7449485359) (lf 13134568224772871192612) (lf 1105992) (lf 7449485359)) (node (lf 1396146124410372118) (lf 139104127590573) (lf 1396146124410372118) (lf 1396146124410372118))))) (node (node (node (node (lf 1335429) (lf 1107989974220161174) (lf 62129856929895) (lf 1335429)) (node (lf 12147925125) (lf 175926222913568) (lf 16846250171) (lf 12147925125)) (node (lf 1351717) (lf 14094467220) (lf 3350935) (lf 1351717)) (node (lf 11879702699) (lf 1892455) (lf 16107233392) (lf 11879702699))) (node (node (lf 13221798021) (lf 103916399665325) (lf 62129722695729) (lf 13221798021)) (node (lf 120409073868947) (lf 1859779) (lf 1720444884831944766) (lf 120409073868947)) (node (lf 12148056197) (lf 6241869851) (lf 3244383) (lf 12148056197)) (node (lf 132503030849709) (lf 7584161893) (lf 15435874328) (lf 132503030849709))) (node (node (lf 1433745) (lf 1564735) (lf 2023651) (lf 1433745)) (node (lf 6375596059) (lf 1925315) (lf 141303419248833) (lf 6375596059)) (node (lf 127005875298467) (lf 123710025162911) (lf 3391859) (lf 127005875298467)) (node (lf 3959857203) (lf 16846250155) (lf 138550948364346) (lf 3959857203))) (node (node (lf 10134659219) (lf 106115691372703) (lf 3080296) (lf 10134659219)) (node (lf 35736342732817) (lf 909391) (lf 3178789) (lf 35736342732817)) (node (lf 1417261) (lf 15772475619) (lf 3383707) (lf 1417261)) (node (lf 1387137825643986964) (lf 139104396091627) (lf 16107044936) (lf 1387137825643986964)))) (node (node (node (lf 1597587) (lf 11585104751532957909034) (lf 140203907735787) (lf 1597587)) (node (lf 118209782210711) (lf 869299194305052832) (lf 208915598884972) (lf 118209782210711)) (node (lf 55528894341157) (lf 1108007568553951430) (lf 3522881) (lf 55528894341157)) (node (lf 12819226791) (lf 128108608413863) (lf 12080021528) (lf 12819226791))) (node (node (lf 1122439) (lf 139100906021021) (lf 141303419363565) (lf 1122439)) (node (lf 18143888236565) (lf 13758931077) (lf 9445881521099734106302) (lf 18143888236565)) (node (lf 125905692565637) (lf 1126021967331868826) (lf 3391845) (lf 125905692565637)) (node (lf 12953460909) (lf 15638257893) (lf 100066027552796) (lf 12953460909))) (node (node (lf 3288604689) (lf 35738356211759) (lf 2056403) (lf 3288604689)) (node (lf 10805829783) (lf 6241755205) (lf 3252619) (lf 10805829783)) (node (lf 1044931881714614408) (lf 6510321697) (lf 3424633) (lf 1044931881714614408)) (node (lf 12282405043) (lf 62129722712109) (lf 14362001475) (lf 12282405043))) (node (node (lf 12013723795) (lf 105015911309471) (lf 8389615707) (lf 12013723795)) (node (lf 123705863954589) (lf 1958095) (lf 3375413) (lf 123705863954589)) (node (lf 6936768500368374268044) (lf 1876069) (lf 196615) (lf 6936768500368374268044)) (node (lf 103366241173652) (lf 139104396091621) (lf 16107823216) (lf 103366241173652)))) (node (node (node (lf 4630683653) (lf 9224227824150620029082) (lf 140203907735727) (lf 4630683653)) (node (lf 1677910037) (lf 1153027620231053472) (lf 140754468946156) (lf 1677910037)) (node (lf 12148056227) (lf 1108007568553853078) (lf 3227975) (lf 12148056227)) (node (lf 35737416622125) (lf 8781695141208057757862) (lf 548888) (lf 35737416622125))) (node (node (lf 79174032212100) (lf 106115557073053) (lf 9445818464107209818288) (lf 79174032212100)) (node (lf 846764701413228684) (lf 98530627489893313900199942) (lf 9408965512754617893054) (lf 846764701413228684)) (node (lf 10847144907794593103878) (lf 12839366271999406604316) (lf 3309933) (lf 10847144907794593103878)) (node (lf 132504104607917) (lf 7449976939) (lf 12080185396) (lf 132504104607917))) (node (node (lf 10805715081) (lf 69823350956063) (lf 1728691) (lf 10805715081)) (node (lf 12819095707) (lf 15906513101) (lf 3449251) (lf 12819095707)) (node (lf 96218878664867) (lf 140752589668512) (lf 3187075) (lf 96218878664867)) (node (lf 12550856883) (lf 62129722662957) (lf 16107724912) (lf 12550856883))) (node (node (lf 29139004465171) (lf 140200551833775) (lf 8523833403) (lf 29139004465171)) (node (lf 123708011454621) (lf 1080978823360118928) (lf 3522869) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 13134568226422340206660) (lf 12483354682) (lf 8707709976289488437388)) (node (lf 1499191) (lf 139104396091565) (lf 138554572243056) (lf 1499191)))) (node (node (node (lf 13221568645) (lf 106115557187765) (lf 9372022478413690945710) (lf 13221568645)) (node (lf 102815008792731) (lf 811075) (lf 140754468831420) (lf 102815008792731)) (node (lf 125906229436579) (lf 794649) (lf 3293515) (lf 125906229436579)) (node (lf 62125695672337) (lf 62129454243941) (lf 1695768) (lf 62125695672337))) (node (node (lf 112711552966797) (lf 139100905971885) (lf 1007667) (lf 112711552966797)) (node (lf 2214846487) (lf 1679555) (lf 141304358772929) (lf 2214846487)) (node (lf 15503581351) (lf 105784551419033653416149022) (lf 3441009) (lf 15503581351)) (node (lf 16174686353) (lf 16846266603) (lf 123157516910646) (lf 16174686353))) (node (node (lf 14027071633) (lf 106115691405495) (lf 17114783927) (lf 14027071633)) (node (lf 1318945) (lf 1062963875027648652) (lf 3244303) (lf 1318945)) (node (lf 129205167038635) (lf 7181492323) (lf 3416479) (lf 129205167038635)) (node (lf 12550824083) (lf 68726792429645) (lf 14362001480) (lf 12550824083))) (node (node (lf 10537312403) (lf 9371810785588483047582) (lf 16980598971) (lf 10537312403)) (node (lf 2886000675) (lf 14430134419) (lf 3522871) (lf 2886000675)) (node (lf 3154468903) (lf 1062977070778040516) (lf 1695879) (lf 3154468903)) (node (lf 1396149973036613654) (lf 139104127393965) (lf 1396149973036613654) (lf 1396149973036613654))))) (node (node (node (node (lf 1597573) (lf 1107986125593821334) (lf 69826572574823) (lf 1597573)) (node (lf 810733704834072708) (lf 106115691421873) (lf 16846119099) (lf 810733704834072708)) (node (lf 29140078338083) (lf 1605780) (lf 3375425) (lf 29140078338083)) (node (lf 12819243183) (lf 61029942616103) (lf 16912539772) (lf 12819243183))) (node (node (lf 188423) (lf 139100906021045) (lf 13577312605488510992432) (lf 188423)) (node (lf 981871590655615122) (lf 1613893) (lf 1720444884026638398) (lf 981871590655615122)) (node (lf 15369412773) (lf 14967070875) (lf 3277151) (lf 15369412773)) (node (lf 12953460911) (lf 7047258185) (lf 16107044888) (lf 12953460911))) (node (node (lf 1302663) (lf 35738356244535) (lf 2023635) (lf 1302663)) (node (lf 6375596055) (lf 1053962173398220994) (lf 3162371) (lf 6375596055)) (node (lf 127005875364007) (lf 140202833862815) (lf 3252619) (lf 127005875364007)) (node (lf 3557187619) (lf 9224444023324234498218) (lf 12885491776) (lf 3557187619))) (node (node (lf 10403094675) (lf 140200686117039) (lf 2056315) (lf 10403094675)) (node (lf 35736342700049) (lf 1712335) (lf 3211559) (lf 35736342700049)) (node (lf 59926672416811) (lf 15504007331) (lf 3408255) (lf 59926672416811)) (node (lf 169328347742228) (lf 139104127639781) (lf 16912449608) (lf 169328347742228)))) (node (node (node (lf 1597603) (lf 11585104751532957909018) (lf 132507192090799) (lf 1597603)) (node (lf 819742003734659206) (lf 1153027620231151792) (lf 208915598884956) (lf 819742003734659206)) (node (lf 55528894275589) (lf 999917328870719638) (lf 3547567) (lf 55528894275589)) (node (lf 16040452263) (lf 131407143297191) (lf 12214255640) (lf 16040452263))) (node (node (lf 1237127) (lf 106115557138605) (lf 132507192107217) (lf 1237127)) (node (lf 103914654638235) (lf 15369543813) (lf 9445881521099733975230) (lf 103914654638235)) (node (lf 8412526040113556504708) (lf 68725718605853) (lf 3424613) (lf 8412526040113556504708)) (node (lf 11879686289) (lf 16175145191) (lf 10469572636) (lf 11879686289))) (node (node (lf 5436088337) (lf 35738356211743) (lf 2056371) (lf 5436088337)) (node (lf 12819112095) (lf 7315497029) (lf 3285391) (lf 12819112095)) (node (lf 127554490237064) (lf 53332555735073) (lf 3449251) (lf 127554490237064)) (node (lf 12550840499) (lf 68726792478821) (lf 14362894422) (lf 12550840499))) (node (node (lf 12013756563) (lf 140200551866551) (lf 8389615675) (lf 12013756563)) (node (lf 123708011454623) (lf 62127843385361) (lf 3391797) (lf 123708011454623)) (node (lf 8707709976289488486564) (lf 59930162520101) (lf 1105944) (lf 8707709976289488486564)) (node (lf 99517749035156) (lf 132507057823949) (lf 126458199326806) (lf 99517749035156)))) (node (node (node (lf 4630814725) (lf 9224227824150619963546) (lf 140203773485287) (lf 4630814725)) (node (lf 2214797335) (lf 1153027620096835744) (lf 1153060609606910140) (lf 2214797335)) (node (lf 15369281699) (lf 712777) (lf 3195211) (lf 15369281699)) (node (lf 62126769446959) (lf 9076843046387410583718) (lf 1597464) (lf 62126769446959))) (node (node (lf 95118293082253) (lf 139101174472877) (lf 9445818464106941382832) (lf 95118293082253)) (node (lf 846763051944411276) (lf 963883583311200390) (lf 141304359002353) (lf 846763051944411276)) (node (lf 12282290339) (lf 1826911) (lf 3211631) (lf 12282290339)) (node (lf 132503030833297) (lf 7315742763) (lf 102266795671606) (lf 132503030833297))) (node (node (lf 11879456905) (lf 69823216705591) (lf 1126035161941164210) (lf 11879456905)) (node (lf 14966579355) (lf 15906480325) (lf 3547567) (lf 14966579355)) (node (lf 102816082665643) (lf 1153045214564843680) (lf 3219847) (lf 102816082665643)) (node (lf 12282388643) (lf 68727060930637) (lf 16913031292) (lf 12282388643))) (node (node (lf 29139004497941) (lf 140200551833759) (lf 17114833147) (lf 29139004497941)) (node (lf 123708011454609) (lf 1761491) (lf 3359031) (lf 123708011454609)) (node (lf 3288719403) (lf 13134568226422340206628) (lf 1597575) (lf 3288719403)) (node (lf 1396149973036711974) (lf 132507057627309) (lf 1396149973036711974) (lf 1396149973036711974)))) (node (node (node (lf 13221601413) (lf 106115557187757) (lf 1974385) (lf 13221601413)) (node (lf 102814874558611) (lf 1614019) (lf 2089087) (lf 102814874558611)) (node (lf 12148121765) (lf 598041) (lf 3342667) (lf 12148121765)) (node (lf 62126769446929) (lf 7047274597) (lf 14362001432) (lf 62126769446929))) (node (node (lf 918820095555379332) (lf 139100905971869) (lf 811059) (lf 918820095555379332)) (node (lf 4228128799) (lf 1794253) (lf 141304224686305) (lf 4228128799)) (node (lf 15503646887) (lf 123710025195735) (lf 3457393) (lf 15503646887)) (node (lf 132504104607889) (lf 15906726059) (lf 131953610063926) (lf 132504104607889))) (node (node (lf 1543675923) (lf 106115691405487) (lf 16577781975) (lf 1543675923)) (node (lf 35736342749213) (lf 663631) (lf 3326223) (lf 35736342749213)) (node (lf 1053937981860438178) (lf 15504023779) (lf 3441021) (lf 1053937981860438178)) (node (lf 1482805) (lf 68726792429613) (lf 15033172040) (lf 1482805))) (node (node (lf 12147925139) (lf 1581121) (lf 17114816747) (lf 12147925139)) (node (lf 11476983971) (lf 14698569875) (lf 3359035) (lf 11476983971)) (node (lf 7449468971) (lf 1062977070778040484) (lf 14362001415) (lf 7449468971)) (node (lf 105015642742935) (lf 8855504637150434525356) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1335431) (lf 1107989974220062870) (lf 110620845065368920025317422) (lf 1335431)) (node (lf 1237015) (lf 106115691421857) (lf 9372081034554964132026) (lf 1237015)) (node (lf 55528894275619) (lf 1761367) (lf 3408193) (lf 55528894275619)) (node (lf 11745452199) (lf 13208364209916567371846) (lf 10469212184) (lf 11745452199))) (node (node (lf 319495) (lf 103916399599773) (lf 13577312605488242360368) (lf 319495)) (node (lf 981886983952621714) (lf 11953832472922519257092) (lf 141304358985919) (lf 981886983952621714)) (node (lf 15369281669) (lf 14698569883) (lf 3318163) (lf 15369281669)) (node (lf 16174686383) (lf 7584161865) (lf 16912449560) (lf 16174686383))) (node (node (lf 1695903) (lf 35738356244511) (lf 2023603) (lf 1695903)) (node (lf 6375858207) (lf 6241787981) (lf 3195139) (lf 6375858207)) (node (lf 96768164659336) (lf 9371950412022486253726) (lf 3375481) (lf 96768164659336)) (node (lf 3557187603) (lf 1941613) (lf 589891) (lf 3557187603))) (node (node (lf 12013707411) (lf 140200686117023) (lf 8523849851) (lf 12013707411)) (node (lf 87046200935750735069642768) (lf 1695943) (lf 3227943) (lf 87046200935750735069642768)) (node (lf 97318390292645) (lf 15772442787) (lf 3441023) (lf 97318390292645)) (node (lf 103915996881045) (lf 130307900350637) (lf 17046683720) (lf 103915996881045)))) (node (node (node (lf 873787397950718084) (lf 7010609527555859234970) (lf 140203907735783) (lf 873787397950718084)) (node (lf 963857191810515078) (lf 1153027620231151776) (lf 208915598770268) (lf 963857191810515078)) (node (lf 10773348923200854310916) (lf 1108007568553951382) (lf 3178821) (lf 10773348923200854310916)) (node (lf 16040583343) (lf 9076870068535266394310) (lf 12482723864) (lf 16040583343))) (node (node (lf 1368199) (lf 106115557138589) (lf 9445818464107210014896) (lf 1368199)) (node (lf 103914654638229) (lf 1026932878448541828) (lf 9445881521099197104318) (lf 103914654638229)) (node (lf 1368103) (lf 68725987057693) (lf 3457381) (lf 1368103)) (node (lf 16174686381) (lf 16175145189) (lf 13087637548) (lf 16174686381))) (node (node (lf 10805715085) (lf 69823350956087) (lf 1859795) (lf 10805715085)) (node (lf 14966595743) (lf 7315628109) (lf 3350935) (lf 14966595743)) (node (lf 127555161342088) (lf 140752589668560) (lf 3473785) (lf 127555161342088)) (node (lf 12148170915) (lf 68726792478765) (lf 15301640259) (lf 12148170915))) (node (node (lf 1220629) (lf 140200551866543) (lf 8523833451) (lf 1220629)) (node (lf 106113677893777) (lf 132506252353741) (lf 3424565) (lf 106113677893777)) (node (lf 8707655931444491223180) (lf 59930430971941) (lf 11543830572) (lf 8707655931444491223180)) (node (lf 846776247694688404) (lf 132507057823917) (lf 138552827412566) (lf 846776247694688404)))) (node (node (node (lf 10000343173) (lf 9224218816401005428890) (lf 140203773452463) (lf 10000343173)) (node (lf 2214797333) (lf 565315) (lf 140754468946108) (lf 2214797333)) (node (lf 99517413499043) (lf 712729) (lf 3244363) (lf 99517413499043)) (node (lf 35737416605713) (lf 9076870068535266164902) (lf 589848) (lf 35737416605713))) (node (node (lf 112711552868493) (lf 139101174472861) (lf 9445818463007429755056) (lf 112711552868493)) (node (lf 846764701413179532) (lf 1035941177349128326) (lf 141304359002337) (lf 846764701413179532)) (node (lf 15503515811) (lf 69825364451415) (lf 3375473) (lf 15503515811)) (node (lf 12953460881) (lf 16040960235) (lf 105565330604086) (lf 12953460881))) (node (node (lf 14026940553) (lf 69823216705583) (lf 17114783975) (lf 14026940553)) (node (lf 12819095703) (lf 13758931085) (lf 3162383) (lf 12819095703)) (node (lf 102815948431523) (lf 140752589553824) (lf 3375485) (lf 102815948431523)) (node (lf 12282388627) (lf 68727060930605) (lf 647240) (lf 12282388627))) (node (node (lf 29138736029701) (lf 7084410014100092207262) (lf 16980599019) (lf 29138736029701)) (node (lf 864779649745649808) (lf 1794259) (lf 3408183) (lf 864779649745649808)) (node (lf 3288719399) (lf 13134550210374361710628) (lf 589831) (lf 3288719399)) (node (lf 1396149973036711958) (lf 139104127590605) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 11074183301) (lf 106115557187741) (lf 62129856946281) (lf 11074183301)) (node (lf 120407060603027) (lf 1630403) (lf 1720444884832075870) (lf 120407060603027)) (node (lf 11611185285) (lf 6376104027) (lf 3277149) (lf 11611185285)) (node (lf 11216124826914795126800) (lf 7584161895) (lf 15033171992) (lf 11216124826914795126800))) (node (node (lf 9961593105864873607174) (lf 139100905906333) (lf 1666398938913718322) (lf 9961593105864873607174)) (node (lf 6375612447) (lf 1925325) (lf 141304224686273) (lf 6375612447)) (node (lf 100617059360931) (lf 140202833862875) (lf 3482023) (lf 100617059360931)) (node (lf 1466419) (lf 16846282987) (lf 13087752250) (lf 1466419))) (node (node (lf 5570207763) (lf 106115691405471) (lf 16577781943) (lf 5570207763)) (node (lf 35736342749209) (lf 647239) (lf 3326235) (lf 35736342749209)) (node (lf 1053944579064430763) (lf 15772459235) (lf 3539325) (lf 1053944579064430763)) (node (lf 169328347856932) (lf 110016382146554406048989228) (lf 15301640264) (lf 169328347856932))) (node (node (lf 10537312389) (lf 175926223028272) (lf 17114816731) (lf 10537312389)) (node (lf 15235113123) (lf 1720516) (lf 3440955) (lf 15235113123)) (node (lf 7449468967) (lf 1044961022799544484) (lf 14362402902) (lf 7449468967)) (node (lf 855784546461073558) (lf 9298240007368015970476) (lf 855784546461073558) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p2455742 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137e2f885e907e2003400284de8adf166c23b84790add17460e1820c8b9b072c0f542a385420a8c22a43f987f212622e4c249094516ee19a85af880a127a29bc5370849167e23b83e50931165612486a08b0b186412486450501160e32684248b0311cc2bd457f839607a227dc473049209fc27d857b880a128226fc00b09bd15d60e7811703d10c3619a82b1061915be006800b0a0514a6113803502d5133e0ca83c90c7902fe23385470aa2152431b86070ab21adc140827f091a02fc18f82a70096133c294456382ae1384006455b8b760c6c2c644f783820e5c0f085fb09ed1556242832a8a8b16e418e858c89bb137418a831d0b39150e29f859f063a177229fc31b06330c642cb453d861a0c3c22e82b68a4f0d7c22a451b83b607641604513838a071c26444e385aa0c0a221c1d9042d0e5e0e081f6872707040fa426b8726110c1cb40a381460b02087c4c50992138c28b83db021d011e113826a808b0114023400f8b06003a286c5850a35140e2b6851289cf15fc28644df8b02140a173c56f09cd0b7e2bc84de858b15ec162429f80620a7a15ac2e705690ade17382b680530b7c14c8028858b15d4162400d801a0b12002c0050589002e00582c4801f174c007451b8baa003a289c595001d14362e6800e8a07174400744e78b5e003a26fc5c9001d0b06160800e853f0a7c00742a18542003a15dc2bb001d0a7614e800e85470a8c00744db8a06137a15cc527057110fe2a284e68833151428944078aaa19ea000c55500010cee2ad833a86d314fc29e433b8a8610fa15cc51b057100fe26d803e84d7074c13542e385c6101a023c0470ccd0bce1ce86868567072433f4131804e04c2099c02702650a9e170833a80670a5c153402980520aca015c02b00650b9617282f2811f00b4047408d805a0232048c02d01210abe14e82ae85d70bac20c434785460da2174c2e9068d0ad614f82b488370bac20d42b7853e0ada263c02b0d6505b601686308003131c000415982b205b2280c50d0a0113f62b184fc8aa701643284541835a19c229ac43d06e906d62b18540834706d40d180488a2b055c10844e18906084226bc1ad0091101e15c84070a2a155429a43398c6e151a101c4610116080a19bc339066e18f2189c03f09ae154c270430d861a1114189421588ce1232107c215089a083a00dc01b06fd1afe09c820089df119c277464f84c60984024454d843e16aa258c1b70c9d09d61398275009112be2588441095d13be277854d09191af60438335061d18d619a84ef0c6a127a35dc11102ae05aa35cc15702011ade23384a2898b154c26280008d6b11041f884928d67014c00b80328a3b147415c46b1839a088c0f741f9838207e2357c07503c11ab60e081de8c7704d431d46ab85aa0bfa354c4750bcf16a418e85e689b3136401f40d588960c02053c0d5014d1a9e09281e88d4b0ea41be46a38112081228bc51705711a8607082808d3f04841be451f826a080228cc51f099b0ae42668518825f04bc1c44161830e03f40b0469d8872122a34dc5fd03bd190e10d86428d330aa417f46978462125a34ac127055a0dfa2d6c5ad063a161a349c40906c60e3a348c24f04fd1a3e30d86848d1b0bdc17f468b822a0df20d3c1a7009106a60de81a900911a260e181de8d0f0d641ba468588ce122a2a6c54d0ab91a0e21d84a28d03182c0ef467f84aa07da33cc43b091909ae33c8049013609ac109467982aa19e233ec36106f919ee28a82b88cf309a4108467784de09c4024467582ae085a339c2f50601097e12e825e8ccf03241098217019a199a338c1a1009119be22783008cdb08dc24b466b84ca099c024466982ae05b2333c1890091199625f83f3046a126a331c11703dd198632281e48cbf0fac1be465d85aa124a32dc4750925194e23383dd0915134626886528cb3142c141465788da123232ac13503aa0812329c359073a0dda223c60b06ed097e12f8048840f111c1034651830a0334024414f834a04e40a7464f834a0122326c5390a57156c295464b822607a2320c2f70601134629584d10a92190230ec459061d142e285861d08c519261d184628c4b18942954647835604740a346458bf6141a321c1cd03d119061ce84628c7318e42d945bf873e118a296c54d0a5915ce2df8573001d18fe0dc842e8c7b00fc15c84d90aaa145231dc201040a035c0474639824a177a316c2f5062114de31b85368ac3074403e81ea89f718b42b044d589aa13ea31bc5630ac118d62a685668c6711ec22a454b8a9a152a318c0d100d20232317c2f5061d13e62a684f88c5b158c28244f389aa13ca315c2f5061518a61e3848a8a83150421f4627810207ba26ec597062e176a267c03f099e1372276c4ed0c4b13442a484628c47042c0ef46218372052230fc54708c5187626a85508c37134c2ae46198386078230bc2810c2b141c2acc55b0ab1184e09281ec8a63158c29846118a0a13d62b184f48c1f152c2a685088997000401f84c70aaa1362264c00109961322306c3750c1713c4297c53f0a5d18260e081e08c0f1354285460580020ae426485450a2d134e26984ee8c0711b424546018916118c2ffc5590ab615222fec5490bf7156c27644e9835e10ba0cfc03f033e135c2a984e88bf304740f445f7875a04f40a742c38586003a2fac19904fd) (ReplayFast.packedGroup 6 0xc0215bc4f50c6e0adc1cb44538bd2128a0adc047044e114c22582f705f20a8410882ab02b60012069c21101a6085a37bc2d507f91bd61b2863383b218ca2f5c4f50c6e07dc2f486b681a7034c052409d83b602742f5800a8cd3045c334401d803a0aba379c04d01cd0e6e202839a8c1b10ec21c860c859b0b3401946458c8a1af2378c111028e06840d6804885c30b842d746e588e61722307c47b0dc90fe611483f8892b11ec24a42e38c1e0b8c24f46458c8a1a22134c45f028a09a410446ef827a072c1b2811306251bb604086728dd701f404182a28dd3001400686e8870311f423f800c82570ab4095838089d30eb427446e98016140a373c24b032a09fa372c22909290ece29386de82f30ecc0bc46e3863a178a370c31d0b8917c618e85e4861b021c18641a587560d7434a81a508a9075e0eb85f1074a178a0ebc3a70746177a0d2c13d03ae069217ec6df06fd075e0eb82fc89cf0014005800d09cd1b7e15682a9058a002c006829c8dbb0d8422a46db80c6021236cc00d05bd1b5e35484968dab0d74090837e80db01b41954529889e0f1c1be43c387860402258c5290961189e2948626808f14a4023414d8a5205320d3c529034d00162948004801714a4005400d8a520032327c5290c9d09d629482748cef14a433b466b8a5219aa0d1c529034506a629481a884bf14a412f40498a520122306c60d03bd0aae03f82ab06091a1e34383788da7041c08741278756049a364c22b02d11b1617f80210601147617f83010cba1472093c35d024e1a5402a44ef89de077a35ec24905011ae611484988d63091413f468187461a02357c3d10916132e2ae854b0c9103e607c84ca8d370f54198848e8d030f4405041ff87ae122a034c20100d207fa0c3c125030d17562ea84628ceb0474358462187ba180230ac11d03e1176636285168b3711843154583832e18f22b1c1c1049e07d22a9c3af024a18822a0c4f30d1114a629485d885e7042c1ce82f28a530c742cd42f38c4a0bca26bc54b08c50e6e0cc839a88870dd4085868087370f4c1ba839b0b050f1613f86150ca50ade35e84a284f704dc2b1418b88c6070434d40a18d92118a023c157000e000c0508227008e0adc107803b0136001c2a086ba82d311ec24b4047800e011c2948553030a05a406984d682d3089c059404782ae001c00180a1044e076401d8035001a097c33b83670886120c069804704f6062c0c78169078914a60ab80070006028411381d902221aec294803b001a0d9c221818b01a60122313c3fb07d2003228dc1170c4d028611380a1090a146c33a46a5886a0b4c217439589a60e52347c68f03c90a2e0dc828a8c1f128c0c0849e8ab706e4307829501e6156a307c4c30ab5110e241844289c30f841be43bd877a1382189c0d7040204040c4827881cf0c4c073456383b20d9408886b8899f0bd404683008717001c1c54337833a133a170c2e1066d0fbe1d483ee80670a5c019438b8012183a15bc1d90ac5049e1d58126840b001c102420783861aba08cc3e7023101161ae86a480830104022415988c2081a017c02f071500c601882b6823304640ac45eb82b6085a17dc13d08be069212dc25b03a60802034c46100d1080e04482fb061d06961d585ea829f053c09c81a5040600640a442b580620ad2101c0430056053a0a6c64f0406012202ac055005605321bac10b07a60dd2368c6730a3a0bfa31dc365026e0e42102c0090c7502d6113809d0169035e10280d704011b3e17c86cd08a607b2366c11302460a8231dc1d50c75147e0ea851e811f0f5c342406980d2023a325c1cf0c951a8e18082ff00fa0a721cac55d0ca50dd61ac839b06e9023e068808e87170e2c15b42fd83aa0a7a02ac14900aa0532103c1d70d45049e1ae8127022a0a7c1ca41ff840e07fa0c5c18903160402032c2fd00ca0caa313c2390c4d1b2e23483cd09151b1e0378687854a0c1233dc4570d8d143e1968686899307940ef807300f210ec0e286790992122c19683310cf5131608583dd03be10ec2454033898a143c01946c98bfe1a12363c41704ca12aa223c30105fe01bc152844703c910fe21f803e8d8b01cc26446c3827a117c100437783be10f41bb469f820e13221f7c35d07de1a7a360c5c1063a163a1e7c469079e122a359c04300551a8633381e08a6f15ec20285368d0f11ac246467f88720dca289c1e503be01dc28945358a6a077a33dc3cd0a2d19c61e48670899f0654267863d0ce311a4245401f802e007c0a6466780de0c0232fc685049e185a328c22d0afd0236188830b01b2018c04646318af610e41c3446f88de18c2326c2f505fd18c6238863c8c370f4c21241b7836e0a52174c0cf05d115ce03e80830ae5183e0e7863a8bd70d741ca45e9810e0cd429e451588a60c020c3c3af0cbd03f60c380fc83c704340f141bb83b2145207ec0fd02b9069e0dd81a68bbb070412781f68a67032c04644ed89da078228ec021055d14660ea81d70539136e1b4842887bf122c30d81de836706cc11682948133082c10683b50132136c28e4247839607b205cc247050202e4106417982f20b8a0a1c45f06ca050c1c842b987be0ae429943338a320cca2eac60f04fd0396072803e8ba7037c140456f88f211dc2cd80050add137e1f58492801f137c1f583f70bd60034002800b001d)) (q (ReplayFast.packedGroup 6 0x122c167833306da0c840da40a7864a029a043c0870b450dd6373869b066e093438743378ce2143c34d863d066e17721a4c0630a650c0e1ba860b0c450b9e23185fd0c310b16162800d000a002c159c29d05420bfa158c44b08f211dc18184e3000a0aba0fdc255056506960e78662830f120c242414989061152087c0470b11021e0a484630aa213cc087808708be15b426e82f50ce601bc0c386ed0bd6162c30c858e830f15b408784dd05ea1b14043864d0a3219cc2cb8315027a0524231855109e6151c31b845f070609f424e818700120d9431986ef0109061e03782f50ada1a8c281858b00c6080c2e7833503c2090c341415f854a1a320a4c10f010e165c0af83a50a261682087c087021e052406a815f8b2e13741d282f5034a16820a4c1490b0e021c087813d0732117c38181d506ca18ec2cb84dd074e0e9417a85a50b4206942048411022a1c141f7815f0201052608785a70292162c0c3842a832307940ef806f087a1a1a0c3c49502f305e4180410f8b4e05242c58467010e117c1c185990b2615ac23186010aa2152405f84f30ab2092410a858f059e074c0c885870a1e061c2ac84c90d96043408385d9021d064604385930706169c0a480bf0492163c0e982430a9215642a884f30b16117c2b686610b1213140c3c5a106ba1c1422a817985ea13720a4c1490b0e02040bc4149810e072c0a482430d8505262338087070616642c9856b017e118c1cc8187094215a42b286070ab209fc140850f042a064406e833102f20e4c09e814900fa0b9a0c3c593070602fc2318399010e10040a183c102f315b42f440bf88ce151c2a885490c6e181c2ac86b7094209fc342842102f1021e2a183490ada16642b5858d049e061c2a384f50c6e165c26e831505ea0ac42d384670d6e128419a853d010e07ec0bf80be856315b42c6824f09ba061c2a382f50566163c22e85990b2615ac33986f507820ac42c543c588ba0bd422a81cf0e15061e2c68463078a162c0c383ed085709642d043ed8b4e0e642a1856d0b2e13741d3845d05ea1694092804509c20f1c1f686e90cbe0cf406d870b06a610ac31d41878ada113c12c85a1030e1694379c3a70b2d0f1623183c509b9137e27585570de6077a1e2c3990b1a150c2b682f50b2e0e9c1d285a50b420f142d384bd0947144c26f449586ba01bc05481dd0ada125427585fb0c6e152423183990d2a021403382f900c6137422e853d08aa0cd423287050dfe128a24ac35d0c1218640f0858d0b1e06fc22f870508aa0bd415a82fa84b30e942cb40c384b2083406184a28807088424a435b88060d6a387c50f04fe0a0406e83368c47070c31141d18a0607440f6469f8396184a2e9c3dd0ca6157c2ae84f30a5a174c0ef425787a21a7a0bec257041605f425046e18dc21642313c49b092e11e4313469f87461836306860089ef11fc195416588da151c2a8854909fa181c2ac820b017209fc0b2848a872f11b423186010a8e154427e8607041602e413f816582ea05940cf40c5824a0ebc0a84097818a0e5a049c093012a025c27b45ef862e17ba0c9c24b032609fa07cc3e701f10dee36f837a858f0b1c199461182161ab2049c2810c22141c2fd80928c230a0430883968b6b043434f42778382070c2da40cd819a09da30bc617091517e60e585f885470b1400582a2816b04740f7409d816a00ec04e46f386de1a122eac3a303321752350c6f3093517ae37a87088ba710f41bc40df88f6089424c403f81be00fa294c0750c11113e22783650e15144e225847708f21a821e2c1c1049e17ac29441798d0a0854167831f02f100fe329810b078a157c0c9803f0c0e174a06fc25104a6194c085855f007e181c27982830a26037a1bdc3ed06f5121624286de86b70d6c1c3458581c201d42c2419780fe02da01fc653032e157c01f84f30a25043e083810d0216043a386c2a50c99043e2fd855903c21a14365850f038e043a330c15b0e19114e07080750cc20a02159c63709ea11cc22982b28e1b011c384470b8d8a1a8a384c30105fe1b1403d829c89c30d7c2704707803a0abc16a816e8d7311ec35c43f988f60fe2382c44b09061214350c6df05fd14a60e084eb0aae1ab43508685020614a2381c07b00fe140a379c3f10add0f06041807d0a050d1e1d0839d0bbd03fe1e080ff068d0a8e002800d05450e4e0c983928de30b4c24d431383aa0c4a16ec2dd0de51bbe22f86ee834b117c0d24007800e1bc2334c2230cd10276113809c8dab0eac36a420388c2080a134c1d304d11c06118864a8c2b08b430a451b839e146a00ec2d700391bfe124858e8dfb071c0f0402d805a022c02445dd81c60a0a158c5470aa213d430384f30bba0a0430482b10d5919f61d5835d06f9183e33e858a87e70fcc3074133880e139409946fb8016001436c40e588f6089424b40df81be039230dc0fb0265027604e848300150ac605d8010803f007c02a429b8332186a097c2b1025d0a6614c829b070d19f62c782230b110b9e08e811302460b9a2f6c11b0cf9173e104845f08c217b214bc29b052e0de42e745838226048c2814393879e160a049c0930c1103e61af837c80bb0fec24c401180220e5c02e827f05020e4c025817701f11be61ee865e8c63101429886370c610446088813702951b3e0cc84fa872b0e5431145e98d9e) (ReplayFast.packedGroup 6 0x109c32c8425059201341e5846f05c10c2e01084e885430bd4185427585f20a820c7c0af01ed033625484ad04ea132c0c780cc821f163c2c3810f0e05158e0e6821b0d4d0e161ae837c817f151c31b84f508ce093c2b184a1017e0e1400845d580fa020c15d43f3897a0fca07dc1b901f6130c14640fb898603ea2a1c3dd0a8515ee261863e84b704f412d454382161832227c5510a9213cc2ac84c883630f6c1e683d106de118c2a485590a1e06c40e3807309d9053623084d50d7e053200ac0db0cb1004e00a801303c902f623185510c0e02f413f42c781e20122107c33f058d04ce076834306a901060e6828d051e12c402080c90906083c321864b026503ee26a80f501f50ed612485d4857309140e4846d0a0a141c28484fd0ab2152c105850f091a16fc23183b5059e0e7415c443381da03d4024416782ce19221cbc24f01250de60e48463048a154430386b10502012c1cb432f88b20d04256421d8d5a13c4269852f0aba1a741bc41b5865e13ba0c1c21d03060a3407a825e80bf16d41b681c7036a017c0f0442f88ce02ee05d857a878b130c07a80ed0a850bf627082fc858f108c21741f1846207c20c0c44f078902f614180bd07ae15242a7855906d210941638181066d08260218375086506c610481b0802308240084077841201da04ac209012900ce104803282cf08240b340e78412039a163c209058d0e5e104839682cb08240b2433784120cda01fc209007d175e1048604872708241c9419f8412067a237c20908dd132610484c88133082404c4523841218f215cc20905710cce1048332899b082426644078412101a26cc20909b1145e104851685f70bbc1ab415985f604f40ac82b48833130424d432981520212193c32706521152185c45906820c2a1adc2090a46148420c840700520d6a19cc33908c5174e17a86d08b9f0bbc1a7405b86a6016c1a74599892e126c31384770a261bda1f5c34f07d610b428e844509510dce1ac839d06e5150e02481a90a83104421a453b88ce18820bec47302f9030e23980c286f70af41bd435186a2150a1aac3550a850d4e1a98542869f0d3c2a1435786ae150a07ac0f50a8503ae075854281db03b42a1433d867a150a178c2f10a850d0e1a18542868b0d142a1433f867e150a1a0c3410a850bbe1778542897312e42a140f181e2150a261c4c30a8512de25b8542897712ec2a140f381e6150a260c4c10a8512f625e854289af135c29d43ed82420cea104c599063a175a0adc04702b6156a0d8c1b1057104be230806300ce08240978310835b00240018084834306b40d0804880230704231818b09da151c2a884f50c0e00440fb4077874a01dc231425782c205ba04ac09508c501de2a883ed0a8100ce1d183d10c92095c30085510a920434083843909e614ac2ac837300e201dc1658032897f119c25f425b881e096a25fc39d0c4110be1d484a888130eb425f81b907c6102421745b786ca103c0ea8454832315442a484f30a5606420afc15f06e516ae1f2865a81770ce42df4011817600422d1c4f30c45034e0048157008e034a2bcc2f5083611522b6c6e30b4908fe037860881f708fc07d4183847e060a0bdc23f02f50f1611f83c483f708fc0fd455b847e1c22227c23f089d14f611f870a82b708fc0ad4533847e1baa28cc23f0d99140611f86a2829b08fc0a644e9847e14620d3c23f034d028e11f80a2853b08fc14e42c1847e0b02161c23f05850a8611f82a0857708fc15d44df847e14f226ac23f0c9d09d611f8274899708fc33b44c5847e19aa0d1c23f034506a611f81a884bf08fc12f4049847e0122258c23f096109ae09b826a870716dc2d5855b0b7901de3658071098a19e4246848f03be01dc23586d2856708fc15940ff870603fa19dc67d06750f161e2833a889f113c19d44958d260cea242c63b0675117e361833a85f70bec19d411182220cea22ec6f5067509a6134833a88af13a419d443f8daa0cea093c127067509ee13d833a885719ec19d43ef87de0cea022c0450675050e0a1833a8283050419d4145828a0cea09dc13b06750e361c6833a826f04dc19d441188220cea20bc4170675105620a833a8813102419d436586ca0cea09ec13d0675108e22b833a8837117419d43ad875a0cea1d5c3ab0675103e22f833a84d709ac19d439187220cea1c7c38f06750ea6207833a86c70d8c19d435d86ba0cea1bac383083500c61c18030869717dc19d41e387520cea05dc0bb050101de03b81e284c70704276423f8af20c742b641ff8216174a07ec46d03fd01a607e806883eb0f44265848e837b08fc24c41b18b6a145a0c1c295051e06c412f417b851e0a540de825e82ef151c26f846282cf15242ac85510c0e0dd20aec4b50cb5048e091808303e104ce0b3818302b903ee14a828f04c612c2073c46d08c610ac2af848b091a0b3c12281c903ea025428284fd041a082c191817b01f60ed40994095848a07240fa81f708da122c24682cf0d620a040bb84230096025405d834b033e039c2878392885709140e4860709aa1404358828103ea082c05c8177009610fc30d41978072065a1a6c47707c6124a19dc5e1063a168a163c4630a9e0da42a4855907ae19c4300848f085211ac1a682c686430c8419d44218bfe123a038c0710df90fb62a485590a8e11b40e186570d96))) (q (q (ReplayFast.packedGroup 6 0x162c00a80610b4a01a424984030936144c354858f046e08d42d0858702fe0e8c1e9800108c501a600a80610b4a01a411b8221046a12442c3858f02fe070c04a85a9010e02ac2d04087859e10ac219808706a502ae0348015046e161c110858f046a05fc04a85a900c20fdc1f286e9067e0d3c02d82e4812b0f1c03085a500021bcc2314001838615ac2c985470aa2153c27e863709e60da40be80c30d120784084810500e600042cb84d9074e066c106406980c21694146849702d216842b7858f0746118c1fd85510b4605fa00ac0150b22008435485a900c2169424985ab07d21684053817e802b164401086a90926125c2c880210d5216a403085a500d20cfc37483f707f60b4c2d0817f06ae0e8c0cc801480d3164401085a906a60d3c02d82d30dd20334222832b019202b407b4061897a01842d480210b2202542c5866502fe128c2d0810b015608dc0dc8597074a137417a83010d8a111c03481ad098e0d640968432815712f424d83f10ade125a04ac69704621a82030c4bd02ba0fc41f186e9067e0d3c1f883e30dd20cfc25e841d05e210b425784c50b2200842d485a507c60fc437484b508ea0e1a025c1c9048a11b403082810d62012c0b28095041602e40ba819e812b13fc27e84f90aae0252043c34109b901761f1804d87e20b12010c087009a169402e80ab0b1612f418c82cd0b4201a41ce80db08c6154430386bd0b1e11ec1f9816902fe008417940ab80ba01342d28087097a0394251858f0b4209241ce806901b6095a034c35705de174c26e405d8b4e01742d08087009a1694034858d0156193426e40ab875e0ab415484dd00621184315862d067a02243748503022a1382034c04d0b4a01742d08467010e15ac2c9824f00d2162c055801080d30ebc0928069078e1804055c3a10b2d01a62f6837d078219ba02ec04d0b4a021c2b58593073a01741e383dd02fe06bc034858d08c60de405f858f0c1e162c0e68669078202d2034c4dd08c20bd402685a500ba0f740bf81af078e021c1b5849d04fa00c4316870d0c9a0074034858b023a17e4158824702de088c0fe83c101fe0c4a034c3dd02fe0f1c1ce856b0b26017c26881c3020606c42c78173044e161a02ec087073a0282026c04d025e021c2d3856b0b260c641cf80a108c610bc1ea83c90a8e15442a4825104a618dc3038559066e16bc10a831f06650136043839f009a163c12483390b010136043804d0b42017411282290b160e6c0bf405d825e021c02685a1015616341ac847b073e01a40cc817f0c4a0172034c47b09320f1c0e98359073e101421285370a72090c295821104260ef402e8068809b0fe40bf8199025e021c1cf8405015616340af804d09ae10920afc1d308f60e7c24c859f078e0fdc29b82c50486084c26e8031064a166a097c087073e1014232846708e6169c2c784630a9e0da409785a107f205fc0cc8425078e013424c412f810e0e7c231854f06d2152429584670b4e11cc2c7843908ca101414d817f0452017624c805d078e0fa40af82c48157093c05d404d8632144c010c3c7092612f42d280870042161c0de822b02fe1b3c2c74021810e0e7c010817f047608a42c5858f0156118a010c0a9010e0e7c2b5859307960f640cc84fb0b1e08942c5804d08c616742a385510ce6193417a85310c6e181c279806f035a0084141869103c20acc121858d087a04ba141c39f080a15ac2c984a1094a11c42668525009a095c06e82a6836b119c356863506a5019e0e081b4801b0f5c1ef400b80ce0212002c00d000a002c14f4121824205fa0c1c281050609341c941598b160c742d9413d830605fa093c159027a049a167c235088605fa163c23502fd0ade17a81fa828f051c24942b18a3e0f0418040eb81d60b1a0c8c66704c502ce0c084dc814f0e8c1e9810b0322118a038c0b300e208dc2e240718166171426080f300e21b24158844b08ee11e403f807b014e1b620a3c47708f20b12059c0b3046e0ada096c12d0276051a15cc46102610ac6146849b056219b2059c0b3056f0c742c8420d85da10a2059c4c101e601c40b4844b08ee11e416280a789361bc427182d906aa01ec05380b283ef0e7c31b84f5080a02ec21d863103ee0c3425240418436010202fc17708ce118c05085510a920f341ed84f30ab2077c10a805f06da0c8428b40e785ea106c15b40c18c920f441d185490c0214ac33f409988c616fc1cc838480c309140e4850509ea07dc284854b0a0e156427e846d01ce0834245848d0182018415c8323059e02621c3c33f07d50dde20a84b286b70bdc19e84df02da155217cc16d09bd0b3625e84a2851f0d6c153428d8a26125a076c4c3051e0a3407681a8838b0eb421a417f88de16c2098c1d50db901c6260849680530d641ce831d062e118c26885470aa20434083853109e601c4000851109ca00a41c3838902fe04c2009c1df06ee14d40e281c700260b32102c44b03db0bd417c8445039614640f682050a6511be18e85888293103c1b18148884f11e417b851c8787130c219829286cf1b1436d8300864f0d9c1e1845481a3034419542e1864e0caa164c3f707ca002a12bc50b050100de15f82d5006e095a055c55109e6181c2a384fd0d7a0b240558618859311cc12485d0809b118c2a783690aa2181c2a38637080a17d40cc825104a6) (ReplayFast.packedGroup 6 0x4e01f811f08ce021424f840108620e640098462810b0af42b4856509e6156426481e50b5a01bc155809d057500262bb86990bbe171c0ac803f057a002400181d502aa011c2d68085014a035418282190336090c0818452811b119c2e481c30c6e05da040c3410bce119c17a86990bbe14f433981cf010216b4070808d0df20f7425f85b90c2e090c22f408d8ce602042d682f50a7a0d042f3848906861a642ef82bf02be045405c812d0b820604124839d0169008e22080230062133a011c4410046050c26740238a8a031c2f3844105ea0c7426085e5004616b407e808d01a9008e17a80d500de02040ac81c1027e17040118705072a177a09fc61903f613aa07ec2f5063a031c0a184c10986178c0a285df0d3202a42f285e708361b1438285c1005e1bec19e830f06ce140408d80990aae0adc09385b88133180c07e83c702d602642a281fb0a8d00be18e81430982179406385e7027e00ba0a2c5e508ca1aba0a1c2f5063a050c15e86ab05fe0aa416885df069e0c240a285e5001e106403485e302cb0b1c0a3c0a702b105161ab8433063a177c06a82bf057a031c244848704d215140a2825d00de0e64231855109e618240208158828b11941e286af0bc5050e06385e705ea0c7406a85d300de1c1428985c10bca05142d680f30ab602041a98159067a070c37d861909da0efc2758399056e050c2dc41458062106c17a831d028e1bec19e830f00b60d3c1a982e5086610440b284490ba602440f181450721059619e841b05ea0c3c054818106cd051e05480c70bce00c41b1813f005e002e0c082f50ce61b140058578805f0c74018821506620cb41d880a908ce106c17a85c7089a120c1dd80d50ba617040378603005e05641b382070386137c27584ed066a18dc24f841f05c500be3628501023617b40178326827f0c742af84f3027e120c1dd85d30b820dac19d82070c7104fe18e855f09e606040ac820700ea1704304825b0b71033e05981e0818f13741a082a1006212ec02d8353098a10cc20b84ae815f02bc05dc0bb0bcd02be18b831d063616fc2a385490a6218dc2ac80ae817707a426e40af873e119c05d8405014216bc10a829907aa0c7c063828e810f0e9c2f2405d897a003c251842680370e641ce8540801f12f4007805d028e124c24d82ef0036021c02c834f01aa033c0c7408780ba12f417d8146803712f402e814705de006c043409181960d243398090810f0eb421b404d890a09ac20d82b4803712f4251801b097a00c402682c507e21ad424d84930896021c0cf86730c5a0bec0578366810f003c02682c507e212f424d823d05de0fc400d84bd05f60d3c06781a7041203da026c4bd0699003e02684bd09460d1c25e81b9009a0e64204800f086e0bbc162400f883a0fc400783a50df5013602683e308ee05ea026c04d097a021c118849a810f0564162804d05de059425e84a30036179c0dc8437075a021c18e84dd0bbe0bd41ac810b088d006e23a81c907e2006c09f8341067e139c18a86fa827f11d425e83ea803711d41f181c88033114400c801a822f068408b80aa812b02042d6408b8396179c10d823105ea118433983110a7a18ac0f3808b02620cd419e81a9090e1adc1938243027e0f0a03fc20f0bcd00e62d682750ab5008e02380cd012a156c13a807f0072065c18280eb004605fa072c0e50b5907b607985ac83d7070c344860306de017a0bdc4c1092503b6261817b01d900a63008371005107a601882a0839312dc24941a5836606940ccc07d01060aca05ec199017906f61268522829f06e41d7814f078506ee13e81c104ee15341c1419f85fe1b1415782bd05de173c174835682f7097c07a817a83130ebc270418581fe030c0f44109833e07bc084827482ff06240c280aa825b112c17f853d058a121c16a82d7023a05540964037806e05fa0d9c67502fd04ae095817e813b02740bf40d381a605fa0d0c1a102fd06c61f6817e835f10fc0bf41ab8aea05fa088c11102fd069613d817e8347115c0bf4197832e05fa0cfc1a502fd03e607c817e83371c1c0bf417d8d7205fa003c00702fd05d61f7817e808f011c0bf41738c2a05fa0b8c51b02fd046608c817e82df06ec0bf416b8ca205fa0b4c1b302fd0596332817e82c71aec0bf415f834605fa0aec64702fd00d601a817e82a7054c0bf415b82c60ffa0abc3e702fd00e601c817e82ab055c0bf412f835605fa096c17102fd00ee01d817e8253058c120411f87ea05fa08ec22302fd045e08f817e822b045c0bf4109825205fa082c1af02fd03fe08e817e81cb08cc0bf40cd844e05fa064c23902fd030e116817e817f108423140b98cd205fa05ac0e104ad02ce0378672815b05540bf4097818e025a009c5490a5615442798012815705ac0bf409582b605fa034c2310b3214f2030c2310e0215841e0858303e10006000858d010e16a404a8060800301a400080ab04621644112858f048a02b204ac45909b9018603480010396025404386a900c2124c0f68455077202cc1fe865d09c619341c583c0816707b434f8131078102b603085a5012a05fc0348001015608c42c88199010e1aa413f85090a9616fc05940ab80d2021c36b409580d2021c35480010476125a043c0210b2201a400082310e021a5c22683c103d501a625b84c10b52005601085908003)) (q (ReplayFast.packedGroup 6 0x22c0c5854900e615642da850f0d96145a05fc46d0d5d022e19883db017d01a601d80a305ea173c03282c500de03441a9805b01d10196034808b00c9000600085a681a7034c1454115801200442318659049609342a782dd09b502760dc809c8227073405540f581ea06da084c0090b41024e0498200815b090c12780c88137017c052809a8157017c05580ac8137010c04d82128193017c08e80c8815b02b41084101812a0c02010c0090041032608081b2806f02540648036820305bc0cc40fd8c96066205cc0090029019601d8065017103de01d80650c55033600485a6816f01c405b409d83da033414a4099813a02640244005807e036403f8071000903ce21a815105e200aa078c4d504c20a1417880cb08690366038844900de01a4002c005071d034606c80d08147019401d862e80a3085c192835500a2058c08b80a281df00d401940ed89e614a2075c5510a9213cc2ac81ea815302a409440e9815203da01ec0a9007902c605885ac819303242d640e181e216b206fc0e90b5900d601a85ac81ab03bc2d640d3843e16b2066c22f0b5901ee03d85ac8137026c2d6409f813e16b2065c49d06e9031e24e82ea817312a42f340b78956179a05ac4af0bcd02ce1a285e6815f12ec2f340ab84de179a052c2710bcd027613385e6813309942f3409384e6179a048c4170bcd023620985e68117102c2f340858752179a040c26d0bcd01e625385e680e3108c2f3406f88fe179a034c47d0bcd019622c85e680c7116c2f3405f8902179a017c289005d01660ec80d280470d7c0114053867e179a027c05d0be1011e0048000808b01e403985d6804f0afc1bd4025804a009c0fc8570808703342d6403f8972179a004c31d001100ee1a085e6806f0c0428a8108806702dc2d6402f89aa0a14178843680530f5c347402382ae04aa00dc6290089004e10d80ec801f057409781610155002e2cb8009801e179400484dd05ea004c2a2801b0bce119c00581590dda174c29e85ad0046171412780e10c2e095c1e383990bd9008e26e8009001605642e982f50a7a046c009800f0bca008c0c080af0bc6007c0c486fa803f0cf417c832a8017003c2f2801b0bce004c2a2800909ba07041cb85c5003e17041ad86fb001600a4059826307320e7c2f183e1031215ec26181030802103421981b48053171c2bb85df068e017a005c0090026137400785e50a8a006c2f383970b8a007c2e0835b0df6008c0e082f50836002c2ad804703b20e5429385de803f0bd4059813e80170d8c00985450036179c1cb85c509ba008c005401b8026151400484dd05ea031c22c8341054218742e2803102da13dc37d847d06ee0604121809302b1004e00484dd05ea004c00d85e705420e0401885b68037003c2f284dd0036056437685ad05ea0bfc00485d308c2004c09881870b82046c339849d003e151c2a885490c6e181c2ac85950d0a17141e3857f013217b42f181e30062022a00fc463073204d400f401b801e179400984dd05ea006c2ef836105720bfc05981870b82070c30c84ed09a60e642ae8603078e1a2a00dc4dd00120dac2e9401389ba118400482f50ba619cc36282ff0a7a156c18582df02b20d9c2d682030c5a0d0419e80310bce1bec1d98149005e17042c285c4801f002426e82f50ba619cc36282ff0a26003c2dc846109d20ae41d982b3067a0192007c4dd0012174c007851305ea1b143398013056614f4031815909be0d0419e85e7059205ec1cb85c48027144c339805d0bc60d840d6800b03d20e7c2f387010b8a093c0fb861e801f144c26e82f50ab61bb40ac8071057215141cb80930bce090c25b832e8013137417a82bd0d32177c00985c50012137c00d85e5001e178c0eb86730d8a0bfc037806305a20acc1a78351096e02442f3846108c618ac2a880310c0e11742e082e70b2a0ed40ac81710b59006e00985c50012137417a86990bbe171c2bb801b05561bb40ac80330bc60bbc2e783510972179c06d80eb007e0e5c01d811f0b720b6c23084e9040618ac14f803106ca011c0a081530b82040408186448037137417a80130b8a002426f801b054200c4014853d03020bfc168834f06a2129c04881cf08bd00a626e80130b8a0bd4004836709bd006e00985c50b5a137417a800909be1a642ef85e708ce1abc2f182ef06a2032c07b805900a6013c00d811f05b60d9c02c804301960bd429e80b90122073c08a827908c200dc100401b89ba0bd434c85df0026171423386af0bc6038437c84bf069616e2009c4dd05ea1a642ef82bf057a031c2f380130bca006c0ac853d05fe0a9401483dd0ca6157429681130c86121c1b981808053137406385e70026179400d815905ea14f406181aa80370bd434c84670bbe171c2bb86af0bc60bbc261813306ae06a4079843301ea16b400d807504c6017c2dc81bf0299004e26e82f50d32177c15e800f0982178c35582ff083201a40b2400989ba0d042f3833505ea1a642ef82bd0012179400785e303ae1aac23185470c6e1b942e0817d01be051a004c4dd0682179c17a86990bbe0af4233800902b21aac35780810bc5002626e83410bce119c1a1833505ea1a642ef85c70aee0774019803f072e02342f1815f023e16e42e082ef0012004c01484310802127c2b285670ab2152c342836f08c500a61cc80290759) (q (ReplayFast.packedGroup 6 0xc0008467000a001c0e5818500620034005c08f09ba155c005859a801b130c2b64003800a001c0108077007a06e4012804501a2000c00b843500ae00aa003c009003a001c2a28001073e119c00683d70c010036000800500e6030c0b981ab001a0954217400d8ae60012003c0050ada130c010800700ee00f40dc8045000603cc00b801900d1000e0018000800b0014004c0bb0001001626e80050012006c00e400b8c6e16ea004c00d02b2000417a80790062002400584610b3618b419e80890dd2008c1948672801b0394097800100620bd403c86c5007200ec162833d0c56166c220801e800b13742b68159000e001417a800a800b130c031800501f5002e00080090b2e0e840c88544800b00040788035005d000e0c680ca8003005402380cd000200242c940018912004c0008003000a1512003c0250ad9001608186ad0bf6152402c80050ada002c2314005809e009c042803f001e001403282b4800700040018071009e016401b8055006604dc0168275053a001c15a838d014603640358454800f0164038804f001e001c1c74003800201c40278059006e0154001813700de0bdc008805300da0b02000c0010171001e02c804f00a200cc1db802d02b5000e0198043008100060668003002600040818007009200342de858d00ea00a2024c545083a119c0e086ad00ce13bc27584d306620cb427a86370aba0f3c20382e309ba148404b8307054d001e024800d0b7a0f5c003400d88ce0704006856c8093119c20e81bb03be13ac00484dd0a8a0bd407381fb0486163c0f680d28003000c00980010ada006e1eb80a100170e9c005400188ce013c1d6800100b6157c2798545047e1902003c6850abe13742a284f30382033a001c007009a018400985a70be6021c231855109e6000c00d82070b86013c02c803700ba143402581db0af217ba00dc04f00b200dc00d850c8007000c02c812f00860122026c0610026001c0278059006e017c097805d0ada010c1e38049053a006c0508685074e157c2cb80ed0b71012602c804d02221acc063401b80f6017402c8043008204bc027803701ca027c05880df01aa00ac024813b0295000600d8000804f009c00040798d320002011c0230001006600c800080ef062400040738ac60002034c6130001018e0a7800080c30484000405f8362000202ec1af0001016e17e800080b30eac000405186760002027c35d0001012e0c38000808b0314000404381f20002020c6df000100f62a980008077046400040378d2a000201ac3e1000100ce1bf8000805b0aa40004025875e0002010c12500010056000840f024d004e0ac800900020d741d58695024a015409b83c103a10046037805305ee0b82007c00100e20d740f18027010a1254002400782ea000600e800102121a040034001800e02e42b680010022056426180c302e603fc009802d02d203d40d5808300fa175426382c3007a003a008c0250ada130c08480090b2e0e942b58593000e00040848463008a03ac00880e503da163c08780ef04bd00060038001002a10740eb810907a60282000c001004200cc01a4021800e00842e24001863a000201ac1590212029c00a40338bca08c4380856102460b7a00ac009002900b6261809c802b165c0038109002a0e9429d4015801200b400a80610b4d005600a8006805b05640128109000e194c2af84f3021607fc36381e4804b15b40278000803b002400040078a7e042400380af003a1aa402e856d004a08c416382210d8200d42198287005a0c0c0ac402d812202da012c6a9015e125a00ec01d019900460978010803b00b400380af004a15b40dc83c3011a007405a4025805a001c0848025006500d60168007015e0a4c25880b306a500ce05f86c0804b0e8c0578041004a04bc09e402d803a001c04c80af00b500962a18158803b00ec26e401183da03941484007808e002408485a7002216340318007003a162c1028101004a02a4040851f0a79009607e85cc803b04242d380110b1a001c12c8542800f018c00e858b01fe072c10282470126066409a851f0caa0e2c06b803b01ee00b400384c700ae00c41aa80790b6d00762b58593003a0964022401d8b26007403b8596803b163c08781d30086026c01a8032802315ac2c985a702121b84008802502b200742b6803f006e01a426e4037812a05e200ec3a30179004637085a70ad6164c08480110b1600dc0b3856d0096041401f858f0c1e069406480ad00be07340d98113073a029412b81990092036c0aa805100b1004637085a70ad6164c08480110ada00fc00e806900e500762b585930b4e1b840848011009600742c7401187a20e8c06086af03ea059c08a8011059611ac234819d032a06f2012c1f30212184427584f5004a134c2ae850909e214bc08583dd03261b2c247848b052e087423582cb0666060c20380e3015501ce2b68105056a01cc0708071011602141d680dd05a60e3c06c845100fd03860f9839d08c6151c27a8025008a0c542e340738b9615f42ed83a500e501fe03f8071010a0eb424a86a505450076021810f060a145400e809b0067038401940dd810a0712055c0dd09b1026e021809b01560122068c2050601024e03181390125022e04281a2808b118c0458549089e1564083810d0a1e1b2c2eb8045038e13b2039c46304c6) (ReplayFast.packedGroup 0 0x1202e400e80090002001400381cb030a119c018800b0ada)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455742 : (runProg 5 (evenMask 217) (s2455742,get4 s2455742 0) p2455742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455742 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1389 u92 92),Z2806,(R (R u1 Z18 1) u5 5)⟩,⟨(R u106 Z485 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3144 121),(R u106 Z485 106)⟩,⟨Z859,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3596,Z859⟩,⟨(R u7 Z1149 7),(R Z2592 u122 122),Z3928,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z70 65),Z1530,Z2863,(R u65 Z70 65)⟩,⟨Z635,(R u101 (R u65 Z1703 65) 101),(R (R Z3233 u59 59) u64 64),Z635⟩,⟨(R u84 Z903 84),(R u37 Z2281 37),Z3752,(R u84 Z903 84)⟩,⟨(R u84 Z1209 84),(R u60 Z2655 60),(R Z3954 u76 76),(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1550,(R u121 Z2935 121),(R u71 Z320 71)⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),Z3306,(R u7 Z716 7)⟩,⟨Z956,Z2414,Z3833,Z956⟩,⟨(R u57 Z1239 57),(R u101 Z2745 101),(R Z4053 u100 100),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z398 1),Z1584,(R u121 Z3041 121),(R u1 Z398 1)⟩,⟨Z770,(R u37 (R u7 Z1973 7) 37),Z3469,Z770⟩,⟨(R Z1075 u69 69),(R u121 Z2523 121),Z3880,(R Z1075 u69 69)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2780,(R Z4109 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1393,Z2833,(R u65 Z31 65)⟩,⟨Z535,Z1636,Z3158,Z535⟩,⟨Z881,Z2214,Z3616,Z881⟩,⟨(R u71 Z1169 71),(R Z2618 u59 59),(R Z3941 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1535,(R Z2885 u64 64),(R u7 (R u1 Z101 1) 7)⟩,⟨Z652,(R u106 Z1755 106),Z3258,Z652⟩,⟨Z907,(R u101 Z2322 101),Z3757,Z907⟩,⟨Z1217,Z2674,(R Z3959 u76 76),Z1217⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1557,(R u121 Z2939 121),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z733 71),(R u37 Z1908 37),Z3321,(R u71 Z733 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2435,Z3859,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u57 Z1248 57),Z2755,(R Z4080 u100 100),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z424 65),Z1590,(R u57 Z3110 57),(R u65 Z424 65)⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),Z3545,Z787⟩,⟨Z1121,Z2537,Z3886,Z1121⟩,⟨(R (R Z1336 u92 92) u122 122),Z2788,Z4121,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1495,Z2839,(R u1 Z43 1)⟩,⟨(R Z544 u76 76),Z1656,Z3193,(R Z544 u76 76)⟩,⟨(R u84 Z891 84),(R Z2220 u108 108),Z3644,(R u84 Z891 84)⟩,⟨Z1182,Z2642,(R Z3945 u76 76),Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1539,Z2908,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z701 u110 110),Z1765,Z3262,(R Z701 u110 110)⟩,⟨(R Z938 u20 20),Z2349,Z3784,(R Z938 u20 20)⟩,⟨Z1222,Z2700,(R Z4005 u100 100),Z1222⟩⟩,⟨⟨(R u71 Z364 71),Z1562,(R u121 Z2943 121),(R u71 Z364 71)⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),Z3331,(R u71 Z742 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2483 u108 108) u110 110),Z3864,(R (R u84 Z1022 84) u92 92)⟩,⟨(R u121 Z1271 121),Z2764,Z4092,(R u121 Z1271 121)⟩⟩,⟨⟨Z443,Z1595,(R u57 Z3117 57),Z443⟩,⟨Z799,Z2057,Z3568,Z799⟩,⟨Z1127,Z2560,Z3905,Z1127⟩,⟨(R (R Z1340 u92 92) u122 122),Z2793,Z4154,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1499,Z2856,(R u65 Z64 65)⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),(R (R Z3209 u110 110) u122 122),(R Z621 u5 5)⟩,⟨Z897,(R u60 (R u44 Z2240 44) 60),Z3666,Z897⟩,⟨Z1197,Z2647,(R Z3949 u76 76),Z1197⟩⟩,⟨⟨Z290,Z1543,(R u57 Z2923 57),Z290⟩,⟨(R u7 Z707 7),(R u37 (R Z1888 u5 5) 37),Z3298,(R u7 Z707 7)⟩,⟨(R u84 Z948 84),Z2401,Z3827,(R u84 Z948 84)⟩,⟨(R u84 Z1226 84),(R u101 Z2732 101),(R Z4038 u100 100),(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1569,(R u121 Z3037 121),(R u71 Z368 71)⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),Z3384,(R u71 Z749 71)⟩,⟨Z1056,(R u57 Z2490 57),Z3874,Z1056⟩,⟨(R u121 Z1279 121),Z2769,(R Z4104 u100 100),(R u121 Z1279 121)⟩⟩,⟨⟨Z457,Z1603,(R u121 Z3137 121),Z457⟩,⟨(R u1 Z814 1),(R u121 (R u106 Z2100 106) 121),Z3575,(R u1 Z814 1)⟩,⟨(R u7 Z1139 7),(R Z2566 u58 58),(R Z3916 u100 100),(R u7 Z1139 7)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2797,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1390 u92 92),Z2807,(R u65 Z22 65)⟩,⟨(R u106 Z486 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3149 121),(R u106 Z486 106)⟩,⟨Z864,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3613,Z864⟩,⟨(R u71 Z1158 71),Z2594,Z3932,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1531,Z2872,(R u65 Z71 65)⟩,⟨Z644,(R u101 (R u65 Z1704 65) 101),(R (R Z3234 u59 59) u64 64),Z644⟩,⟨(R u84 Z904 84),(R u37 Z2285 37),Z3753,(R u84 Z904 84)⟩,⟨Z1212,(R u60 Z2658 60),(R Z3955 u76 76),Z1212⟩⟩,⟨⟨(R u71 Z321 71),Z1553,(R u121 Z2936 121),(R u71 Z321 71)⟩,⟨(R u7 Z720 7),(R u101 Z1899 101),Z3310,(R u7 Z720 7)⟩,⟨Z958,Z2415,Z3835,Z958⟩,⟨(R u57 Z1242 57),(R u101 Z2746 101),Z4063,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z415 65),Z1585,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R u65 Z415 65)⟩,⟨Z772,(R u37 (R u7 Z1974 7) 37),Z3488,Z772⟩,⟨Z1076,(R u121 Z2525 121),Z3881,Z1076⟩,⟨(R (R Z1312 u28 28) u58 58),Z2781,(R Z4110 u100 100),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1469 u30 30),Z2834,(R u65 Z32 65)⟩,⟨Z538,(R Z1653 u92 92),(R (R (R Z3180 u30 30) u58 58) u64 64),Z538⟩,⟨Z882,(R Z2217 u108 108),Z3619,Z882⟩,⟨(R u71 Z1172 71),Z2630,(R Z3942 u76 76),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1536,Z2887,(R u71 (R u65 Z115 65) 71)⟩,⟨Z653,(R u106 Z1756 106),Z3259,Z653⟩,⟨Z909,(R Z2325 u110 110),Z3776,Z909⟩,⟨(R u84 Z1219 84),(R u84 Z2677 84),Z3963,(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1558,(R u121 Z2940 121),(R u7 Z342 7)⟩,⟨(R u71 Z736 71),(R u37 Z1910 37),Z3322,(R u71 Z736 71)⟩,⟨(R u84 Z1019 84),(R u44 Z2448 44),Z3860,(R u84 Z1019 84)⟩,⟨(R u121 Z1265 121),Z2757,Z4087,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z427 65),Z1591,(R u57 Z3111 57),(R u65 Z427 65)⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),Z3563,Z788⟩,⟨Z1123,Z2541,(R Z3895 u76 76),Z1123⟩,⟨(R (R Z1337 u92 92) u122 122),Z2790,Z4125,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1496,Z2841,(R u1 Z44 1)⟩,⟨(R u44 Z550 44),(R Z1657 u92 92),(R (R Z3205 u110 110) u122 122),(R u44 Z550 44)⟩,⟨(R u84 Z892 84),(R Z2221 u108 108),Z3645,(R u84 Z892 84)⟩,⟨Z1184,Z2643,(R Z3946 u76 76),Z1184⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1540,Z2909,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z702 u110 110),Z1787,Z3263,(R Z702 u110 110)⟩,⟨(R Z940 u20 20),(R Z2351 u42 42),Z3816,(R Z940 u20 20)⟩,⟨Z1223,(R u37 Z2703 37),(R Z4022 u100 100),Z1223⟩⟩,⟨⟨(R u71 Z365 71),Z1563,(R u121 Z2944 121),(R u71 Z365 71)⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z3333,(R u71 Z745 71)⟩,⟨Z1050,(R (R Z2484 u108 108) u110 110),Z3866,Z1050⟩,⟨(R u121 Z1274 121),Z2766,Z4096,(R u121 Z1274 121)⟩⟩,⟨⟨Z446,Z1597,(R u57 Z3118 57),Z446⟩,⟨Z800,(R Z2060 u100 100),Z3570,Z800⟩,⟨Z1128,(R Z2562 u58 58),Z3908,Z1128⟩,⟨Z1341,Z2794,Z4163,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1527,Z2858,(R u65 Z65 65)⟩,⟨Z628,(R u37 (R u1 Z1678 1) 37),(R (R Z3210 u110 110) u122 122),Z628⟩,⟨Z899,(R u60 (R u44 Z2242 44) 60),Z3668,Z899⟩,⟨Z1198,Z2648,(R Z3950 u76 76),Z1198⟩⟩,⟨⟨Z293,Z1544,(R u57 Z2925 57),Z293⟩,⟨(R u7 Z710 7),(R u101 Z1890 101),Z3300,(R u7 Z710 7)⟩,⟨(R u84 Z950 84),Z2404,Z3828,(R u84 Z950 84)⟩,⟨(R u84 Z1227 84),(R u101 Z2734 101),Z4043,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z369 71),Z1580,(R u121 Z3038 121),(R u71 Z369 71)⟩,⟨Z758,(R Z1957 u110 110),Z3385,Z758⟩,⟨Z1058,(R u57 Z2499 57),Z3875,Z1058⟩,⟨(R u121 Z1280 121),Z2770,(R Z4106 u100 100),(R u121 Z1280 121)⟩⟩,⟨⟨(R u106 Z473 106),Z1604,(R u121 Z3138 121),(R u106 Z473 106)⟩,⟨(R u1 Z823 1),(R u121 Z2106 121),Z3579,(R u1 Z823 1)⟩,⟨(R u7 Z1141 7),(R Z2588 u122 122),Z3920,(R u7 Z1141 7)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2799,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1391 u92 92),Z2811,(R u65 Z23 65)⟩,⟨(R Z487 u76 76),Z1634,(R u121 Z3150 121),(R Z487 u76 76)⟩,⟨Z869,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3614,Z869⟩,⟨(R u71 Z1163 71),Z2601,Z3936,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1533,(R Z2881 u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z647 u69 69),Z1712,(R (R Z3236 u59 59) u64 64),(R Z647 u69 69)⟩,⟨(R u84 Z905 84),(R u101 Z2317 101),Z3754,(R u84 Z905 84)⟩,⟨(R u84 Z1213 84),(R u60 Z2661 60),(R Z3956 u76 76),(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z327 71),Z1554,(R u121 Z2937 121),(R u71 Z327 71)⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),Z3317,(R u7 Z723 7)⟩,⟨Z961,Z2418,Z3854,Z961⟩,⟨(R u57 Z1244 57),Z2748,(R Z4067 u100 100),(R u57 Z1244 57)⟩⟩,⟨⟨(R u65 Z418 65),Z1588,Z3105,(R u65 Z418 65)⟩,⟨Z775,(R u101 (R u71 Z1988 71) 101),Z3500,Z775⟩,⟨Z1080,(R u121 Z2529 121),Z3882,Z1080⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2784,(R Z4112 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1470 u30 30),Z2836,(R u65 Z33 65)⟩,⟨(R Z540 u76 76),(R Z1654 u92 92),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z540 u76 76)⟩,⟨Z884,(R Z2218 u108 108),Z3620,Z884⟩,⟨(R u71 Z1174 71),Z2639,(R Z3943 u76 76),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1537,Z2888,(R u71 (R u65 Z125 65) 71)⟩,⟨Z681,(R u106 Z1758 106),Z3260,Z681⟩,⟨Z915,Z2339,Z3778,Z915⟩,⟨(R u84 Z1220 84),(R u84 Z2680 84),(R Z3968 u100 100),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1559,(R u121 Z2941 121),(R u7 Z343 7)⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),Z3324,(R u71 Z739 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2450,Z3861,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 Z1268 121),Z2758,Z4088,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z430 65),Z1592,(R u57 Z3112 57),(R u65 Z430 65)⟩,⟨Z794,Z2030,Z3564,Z794⟩,⟨Z1124,Z2548,(R Z3896 u76 76),Z1124⟩,⟨(R (R Z1338 u92 92) u122 122),Z2791,Z4142,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1497,Z2843,(R u1 Z45 1)⟩,⟨(R u44 Z553 44),(R Z1658 u92 92),(R Z3206 u122 122),(R u44 Z553 44)⟩,⟨(R u84 Z894 84),(R u60 (R u44 Z2231 44) 60),Z3663,(R u84 Z894 84)⟩,⟨Z1191,Z2644,(R Z3947 u76 76),Z1191⟩⟩,⟨⟨Z287,Z1541,Z2910,Z287⟩,⟨(R Z703 u110 110),(R Z1813 u100 100),Z3292,(R Z703 u110 110)⟩,⟨(R u84 Z945 84),Z2382,Z3820,(R u84 Z945 84)⟩,⟨Z1224,(R u37 Z2710 37),Z4034,Z1224⟩⟩,⟨⟨(R u71 Z366 71),Z1566,(R (R u121 Z2945 121) u122 122),(R u71 Z366 71)⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),Z3339,(R u71 Z746 71)⟩,⟨Z1051,(R Z2485 u110 110),Z3868,Z1051⟩,⟨(R u121 Z1276 121),Z2767,Z4100,(R u121 Z1276 121)⟩⟩,⟨⟨Z452,Z1598,(R u121 Z3132 121),Z452⟩,⟨Z804,(R u121 (R u106 Z2093 106) 121),Z3572,Z804⟩,⟨(R u7 Z1132 7),(R Z2563 u58 58),Z3914,(R u7 Z1132 7)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2795,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1528,Z2859,(R u65 Z68 65)⟩,⟨Z631,(R u101 (R u65 Z1692 65) 101),Z3211,Z631⟩,⟨(R u84 Z901 84),(R u60 (R u44 Z2243 44) 60),Z3670,(R u84 Z901 84)⟩,⟨Z1202,(R u60 Z2649 60),(R Z3952 u76 76),Z1202⟩⟩,⟨⟨(R Z295 u69 69),Z1545,(R u57 Z2927 57),(R Z295 u69 69)⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z3304,(R u7 Z713 7)⟩,⟨(R u84 Z952 84),Z2409,Z3829,(R u84 Z952 84)⟩,⟨Z1228,(R u101 Z2736 101),Z4046,Z1228⟩⟩,⟨⟨(R u1 Z389 1),Z1581,(R u121 Z3039 121),(R u1 Z389 1)⟩,⟨Z761,(R u37 (R u7 Z1962 7) 37),Z3390,Z761⟩,⟨(R Z1072 u69 69),(R u121 Z2516 121),Z3876,(R Z1072 u69 69)⟩,⟨Z1288,Z2771,(R Z4107 u100 100),Z1288⟩⟩,⟨⟨(R u106 Z476 106),Z1606,(R u121 Z3142 121),(R u106 Z476 106)⟩,⟨(R u65 Z849 65),(R u121 Z2109 121),Z3589,(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),(R Z2589 u122 122),Z3923,(R u7 Z1145 7)⟩,⟨Z1384,Z2802,Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1392 u92 92),Z2829,(R u65 Z26 65)⟩,⟨Z493,Z1635,Z3155,Z493⟩,⟨Z873,Z2170,Z3615,Z873⟩,⟨(R u71 Z1167 71),(R Z2615 u59 59),(R Z3939 u76 76),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1534,(R Z2884 u64 64),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z651 u69 69),(R Z1734 u42 42),Z3241,(R Z651 u69 69)⟩,⟨(R u84 Z906 84),(R u101 Z2320 101),Z3756,(R u84 Z906 84)⟩,⟨(R u84 Z1215 84),(R u60 Z2664 60),(R Z3958 u76 76),(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1556,(R u121 Z2938 121),(R u71 Z331 71)⟩,⟨(R u7 Z725 7),(R u37 Z1907 37),Z3319,(R u7 Z725 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2434,Z3858,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z1245 57),Z2753,(R Z4079 u100 100),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z421 65),Z1589,(R u57 Z3106 57),(R u65 Z421 65)⟩,⟨Z780,(R u101 (R u71 Z1997 71) 101),Z3501,Z780⟩,⟨Z1103,(R u121 Z2532 121),Z3883,Z1103⟩,⟨Z1331,Z2786,(R Z4113 u100 100),Z1331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1494,Z2837,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z541 u76 76),(R Z1655 u92 92),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z541 u76 76)⟩,⟨(R Z887 u20 20),(R Z2219 u108 108),Z3632,(R Z887 u20 20)⟩,⟨(R u71 Z1175 71),Z2641,(R Z3944 u76 76),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1538,Z2907,(R u71 (R u65 Z126 65) 71)⟩,⟨Z690,(R Z1761 u100 100),Z3261,Z690⟩,⟨Z917,Z2345,Z3780,Z917⟩,⟨(R u84 Z1221 84),(R u84 Z2686 84),Z4004,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z362 71),Z1560,(R u121 Z2942 121),(R u71 Z362 71)⟩,⟨(R u71 Z740 71),(R u37 Z1913 37),Z3328,(R u71 Z740 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2482 u108 108) u110 110),Z3862,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 Z1270 121),Z2762,Z4091,(R u121 Z1270 121)⟩⟩,⟨⟨Z440,Z1594,(R u57 Z3116 57),Z440⟩,⟨Z798,Z2051,Z3566,Z798⟩,⟨Z1125,Z2554,Z3902,Z1125⟩,⟨(R Z1339 u122 122),Z2792,Z4145,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1498,Z2850,(R u65 Z63 65)⟩,⟨(R u44 Z559 44),(R u37 (R u1 Z1666 1) 37),(R (R Z3207 u110 110) u122 122),(R u44 Z559 44)⟩,⟨Z895,(R u60 (R u44 Z2233 44) 60),Z3665,Z895⟩,⟨Z1196,Z2645,(R (R Z3948 u76 76) u100 100),Z1196⟩⟩,⟨⟨Z289,Z1542,Z2911,Z289⟩,⟨(R Z704 u110 110),(R Z1814 u100 100),Z3293,(R Z704 u110 110)⟩,⟨(R u84 Z947 84),Z2394,Z3826,(R u84 Z947 84)⟩,⟨(R u84 Z1225 84),(R u101 Z2729 101),Z4035,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z367 71),Z1568,(R u121 Z3036 121),(R u71 Z367 71)⟩,⟨(R u71 Z748 71),(R u101 Z1938 101),Z3382,(R u71 Z748 71)⟩,⟨Z1054,(R (R Z2487 u108 108) u110 110),Z3873,Z1054⟩,⟨(R u121 Z1277 121),Z2768,(R Z4103 u100 100),(R u121 Z1277 121)⟩⟩,⟨⟨Z454,Z1600,(R u121 Z3136 121),Z454⟩,⟨(R Z805 u76 76),(R u121 (R u106 Z2096 106) 121),Z3574,(R Z805 u76 76)⟩,⟨(R u7 Z1135 7),(R Z2565 u58 58),(R Z3915 u100 100),(R u7 Z1135 7)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2796,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1529,Z2860,(R u65 Z69 65)⟩,⟨Z632,(R u101 (R u65 Z1698 65) 101),(R (R Z3232 u59 59) u64 64),Z632⟩,⟨(R u84 Z902 84),(R u37 Z2278 37),Z3746,(R u84 Z902 84)⟩,⟨(R Z1205 u20 20),(R u60 Z2652 60),(R Z3953 u76 76),(R Z1205 u20 20)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1546,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z3305,(R u7 Z714 7)⟩,⟨Z954,Z2411,Z3830,Z954⟩,⟨Z1235,(R u101 Z2740 101),Z4052,Z1235⟩⟩,⟨⟨(R u1 Z396 1),Z1582,(R u121 Z3040 121),(R u1 Z396 1)⟩,⟨Z764,(R u37 (R u7 Z1971 7) 37),Z3449,Z764⟩,⟨(R Z1073 u69 69),(R u121 Z2519 121),Z3879,(R Z1073 u69 69)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2776,(R Z4108 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3143 121),(R u106 Z484 106)⟩,⟨(R u65 Z856 65),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3593,(R u65 Z856 65)⟩,⟨(R u7 Z1148 7),(R Z2591 u122 122),Z3924,(R u7 Z1148 7)⟩,⟨(R Z1388 u92 92),Z2803,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2455742 ok2455742)
