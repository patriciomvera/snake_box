import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1447635 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 68725718605909) (lf 17314234372) (lf 17314234372)) (node (lf 10404369013426501148690) (lf 16980484269) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1450159) (lf 3547567) (lf 1450159) (lf 1450159)) (node (lf 869299194305118384) (lf 3506539) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 148437157003280) (lf 139103053766813) (lf 148437157003280) (lf 148437157003280)) (node (lf 4228112407) (lf 974899) (lf 4228112407) (lf 4228112407)) (node (lf 12752191638) (lf 3195163) (lf 12752191638) (lf 12752191638)) (node (lf 6241787981) (lf 3408255) (lf 6241787981) (lf 6241787981))) (node (node (lf 1220629) (lf 69825498701911) (lf 1220629) (lf 1220629)) (node (lf 53330676293657) (lf 8255135803) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399665309) (lf 3522869) (lf 103916399665309) (lf 103916399665309)) (lf 1712273)) (node (node (lf 47830836387863) (lf 1585320401323032608) (lf 47830836387863) (lf 47830836387863)) (node (lf 1342130966160048171) (lf 115457101795695841518534718) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 69823350956091) (lf 3178833) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509781))) (node (node (node (lf 4630814725) (lf 68725987057749) (lf 4630814725) (lf 4630814725)) (node (lf 119859250970779) (lf 8523735147) (lf 119859250970779) (lf 119859250970779)) (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 5704818693) (lf 3391859) (lf 5704818693) (lf 5704818693))) (node (node (lf 11678236816) (lf 139103322218701) (lf 11678236816) (lf 11678236816)) (node (lf 12819095707) (lf 1666398940255895602) (lf 12819095707) (lf 12819095707)) (node (lf 1581241) (lf 3391773) (lf 1581241) (lf 1581241)) (node (lf 7315496973) (lf 1409068) (lf 7315496973) (lf 7315496973))) (node (node (lf 46732801122323) (lf 12913153249393756520478) (lf 46732801122323) (lf 46732801122323)) (node (lf 123705863938193) (lf 1711436586065690716) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 3277119) (lf 139100906021021) (lf 139100906021021)) (lf 5704933395)) (node (node (lf 14429708439) (lf 1013431976446263456) (lf 14429708439) (lf 14429708439)) (node (lf 59926672416781) (lf 17114579134) (lf 59926672416781) (lf 59926672416781)) (node (lf 12953575599) (lf 3490133) (lf 12953575599) (lf 12953575599)) (lf 1794139))) (node (node (node (lf 1253513) (lf 68725718556749) (lf 1253513) (lf 1253513)) (node (lf 10478164982626875768844) (lf 17047609518) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 169328347856932) (lf 3211543) (lf 169328347856932) (lf 169328347856932)) (node (lf 14564335815) (lf 3219847) (lf 14564335815) (lf 14564335815))) (node (node (lf 3288473609) (lf 121510330736797) (lf 3288473609) (lf 3288473609)) (node (lf 1318945) (lf 8523849851) (lf 1318945) (lf 1318945)) (node (lf 11585104751532957843482) (lf 3326251) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906611405) (lf 1572928) (lf 15906611405) (lf 15906611405))) (node (node (lf 46730922074117) (lf 140202833862815) (lf 46730922074117) (lf 46730922074117)) (node (lf 29140078338053) (lf 16980345020) (lf 29140078338053) (lf 29140078338053)) (node (lf 139100905971885) (lf 3408193) (lf 139100905971885) (lf 139100905971885)) (lf 1531274456545656852)) (node (node (lf 1261025489527685140) (lf 13355992209000642732074) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4228259887) (lf 3227907) (lf 4228259887) (lf 4228259887)) (node (lf 17114325167) (lf 3277151) (lf 17114325167) (lf 17114325167)) (lf 14967087323))) (node (node (node (lf 112710479126669) (lf 139103322218715) (lf 112710479126669) (lf 112710479126669)) (node (lf 2214846491) (lf 15973613744) (lf 2214846491) (lf 2214846491)) (node (lf 12617973941) (lf 3408153) (lf 12617973941) (lf 12617973941)) (node (lf 181426532859980) (lf 3441021) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 11879587985) (lf 9298167940976811278492) (lf 11879587985) (lf 11879587985)) (node (lf 35736342732825) (lf 8523833451) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466222637210) (lf 3391797) (lf 104466222637210) (lf 104466222637210)) (node (lf 15101206733) (lf 2064508) (lf 15101206733) (lf 15101206733))) (node (node (lf 98966516727957) (lf 1008928926708973726) (lf 98966516727957) (lf 98966516727957)) (node (lf 1507504) (lf 2089087) (lf 1507504) (lf 1507504)) (node (lf 9298023808194401632412) (lf 3195211) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1761367)) (node (node (lf 32437673631771) (lf 8389501005) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416605713) (lf 3350935) (lf 35737416605713) (lf 35737416605713)) (node (lf 175926223028272) (lf 3514795) (lf 175926223028272) (lf 175926223028272)) (lf 1810525)))) (node (node (node (node (lf 872488965) (lf 51133398294557) (lf 872488965) (lf 872488965)) (node (lf 120407194837147) (lf 15906480301) (lf 120407194837147) (lf 120407194837147)) (node (lf 1450157) (lf 3178761) (lf 1450157) (lf 1450157)) (node (lf 869299194305118368) (lf 3285391) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 1302673) (lf 123709890928845) (lf 1302673) (lf 1302673)) (node (lf 6375596055) (lf 1007699) (lf 6375596055) (lf 6375596055)) (node (lf 1507478) (lf 3244315) (lf 1507478) (lf 1507478)) (node (lf 6241755205) (lf 3539327) (lf 6241755205) (lf 6241755205))) (node (node (lf 29138736029715) (lf 53332690001951) (lf 29138736029715) (lf 29138736029715)) (node (lf 106113677910173) (lf 2072701) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021045) (lf 3359035) (lf 139100906021045) (lf 139100906021045)) (lf 15101206673)) (node (node (lf 1252047977422446610) (lf 1013431976714764496) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1417261) (lf 140203773386943) (lf 1417261) (lf 1417261)) (node (lf 69823350956079) (lf 3211601) (lf 69823350956079) (lf 69823350956079)) (lf 14564384981))) (node (node (node (lf 1122313) (lf 53332555767837) (lf 1122313) (lf 1122313)) (node (lf 1286173) (lf 69826438324271) (lf 1286173) (lf 1286173)) (node (lf 3959857203) (lf 3244303) (lf 3959857203) (lf 3959857203)) (node (lf 14295867589) (lf 3252619) (lf 14295867589) (lf 14295867589))) (node (node (lf 1187857) (lf 123709890863261) (lf 1187857) (lf 1187857)) (node (lf 14966579355) (lf 1040503) (lf 14966579355) (lf 14966579355)) (node (lf 1515673) (lf 3440925) (lf 1515673) (lf 1515673)) (node (lf 14832771277) (lf 1474612) (lf 14832771277) (lf 14832771277))) (node (node (lf 29139004497941) (lf 123710025195735) (lf 29139004497941) (lf 29139004497941)) (node (lf 7084274890716363292816) (lf 208915598770268) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472885) (lf 3326271) (lf 139101174472885) (lf 139101174472885)) (lf 1744981)) (node (node (lf 117658348617879) (lf 1013430876934635680) (lf 117658348617879) (lf 117658348617879)) (node (lf 103365905588364) (lf 140203706269886) (lf 103365905588364) (lf 103365905588364)) (node (lf 12953575583) (lf 3539285) (lf 12953575583) (lf 12953575583)) (lf 6376104027))) (node (node (node (lf 24740957888517) (lf 68725718556701) (lf 24740957888517) (lf 24740957888517)) (node (lf 103914654638235) (lf 16040960209) (lf 103914654638235) (lf 103914654638235)) (node (lf 169328347856916) (lf 3227927) (lf 169328347856916) (lf 169328347856916)) (node (lf 114362498449544) (lf 3375485) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 5435957257) (lf 139103053717661) (lf 5435957257) (lf 5435957257)) (node (lf 18144022470681) (lf 8389615723) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104749883086422042) (lf 3178801) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832738445) (lf 1736788) (lf 14832738445) (lf 14832738445))) (node (node (lf 46732801155093) (lf 140202699612375) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557138469) (lf 139104060407996) (lf 3557138469) (lf 3557138469)) (node (lf 139100905971869) (lf 3440961) (lf 139100905971869) (lf 139100905971869)) (lf 120960776315076)) (node (node (lf 1261025489527685128) (lf 1941613) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7449485359) (lf 3252619) (lf 7449485359) (lf 7449485359)) (node (lf 17114325151) (lf 3375457) (lf 17114325151) (lf 17114325151)) (lf 14832853147))) (node (node (node (lf 112711552966797) (lf 123709890977949) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228128799) (lf 15839396016) (lf 4228128799) (lf 4228128799)) (node (lf 12349513876) (lf 3424537) (lf 12349513876) (lf 12349513876)) (node (lf 1786060) (lf 3539325) (lf 1786060) (lf 1786060))) (node (node (lf 7674638256168252833928) (lf 1826911) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 8523833435) (lf 53328528777241) (lf 53328528777241)) (node (lf 12617998490) (lf 3424565) (lf 12617998490) (lf 12617998490)) (node (lf 14027432081) (lf 2080894) (lf 14027432081) (lf 14027432081))) (node (node (lf 116558702772373) (lf 1843297) (lf 116558702772373) (lf 116558702772373)) (node (lf 12349472904) (lf 14093884496544902529118) (lf 12349472904) (lf 12349472904)) (node (lf 1564735) (lf 3244363) (lf 1564735) (lf 1564735)) (lf 12618104422856248672278)) (node (node (lf 32437539397651) (lf 8389500973) (lf 32437539397651) (lf 32437539397651)) (node (lf 1369121227842879504) (lf 3416479) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 175926223028256) (lf 3539297) (lf 175926223028256) (lf 175926223028256)) (lf 53332555817045)))) (node (node (node (node (lf 2483101701) (lf 68725718605853) (lf 2483101701) (lf 2483101701)) (node (lf 120409073885339) (lf 139104127393965) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879686289) (lf 3244301) (lf 11879686289) (lf 11879686289)) (node (lf 869298094524989600) (lf 3482023) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 1433745) (lf 139103322218709) (lf 1433745) (lf 1433745)) (node (lf 6375858207) (lf 1007667) (lf 6375858207) (lf 6375858207)) (node (lf 1556630) (lf 3277083) (lf 1556630) (lf 1556630)) (node (lf 5167947789) (lf 1245208) (lf 5167947789) (lf 5167947789))) (node (node (lf 46730922074131) (lf 69825498701855) (lf 46730922074131) (lf 46730922074131)) (node (lf 123705863954589) (lf 208915598884972) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399599773) (lf 3391803) (lf 103916399599773) (lf 103916399599773)) (lf 5839167571)) (node (node (lf 10671562903) (lf 8302034753247350751392) (lf 10671562903) (lf 10671562903)) (node (lf 26941055131661) (lf 17114710238) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823350956063) (lf 3391829) (lf 69823350956063) (lf 69823350956063)) (lf 15101272279))) (node (node (node (lf 145136608681988) (lf 68725987057741) (lf 145136608681988) (lf 145136608681988)) (node (lf 10477894764999764770828) (lf 8523735087) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3557187603) (lf 3260687) (lf 3557187603) (lf 3557187603)) (node (lf 14228750533) (lf 3449251) (lf 14228750533) (lf 14228750533))) (node (node (lf 1140957193) (lf 139103322218653) (lf 1140957193) (lf 1140957193)) (node (lf 12819095703) (lf 8523800663) (lf 12819095703) (lf 12819095703)) (node (lf 11585104751532957909034) (lf 3490077) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832738501) (lf 123157785346106) (lf 14832738501) (lf 14832738501))) (node (node (lf 46731190542357) (lf 140202833862875) (lf 46731190542357) (lf 46731190542357)) (node (lf 8265006124671624773784) (lf 16980476124) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472861) (lf 3350935) (lf 139101174472861) (lf 139101174472861)) (lf 1531274456545771540)) (node (node (lf 1253401) (lf 195720318058532) (lf 1253401) (lf 1253401)) (node (lf 1062952877965025420) (lf 3162371) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 17114341567) (lf 3359063) (lf 17114341567) (lf 17114341567)) (lf 6241869851))) (node (node (node (lf 9887797121270329483268) (lf 105181121531399715726917660) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103914386186381) (lf 130857723101360) (lf 103914386186381) (lf 103914386186381)) (node (lf 169328347742228) (lf 3277079) (lf 169328347742228) (lf 169328347742228)) (node (lf 118761216065672) (lf 3391869) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 5436219409) (lf 139103053652125) (lf 5436219409) (lf 5436219409)) (node (lf 35736342749209) (lf 8389615707) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 3326257) (lf 105016045559963) (lf 105016045559963)) (node (lf 184723389906960) (lf 1753174) (lf 184723389906960) (lf 184723389906960))) (node (node (lf 29139004465157) (lf 140202699612319) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557072901) (lf 139104060407996) (lf 3557072901) (lf 3557072901)) (node (lf 139100905906333) (lf 3506497) (lf 139100905906333) (lf 139100905906333)) (lf 990910679573102740)) (node (node (lf 1261025489527668744) (lf 8389501035) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1450033) (lf 3285391) (lf 1450033) (lf 1450033)) (node (lf 1581121) (lf 3408225) (lf 1581121) (lf 1581121)) (lf 14967070875))) (node (node (node (lf 112161730035853) (lf 139103053766869) (lf 112161730035853) (lf 112161730035853)) (node (lf 2080595991) (lf 1007735) (lf 2080595991) (lf 2080595991)) (node (lf 12617949332) (lf 3490073) (lf 12617949332) (lf 12617949332)) (node (lf 1679437) (lf 3359103) (lf 1679437) (lf 1679437))) (node (node (lf 1812111379) (lf 53332690034775) (lf 1812111379) (lf 1812111379)) (node (lf 53330676293661) (lf 8523833403) (lf 53330676293661) (lf 53330676293661)) (node (lf 12752216218) (lf 3473717) (lf 12752216218) (lf 12752216218)) (lf 1843409)) (node (node (lf 1237015) (lf 1585320401457348640) (lf 1237015) (lf 1237015)) (node (lf 58827831877675) (lf 14093884496544902529086) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356244527) (lf 3260747) (lf 35738356244527) (lf 35738356244527)) (lf 122060287959190)) (node (node (lf 50031738724379) (lf 68726792233005) (lf 50031738724379) (lf 50031738724379)) (node (lf 11879702701) (lf 3449251) (lf 11879702701) (lf 11879702701)) (node (lf 1441187619047604256) (lf 3424613) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 68725987057755)))) (node (node (node (node (lf 4630618117) (lf 53332555767885) (lf 4630618117) (lf 4630618117)) (node (lf 102265185861787) (lf 1957999) (lf 102265185861787) (lf 102265185861787)) (node (lf 12953460881) (lf 3162383) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 3359091) (lf 1613893) (lf 1613893))) (node (node (lf 1433759) (lf 123709890928797) (lf 1433759) (lf 1433759)) (node (lf 14966595743) (lf 679987) (lf 14966595743) (lf 14966595743)) (node (lf 1515701) (lf 3326235) (lf 1515701) (lf 1515701)) (node (lf 7315628109) (lf 1277980) (lf 7315628109) (lf 7315628109))) (node (node (lf 29139004465171) (lf 69825364451415) (lf 29139004465171) (lf 29139004465171)) (node (lf 106113677893777) (lf 208915598884956) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021037) (lf 3244351) (lf 139100906021037) (lf 139100906021037)) (lf 6107603027)) (node (node (lf 14429659287) (lf 1013431976714698912) (lf 14429659287) (lf 14429659287)) (node (lf 59926672416805) (lf 17114710206) (lf 59926672416805) (lf 59926672416805)) (node (lf 11732696719070832476190) (lf 3424597) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15101272277))) (node (node (node (lf 1187977) (lf 68725987057693) (lf 1187977) (lf 1187977)) (node (lf 10478164982626875818004) (lf 17114718383) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 3959840787) (lf 3326223) (lf 3959840787) (lf 3959840787)) (node (lf 1753287) (lf 3187075) (lf 1753287) (lf 1753287))) (node (node (lf 3288473613) (lf 139103053717709) (lf 3288473613) (lf 3288473613)) (node (lf 14966579351) (lf 974935) (lf 14966579351) (lf 14966579351)) (node (lf 11585104751532957909018) (lf 3522845) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906480325) (lf 1523770) (lf 15906480325) (lf 15906480325))) (node (node (lf 29138736029701) (lf 140202833862871) (lf 29138736029701) (lf 29138736029701)) (node (lf 8265006124671490523280) (lf 16980476092) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103915996946589) (lf 3375425) (lf 103915996946589) (lf 103915996946589)) (lf 1531270608053633044)) (node (node (lf 10330320810210796666888) (lf 7315742763) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3288719403) (lf 3195139) (lf 3288719403) (lf 3288719403)) (node (lf 17114325179) (lf 3277149) (lf 17114325179) (lf 17114325179)) (lf 6376087579))) (node (node (node (lf 95118293082253) (lf 123709890978005) (lf 95118293082253) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 130857723101360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916265447573) (lf 3375385) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761216049288) (lf 3416479) (lf 118761216049288) (lf 118761216049288))) (node (node (lf 10805715081) (lf 8265136760400524181660) (lf 10805715081) (lf 10805715081)) (node (lf 53330676293663) (lf 8389615675) (lf 53330676293663) (lf 53330676293663)) (node (lf 12752224443) (lf 3375413) (lf 12752224443) (lf 12752224443)) (node (lf 15101206733) (lf 1835104) (lf 15101206733) (lf 15101206733))) (node (node (lf 117110136348821) (lf 140202699579551) (lf 117110136348821) (lf 117110136348821)) (node (lf 12349472904) (lf 139104060407996) (lf 12349472904) (lf 12349472904)) (node (lf 7084401006900703232156) (lf 3522881) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 120960776315028)) (node (node (lf 1269787) (lf 68726792478765) (lf 1269787) (lf 1269787)) (node (lf 35737416622125) (lf 3326211) (lf 35737416622125) (lf 35737416622125)) (node (lf 1441187619047604256) (lf 3490145) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 122060556427418))) (node (node (node (lf 253969) (lf 121510733455517) (lf 253969) (lf 253969)) (node (lf 6375596059) (lf 974931) (lf 6375596059) (lf 6375596059)) (node (lf 1556664) (lf 3522841) (lf 1556664) (lf 1556664)) (node (lf 5436448837) (lf 3383707) (lf 5436448837) (lf 5436448837))) (node (node (lf 1812127763) (lf 69825498701915) (lf 1812127763) (lf 1812127763)) (node (lf 35736342700049) (lf 8255266875) (lf 35736342700049) (lf 35736342700049)) (node (lf 103916399665325) (lf 3506485) (lf 103916399665325) (lf 103916399665325)) (lf 15101206673)) (node (node (lf 47830433718291) (lf 1585320401457250336) (lf 47830433718291) (lf 47830433718291)) (node (lf 58827831894059) (lf 14093884496544902398014) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356244511) (lf 3342667) (lf 35738356244511) (lf 35738356244511)) (lf 122060220711062)) (node (node (lf 10404368998033204142098) (lf 16980484301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953460911) (lf 3514795) (lf 12953460911) (lf 12953460911)) (node (lf 175926222913568) (lf 3457381) (lf 175926222913568) (lf 175926222913568)) (lf 53332555816989)))))
set_option maxRecDepth 524288 in
private def p1447635 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21407580a901f903ae0a2813a810b02140a280ea810b021400d819a86cb062c11881d2862b012c05c8338836306c41674269877e0f2c20c811280ab01541a64085828a021409d4183808a0e2a068c0d10699060613d80d3022a0bf41cc841e8273021409c4169861a0c540314107809a041a061c1290185041e109836481ff0f541654039838609a4131803902d5030e061810702d1030e0c0818301fe030a232c0f708c902b609180ad023d05c60b8811e851b0aac0b1828d05b911ae0268213063d11a60a1813888cf0f0c21d4465861a0c941f9807f057e04ba0a5c14302960ebc0b083b081bf0d6c06f830a88c30ac41af43f583ce0fd2187c14f061d09d6159827483ff07fc11f825c8487081412140c781a609ec2308110806b03c4130825d006a0294185404781aa0d3417780470225030e06380c30051020e04181f6885b0acc13b82c488030f2c1e18209080210b2231c3e507ad0dce16f837304b90146022805105dd0fbe02b83ee88c30a941624243856a0b1a11ec243047a0fca1f0c04b01720f8408a445f822a0444027834c88bb0c2418582ef069a010c08943df84120f6602983d907360e641a0836707c50f660298419058e0e2415183de872b0e5416340bb81760f6216ac24104860d22142c28505a906c60d882d0830b07e41684107818e041c0c24365817207341b28070862f076c18b807087e3049c1f8445b86ae0f5a1c8c0b702f50de6060837885e705ec1fb839e800b013c19c817f000a0bca080c10902010a7e14f839080f7018402f807a887b04140dd843c87d70fac1654313825a04bc137807f06260662059c0790166023a1e7c209079d02660af817b013204ba13ac27505890a2e14582dc88b302fc18542c185460afc16084578346066222ac0b502f5114e060817e84cf06e41334451837a099a227c34d06b50dbe05e817a842b068c10a41a183f609720cfc1a1033e074217bc42906aa05ea17ac2f70331073e1a18132834707340d181ce842b0bd41b78214889b02d40af817a814702d4051807083d7071c0f581cc80030004031444b80a60e5a224c38f07ca05ea210c1c703f60732156c2ad07690226044809688270efc08a439787a605841cb42fb85f60f4a1cbc3f702f50e3e15e8161071d0c5e1b683168723013410581cc840f07ec1038198871f0ab4209438b839207321c4c05302250e060aa82d085e70bcc03a435982de04f21a6c10d05e10d2e0b7813684f30bc413c835a866b0d341a54331869a0cd2193c34d06610c4e1a6832686230e2c189430787220d62177c39105dd00861c7802085530e5c1c482a884e30e041384021860e0082185c30b00410c361868020800300042108310873f014c1e942ef85de00021a2c345072e0e821a1c39f0685111e12682e8888b093c0de81e504c503f608280fd00510e1e1cf8386824301a4090444383e20ba21f1c3e3022511061ea8114863f0c7c1634297835606c414b438385620b1a186c383061910fe0f98138887b0a0c14b443b838a07320b5c29b0362066a0b4c16b02d200a21ffc10707fd10e60b88173005110d621a826c886f0a8414f8430886b061c0cb443385620b7a176c38f05da0002218c11307bf0f7c0e6435f841e0b1a0ccc35f03310de6029831d80ea0c741bc833f022510be10e81f6885b08240e6441b854607321f1c2a703990e36164831f8836073218dc38d06350c06180831e86130c2401043e187c601d21adc35b03310d961f0836488570304038435d80a6073a17ac19905ea0d72214c37906390bce179831a881b1034162442781820fac162442580a604521b6c39f06d90d260108167061a0e0c1a4439d873a0e7c19b4101820200a2211c27f033510861c882ee883f0ac416240cf87aa0b12066c0a9010d008e0668023019d107615e812c88370e641b3c38d06cd106615282c686b30d640cc441780ae102a196c27305990bfe17f832c882b093c174441384820b7a208c233081f052416841ad82a60b420c6c1ad031906de0db826a881b0b7c1f38392881708cc0eb4329872e0ca2204c3f702290b5e14082d6880f040c140829a835f098c13580a7019506b60d781ad05990ce608a82fb86720bec1f44405856209ec1624403856e0b1a200c2a3058d0cae1b3838d06550cbe180832e87ff03fc01443fd841e02421fdc1c5039d0fe6188832187220c821fbc3bf06a10fd60de826a86fb0e341be437387ce0dca1f9c02103320c241c8835887e3047c09180ad00d50fbe11381d687db08940eb43eb879a05fa1bbc37906ed0e5612e8395072e0dd21f4c35102fd0f961f2839c87cf0e7c1ce43e5873e0d3a1a0c30106810f8e19c83e1872e0c621efc369067d0f7610982c6870f0e1c15443db80420034183838f06050c3e02b811c85f3008417c830e87b3083c12e43d7818205ea1eac2fd07310da617f836887a7042c08943d1879a05ea1e7c0c102f60b1c1e6c35107970e5c1ca43c98386099a182c08703ed0bce1c6835280f7000401082ef07220c2200ac091011e005403d830505e3000417982f0870b0cf41bfc38506fd0f1e085811086af0c041ab43c582da05bc0ab43c3872e0d9219dc22505990bf617e833a8783070c084829885ef000417c82f6877f0e5c19c4333804203ec183838f0665031606480c500510ef611082350335) (ReplayFast.packedGroup 6 0xee402283ab047e014c0c082b1008e06fc1d3805102f605e407e80b5017e0ebc0cc839d07a5014611f8053003e0d440f08412808f08fc02981810752040c158816102ca058c1d78047074e01440a2801b050603b2023c05301720f74109839b06ae0d04197817f051a011a028c15b02c209041d7404587660ee4022819f03b20ecc155812700a20ea4051c10301b10146158823f080a04ec07b839b06ae05ec09f80b70402071c154404587720b640a683b5038a08fc158812708d60e9c08c8141029e0ebc1d48161080a04ec07b839307360e6407c834307ce0d5c1808367086605ec2268247016e0be4190805100fe043c0c18045015208440514051838a04c406e805108ad0aa6028831e835f058c0b280c1035d0a36017809080b3052402c4081810202320d7c461009606bc1cd80d506ae0d04197845d08a600bc1fe41af88c2012c2204195837a06540d7424982c20304224413f85620f3c0bd8179016a02fc07b830d05f20dc409f8249081906661468332827f09f413b819881e704fc09b4057824e015c08d4055866603cc077805505b90a8603683f0853b061c1364275880a034c09d839b01ee0a741ab84548483051423941ef84ea0a120d3c16302ca1014069839b053a0d5c1a0817f08be090204fc09f0172012c1cb409f8216058400f82b1069e0d441a183e7077e0f2c097843307a6107c201809f03de010c0d3429d880a03e41cd830b0682117a121c0d504850a2e141829a84eb035405c804b02f60d44121c3bf0796044c20f82750486043413c42858172012c204817a842f101c1d440c3842e030a130c30f074d069e0d38312848b027401f816881530ae40544033856200ca054c2ab01510656007819480930124086811283d702e402680708147028c0f583f280670ae415d82a3006502de05a80b6845308a41424241816a1162004c009069906fe05c81be80b7046c0ed8153039601b402d42238202036210fc4230336085611482cc83e70af41d7814303b70b441678219084506c607b821e804300841db40b7817e0c22010c175039600441118021075602dc0cfc15b030b049c08f40db86520c6205bc3a507720ac41e7402180420eda019c215083500861208033047e054c1d3814b04160134060836f01b60d541bb80c1016e008206dc35306aa0c6c1bb81db00e902de12280b706e60dd41e1841a8043098406d834f06a20f9c1e18020806700cc0b0815b04820ebc23482d103e60ef40d882368043067c0104033830a00ca08ec127023100ce11f8463047e090414e80c101b602dc13083d706a20d4c1e1831b006604740cf4033818200840198075023b010408e4021836a0d8c1b0830700420ae4145429d88b60dea120c223075508fe00883a4844700d41d8421f885a0e2a0f0c2b1069e0d441f3826905ba084414480d503c106fe10981be83c30efc13481130402113a068c38901a2109201ac3b3006a00441db83a507be0ee201ac011074a0edc1d980c108960ebc01a81f90416103c1d3406383120d7201ac011074a0edc1d98053018207ec1a8831906ea07841eb817f0856097401a82410622018c090c10d02410826191808080ab0d1420e404786120c2c0238054816f091405b41218092082205ec0bd024108260e4843083b700cc13041bf87a20e0a0d0c3bd05a106560e08194825702840ed412187a2118207ec0850751036e11f81a081af06fc1d0406581fa035a008c12b02420194008810101b502a614482a9015107ee1df83c307c507860b2839080ab015408840b7816e09720dfc3f7078d05b60b0836f07ca0e3a0a6c2ad0775019e12982e4803f007c1d2812b055e019c09141218256048a061c223033500e601484390241007e00f82ab07760abc127829d054205341dc803907660e2417e839903ca06f413181f9059209cc13d829b02060ea201cc0c3003e0aac1dd82af049e07840ee8069051e06f40148039042e098a061c01f05560eec157824f0185053600f82ab07760abc1278415087207940df8263045208640cd4109888e066a061c2eb078210e200fc01f076e0ecc0298109076210dc104820b07720e9c0a680c282130abc0ec8471003e0ecc02983b7053a0a841c48437066e0cfc10581fb068610a4236810902b605bc1d7812f013a0fe2084c3b7003e0ecc23882af07be0ee412b810903820ba410f829a803f11c400f812902da047a10fc2530845065e1c2826c81f705bc092401f87620edc0cb82af03b2007c020804b074e078c1b281d701c3087c0cd401f81820aac14e82a102260cdc19f82fd068610a41a9839908a605ec16282c706be09d407881a704f607f40cc832706620cd407d801f0062059c03783f901c10abe15783b4832f11c41dc82af076a095c08482a103c6003c0e0840b0536065c203811304e6061c1d4833d01a60dfc136436583c60d9223ac415076906de11181e7036d087616881b1043a066a239c139033511c615583ba84af10e417482e704ae11be147802886bf0a741af446d80a610aa205c0410096102c1d3422f843a08bc0cd4419874e02141d743f9807e01fc1fc806287ab0ecc1d3823307710b5e188806282670ee416b83a881c30384099405580aa04521e6c22d02920b4a1d0c16102f50e2e07c83f2827705e41e6840481d7028403840a987420b72042c145026e)) (q (ReplayFast.packedGroup 6 0xd441a9834306520c6c09680b303d60f0c0e68183038e0b5c06f405383ca077200cc3a700320ef4031805500320b44207815500b201ac1cf8337067e0da4029842905fa0d4c1a1810b00120ea41db83b501820de42368421038a05dc018805f00c2068c232406b80c6015400c840f00b20e7c17e8353059a0b4400483b70846095c060806704a605dc14981f700d3024c04a802e80b30eb4060805880c70e9c00c822d0152066c0508439049a03241e4405980120bcc1d7405587560e9c00c804782a602d40d6401980320ee201cc00f0325006601c805500720eac0238351077e0e7c1d7816f0031011e1ec81f904020844004817b0162114412681bd02f203d402383a90516066a022c439008900e608e83b900120e9c0a083af056e0f3c1db806d024e05c401c81d907e100e61d383b5049e00e4028c0c50792086c0cd822b04cd01261dc8401076d00ce085843080130024019402d809a0c0403a804d01720c0419781eb011e024401682448013002406080bf00b2014c024801f038a01440ad83b705d2094403183af02ba0e7c08582f9066e0cfc1b4806880c70764036806b01f5002602c804900a6007c0e280510026018c18c831b077e0f0c1a98389073e0fec0bf800901e20d1c0b3406380b2014c024801f038a014403a8063075e05741cf810b05f60cdc19f803106d20be4034c2c1070d018e02c805300e2017407d404982b611d402480c1076d01261da80b700b2018c029804906320efc0fd839f04160ebc1d381490695012602c801f00a6004c034807100ea02f4078803105f205a41a48049021a07240908337040e0afc1c340bd800a05fc1a883bf0092000205bc15b082a0eda05ac2cf0442108a054c27f046a0b32051c0c1009a07ac06d809a8143111c10f409f84fe085204dc20b011d018e03183b8811b06d412f40638026018c1dd408783760414145406380c6067c02a408180060f6a028c0a500a101de134835080d3026c075406380b2056c1ec821300330b9c14782e904a2111c0cd83a7008a031400c4059833e0eaa02ac3ab07be0eda028c09b01420c5a022c2e905ce0944237403380260eea010c06d00d500660dc801902020082017c0f50041009e01380770279009e1d383b7009a084c23a808f065610ea004c00908490086007803a8027009c01081cb0586004c1d383d5005e0e041d4402f805e0edc11f80c1004e008400983a700660eac06980d708220eba019c013074e00bc1db8027004208fc20883af04920ed40f184168027008401382c3002600cc11781328067004c0178033075608fc05c804b072e0ebc069828502b604da009c02f00660eac1db823f0172012c1cb83af0042009c03681470752034c009822f00b2075a009c23f0172012c19c80f901ee0a140b283090642045419f837705fe10a41cb802103c60f840ff8071076a0f6c02f8013010100ce1db823f0172022c019811d076e009c010823f0296050c0bd83af069e0af412483e7076a0aac16f823b03ba01a4043842f045e074c01ac18b033500ce013802103c60ed40b683af02860472017c027004208940f383ed037a076c020833b07ea098c13980a703a6061c01783ab00aa065c08a402f822e088a010c3b3004e08fc0108051005e0eac00f803500a6096c0de8055084a0cdc19f82fd07ce0da41a98045074e08b41358263016208ec0bb80f505320a1c01982e0808b08fc1d9802f0756009c01a81bd00aa109417e8353067a0dfc0288021017205dc1f0800b00b609cc21a402f876600bc02283b280b703d414d4051847e009c010815b02c20ebc02883ab006a06f402a8063074e06f41d5806d02ea022c18a80f50536108c10c8263032a092c0c74045804e08fc093805a80430ecc013823f00420eac00f803500a6096c0de81e5076a07140228055050a10941d38337067e0bf411683e706d20d4c019817b05be02c411d845080ab0eac0698216808b009c11f815b02c205940b183af00aa0ea402283a700c705241e6813908450156140814704520b4c21f819a808b034c212831507c20cfc07c836900c60f6a010c3b3004e014401083a702a60112010c027047e02e4026817b069e0d441a983c3063601c402a83b7053e008202ac3c307ce013416c81e503e60ed40a682dd038a10ec1fd805f0346080c0c4828905e9014601383b3029601160ed802f85560082013c23f004e0edc06083b9005e0eac05483a9008a05ec05e809f0831011611f83b9005e0eac05483a9004e0edc0b081af083100be01783a90772009c1db804500a202f41304051805e02d41d4402f877208fc01383b7018210141cd8357024e067c028817c804f08fc1dc80a3075602a41d4801f0562009c0f783a7010a0ebc04f810b02f605e422680bf00a9009e11f83b901460eac05483a9008a079c0b0816502c60ebc04283a70172012c013817f062a090c1a84027847e02a41d483a7020606f402580b9003e0ac403682d902ea0ccc015802f011a0e6c1d18383083e07e41398295050e0b6c11d82650196009c148408d86820cbc08a81130122023406a810d040a0d3410440a9834e09d2051c0a90752049c05140b582b6058407983ae81530ee4202839b06ae01140f3823f024e0fbc1d380b902fe014607a80d8808f05ec0bc80b5017e03dc0d8830b07360d0406840458766) (ReplayFast.packedGroup 5 0x5bc1db82e7051e014c06281b6801309f413b80c101f203dc073823d00120cfc1bb825f04ba07f4183836303690026060811108be0a941ad81fd072900160608009000a114a004c0c1003e03e407b800d00120cdc17e836d06a60e640bd82c505aa0d24151812a801b030400f82a5054e0b141c9839b06da0d5c0bd82d502560d22004c113009e010c03d82ed0606003400482c4801b0e6c180800d00e5006608582b7058a109c1c9839b01f203dc1a18357068202641e98309009e010c17740158002015c1d94009856a10b416282cb054a0834004400586a20fac2138005077e08340fe82a5056600261ad811300860bc2003c2550105000600980010775000e03b817a8003006400183b70416013405c800900020ed40138001076a001c0e2801900060edc105806d009a0054174816f075e00cc1f883aa802b07c412c8173015e0492003c019000600541db820b009a02e41668281075210ec07b80f906d60c0419781eb00ea024403080808003006400183b70416013405c800903b200740bb835106a60ca41e1831b013602440e881eb013a00fc0038000803b00640458003002a00b412b817500da008c01782e5006e0a0413f8293003900de00c8003002a0ba40b783af05ca0a1c07a808b005a095c01583b7041605d40368023009a02e4167803b033607a4024805d03d6028c18c842900f20ca41e181fb0122106c0e883ab034a00da024c1dd03be064414d403b81ea00ac105804d017206740d581b30076002c03a831908520ca41e181fb01360244059841b075601f401bc151075203dc07480e504e20fca017c0f50032000c12b83b7041605d4045806d0046013405c81cb04a608dc0d581b3052e00ec171800b00ea0c640fd81850755007600e802e805b0b44166842304a607dc1748135019900561db804d001201241a8836e800700640458003002a087a013c17708ce0d4200ac015031e072c10c824d088e0b3422882e508720a4c01b818d0325005604f8053082a05cc10f821900b1000e00c80b90772084c026802d076a10ec1b5832f01220c0403a800300120d5c0bb8031038a009c02983af056e0e3407481a90029014e0b78108804f00b400c80b90772084c02683b508760dac1978091060201d4001800906ae05dc01881c5033a009c1d782b7071a03a400a402780320ee412d80b9011605bc013402d84ae070c20a816f049e0ee400c802d054e041c02e8052805b0ee41d782b70056076410980b9001201540bb805b04e60b241c9839b068600b4077812c80ab0adc109804d01720d4402a8329079602440d482c880b3093c1824055856e084c0268009069e))) (q (q (ReplayFast.packedGroup 4 0x474093814f02360e9c02080b90246047c056805d02b6019400582f700dd0016003800f000a00041d98175054208741e2815705d208bc166842303ea0d62002c3b9001e0ed400383a707520b6403683f1075600141db80010766079c00a4005809602e4107800504d200241f44015808a070c061826303a6093401a400f800e003c00083b3045e00b2007c3a70772000400683b7041e02e41d48175001e0eac025826900060d440ad817f01ea005413d80ff003900562218239035605aa006c00d0765003e08e812702b205bc08f400d81861112002c0190009001e00083b307520034119832d00020ecc02383ab002a0edc06080d30466007c1d783c7067a0bf41bf8353059a108c003802302b610e4007802502ed003e00781c1031e0a740c9402584660b3421181a100ce094c1498069085d008e21182e705d20a3c1498253031e00a413681870071007e00084110765005600083b3067601142118025049a0142006c00d00020ecc11880e0801b0ea41dc8015075609ec16c800d0182006400283b5003a0cfc17e837706a60e64229817b058a10b416580f901ee0d2405282b5041a0c1c1b1808c803b034c13d80010766031c08a839900820df4136818703c60752006c3a9077200541d580d304f600341d782b7019e0f1a006c0010766) (ReplayFast.packedGroup 3 0x341db820f0006056c174825704a6002a004c005000e0eac00083b3074e02141d7800f076e03040048014801f089c007804501920f24171824d087a066a00ac10b056e05ec1a7835106860efc1e5812d025e0f4c20182c504de00f40f6804f04f1003e22380450017021c0cd4009800a0e9c04283af02be05740ad80070756042c15b80010766038c17382e9051e08ec00480410086002c1db839503f207f4106800f005200ac199830d07e6114c213832504de0d3c03f81ce801f095405580a70336006c04b400b85ce0a3c1748045044e03142238251002e0222004c15f02ba042c00280e305f60ccc018831c800f)) (q (ReplayFast.packedGroup 2 0xc09480d8800700041ff8129015900061d88011074a004c1dd8005000600041d98281045e0b32001c3b9001e000400280070756002405c804b0016005400183af041e05bc00683b6801f0ee40ad8001000a001c1d580090172012c00582e9047600341db820f04d20dd405d400d85d2094401081248017) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1447635 : (runProg 5 (evenMask 217) (s1447635,get4 s1447635 0) p1447635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u56 := (R u52 (R u51 (R u50 Z2648 50) 51) 52)
  have u36 := (R u52 (R u51 (R u50 Z2650 50) 51) 52)
  have u20 := (R u52 (R u51 (R u50 Z2651 50) 51) 52)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u100 := (R (R (R Z4111 u36 36) u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s1447635 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z2335,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R Z625 u5 5),(R u120 Z2794 120),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z3339,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z1654 u128 128),Z3808,(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2365,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z722 7),(R u57 Z2922 57),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z3443,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u37 Z1907 37),Z3882,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z440,Z2388,Z440,Z440⟩,⟨Z777,(R u57 Z3124 57),Z777,Z777⟩,⟨Z1532,Z3570,Z1532,Z1532⟩,(R u120 (R u100 Z2056 100) 120)⟩,⟨⟨Z500,(R (R Z2461 u44 44) u64 64),Z500,Z500⟩,⟨(R (R Z1046 u5 5) u17 17),Z3237,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1557,Z3689,Z1557,Z1557⟩,Z2250⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2341,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z651 u69 69) u73 73),(R u51 Z2817 51),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z3384,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u50 Z1732 50),Z3835,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2369,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z745 71),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z3452,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u37 Z1915 37),(R (R Z4014 u60 60) u124 124),(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨Z450,(R Z2404 u39 39),Z450,Z450⟩,⟨Z799,(R (R Z3183 u30 30) u58 58),Z799,Z799⟩,⟨Z1536,Z3610,Z1536,Z1536⟩,(R u57 Z2074 57)⟩,⟨⟨(R u91 Z538 91),(R Z2486 u128 128),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1092,(R (R (R Z3260 u123 123) u125 125) u128 128),Z1092,Z1092⟩,⟨(R u91 Z1584 91),Z3713,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2276⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z2346,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z678 u30 30),(R (R (R Z2858 u103 103) u115 115) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3424,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z1849 100),Z3868,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩,⟨⟨(R u7 Z340 7),Z2373,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z758,(R u57 Z3106 57),Z758,Z758⟩,⟨(R Z1471 u30 30),Z3525,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u101 Z1939 101),(R (R Z4076 u60 60) u124 124),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z455,Z2418,Z455,Z455⟩,⟨Z881,(R (R (R Z3207 u122 122) u125 125) u128 128),Z881,Z881⟩,⟨Z1544,Z3615,Z1544,Z1544⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z2722 u49 49),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u7 Z1137 7),Z3321,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u91 Z1597 91),Z3754,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨Z288,Z2358,Z288,Z288⟩,⟨(R u7 Z707 7),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z3433,(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3876,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u71 Z368 71),Z2379,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z770,(R u57 Z3116 57),Z770,Z770⟩,⟨(R (R Z1496 u89 89) u125 125),Z3564,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u120 Z2051 120),(R (R Z4165 u60 60) u124 124),(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z2430 u103 103),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116),Z3211,(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116),(R (R u84 (R (R Z1018 u82 82) u83 83) 84) u116 116)⟩,⟨Z1550,Z3663,Z1550,Z1550⟩,Z2170⟩,⟨⟨Z602,(R u50 Z2770 50),Z602,Z602⟩,⟨Z1196,Z3328,Z1196,Z1196⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3763,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z629,(R u120 Z2795 120),Z629,Z629⟩,⟨(R u120 (R u84 Z1221 84) 120),Z3351,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z1655 u128 128),Z3823,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z2366,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z723 7),(R u57 Z2924 57),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z3445,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u37 Z1910 37),Z3886,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z443,Z2389,Z443,Z443⟩,⟨Z787,Z3158,Z787,Z787⟩,⟨Z1533,Z3589,Z1533,Z1533⟩,(R u120 Z2057 120)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z2482 u128 128),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1076,Z3257,Z1076,Z1076⟩,⟨Z1562,Z3690,Z1562,Z1562⟩,(R u100 Z2251 100)⟩⟩,⟨⟨⟨Z141,Z2342,Z141,Z141⟩,⟨Z652,Z2821,Z652,Z652⟩,⟨(R u57 Z1242 57),Z3385,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z1749 100),Z3854,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨Z334,Z2370,Z334,Z334⟩,⟨(R u71 Z746 71),(R u57 (R u51 Z3010 51) 57),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z3454,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u101 Z1933 101),(R (R Z4031 u60 60) u124 124),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z452,Z2409,Z452,Z452⟩,⟨Z805,(R (R (R Z3184 u30 30) u58 58) u64 64),Z805,Z805⟩,⟨Z1539,Z3612,Z1539,Z1539⟩,Z2117⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z2487 u128 128),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z3262 u123 123) u128 128),(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,⟨(R u91 Z1585 91),Z3715,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨Z264,Z2348,Z264,Z264⟩,⟨Z681,(R u120 Z2888 120),Z681,Z681⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3425,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u100 Z1867 100) u116 116),Z3873,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z2374,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z759,(R u57 Z3110 57),Z759,Z759⟩,⟨(R Z1472 u30 30),Z3545,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u101 Z1940 101),(R (R Z4137 u60 60) u124 124),(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z456,Z2420,Z456,Z456⟩,⟨(R u50 Z882 50),(R (R Z3208 u125 125) u128 128),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1545,Z3616,Z1545,Z1545⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2753,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u7 Z1139 7),Z3322,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u91 Z1598 91),Z3758,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨Z293,Z2359,Z293,Z293⟩,⟨(R u7 Z713 7),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z3434,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3879,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩⟩,⟨⟨Z386,Z2382,Z386,Z386⟩,⟨Z771,(R u57 Z3117 57),Z771,Z771⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z3566,(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,⟨(R u120 Z2053 120),(R (R Z4166 u60 60) u124 124),(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z2435,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R u84 (R Z1021 u83 83) 84) u116 116),(R Z3232 u64 64),(R (R u84 (R Z1021 u83 83) 84) u116 116),(R (R u84 (R Z1021 u83 83) 84) u116 116)⟩,⟨Z1553,Z3665,Z1553,Z1553⟩,(R Z2193 u44 44)⟩,⟨⟨Z605,(R u50 Z2771 50),Z605,Z605⟩,⟨(R (R Z1205 u20 20) u56 56),Z3331,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3764,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2339,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z635,Z2799,Z635,Z635⟩,⟨(R u120 Z1224 120),Z3375,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z1658 u128 128),Z3830,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z2367,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z725 7),(R u57 Z2925 57),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z3446,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R u37 Z1912 37),(R (R Z3957 u60 60) u124 124),(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z444,Z2392,Z444,Z444⟩,⟨Z788,(R (R (R Z3180 u30 30) u58 58) u64 64),Z788,Z788⟩,⟨Z1534,Z3591,Z1534,Z1534⟩,(R u57 Z2067 57)⟩,⟨⟨(R u91 Z525 91),Z2483,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1079,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1079,Z1079⟩,⟨Z1563,Z3708,Z1563,Z1563⟩,(R u100 Z2254 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z2343,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R Z673 u30 30),(R u51 Z2824 51),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u57 Z1245 57),Z3386,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3861,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u7 Z335 7),Z2371,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z748 71),(R u57 Z3011 57),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1469 u30 30),Z3456,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1936 101),Z4058,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z453,Z2411,Z453,Z453⟩,⟨Z807,(R (R (R Z3205 u122 122) u125 125) u128 128),Z807,Z807⟩,⟨Z1542,Z3613,Z1542,Z1542⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z546,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z546,Z546⟩,⟨(R Z1126 u85 85),Z3317,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u91 Z1586 91),Z3716,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2285 37)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2353,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z686,(R u120 (R Z2908 u116 116) 120),Z686,Z686⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3427,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u100 Z1869 100) u116 116),Z3874,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z2375,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z764,(R u57 Z3111 57),Z764,Z764⟩,⟨Z1476,Z3551,Z1476,Z1476⟩,⟨(R (R (R Z2034 u36 36) u39 39) u56 56),(R (R Z4144 u60 60) u124 124),(R (R (R Z2034 u36 36) u39 39) u56 56),(R (R (R Z2034 u36 36) u39 39) u56 56)⟩⟩,⟨⟨Z457,Z2424,Z457,Z457⟩,⟨(R u50 Z884 50),(R (R Z3209 u122 122) u125 125),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1546,Z3618,Z1546,Z1546⟩,(R Z2165 u105 105)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u50 Z2758 50),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1182,Z3324,Z1182,Z1182⟩,⟨Z1606,Z3759,Z1606,Z1606⟩,(R u101 Z2317 101)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z2361,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z716 7),(R u57 Z2919 57),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3437,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1905,Z3880,Z1905,Z1905⟩⟩,⟨⟨(R u1 Z392 1),Z2383,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z774,(R u57 Z3118 57),Z774,Z774⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z3568,(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩,(R u120 (R u100 Z2054 100) 120)⟩,⟨⟨Z493,(R (R Z2458 u44 44) u64 64),Z493,Z493⟩,⟨Z1032,(R Z3233 u64 64),Z1032,Z1032⟩,⟨Z1555,Z3666,Z1555,Z1555⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z609,Z2773,Z609,Z609⟩,⟨(R u120 Z1212 120),Z3333,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3778,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z646 u69 69) u73 73),Z2806,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u84 Z1225 84),Z3382,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1712,Z3833,Z1712,Z1712⟩⟩,⟨⟨(R u71 Z330 71),Z2368,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z740 71),(R u57 Z2928 57),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z3449,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u37 Z1913 37),(R (R Z3977 u60 60) u124 124),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z446,Z2394,Z446,Z446⟩,⟨Z798,(R (R (R Z3181 u30 30) u58 58) u64 64),Z798,Z798⟩,⟨Z1535,Z3609,Z1535,Z1535⟩,(R u57 Z2070 57)⟩,⟨⟨(R u91 Z529 91),(R Z2485 u128 128),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1089,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1089,Z1089⟩,⟨(R Z1579 u27 27),Z3710,(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u100 Z2260 100)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z2345,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z675 u30 30),(R u120 Z2841 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u57 Z1254 57),Z3390,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3866,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u7 Z337 7),Z2372,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z749 71),(R u57 (R u51 Z3013 51) 57),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1470 u30 30),Z3458,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u101 Z1937 101),(R (R Z4062 u60 60) u124 124),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z454,Z2414,Z454,Z454⟩,⟨Z810,(R (R (R Z3206 u122 122) u125 125) u128 128),Z810,Z810⟩,⟨Z1543,Z3614,Z1543,Z1543⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R Z567 u28 28),(R u37 Z2710 37),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u7 Z1132 7),Z3319,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u91 Z1592 91),Z3746,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2291 37)⟩⟩,⟨⟨⟨Z287,Z2356,Z287,Z287⟩,⟨Z700,(R (R u120 Z2909 120) u128 128),Z700,Z700⟩,⟨Z1326,Z3432,Z1326,Z1326⟩,⟨(R (R u100 Z1870 100) u116 116),Z3875,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z2377,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z768,(R u57 Z3112 57),Z768,Z768⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z3563,(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩,⟨(R u100 Z2048 100),(R (R Z4150 u60 60) u124 124),(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨Z485,Z2427,Z485,Z485⟩,⟨(R u84 (R (R Z1017 u82 82) u83 83) 84),(R (R Z3210 u122 122) u128 128),(R u84 (R (R Z1017 u82 82) u83 83) 84),(R u84 (R (R Z1017 u82 82) u83 83) 84)⟩,⟨Z1547,Z3619,Z1547,Z1547⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z599,Z2762,Z599,Z599⟩,⟨Z1184,Z3327,Z1184,Z1184⟩,⟨(R (R Z1627 u28 28) u30 30),Z3762,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z2362,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z720 7),(R u57 Z2921 57),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z3439,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R u37 Z1906 37),Z3881,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u1 Z398 1),Z2385,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z775,(R u57 Z3123 57),Z775,Z775⟩,⟨Z1531,Z3569,Z1531,Z1531⟩,(R u100 Z2055 100)⟩,⟨⟨Z497,(R (R Z2460 u44 44) u64 64),Z497,Z497⟩,⟨Z1038,(R Z3234 u64 64),Z1038,Z1038⟩,⟨Z1556,Z3670,Z1556,Z1556⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R Z621 u5 5),(R u120 Z2793 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u84 Z1213 84),Z3337,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3780,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2333⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1447635 ok1447635)
