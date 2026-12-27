import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823216705567) (lf 130857387704486) (lf 10200907800)) (node (lf 1220629) (lf 1695949) (lf 1007699) (lf 15033172026)) (node (lf 12819112095) (lf 990910679573217428) (lf 3277079) (lf 126459138850916)) (node (lf 11068532859376786292772) (lf 1826911) (lf 3359063) (lf 11068532859376786292772))) (node (node (lf 13745036271621) (lf 581699) (lf 7449960491) (lf 360476)) (node (lf 10256777031044749778950) (lf 15906513101) (lf 2089211) (lf 983104)) (node (lf 53328528777233) (lf 999917328870719638) (lf 3359011) (lf 53328528777233)) (node (lf 1450033) (lf 140202699579551) (lf 3408225) (lf 1450033))) (node (node (lf 385041) (lf 125358554284229) (lf 15906676941) (lf 12214255660)) (node (lf 119307280490633) (lf 62128917192781) (lf 140204511707326) (lf 139651399532616)) (node (lf 55528357404677) (lf 1794139) (lf 3473719) (lf 55528357404677)) (node (lf 34638441930775) (lf 1013431976714764496) (lf 3424627) (lf 34638441930775))) (node (node (lf 3288473609) (lf 114912455614601) (lf 132507192058031) (lf 12214460470)) (node (lf 10477894764999764770828) (lf 5839167571) (lf 3547567) (lf 125358553464916)) (node (lf 11812520100) (lf 1810525) (lf 3211591) (lf 11812520100)) (node (lf 67624193450011) (lf 6778560549) (lf 3441023) (lf 67624193450011)))) (node (node (node (lf 872488965) (lf 140200551833759) (lf 7584145509) (lf 10201096216)) (node (lf 46731190509573) (lf 1925327) (lf 1666398938913718322) (lf 983098)) (node (lf 14966579351) (lf 1761367) (lf 3490073) (lf 131956831289446)) (node (lf 7449485359) (lf 53332690001951) (lf 3539287) (lf 7449485359))) (node (node (lf 9740205138888510980100) (lf 46734412161093) (lf 16040943843) (lf 548892)) (node (lf 14429659287) (lf 14832738445) (lf 17114816731) (lf 15301640259)) (node (lf 53330676293649) (lf 123709622509769) (lf 3326247) (lf 53330676293649)) (node (lf 62126769446957) (lf 1843297) (lf 3539297) (lf 62126769446957))) (node (node (lf 647215) (lf 98531217785703672605851654) (lf 62129856929839) (lf 647212)) (node (lf 972865490711134344) (lf 62128917192721) (lf 3195139) (lf 15033172047)) (node (lf 56628003266595) (lf 6107586587) (lf 3391803) (lf 56628003266595)) (node (lf 11437260579116744491030) (lf 1013430876934635680) (lf 3408249) (lf 11437260579116744491030))) (node (node (lf 10805715081) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 123157516910646)) (node (lf 1302559) (lf 1745107) (lf 3326217) (lf 139652204838996)) (node (lf 32438747504683) (lf 53332555767885) (lf 3244363) (lf 32438747504683)) (node (lf 35738356244535) (lf 129757741858980) (lf 10200743943) (lf 35738356244535)))) (node (node (node (lf 4630618117) (lf 139650795946142) (lf 7584145481) (lf 116558433779736)) (node (lf 1745045) (lf 5436448837) (lf 16779067602) (lf 647232)) (node (lf 18144022470681) (lf 1540278906820018198) (lf 3440925) (lf 139654083887216)) (node (lf 11879702699) (lf 105784551419033653416149022) (lf 3277149) (lf 11879702699))) (node (node (lf 109961364504713) (lf 46734412128261) (lf 62129722662957) (lf 14227767324)) (node (lf 14429905047) (lf 778319) (lf 2089087) (lf 13422420040)) (node (lf 88521290481808) (lf 123709622493337) (lf 3457325) (lf 88521290481808)) (node (lf 16174686353) (lf 1585320401457348640) (lf 3457387) (lf 16174686353))) (node (node (lf 1433759) (lf 126458200178887) (lf 69826438324327) (lf 15301640236)) (node (lf 50031738724379) (lf 123709085556881) (lf 3260675) (lf 16107044943)) (node (lf 12282355879) (lf 16846135515) (lf 3350935) (lf 12282355879)) (node (lf 12752183446) (lf 6778806307) (lf 3506553) (lf 12752183446))) (node (node (lf 14027071633) (lf 972891882211803272) (lf 7584211025) (lf 12214796342)) (node (lf 6375612447) (lf 1744981) (lf 3244303) (lf 131955757547606)) (node (lf 10994736874783114616866) (lf 12839366271999406604316) (lf 3178833) (lf 10994736874783114616866)) (node (lf 35738356211759) (lf 1892455) (lf 14227767303) (lf 35738356211759)))) (node (node (node (lf 188423) (lf 1441187619047604256) (lf 8121000009) (lf 126454038577176)) (node (lf 47830836387863) (lf 7315628109) (lf 8523833435) (lf 15033172032)) (node (lf 53330676293663) (lf 999917878962176198) (lf 3440927) (lf 53330676293663)) (node (lf 12819226795) (lf 123710025195679) (lf 3293535) (lf 12819226795))) (node (node (lf 9887797121270329483268) (lf 125908377215173) (lf 15906726117) (lf 15435874332)) (node (lf 10330320810210796666888) (lf 1827023) (lf 1720444884026638398) (lf 125357748158536)) (node (lf 2886000675) (lf 1008925627905638552) (lf 3260721) (lf 2886000675)) (node (lf 3959840803) (lf 123710025212121) (lf 3342703) (lf 3959840803))) (node (node (lf 1187857) (lf 44535120437257) (lf 132507192090855) (lf 17046683692)) (node (lf 14631026843) (lf 132506252353681) (lf 3416479) (lf 17046683727)) (node (lf 11879637157) (lf 14967070875) (lf 3473729) (lf 11879637157)) (node (lf 66524279136281) (lf 15504023779) (lf 3416479) (lf 66524279136281))) (node (node (lf 1728661) (lf 876623) (lf 132507124990128) (lf 647226)) (node (lf 6375858207) (lf 12544200348022960848916) (lf 3457297) (lf 126458870415456)) (node (lf 26941055131661) (lf 15101305045) (lf 3391829) (lf 26941055131661)) (node (lf 34638576148527) (lf 61029808136231) (lf 16107044871) (lf 34638576148527))))) (node (node (node (node (lf 286725) (lf 69823216672815) (lf 127008761233574) (lf 100065759117336)) (node (lf 15944596496389) (lf 1794253) (lf 1007667) (lf 15301640250)) (node (lf 14966595743) (lf 972894631594852500) (lf 3375385) (lf 131956697071716)) (node (lf 11068532859376786243596) (lf 53332690034775) (lf 3408215) (lf 11068532859376786243596))) (node (node (lf 40133315338245) (lf 680003) (lf 109412288176133265261609002) (lf 12214255644)) (node (lf 10256777044239291965446) (lf 14832738501) (lf 2056427) (lf 17046683712)) (node (lf 53330676293661) (lf 123709622509781) (lf 3211559) (lf 53330676293661)) (node (lf 35737416622125) (lf 8265145767599913156766) (lf 3440993) (lf 35737416622125))) (node (node (lf 647185) (lf 125358554316997) (lf 1080994218402152652) (lf 475180)) (node (lf 720660063086346376) (lf 53331750395921) (lf 140204511576254) (lf 14227767375)) (node (lf 1876133) (lf 6376104027) (lf 3506487) (lf 1876133)) (node (lf 11437260579666835947558) (lf 1013431976714764448) (lf 3539315) (lf 11437260579666835947558))) (node (node (lf 5435957257) (lf 119310502125705) (lf 140203907735727) (lf 13893025846)) (node (lf 10478164982626875818004) (lf 6107603027) (lf 3383707) (lf 126458065109076)) (node (lf 11141415048) (lf 53332555817045) (lf 3227975) (lf 11141415048)) (node (lf 11585104751532957909034) (lf 13134568224772871192612) (lf 3473791) (lf 11585104751532957909034)))) (node (node (node (lf 1409359877) (lf 105015575691422) (lf 8121016421) (lf 109961363914776)) (node (lf 1243008891927830532) (lf 1925339) (lf 2056419) (lf 17046683706)) (node (lf 14966841503) (lf 1540282755446358086) (lf 3522841) (lf 15436021862)) (node (lf 7449468971) (lf 69825498701855) (lf 3359067) (lf 7449468971))) (node (node (lf 10268844169) (lf 55530505183301) (lf 9224444023324234498218) (lf 13422362652)) (node (lf 100615985504407) (lf 8707854109071898083468) (lf 2056413) (lf 16107044931)) (node (lf 87046200935750735069642768) (lf 123709622509721) (lf 3195179) (lf 87046200935750735069642768)) (node (lf 62126769446929) (lf 53332690051105) (lf 3424613) (lf 62126769446929))) (node (node (lf 9961593105864873607174) (lf 127008023060679) (lf 69826572574823) (lf 1695788)) (node (lf 972865490711117960) (lf 101553901283135817486237712) (lf 3219847) (lf 15301640271)) (node (lf 56628540137507) (lf 104576584825608357357961242) (lf 3440955) (lf 56628540137507)) (node (lf 105015642742935) (lf 1859683) (lf 3424633) (lf 105015642742935))) (node (node (lf 11879456905) (lf 936859236700815496) (lf 9372026984762365821102) (lf 125356540198966)) (node (lf 2214846491) (lf 14698602707) (lf 3195149) (lf 123159664394326)) (node (lf 32438613270563) (lf 53332555767837) (lf 3260747) (lf 32438613270563)) (node (lf 35738356244527) (lf 125909249589412) (lf 229383) (lf 35738356244527)))) (node (node (node (lf 4630683653) (lf 11806208975238511067168) (lf 8121016393) (lf 117657945423896)) (node (lf 14295441557) (lf 6241787981) (lf 25233924152) (lf 1695808)) (node (lf 35736342749213) (lf 1540282755446259734) (lf 3473693) (lf 17046683768)) (node (lf 11879702695) (lf 105785658223678075989245982) (lf 3211615) (lf 11879702695))) (node (node (lf 24740957921293) (lf 55531042021381) (lf 59930162339885) (lf 14362001436)) (node (lf 118209782210711) (lf 909391) (lf 1720444884832075870) (lf 116561655005256)) (node (lf 123156108132504) (lf 119311307448473) (lf 3522861) (lf 123156108132504)) (node (lf 131953275027600) (lf 12986944728738600452128) (lf 3506539) (lf 131953275027600))) (node (node (lf 1695903) (lf 1646665) (lf 69826438324271) (lf 15435874348)) (node (lf 1270064574955225115) (lf 132506252353737) (lf 3285391) (lf 16107823216)) (node (lf 15503581351) (lf 14832853147) (lf 3375425) (lf 15503581351)) (node (lf 12282282134) (lf 7181492323) (lf 3539321) (lf 12282282134))) (node (node (lf 14027202705) (lf 647245) (lf 132507192107217) (lf 139650191573046)) (node (lf 2080595991) (lf 1531274456545771588) (lf 3260687) (lf 14362280022)) (node (lf 10994736881380318601250) (lf 15101305051) (lf 3211601) (lf 10994736881380318601250)) (node (lf 35738356211743) (lf 6913024039) (lf 14362001415) (lf 35738356211743)))) (node (node (node (lf 319495) (lf 11806208975238511067168) (lf 8121098313) (lf 131951596797976)) (node (lf 47832447000599) (lf 100344827939109294114897932) (lf 8523833403) (lf 15301640256)) (node (lf 35736342732825) (lf 999917878962176150) (lf 3490079) (lf 35736342732825)) (node (lf 12819226791) (lf 140202833862871) (lf 3318163) (lf 12819226791))) (node (node (lf 1179789) (lf 125908377247941) (lf 16175177957) (lf 16107044892)) (node (lf 10330428900450345598996) (lf 1958095) (lf 14093884496544365527102) (lf 126457259802696)) (node (lf 87650737709102135901454371) (lf 977398781112287384) (lf 3359031) (lf 87650737709102135901454371)) (node (lf 1351829) (lf 123710025212113) (lf 3482023) (lf 1351829))) (node (node (lf 1140957193) (lf 114912455614661) (lf 140203907735787) (lf 12214288438)) (node (lf 51129505521691) (lf 8265082710607389065360) (lf 3424517) (lf 17047347326)) (node (lf 11208532105) (lf 14698569883) (lf 3506497) (lf 11208532105)) (node (lf 66524816023577) (lf 15772459235) (lf 3359103) (lf 66524816023577))) (node (node (lf 1269911) (lf 745539) (lf 1085498367919390896) (lf 1695802)) (node (lf 86441664369572614550798358) (lf 1531274456545656852) (lf 3195157) (lf 131956428636256)) (node (lf 26941055082509) (lf 15101305037) (lf 3424597) (lf 26941055082509)) (node (lf 34638576148511) (lf 13208364209366475784230) (lf 983047) (lf 34638576148511))))) (node (node (node (node (lf 548869) (lf 69823216672799) (lf 130857387475110) (lf 10201022488)) (node (lf 46731190542357) (lf 1925325) (lf 811091) (lf 15435874362)) (node (lf 12819095707) (lf 990909030104334484) (lf 3408153) (lf 15301804132)) (node (lf 1433647) (lf 69825498701915) (lf 3424599) (lf 1433647))) (node (node (lf 40133852209157) (lf 811075) (lf 16040960235) (lf 475164)) (node (lf 10671562903) (lf 15906480325) (lf 2056411) (lf 14227767363)) (node (lf 35736342700049) (lf 119311441764553) (lf 3227943) (lf 35736342700049)) (node (lf 62126769446959) (lf 9371954918371161129118) (lf 3490145) (lf 62126769446959))) (node (node (lf 385055) (lf 1630279) (lf 1957999) (lf 524332)) (node (lf 972865490711134356) (lf 62128917192777) (lf 140203706269886) (lf 14228774996)) (node (lf 1368103) (lf 6241869851) (lf 3522871) (lf 1368103)) (node (lf 11437260579666835947542) (lf 1013431976714698912) (lf 3252619) (lf 11437260579666835947542))) (node (node (lf 3288604689) (lf 119311039013061) (lf 140203773485287) (lf 116560447045686)) (node (lf 10478164982626875817996) (lf 14430150867) (lf 3178761) (lf 131955623329876)) (node (lf 11812520072) (lf 53332555816989) (lf 3162443) (lf 11812520072)) (node (lf 11585104751532957909018) (lf 130307497681093) (lf 3506559) (lf 11585104751532957909018)))) (node (node (node (lf 2483101701) (lf 139650796011694) (lf 6913040457) (lf 10201194520)) (node (lf 1253525) (lf 128657491869900) (lf 2056403) (lf 548928)) (node (lf 8191210140627843104918) (lf 12617996332616565440534) (lf 3195163) (lf 139653412798566)) (node (lf 7449468967) (lf 69825364451415) (lf 3178845) (lf 7449468967))) (node (node (lf 13490069641) (lf 55531042054213) (lf 1941613) (lf 647196)) (node (lf 118209782161559) (lf 663631) (lf 1941725) (lf 983107)) (node (lf 123705863954585) (lf 119311441666201) (lf 3391789) (lf 123705863954585)) (node (lf 11216124826914795126800) (lf 1585320401457348688) (lf 3359079) (lf 11216124826914795126800))) (node (node (lf 1302673) (lf 117661570236615) (lf 62129856897071) (lf 14227767340)) (node (lf 1269787) (lf 132505178579145) (lf 3227907) (lf 15302516836)) (node (lf 56628540203047) (lf 14967087323) (lf 3506491) (lf 56628540203047)) (node (lf 104465886920854) (lf 6913040483) (lf 3449251) (lf 104465886920854))) (node (node (lf 14026940553) (lf 972888033719779464) (lf 9372022478413690945710) (lf 126456051843126)) (node (lf 2214846487) (lf 1761491) (lf 3162383) (lf 125358687682646)) (node (lf 58826892337187) (lf 53332555702301) (lf 3342667) (lf 58826892337187)) (node (lf 35738356244511) (lf 1062975421309026468) (lf 524295) (lf 35738356244511)))) (node (node (node (lf 78582687194285503361908741) (lf 1441187619047669808) (lf 8121098341) (lf 123155503644696)) (node (lf 1237015) (lf 6241755205) (lf 2056315) (lf 14227767360)) (node (lf 53328528793629) (lf 12617996332616565440534) (lf 3490077) (lf 53328528793629)) (node (lf 12819243183) (lf 123710025195735) (lf 3244383) (lf 12819243183))) (node (node (lf 24740957888517) (lf 117111747322053) (lf 132507057873125) (lf 15033171996)) (node (lf 963870386419859607) (lf 1712335) (lf 1720444884832075838) (lf 117661166649416)) (node (lf 123156108132496) (lf 123709622395033) (lf 3457327) (lf 123156108132496)) (node (lf 3959873587) (lf 1585320401457250336) (lf 3211631) (lf 3959873587))) (node (node (lf 1695919) (lf 44535120453701) (lf 69826438291503) (lf 16107044908)) (node (lf 1270064576834289691) (lf 123709085524113) (lf 3326211) (lf 983119)) (node (lf 15503646887) (lf 14967070931) (lf 3408193) (lf 15503646887)) (node (lf 35737953558553) (lf 6913024035) (lf 3187075) (lf 35737953558553))) (node (node (lf 7674638256168252833928) (lf 630851) (lf 132507057660081) (lf 524346)) (node (lf 4228112407) (lf 1531274456545771540) (lf 3293455) (lf 139652339056726)) (node (lf 1425579) (lf 14832853205) (lf 3342673) (lf 1425579)) (node (lf 69823350956087) (lf 7449927719) (lf 15033171975) (lf 69823350956087)))) (node (node (node (lf 581639) (lf 1441187618644951072) (lf 1925227) (lf 10201530392)) (node (lf 47832447049751) (lf 14027432133) (lf 8255266875) (lf 15435874368)) (node (lf 53328528777241) (lf 972895731106496662) (lf 3178785) (lf 53328528777241)) (node (lf 16040583343) (lf 140202833862815) (lf 3342687) (lf 16040583343))) (node (node (lf 1671309) (lf 116561924391109) (lf 132507057823949) (lf 983068)) (node (lf 10330428900450345598984) (lf 1712209) (lf 140203773386943) (lf 131954818023496)) (node (lf 1351717) (lf 1008925627905540248) (lf 3408183) (lf 1351717)) (node (lf 1343636) (lf 123710025113761) (lf 3359091) (lf 1343636))) (node (node (lf 5435957261) (lf 119310502125765) (lf 132507192090799) (lf 12214337590)) (node (lf 51129237069845) (lf 8855378520966094717072) (lf 3449251) (lf 117661971955796)) (node (lf 11879620745) (lf 16846119067) (lf 3522881) (lf 11879620745)) (node (lf 34638576115739) (lf 15772475619) (lf 3383707) (lf 34638576115739))) (node (node (lf 1728663) (lf 876635) (lf 132507124760752) (lf 14227767354)) (node (lf 10805829787) (lf 119311307415701) (lf 3211543) (lf 15033368672)) (node (lf 59926672416781) (lf 14832804045) (lf 3473749) (lf 59926672416781)) (node (lf 69823216705591) (lf 131407143297191) (lf 17046683655) (lf 69823216705591))))) (node (node (node (node (lf 1161964990027055108) (lf 140200551833775) (lf 1071983720075411622) (lf 10201071640)) (node (lf 46730922074117) (lf 1794255) (lf 679987) (lf 16107044922)) (node (lf 12819095703) (lf 990910679573102740) (lf 3424537) (lf 139653278580836)) (node (lf 3288719399) (lf 69825498701911) (lf 3490135) (lf 3288719399))) (node (node (lf 40133852274697) (lf 1613893) (lf 15906726115) (lf 524316)) (node (lf 12282175639) (lf 15906611405) (lf 17114816747) (lf 14362001475)) (node (lf 53330676293657) (lf 119311441764505) (lf 3309863) (lf 53330676293657)) (node (lf 35737416605713) (lf 9371950412022486253726) (lf 3514795) (lf 35737416605713))) (node (node (lf 647199) (lf 56630687899719) (lf 69826572574827) (lf 13422362668)) (node (lf 972861642219094152) (lf 53331750363153) (lf 3187075) (lf 14362001487)) (node (lf 30239724199971) (lf 6376087579) (lf 3359035) (lf 30239724199971)) (node (lf 11437260579666835849238) (lf 1013431976446263456) (lf 3375481) (lf 11437260579666835849238))) (node (node (lf 82209907429036952849055752) (lf 119310502109321) (lf 140203773452463) (lf 117659958689846)) (node (lf 10478164982626875768844) (lf 14698586323) (lf 3227913) (lf 14228062292)) (node (lf 11812503688) (lf 51133398294557) (lf 3195211) (lf 11812503688)) (node (lf 1564735) (lf 129757741859012) (lf 3539327) (lf 1564735)))) (node (node (node (lf 4630585349) (lf 139650796011678) (lf 8121098343) (lf 13892780056)) (node (lf 14295441557) (lf 1679437) (lf 1859795) (lf 13422362688)) (node (lf 1318945) (lf 1540282755446358038) (lf 3391773) (lf 16107110512)) (node (lf 91277957943850287122169894) (lf 69825364418591) (lf 3195229) (lf 91277957943850287122169894))) (node (node (lf 13490135177) (lf 55531042086981) (lf 59930565189677) (lf 1695772)) (node (lf 12282224791) (lf 647239) (lf 16779149532) (lf 17046683715)) (node (lf 123705863905425) (lf 123709622493385) (lf 3440941) (lf 123705863905425)) (node (lf 16174686383) (lf 12986944728738600452128) (lf 3457383) (lf 16174686383))) (node (node (lf 1433745) (lf 126457663258823) (lf 69826572574767) (lf 14362001452)) (node (lf 32437673631771) (lf 132506252353741) (lf 3252619) (lf 15436734566)) (node (lf 10847144907794593103878) (lf 14832853203) (lf 3522875) (lf 10847144907794593103878)) (node (lf 12752183462) (lf 7181475939) (lf 3473785) (lf 12752183462))) (node (node (lf 11879587985) (lf 972891882211819656) (lf 1974385) (lf 131953610063926)) (node (lf 4228128799) (lf 1794259) (lf 3211535) (lf 126458199326806)) (node (lf 58827831877675) (lf 51132995575837) (lf 3457357) (lf 58827831877675)) (node (lf 69823350956091) (lf 129757741613220) (lf 13422362631) (lf 69823350956091)))) (node (node (node (lf 73735) (lf 1441187619047669792) (lf 7584129097) (lf 125354526933016)) (node (lf 30238650343447) (lf 5167947789) (lf 8523833451) (lf 14362001472)) (node (lf 35736342749209) (lf 119311441649815) (lf 3522845) (lf 35736342749209)) (node (lf 16040468655) (lf 140202833862875) (lf 3277151) (lf 16040468655))) (node (node (lf 42334217805837) (lf 125907840344261) (lf 16175177963) (lf 15301640220)) (node (lf 1253401) (lf 1695943) (lf 1720444884831944766) (lf 123158724870216)) (node (lf 123156108083344) (lf 1008925627905638600) (lf 3178801) (lf 123156108083344)) (node (lf 3691405347) (lf 1585320401323032608) (lf 3285391) (lf 3691405347))) (node (node (lf 113261375897744) (lf 5436416069) (lf 110620845065368920025317422) (lf 983084)) (node (lf 14698143899) (lf 132505178546321) (lf 3350935) (lf 1695864)) (node (lf 126456052433063) (lf 16846151899) (lf 3440961) (lf 126456052433063)) (node (lf 66524816023607) (lf 7181459491) (lf 3219847) (lf 66524816023607))) (node (node (lf 1237141) (lf 745551) (lf 132507124990160) (lf 13422362682)) (node (lf 6375596055) (lf 1531270608053633044) (lf 3326223) (lf 125359358771296)) (node (lf 1917099) (lf 123709890928845) (lf 3375445) (lf 1917099)) (node (lf 69823350956079) (lf 61029808365607) (lf 15301640199) (lf 69823350956079)))) (node (node (node (lf 1122313) (lf 565315) (lf 7449960547) (lf 139648178307096)) (node (lf 10256632915856673923078) (lf 14832771277) (lf 8255135803) (lf 16107044928)) (node (lf 35736342732817) (lf 999917878962077846) (lf 3277089) (lf 35736342732817)) (node (lf 8781505959783715651750) (lf 140202699612375) (lf 3375457) (lf 8781505959783715651750))) (node (node (lf 253969) (lf 125358017413317) (lf 16175177933) (lf 17046683676)) (node (lf 10330428900450345582600) (lf 53331750395977) (lf 140204511707358) (lf 13422755912)) (node (lf 55528357404707) (lf 1008925627771322520) (lf 3424567) (lf 55528357404707)) (node (lf 1499191) (lf 123709890961617) (lf 3391859) (lf 1499191))) (node (node (lf 2214731785) (lf 119311039013063) (lf 140203907735783) (lf 109963377180726)) (node (lf 51129237069837) (lf 1728595) (lf 3514795) (lf 123159530176596)) (node (lf 96768164659336) (lf 9224371956933029675162) (lf 3547567) (lf 96768164659336)) (node (lf 34638576050203) (lf 128658297356515) (lf 3408255) (lf 34638576050203))) (node (node (lf 115459056910484) (lf 12175328519692063703106) (lf 132506990543024) (lf 14362001466)) (node (lf 10805829783) (lf 990910679573217476) (lf 3227927) (lf 139653010145376)) (node (lf 11068262641749675245580) (lf 1008927827197329612) (lf 3539285) (lf 11068262641749675245580)) (node (lf 69823216705583) (lf 130857387704518) (lf 10200776728) (lf 69823216705583))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x75c0f381d10c0500360f78604800b137c28a40018006025402f80230016003c004801f00021a3c3ce87990f3600143d68626800b189c3d787cd01c10006001809500c6017c01180590016003c004801f000218ac070851109ba15ec00286b301261e8c06180c701fa0cc409a40058f6a14c435b86b506561e6a000c79f065a0cd400f80950f320be4001806300c2017c0108043007e0034005800f0012001400080d30c6218d431985310faa15e42bd81d709b2137404f85a10a5e13f41da83b70c4a1884265834306d205fc2b3879081a70384287851109b213742aa857b0e9a034c10c81d703ce0744332474d8f6a1eba295c39b098514360fe86a2868b0e1c25b42f98006018402f80230016003c004801f0d4218f417c80e10a1e13642aa809501a608640f381c103a2197a17cc0950c7a1eac070851109ba15ec3cd833505f60dac37e40d38e9a0382001c02101a6000c2ff40d3803e008c02f8063012a000c31e8021007e18ac3cc863105f215e426c85a10a56034c0eb862681a70254000809f09fa132c28680d3068a1f2431a45db8fca090a1d9c4a3094a0a321a2c347068a0eca295c7c305f10d26169833507910be60018021007e002c00780010a62028427e84cb0a1a034c1a4834505f1144e0a8805689c706bc0b2429987b20f9a0efc5d90a1d05ce0a1823908760fba001c003019a02543db40d588760fa2020c361095d000e01087a50c3a1844001800b001e008c305805f00c61f043da86150652184c17082f70af6137429785110af213642e4857709c6176c0308059007e0034004801f000201041698601030605fc073842d05320d8423b8793088a132c25784fd092a128404f861f03ea12d2020c49303ae1fa430140038f4a0084007800b00be018c3e0861d0c221ed430a80230c16018402c8041007e0034004801f000600043ec81d7013e180c27e84cb0a1a14ac3f482d30c021fb41b080e70a26143c0b984d901aa15540ef82188fdb0f041e487eb820604c23f4c0950c361fa40e68165032a06ca3f4c155081e18623f3c20903a11f663d280210f821f6430e47e5854a0a8c25747e382ce064c0ab47e1894212ba3efc45f09811ebe19a832d0dbe14c4375474d8e9a08723cfc01f0f3d1e963d780cd012a008c00f87a50f361e8c35986470f82008c031806100be008401f800d0016003c00480010f6a1adc19586b505c20bdc2bc857b09b213742aa85110a5e039c0bf836f0f26132c27e809f03ae19dc0f482128fbb092c18e47db85d20c0a3ecc06100be1f523d2c7af0f82033404a806300c2017c02c800b001e007c3d2879a8faf023406147a5866a1e6404680c300fe04d416f810103a21f5c33281d7043a1cdc3d247d78f6a0bdc334857903ae13642aa821303d21a023eac21d0fa7155c3e8c4dd0b96124a3e7c36b01cd1ebe00f8009001e002c011805f012a1afc3d5879b066a1e5c37e82e106d61ebc17b47cd8af6173428847c180421f0430347cb84720faa3e4c3350f351f1e0ca87c58202015a3d6c7ad0f75145e27085168f83008c347809500be002c0078009003e1f023e1c7b109251f063ce80cd011a031c03f833505be0bdc2bd84dd0a22039c1b586988f5b15ec1b587ac84db09bc136829d04851ed63dd836b0f691efe26e85a28a630b8417b451382fe039c29885bb0a251ef61cd831a8f770dac17d47b98aaa14b62ec852c8f6f02443d047b5876e1df63be85788f67175c29547b18e6217223a6c74d0a1d1ebe2bd87ad89ba144407347938082000c29581730f251eae3d3879a8f530b4c13747a786661b9a3d2c33309261b9a3d1c0930f430ba403f479f812a1e6a2d5c5cd0b551e763cc86948f370234063479981260ccc0634797865a1bca3cac14302c505ce13e80d102e51e4e2b3850d008600fc00280d50f2305bc13f476388721d8a3c7c75f04311e363b8859e8f1707f425b4789838a02ec29dc53b0bba140a3c3c04b04fe13bc3c2c5d70acd1e0e10b874303891e061d8877f8ab616962d385a48efb17642d0477b85ca0c723bcc1430eef02440de475f8ebe176a3bac0a703a11d5e049837906621d5a2a2c4e10a891dce1b5812307611dc62ee85da8edf17342e5476d87b210023b5c38707611da62f0853f8b9a14fa235c155039e100c20283dd033a11aa3b3c5e10ecb17342c2476388820a323b0c2e709211d7e2ee85528ebb0b9418c475b88161d5435c4759811e1d5e17483008eab050c3a9c08d03791d4609780568b7b16f424444e5809600a427685d509c913de176832089af012c26b84f68e9f06c401581648e9b17642aa474b828606f23a4c2ef09211d1e1af807b06411d161ef84908b5b17742d647438aa61d062ee853a8e7b050c39e473f80ee074a39ec1b102ce01b423f473b814e074a39cc2170e6f172c39ac5cd0aad1cce07380e3006a033c267c007009613242eb84ee899b001c26784cc8abb13842ae47318bb215e2397c23d07cd1cb61b9837b05191cae026804f041506660cc81748e530de4257472782860fa2392c2d9036211f2391c27f0ada135600384d709a914de02581ad09da175429b41f382aa059204ec09d071207cc187848703891c86160871f86da0eda38ec36507060ec238dc23905fd1c6638c8701081e1c0a38cc41508161c2238bc66b082a19ba38ac1a90429) (q (ReplayFast.packedGroup 6 0x214e0fe84b488a7114c25a46ab8bf21aac3c342238446087c17946a98d961aa42fb878690a31cdc10a484f86520f0a426c2eb0921212e0fd81c49093049c10b46c58d8a0a32423c43b095d131e36684c6908b16ec21f869e8d9b10ec22086d30519131e38186cd098d210e16983c4908318ec21d8636840b02540e84203840a080c277459782420eda269c123042d0a5614a84d286c70d8c1d840178032005c05e459185260a4417d458d855a0ac41da429585ea0a5417b44d389a616441b842e385c6136c279858d0b2e0924170853105ea0a541b8483f8446087c17b4343822e03dc05d42e385c60d0c17a434b85c60d8c1c2834a8403126c07b8200907b03bc07884b69077126c1c582009073126c0ff844f096920de0f785c48403080425b4237846e0f9a41ac1ef0f5902ce059831c826f0b2c09b8570906705bc3c3481d893607bc1a247f7884a11a23cac127023618d22eec663051917662c08502816702cc1d283188baf02141b582f48bab01f424845cd89360d122e2c49b0895170e1a286668adb0d8c1b4856c8b83126c0f782150ebe112a1eac2c7057e0f52225c44b09690f561c2838b0f0d04ee0b583d5027516fe32584c70ca916ee349828c8b6f0b043c345b382de0f4a2d8c169099d16be2bb859f05f60edc11382bd04e1169e1ec859b87d60fa4152823c87ff11941ff4599891a0c022c7c4d70b39162e23283dd0855161e1ed84908adf0a9c15283048ac70f3c1074551894a1e52128c2b704a1093615b824c849f0adc127401d855e088400e45298aa214a2274c55109d1012e2cd804a8abf166c2cc40078b6e001a292c5c50a4913fe2e284fe8a9317142b1400b8bae002a264c5d7099114d62eb858e89f7175c27d44eb8bae13aa26dc5d509b514ce2af853289f3173427c40158b9a005227ac5d909e914862ec854889db169c276451b8b4e161a278c5bb09e10a6e2dd829a831f16ec0c740678b76019a28cc5bb0b5d0d2e2ee834a8277177409d44898b86122227cc5c1091113d62df8488884716cc21144f18b62108a1a5c58b06950a6e2b7829a831f14d40c7413b8a4204ea07dc51901f513b628d80fa80cf13e4033404b89ea012a26dc4ed00951346278804a802b136c00a400789a2001a3f7c8111039159e00c87ee87a70acc2b34225844a0f4a272c01709c91e5617387f680bf06d402f4457805e1e520a7c01b029d0b2e15682ca87270acc22b439185620e4a124c2b1072100a600b8028803b007412440a38032028a050c01901411e4e15c879285bb0ad416e42db856a0b6a234c2bb08d10e9615c83a4874f0ae41d343a385720e8a236c2bb08d920c612583fe8f0b0b8404d830e89e713cc025427f872209fc3c28592821b01dc08644c98992001a2a7c55f0a9d151e2ee85468f8f01bc3e345bd816207422dac39b05a60ca41e0420f8bba16f2106c20f00a208322b3c27f08ae159c2eb85b48a731dc42e3451f8a7216dc28f482f816607421a8c351069a130a416c02f019520ae14f82a708f520a6125869c871b0e3c1c687868a3b14740254255875a0954185451d89da175428e482788ca1302279c5b709e5209622f847c9047007c13747fd85c21ff4249482185c20bd2289c1d1039e02ac289481f814e030a40ec47d08fe0a9c212828c9037103c20d86ba90330d3c1a68318902f00bc0644815840e082402b48138b02171a408c2bb056a11f2407c48105e5203617083109017117c25f4809812a0e0418d48078362201601681649007061c0e1480182aa1ffe017816489cf171427347fd8f620bca3dfc45f07fd16163df85848ff70c1418382e5067915b62b6827e8e871fa43a182168ff30b9419283008fef0dd41af47c583a607440cd87c48feb0c6c131832087a70f4c1ea87228fe707540f481b504261d0c3f447f189020bd23f7c097099d1fa604d81c48a0f173428347d983d21eb2285c09106011386270850a89df13bc02547c9823618fa166c4a1059a1c4a1d9c55d04310b3625086db07661f6416687068f6b046c3ea479d88161c322e5c5c709250b3616684a10f6a1a8a166c4a10d461a2c20584150e1a1c443f482cc89bb05543ce42cd89421a8c36d83b30f921b04166843f0926172c26e8557042a1fb60d0847e8fd3079c0f486730fbf05540e747c989421b6c1d987c90e0e1f66220848b0e4d1f363bf83b68f93128420c87128f870b141db47c18162074a3dac1db03ae187c3398753094a12340dd80a703a201fc3d7c10501b115a62b4827e8f5b046c10b47ab85c20bca3cfc36b0f3d1e9611685308f3f08b417d456b83520872269c27f09a615aa284c5a70a111cb624583db0e5a12ba3cec1d3039e02540f387358176084c39a85068ea304b43a8479b815a074a3c8c3750f2116062ee85808f27040c03780568f230b9c182474d872a0f022bdc45b0af310dc23b456585ce0bfa297c1af00ad145625087de8a1f08d417f44df886e131a26cc2d700ad132e054831a898f10fc1464137898e159413f41338266013409b42f985c20c3a0bfc49b03c5038624184b681a7118c0d7847c813f17342bd405f83fa0712010c19b02c9000e11c83e68003008400080030c0d008e12583208017159c13f400380be008400080090016000c01180e10bfd008e28784d90aaa0084000805f00c2025430e821d0432) (ReplayFast.packedGroup 6 0x1ff41d68497093200741488568929b18cc40e862485470a8c4a6411982320ec24a6c23d05311d9e1c385cd0ece0be24a5c1550e75095617085df0bca1cc428d82549293134c4a3c75f10392516251887a928702b43bd824f128300bc3cc482582aa07323f3c2d7104902ae05587e6904f129c413493f8102030a49ec4a9073e12fa039c07305b524ee085820a927302a406349378056015a49ac1f1034a0852499c52f03e524c623b892f80e611e2417c0570f8a20ba289c7c50a2524b6027813492571c943e24929894212fa493c45f0809249621c83ec9247129c2c3492186020974182491f87b2124248ec37d0519246e48b87031233106435e49178836105435c46cf8632220c1ff839f0d9e0c0248ac329078d24461bd8910922708ec146491188821f8244ac45f11292436169890c921f0dec1b988e8921b117c23b48458d3e10dc42249078f8a130c26083a1120b118c02b48158352222a3f2c45f0801192e1be85ba89b30b94325405380a61362297c0530a5d0a36029828c8f8f014c3e347c580a62052289c0530a251d7602987c48e5b014c396475180a61d42235c05308d5015e029805683f70ca40fd46db8176202416246d786ea1b3e1be88e88d271f9417f467b82aa1f02331c06d00e60592325c3250e350a0625184a511d102ce38586f30ce2239437386bf04960a043ae80b306ae1242183c239060d0a4e1d8829307690ae61ba837d0c5d0a06247824b064a1f743ae80b3069a238a029c28100a61b5c249840f0d9e241c33181d70d25014e36b85d30aba0a0434980530cc619ec3258055835221d2029c5c70ee2014c15c86da80a719ec349828100aa014c258883704221f7c367487583ae07a410a48118592165a3dac1d90fd11e3e17481b28da7091c185430f85be0c3a307c78f0b890aee170838710e90ad605380c685030aec15a828108ee1b4a15bc7d304290a260f484d2850f06d4482415787e2055a140c6930da60adc36b881102b206841438289050206f431787b5011a183a3dac1db0f69242e09387398e72124a15bc28705120adc26342b989420ae215bc2b70d9e102c36b490982361fca483c155056d170e2e18668920b07f40e1490385be0bd2480c47d054211e2479c8f3060923fe21a88fd88b611ea47dc19d08f50fa621a83e889970bb426548f983ea07bc32d48f789e61404051451d8a3a04aa29dc53b038923d60f4868891e7123c1f348f1859a0dd425742b7856e0aec20242e385620b8a2d4c3870b510f5615883d4888f0acc22345b7855a16da42ec01910b90e36158838c91c7123c47146ab8da21aaa314c62d0c510d2e24f834a827706e409d48ef87b20fa211bc3d9046d0a6621d82988d9b10e4366458b894e162a1ffc3dd07fd23b6325828c91d719ec14648e98dae0a32430c33510c112263f485450911239e03b80c890df026c43748e58dce0b94379486982aa21a2471c07706011e7e042879e91c30bb405881d303a201fc0a881050421237e21482ed09210b1e1638129076d237616383b491b70e1c1a28481061523660e98107039d235e23f846d08f921ae33281d50d29109625084c3097e06742348285051610941bf84ae8ec30f7c3b041b390d60c0a035c16100d606ca46ac151040e073a469c429092111561748077060907de0fb8455096902be05787e690eb048c1b5887491a3048c2ff48cf83fa1732466c07703a1232e128826a9193050c06a48c786d6188a462c26b11870a9412148c18d2e06a432748bf8d2a06a432648bd8d3a06a432948bb8b3e160417c4203840613bc1c584b690eb21d41d841c1870e16043b882f903820d1245cc73110410ae615d82b9097d22de0d4864088db109423648b5836a07f40e448b383521802458c02f02cd22be0168166915b1a240f786a091570e1c37948a9872e12a4261406b82c201ac0b1426384c60932317c62f0519212e0eb849303ea212a3b1c6d70ec5137e36b84de914f092c202484d89522132452c365070a0ec2451c0a70f311dee05683270ef5228606580ff018d227e29284d0913b11641ee88309137116444cc3dd0801225e05280c289b3209444984d8912b0e6c25f489388be12fc08584c091230af423e488f805a09aa446c1a102c9222e093821c9113013c0184887853a08f2188c48706211e3625b878d0761021e04384c88b0b043c061444f8b0a0eb2223c44f088e1e1a442c15504a113de05884f690eb21d42d042558b4a095417945858b0a0c2a162c2c50769220e03b831c910305540e9487f819201dc065477d8efa0bca43ec2e1061521ee1ee849090f30dd418045b7859216da43bc48507c5065e23f8477032e11b22d4c8490aa616043b8830f09020d121d9c3b30b5121d639882f490e71cc42c1487182060e9a2ecc30f0bb202ea437c11d017521b615183ee90d70c04151823e8fcb1f9411f486987b2100a433c3d901a92196166884690b31fa442c87848a5f06c42974863804a133a2b4c5490ad12186169827090bf120c25a485d8132133a42dc23907d6123c18148598a36150a0fdc0b105da1f72088c0cf0222038a0fcc1fb03f213421a5c0d10695215e29c8492909714e425b40f781da03dc1d840eb83da03ac10b43d183720f4427a40eb81d6079204bc1b5012e212a42ac45b094e12fa314c5eb0c521e1a427c39b109d))) (q (q (ReplayFast.packedGroup 6 0xe1c091849b036a207432b85e70bca15742a785a5043205fc0f281a703460282110c005013a064c496806703ea088411786f312921a22117c1f5000d088629c863c8327024c172830106ea064c2658103074907260eb87388327024c3c780ca80cf024c31188f90cb6048c24d80670cce170c1c381930bca1e3401787990a360d8404a830f0601019e04982e506020d8432d849b0c46048c47c80670f190276002892d064e0ccc0c981f503920e1c1178123013a075c36a86ad0bf61afc32b8689093606d440e878d0bce17941b683650aba153c2d2821903ca05fc46e81a3019e20ca04ec12303ea252410b85530e821dc4110801b12da0274344422f925a00141938333032618f40eb853883931bcc35a84190836104c37686f1007e1bba0c9c6710cce197c1c386230cb6048c40e85e50826169433682c50cde00fc43341198b56027c43b82f2814305bc0678292800b001434a884b0dce075c0fa80138c62001e3e984d2800b0014425892d000e1a84313836b0cea126c0fe8013070e1d9c2e6878d012a095408788170d1d004e33a81b503fa1914313836b0d2e004c050868f005e04640a281930392025406480c7021e02042d7419381421a3c24d836b0bda1a34348853d0a8214fc29085e103ca05fc41d84b501a205a40b7844503261a6c20a840b07a616dc01b822f08660a6a0c9c14302ce064c0ab869d07b220c208cc02f08ae1a6c136840b1051028620c841308361a6c34e869f007f0f6446440138d2e06d40fe849b0bda1a3434880b70e82151c3b8834b02fe20ec25a816902d605bc00985a10e6200fc45a80a109fa1324005808904621eea01fc445028a0fd434e88a70eda00fc347401390761a5c0fe849b06d617b43468691016e004c45a80a109fa140400584f30586165a009c4b5088a12dc2f6868d0d220514009868f005e229c34e844b0d3e05940b1852f03762282009c36b07aa0edc090804b0a4e104c0a74007800a212c00381d70c7a004c34440e5837624e2033c3810995004e24d836b024607d43c68381070e132c379400783ea02dc00386d50d5a17ec31e86890cae048c0da894909a6154c2ac87410a8e1dc41a5805f02fe20ec0b4816b02de028427e8501001613242798037058600040d38066800f07d439c8013021e048c04a80c90a7200bc00340c187160462002c84b000a1a542f886a50dce07d40eb86310cfa1934091849b036a252426986dd0aa6156c19687410a8e1dc42d286b3050e05fc25b84b5114a06340b783f508360f4c1ea871e800b212c00286a10c4e0dac33a80c103fa126c35083370d2e00bc1c382e101ca1d9c24981c10f1a02542bb810f127e0bd2072c2e10b8e17242e885810e62169417c82f5076202542c240c1865a1a3c3aa803f88321a6a002c84b03ea00fc0eb86570c7a048c1b5868909360014455878c800b1a240da849b0c7a0dac09185fb0d5a07d419686bf0eaa1c14116877d000a030410182190aa6156c2a380e4840706840b340e58b4a05fc1db816902de0f52002c13d03760bb4054807f019a07942a5854d0a8e027c2d580050aa60bcc0728219090a05f41f1408b835201161d987c2807f212c0fa803f066e094c0228797070e18f4269877f0ee501160fa84930ba6157402284d30c65011624985c70ee216043a081f5070e0a442b484b901c20fe40e1403f909607d405b832d000e1b542fd86bf0c7a0dac26985530aaa156c3a087710e6216943b982c707161d54382822d05e6121c24081c3008a0712003c30903ea02dc00380138926171c3a081f500be1ce40918624800f1ce40918625000e0eac4b0400783ea124c2e3877112da1d0400d85d10b4a1724398822301ee022c01f81c3090e06dc17982f50026001a045c5d10b4a174c2ae8129058e086c0d38646807f25b401f82f5090201164b584b50a020634279403f92da028427e850109f613cc045818d0026203a003c4d5000e132428080a1008a00fc07b8203092e15b24b6c2b3056212e2425c92d0cba1994425862311f2196c091836b09361e341c083870996199a425c92d0ce21974311812306d623e432d849b0f1a0e1c333832d0cbe212c433c4190cd5212e31181230286212c10c855b0b4a1f0c209866f10ce19b2425c1430342059c060c0c10379202640484b6813b0e1c0eb81f50926212c2e385d10906120424b84990e8216043b885a50386027418584b9076a06341fc85b78b6e0e4c1e985b90586135a039c07308f125ae17080a08efb1e341d884810ef925a60c3818910be070a4b3c49b0d11259603183b6923b0dd448e40dd81ba0bca4b1c1fd0ce9203e40784b48037006400d81c689ff13fc0504561888a051420242918612124c2e385810ee208842b48345055e007424b8499052215841b4800a92c3126c425495f83521f524aec2b50f1f00bc04981bd02861e3a2cdc1430b350ad604682b492b70b5c137464b86ea192a4acc08d12ad0a4e149871d0f0d255e05680c7018a01a43ae4955870a0d8a27cc4f90a9524b604681bd014e07440e9815b01860404496821092a7085c10a8065034614724a8c74b0d35253617c88139026124a2c2c0810b0914e624985391299253e15f83ac91bb048446e48db8226047c2684569870e21f2110c7710b02088446d86a6852317442d285c70ee216041c3834511b6) (ReplayFast.packedGroup 6 0x111425a85e70bbe153c39881e501ba1e920adc725080a054c0ad8751112e015a242c0b903ae0fde20b870487c7043c3a8821902a6223205cc06305e20f8c22983f702860f6405c859a87ef0f8c229806305e219ac1fb83e1066a00bc169886111860234110847e817300bc19a816702c614bc05c88a087ef106433843e380c60fdc1f08335005e0f8c22b847182a61d4405c80ca87ef106c33843f58286169a1d6c0c1075a0fd433681d70e150fd63aa83f508a6018c25882f107ee111c1f044538e1e075c3374447805e0b4c43088c304860a140cb43f780c612c417883f703ae0a8a1fbc4130ce10fd620883e1005e0fd422b81430fc50fd61f181d707cf102438243e388de1c5c33843e18cbe075c35f43d58de6075c33343d38b8a1a221d6c0c106d3180c0eb861c85471c2c129840d08221c14387843b054608f414282cf032d0a8e21d872d07cd030606082a306d2252c1d5c063043a1aea1c5c55d0a6608640c188db006a13321b4c755061e252c20c8700861f252c38542a381820a8c3aa806304ae0b1e031821d0583102c35c42bb823e0aea151c41305450aee0d38218854703043aa829485330cac4ac4295881a1c1212bc6bf043b0cd401782b4839b0b8436940c180c612c430e80c10c3205540e7813b0c36105430b81430eda0674035413b82aa23640e789330422013c01882d30249030603180c10c3604ec30b817b828610ec39680d48277102c30e4125839e23642978057033a11f2060c40f0c3902e60a9875111cd022e47c81ef00c602e430281e70376029c0e6815b02a2022a05cc1ef0ea61812045c7510185018e00b84b1000a185404580b900c6155c3b784930df902e60f78680811718540ed86fc80c71e5410b405d824a13ba00bc13b0962001410e817b002e049c09e81db03aa08bc35685fb0daa19c424d81bd0cae020405c836b01821e341c08387070a1bcc045870f058e1c140a0813f04ae08642a985550ab61dc40ef87310b4a039c3cf83b7006e017403142578346069c2674017802e02e20bdc21d027612c4002861d0532187430686090bd212c40eb822f0c06126c16080810c0217fc091836b057603043c6861307020e140bd82190aa615542ad877103be1cc42d284b501ce1eec1db803700ba095c238806282f717fc1b58123010204f40bd81a901ce186c28882c7013e185c1f087ba843b04ec258800503de04f411786050d12049c24985d3037a190c2ae85170102087405c817b0f9d08be30281db0d1104ee258813a8033006447b421f83be1412101c2490abe149a09dc13b05461bf40ed84930ba6157431a88350d0107de14a87f082770a8c09380b9010a0dac10f81d503b619c436a88ad0d12195c24d878d07020e141c3808b0de61c3c47081bb027601dc03c87c109ee1fd40aa824e827717ec35686d5045e05140aa870b0276080c10c413b8936154c2aa87710276077c0fb87330066039a117c8d90a5e057a10fc0b9010a049c00b81e7115a23e424985d309c2081405d401786d6021409380168173049c31e862503b607bc39c408b8936049c1b580c10352022c10c85530aaa155c2ad877103be1cc428385a51072039c17d8231006a00cc10f822f09ca006405c42c9849e13da00bc4d30592156c2d281270182005a164c5570ab6141c2d28965017d09660d582c90f9a086a060c38b01821e342d087310fe1005e1db89550aa615542ab87710e62141c00b896d017e0bec3f88591043e09641178062801f138439885a5017e003c17d42c382861c12031c2cb0ae615c400584db092e114a007c00f00c50a8e002861d0546001430a81d70c060b042ff836b0586079c46642c3810218040dd85ff0c0a048c15d849b0c261e341c082c30c3606a410c85530ab61dc42d284b508e20eda161c2c70586185a163c43b11de03541f7848f00ee13dc18d825d049d0b0e3e0815508161862160c605093607bc2ff812306d61e341c388e10c250a8e002861d000a003400286150533234439c429391660852031c2fb076e02fc031859104b20b2c01484e90ae908be25a822f096d0a4642382a3053109562488361120508c61b482c1076d08be1c58446844322842974005800a24b433986a30dfe1c4c0c9c1d70c7e1a2c08ac1e9000d036e11c87da80cf043c43f4005800a1bf449680050cd21a040da869900ce024c0fa81d701b61e3c06580c7021e02543c140db83ae1a040fa83270666093435b84130df2126c24985c70e821dc414385610969019e00286df0d3224b433481f50dfa075c3408067005e124c2e385d30e8215741438215028a2232033c6690d0206d424d81d703ea124c2e385c90e821dc40338287096a0c241708145088a093427a83f7080a1be2050c3db1249019e33481d70926174c2ae85c70ee21d040fa85f50d9202dc24d828700be12d4100818d0c6a085c27f88da800b0014033809305d224b432e86270cea19140fe81b50142064c04e83010d2e0d841be85bb083a0e1c24d85ed0d1a1a442e685e70bca1e342a785a5021e045409081e502fe0eb406580d102d200bc3c382bf0d1d028624d85ed0d1a1a4419383330d2e1a3c1c385cd0bce17942a785a503ca05fc46e80cf01a205a40b782930f0e036c4a7409d85ce21e2033c005125a027403381f5032608840eb86d50d5a17ec379863d0d12)) (q (ReplayFast.packedGroup 6 0x1b9c072800082c7005c18481710402025c0b142018c7a195c34488ad002e0964000837905ca0a8a000c14f0f5a155c28385550e62154c3b885470e0a046c24d801706121afc36a85fb0d5a1b9c1168085017602fc17b8027090e078c0f2840d040200040b480f084b3005c18480e502e31b9c47283790545005e12c86890de6005c37e83ad0c79058e0bd870e802f053c31e811b04b21a2424d81ef002e093437986bf042e154c3b8817102f619c4387886902c5096600b80e50ef21b9a0b1c44b0e15005e38286bf029e1bcc12680b702c61bf419e8017024e0e1c37388ad0d1218f424d83ad0f1a07541b08671081a1c2c440815511c6100a0b1c6bf029e1bcc36a85fb0d5a12c434481ef0936096415d86570c7a046c0b1867103aa06d404d87f30fd2068c0d3853f0a86152c284817f03ca02f40b580cf10c5058e1bc809105d206f4182823f087e0b3c0b181cf11b214bc47d821085771c3c1fb86be84b31a240f787050d7e053c37986e701ca18f404287a50afe15743d642478d66025c35e422f891a128c252822e82e309640b882470e150a8e191850a84fb0244470406d80da0b7212cc09b0e82160412c426d9012017a12cc3110fd1071e0fa809b0b5105c604d874102e215840e3425787b60fa2124c2e709bd08be48982fe841b02741bc84df0b321ca20a7c14f0962187437387570009058601781b28097104c160401588260b1a000c1b502fe05ac0b485530aae1d0402f81610a46149c264804b011200d40a08233000200520a7c8ad029e19c41068063012e1a240da86570c7a259c36a85fb0752039410dc18d0aa60aec10b82150226068c26b804b0b3a16e4293821b0bce15142a78160843712d425b839304fa108420f824902fe0b8427c418d836a1d042a38771050e05fc25a818d084205841c985290b71083603180970e1e187425882f107e205ec22387050407103435f41a5805e0cd43d4414f8c3a053c30e806309620bc41518256829f0fc418740f181e6006204bc09701e2076c249814f0ba6157418a81778e2a18820a7c09701e2076c24985d30aba046c41a856b0c85025e31e81a507e205dc184814f0ce2018c1d481f501e2075434481b509361eb42a987410a8e1dc404b81e5107212dc068820302c106ae2ca84e70051069631e814f0e1619c40fa80f103aa1a2441b875f0f5906160ea853b017505de0a786710daa17ec379817707e218f4078809b05c207d40ea811b010a083405d85d903560694281838f030905de0a7867101e21bcc04d81d50e1605dc34441718e821dc442f87e8829f18f407280f10272195c0d4811b010a086c2a9877107a61374385413983de1a22022c36b02460112078c0e5027203c42ab876f092618f2078c13900c60ea411780e50c5a18f42f584930c4a171c24d877101e103b6076883d0906071209cc0e502721f4c0a7822f01ca085410b89350352190c0a78139045e03942e587410a8e1dc400d896d11b6149441b8161836a126c0b08286829f04e412c822f01ca09b42e9855d116e085209cc259045e039433886890bf61ab436a81b509360f442a985550e82151c3b881df050e078c0f28839106e12d409c842101a2053c29185250f66132400588db02e200d41b7808901cd096612c838b0aa6155c3b8876f04da1a2441b830e8717096411780e5042a06a41e8840f08360e2a1e8c0e5045e0854149c1a90cad03c641c84b7042e085403280f084b308bc1494129825209620b1c15502c50eb60f78948871b00b44ad438b834222f440086468527039430e84930ba61574149431583de1892117c1f503de08bc32d426d81ca124a117c8ad03de079c3ef840f0d0902ee08d8085017507de24b8499090207da0bbc177106d083608d80850e6907ee0da848883a7109c1ef405d822e01720dbc44111d9067e1b9862e830b13443a085250fd2071c0db814e82ef1da402f40f181e214720b0c1e302b704e40a740e580c6022c0ed81d50ce2056c35f80e5024b0b4c0b081550249058616984b102c206f40b18125900e04920b1c15102b2235a0b0c1bb018a0134169807700f207443ae810b10860dec1b984ab095a0a34248842908ed039604581db02b61afc0ea86710cae1b542fd86ad00c612c438781a901ca1c2c0aa846b03f6073c0e988d90e7e091437981e7012a06f41708689042204f40a1880d0936061431e87050b12160c21883d1071503960ed8657035202dc072415b8116076c0ea8671016e018c258825302b61c3c0b08155039e236449988890421058625882f10545056e0ed815b037a050c1fb415b83b60754338873f03b607543388657035202dc0aa870b01cb18f408d822f01bb07bc30740c58a5e03140a88160818b14bc45780568183137c47480b986f612ba045c08b01820eb41b4806305e202e41fa815b08ad02e605c81d70bf61ab403182f10e0a18f43448657093606d406e83e1066a00bc0ad816302ca04f413681bb01ca068412280c5018e032c3798185035e02541f182e10e1e154c2aa84310b02083c2968183062a0f3c01b80330719056e017833508e10376258820d00c6121422980dd0ea606ec062815308c206bc0cf8479086e05da062c7510196031401580a500ad0376031848508a602e40eb8705045a094c34481b5093618f4195824d07aa0b843a981bb02b6) (ReplayFast.packedGroup 6 0x130c1c0863d0236021409c421f824e021405d821f03e5087610e809b0ce108760f3805d059a0b842618381043a046c04285d8843b23d4311421b89261ec42eb420589860e0409cc2050bb101060f3804102721bc43798633023623043ea413980ba0b3426184c10702116c379863304361bac09c8772843722a414681f7887e0dec3f040418082079c0f481f70b7a0174166852b0cd2049c26188c7070204e41d841f78b7a19c2020c0410942079c33f852b0d121a0424985d30aba205432141f386d6038a020c6870cfe079c0f984a10d021a2409384c30982124c1c0839f08b6174447585a5087e01041d841f3894214ac33f40f980121392077c0f901dd07363d28873039903d63c383d710b903be07780f50bb1045e3638116838f1ab42fd86d511d20a3c3c341b9870208144a641ad898613041ce8904831310a41ef411f8342047a0a7c1270b1a04e63e885a28257204c43e41178d4e17cc3c3408783b6075433840638c7e18d431d8639112a18ca02ec1390bd600040ed84930ba6157409c8315042a018c2e38771042e019408b83a90c42068c4b685c90e62151c02e85350256021c13a827b06e2088a043c0870c4a04ee0dc816b02fd04ae4b6883f025504e600081db0926174c270855d023602ec10b809503ce074447c412b83ee0b8c25b412589461294146411f805a01d2076c08b0eaa006a06ec4a506e6211a045c01b012e186c0bd81248037005430880dd024a1b8400d80670dca12c433e849b011619940a786b3038e154c0c683f1088d022e000894b08161b8a033c4150001006e00081d70cca106410e86b2802b006c31b801b0ca2006c09280dd0002022c30b80150cd6025c38186cb0bee0ea4258868304360fc409d401b80ce06b406e8001011604941d4811f0926022c04b85c70ba61d043b8855d003625b410a821700ca04ac07684831006147208fc067035a0374000808b024a0ea424985c70e821dc400d896d0b8e174c3a087710aba085c076895280cf06b406e80010116025c03384930b8e174c3a087710aba047a033c067035a037400a8139011604941d4814f03e6062412341c785a6071a0c4c0010962111c3e982d3005e08541f181a10311091e04586b10bde19dc10dc097093606d410d41f3881600020e3c215042e06840878189803a0d22033c0dd002a04e40458125029e091c01783350002124c2e9855d00ce085a095c065096a20f40c4812a823f25b400d8215042e047c08989690a6d06b606e80150272022c09280010cb6126c0d68857096906b604b866f0002111420c865f05a600bc23b88c310c104e630180010116025c24985c70c0a126c205818c802b12c400081250272005404b870312961c0409dc44708261ae200ac1390002022c06e8125092604ec00a8001129618e4209821d0c5500562e9855d0b8e1dc42c0896d0116085410b81a1021e053c00a834905a600761b987ee802b00042f786470532068c35a88db0a92005400e83ab101a0254440414f8832000209dc139012e04ec4a58708827700540004139824a185c04b861b000212c4205813b0c3104ae0d6851f0255037647c81ef03ce04940068001043a0374341412589620014031861081bb102c20c87df0d75000e0e181c5029a052c2b34001800619c40fa814f03aa049417880010d12126c06e83790dfa071c42486f311ca154c19287410ee209b206ec0030ce2053c0ea812505e2000406e86fd038e1bcc47283250a1503760008125065e000c3388689036a18f40fa814f03aa0bc441a85530e821fa4472850a8167028436b40038002049406e8139047218f4059843b07de000c0dd83db0dae23ca09cc379065e0b0206ec63d0e0a04e432b80b30dfa053c08d80dd024a12c44568689093609f437983870f1a0d8412c40dd824a000419286f3070e11bc0a7811b0daa1ab412988ad04fe1a240d081a7093620743bb878d0bca178c0dd836106da0d942d282e9076a0c1416582670ae607cc005870b079e10bc0b7845109e102ce37e870f09620a04149814f023606fc09282f10002094c13f868901ba02ca140c12500020c943798293029e046c13fc8ad0432251c3444139824a00041bc832f04fe04e4387872909be0b9c285812482730004092832f06f2053c08d8139052608643448553093603743b884b50e16111400b8155080109fe1978379091a143c14041258dce049431e8671029e046c04b870f0002018c16981f503aa259c3448657036a0b1c13f88590de60bdc3f682130aa61dc425d844508ed0bde26f84ad0e990b1e194818501361bca092c6e700c60494373427f85a6046c1c0827f0782155425687ed042509fe39881df0752021436a86ad07020f041b0837b06e6208408880e301ce23a40688037083a09fa092c0970e1e049400042c185d21c6a151c1430122216a12cc2e90a1508b644587b90301080617f8171846a0a320b1c4510969005e247850a8003053c0b186fd002e12c445686890c7a126c000820105ca05c426985530e821dc413e8671050e017c25b84b5028a02541c084450eda093c19040198032028c0b484fd03c606e4264420182c6018c37340018c7a1a2445686bf02c61bf400b84b10e0a000410084d30aa6105c13e8671093610340c642018002005c0a784b102e3075413e8670800318f432b8689115a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1432b88210346069c2bf84e10a2e02ec05f80e7081a026407c40118e1e00240df805d003a009c16686fd06d61ab436a85fb010a046c0208309120e016401e82130aa615542ab854703be1cc428381f301ce1fc417d80bb01e60a5c00880a309fa13ac01c80190d1100f602e801d004e0b34004870f01d2241c18481bf0dfa0dac36a80b70266046c07a84bf00ea10fc21d84730cae1c140d180f10afe1e7c35f803d023d01d6004805d003a009c1668689097e111442a81a101d2241c02c870b0dfa0dac35686d50bf602dc099808502360bc400f88e906820bac03a80950176087c42685050a12033c1e581df0e62039c3f882fb052e046203ac31b06420cfc12f847e803f068402c836b0d5a1b542fd808502360a3c14f82a900ea007c05f85050a12077c39881f301ce04443f882fb01a2004411281198cae068c0be817908461e1a07ac1a1004e1c3c00482f1073e0dfc41584bd0b7903a63f08865086e137c02dc3df1099002600e80270dfa0dac042811b00820174074830900b61c3c09482170aaa155c2ad81df0a0e16940f980e7017602fc3e183b101ee00241a381ab0721016e00e802701d2017416682f101ae016c22f8893127a0dfc297882a80b719c400e80270dfa0dac35686d5010a046c020870b01ea084c2a985550aae1d040ef87310a0e039c05f800900b6000c24385d681eb007401380e90e1606e442a80f511d20bac02e82cd097e118c22284c30ce21bf41b586ad0daa17ec042811b00820684344820b020e0c8418d8245049e097c23f842d0876195c38281a3034e0f3408c853d0a82077c28c873302960fea08cc1b5010a070c001814b028208cc39981190a2103d63858671003a009c02e82cd01d2035c37e836b0d5a1b54042811b008210fc14f87ed0426154c2aa85570e82077c28380e7017e002402d80f483730074013838103710816297847a83731bf41b5811b0f02046c020821681eb1a240da800281af1f8426f893d05d60e7c231835f0986035c1054027803a046c12a8041003a046c01380f5040a0a4c10985570a0e06e20a4c1690292063a102c01d01ea021408d804104da1bcc1028361052603ba102c027040a081c385805d01ea0b3423787e104ea1fdc25f4275872e1d8c1f3420584da1bcc170805d003a009c166808502360812136c05d004e03d4166846f073614ac25f820711be11a20dcc1b91101091e3e3806902c903d613680f4835b089c135414d8f8a06b207ac02700ba1c3c16680f5072e202c06e40f5803a009c02e82cd029a1bcc05c80850236010426f80c101ea12bc22d82d906c211ec0d080ef842622e42aa40dd829a094417880b706e603741cb88a90fc203bc25f87c508e601a41e0833b030b176c135414d873621540608373112a0e6c2da82c8804f007408d802704aa03a602081850ce1009e00e811b04aa017400e8247059a14ac1cd8929033a1a2410e820b06c20dec1b980e911d21194338870b036a1ab436a80850236010432b81a90426154c2aa85570e82077c39885070386039c17d80bf029a016c008802709c9087610e87e083bb14ac1cd8929033a215444a80b900c6082c0ee8107049e0c84175828c817310fc05c4247848e09b600e811b04ab010439c4247803a010402e86710e1e0b3412381858de6026c34481b50309091e1cd889510aa03041b985b503d7093c0f5401d803a076c31e422384120e8a10ec52b073608740808929033a082a10ec52b0736213c3958929078a11cc0f041eb85d60e7c3a341e185420b7200ec01d00821e5439c863c833f0a3421b86fa82ef10e4146415d8d9a131c21b870280c70404105401d8c7a010424985d30aba018c0bb805d0926172416682f1003a02040f0862b033e0b4c0bd81bd0c6e15ec2ed81eb121a11fc128815d04d507ae21f840b0c5e18e41cb845f125107860bd84190c6d0076237873100ba0b340f08419003a18aa0cfc39b0b6a21541bd819e803b0b4c2bd801d0c6620842988361044e1f8421f862f115208243e2852f0fce00b4465401d85a6034c41785b5036200720f0c8410c6e12bc396825480c7124c2e9855d0082018c0bbc1770c75018e02e862307520b3423781e10c66018c1cd885503d607de205863683d7244406e862e83c3124c2e3874100821ed40da862483bb0b4c1cd891481eb23a43e284a70359009e0138025000503be421833b07850106020805d0e26076c0f381f702361a2c32c81e912be19cc38880ef06c2219407a87068373025405d40f58fbe1e72077c1eb03b606e4170808501de046c02e80410d5e1b642fe88210aee15fc2708517017602fc07180e703c203440ee800900b600dc07a820e83ef010402e863e81c7046c04280e281e3021427080f1017d06e6020805d03ce06e42de86f481e3021408d84e10a2e02ec07180e700b603c20dcc05d008219cc0f4868a80c301842724139858a009c09c40418082021c0f381d100ba0b343ef8189898201dc03e81bd0922050c0c441398b1e0e42020c041027207dc02e82cd03ce06e4261421b86aa12420fbc13903ee08740f482e10d02086c312421d85c219a424985c90e62175c31141f780ba04e416681e7098613044548381043a188c0fb811b12be190210ec1e901361e14312858909c202ea0fbc66f08b607dc2ee4139843a079c02e82cd05c2) (ReplayFast.packedGroup 6 0x3c638587790e02016437c80d181a2106435d40e98d3a03a438581db0e1a18e4249868501df174c2ae883481d31c3402c86f90d3a1864074801b06622572075c0ed0dc5016634e870b00b212c41d480050c32076c31c868500bb07bc04c40598d3a0ea438682cd01d60164289804d0056023405382b50e96030c2ed807100ba0bb4196807f049e03641ac832080bb0944135833680b30ea4049851312860ba43a5804d0922016402e83de81d71c2c30c80090dc603ac048874b0e3103ae166861900121b8c093870b03b603ac21f843708761d8414640eb859a1c3425788f106c20df4174828d10aa035c008c38103ce0042074c7550c31038e0eb849280cb07a40da81d70aba15142a78875042e070c0f180eb030e019444f815a81bf106435040dd805e02b43cc40a985da02a418e40cf893607940bf80cf0b61035e25388d309810346197837904b1030604e828c8177002c38940b98936214a059c5a30ed502c616b847c803b040c00e408b81161842051c4410519026600380008107073c40387c480eb162c0cc882680e707fc0f1818b0969018605287d680bb10a425f405b894e21ea02cc3a306ae0a2c3a24053825e0012012c7df02aa01043e287c1100e093200cc1b503d21ed2005c00b004a18f432b80090dce1284379811b0d5a1b542fd80b70d12024417481bd027a050c38280190e1e06a421880530dfa205411685550ab605ac0b7852d0b4a060c38e8721006a1c8a029c3790e52142c182856f00a500662508091037a050c174849100b2016c19e805d06ea006202ec7e1124201040e9405b8942024417481bd02860164180809d00331b5c00c822310a901661bc80b9041a0c14029c32f047d01060aa8926804b195c00580090dce009438784a105ca010437e8053064a1afc20b87050822247c385405391aa20bc02680090dce18f40298081013a036405887a080a71c3c40a855b0b4a155c28380090dce0b9408d86db0d7e0a8c38280530dae251402d405385ca142a020c8d509420e6c394867b0fee24a2012c4a1120e06c4258867b01d21b5c256845b08f1002e32b863d008206a408d867100b2014c00486e700161c1420b86bf004a016e204870a804b0c94172824b0d9d002e00486e70942050c00584d9047202ca005c0090dce0b9418486fd102a156c2d285570a0e156408d86710d5a1b542fd84b1016e1afc3e1872106c20d9400580810ff608ec248858707b207ac474400b858a06a405f8343027200941c881f10b2a164c266800b028e05b4224818e80b31bcc3f9868880a706a400486e706f219c42508689043a2424379404180121b9c387863d00820ea433886d5016e016402d86890de6014c129809b023624240f481b5034607142a1850910de02f404180610712033c27640538942014c1be83750dae137c2bd845b00e5014e257824900a5016e0a1804504ae1b5a02cc4a101ae0dd436b84df08b6215423c83a10a5d010600486710dfa0104344811b03d206d43c14053867a1a4a022c4a1108d0106373809501361bcc47283230f79003e249836b0ba6172400785d0807b16fc21b865480730c6c12e8320804f0bac1cf831a80130174004802703b61c4a013c05d0012009c3e48254804f01740048712803b0d541d340118f02085a004c00903b6021c00e80850236010417880b700221bf41b5802702aa1f7c44088d90f8a00e43878293043201142aa86bf0e6200b417d8663044e09c405883388073117c297866308f9009e00e800903b6004437e836b010e046c020805d05e20b3432b80270e1e10940d4838107660ec2013c70b05e202dc013843b086e137c382803d0f8a016c19c8251007100f626181d30435009e38584af003208243e2852f0e7a1c14101801f85ae11fa00cc35103a2130c08485bd07450046004808703b6007408d804100ba0044387801902aa1f7c44087c5012a1a2402c82cd0526195c00f890f0fc210b433d86f30e7e06f409e814308860a0c1688247078a12f41708085097e10141c08245061a160c398882106ce16243b285330306060406f816f02d203ec0e3401f88ca226200cc00903b60044387808711aa0174178870b059a00643e2801f0fee12fc1cd839704a21d8c20886bf05aa00b40c2401f8012021c0ed801d0022017416680190f8a016434486570e1e0a4c38586ad0daa17ec04284af06c20dec1b988e9083a007c042811b008215fc2be851701c6039c08880d1006a00dc3c38723089a052200fc37306f623a41b0882105ea1bcc16f839b092210a4494401983120742008c009010e004422f892b0fbd004600481db010e0174166814d01ba0b640d884df11fa0302004c01d0236095400e80270236010417886fd0012004423782170aae156c28385a501761dcc04a838111021092008c00900ba007401382cd0dfa046c38780110a2a117c4498207097e0e04297845f06d60bc402986bf05221c143cf809f0b4622441d74011803a009c37e836b010a046c02080110de603bc00882510de6009c17880b706721c2c38780090032007c21d84df0e0a0d443e28039871a080a00fc70f0e16004437980190012017400e8027059a1bf405b81330072215426184bf0f8a1114344801f11d20d3c248873d07bd00e61a683a3041204240e84019803a009c37e836b0daa021408d805d10ca)) (q (ReplayFast.packedGroup 6 0x9dc1398049008e010c06386c30826103c20586b10da205cc35440db8b1a048c31640c78d220abc15886c7018e21f42c0859f0ee618b2063c1170d221b5402d814f0d860024306840f0da2031c358827f052e0b0400282a3025a036a0a7c05b04a605840a786d9059a1f840be840f0da105f612982c102f711cc25f416180b60944095c4130d61045e09581170db21a440a7c05b04f209dc1398049008e010c15882b3047618a433c825303de12e42f384130aba1ac4128814f012618340ed8834829f0c1c20586ca8257045c36c80010d21045e36a827104f6031c35880db80b6103c20586d102ba14bc13f847e818f104c02dc0c700b61ac420c86d4818f09e413b82730092011c02186a900b61ac401f86d108361b5202dc05b01b61a4436a80c70d86053c04e82e90606077c0b840db80b6031c04886c2818f1a4436a827904ee09cc024804700860394004812b022e183202dc6d9018e1b0c06d84a100b6124408881610d95045e054811682c3031c36186d909421b5413c827704e60124023804305620abc1568629082a1b440938195087e12fc146839f04e21b1c1b5822e81b71a44004860d0daa09e413b82730092011c021848f01b604ac08b816b05d605ec0cc828d0da205f420a86ca82570ac4157812a81b7075c0f58660818f1b6434886d5029e0bdc049809d01b6031c36340db82d60b940bd82e2818f1b54348814f0126036c13c827704e60124023804305620abc1568629061a048c1da859f0b020c2c18982df012a0584063430d8d221b540a782fb84a61d6217bc6d904f209dc1398049008e010c30686290c921a4408d86d503b6257c06086d103ce061a171c1710605053e19982510c1a076c0a742db85460a32039c49b00e508061288200846f094411b42d987520cda16ac3a9067d04d61d4813485a70ea41bf42d187520cf2167c3a905b504ce1d4813285970ea41d242c987520e8a002c3c700090b1e1e28004858b0f0c00242c187820012154c3c9000904be0978004825b04b400242a7872a0012151c37300090a861918004853f0cac00242998652001214bc33500090a4e1df800485230b64002428f877a0012140c2d5000909fe169800484fb0eec002427b873a001213ac399000909c61cb800484db0e6c002426b859e0012132c377000909861bd800484bb0ee4002425586620012129c379000909461978004849f0a9c436424b886e092621f828c848f052c2bc417d888205f211dc0ed0d8508de24684a3094a0802116c22d0c1908be170844e845b00243614225917e1b920e3c40b038d07fe0b58882828311140a040a9865a02a20f6c041037200bc126419f822207fa069c1270981001600286fc815305ac0544025824e12fa002c19f02861bdc20a8025044a00140cf81430dee102c37d84a103da061c0938185087e1cac105852f0336034c0b2813d04c20b6a112c19f02861bdc0128223814e087e20581e2833f1d4c012c025033e105437b419f804a1a6430a80090dbe067c111891d09b2087a111c143004a10e42078014833f050c34c80250c2a002436f819f0f96087e20d86b6833f123c1ed8091123a142c1828239067903d619281788183076c3e987ac804b1a6430a80090dbe024417480250cd206f434c861500121b7c04886350d021bec0a186f701de1bfc166840b03da049c0c2805b087e067c29780c10f2224f423e8265067903be0ed849b106a154c20580f4804b1a6430a80090dbe024431a86810df606f410f802501dd087e34c861500121b7c31a86810df6050c17480ef0942124408f81d308b60652077c61503b61bfc077849284032474100421d894604640a5842a82770ba40d240cf8276033a06ec0dd01f21dea0f6c4a10439044e0f68113042d08760938195898212fc23c8931021606543e2820a81a3024c0684213812215ba106c3250631080e16b888e81d70fc4075401591de0052012c025002901d603a801480b7016c00a41ff8fca00520f9c3f10fed0106020801483e30fc446b41eb929600520e9c3f103a5078e4408014807f00fc00a41df928a00520eec7df0029071e3f38014837324cc00a41ab904a00520d2c91f002906663df80148047008c00a4197914e00520c7c3f1032d063641880148317227400a4189913600520c3c51500290616449801482fb08dc00a417b87fe00520bcc7dd0029054e0a9801482db0ff400a416b849600520adc461002905562338014829b119400a414b88b200520a4c1550029051e1f884688283101c00a413d880a005209cc401002904a61f88718824f117c00a411f87e20f7a08cc3dd002904461ec801481f70fc412840f987e2093a076c00901d903d60fe818c81d70b5c027847d08da007a068c2e5064e0c0200ac0150e1501661ed88c8802b1a7402c80f50df2034437180090c3203ac38080150e1a0b3420a870903ba094420c81a50d7503ae07a86f901a203ac386891101f20dcc14684ad07b61c9a07cc0f50df21a7402c866d0d0a0344075870d03ae0114384865309261cdc02a40eb8d3a1b8c00480ea81a3034438080f9065e206c0bd870881f30de411788470e120a8c40d40f58d3a0164336868503ae07a4003863881e3126c3c540e983b2124a059c09f0165016634e80f10dc6002430c80e900b21be446a85130ea200ac079c08d103d) (ReplayFast.packedGroup 6 0xb5c10188c308fd07960cc870f00320a52047c6a100021c4c055808f05d2029c3d084a101b20706248828b023d06fe35080010e261d3c28940198d42000400c871283331d4c39d814908120b0a0bbc2d9056904560eb863b022a1a1a082c44102ed032613882a3058d02b6017829704dd01fe015812f0191013602680ad03c607440468957065a03e405682ed00fe13dc082835901b1013639d8753009a1d540cc8513005606fc14e82a502921bb40ac847f08121bc20dfc23f1146090a0bec51300560702026c1bf03d61d5437981990a26013420786f10a5e00ac05382b5011a030c097807105b211fc3d081d302fa03620e0c12f01e506fe0df86f10eaa1bb420481ea837f06642898083110a080a0ccc6970dea000405b819900361bb44ae833308321ad20ccc6970e96024c07686dc832b104c3ad4193805e0a5c064418f825e04b402b418780120bc416680a3003505a614f822f097e01240b482c482df12fc26181698f8a0674031412185020aa2070c2c7058a09fc19d40cd84a209fc15440cb850609ac163810b074d022612a82fa80870a5c4164027804e07d44b140278086009c07081d708161a540488950808703840eb8042804f03840eb802700870b841c385ed0d1a189c1b586450cea126c0da88cf03821e342f385770242153c17a80890085029601783330195009e07081d903ae1a5430380e1012206f40a182e903ae12c434d8675093606d446785e70a9e079420a8419019a1a7c347807f005e0ccc052802681c303842e5413f82de05a410640e1870e1d042c08771068a12e40708481088a070c1858145048a0fe409e402781de04fa003c0070c3e1a8c00486e9004e1de4383416785ce0206048850b060a094411f4027804e102c38940278102077438981e7000e187c01386a2819f07a40da87428103001c30f86a30ce61a2c31f81e901821c4a029c143047204441f54027818218fa003c0cf0d8200bc38987550e0e001c39885c9082a124c205871101aa19cc0eb86a2800f033c3608167019e1b0401780270dd20a5c19686f50c7e0dac4108081000e19cc05380c300a61d72003c7130d46001c3454167805e1d5438387130816105438880ef011a228409fc0cb00a6015a077c15309c503560a488d90371033e389875508321c1a01cc13f0435009e38987550e0e088c3aa809305d219cc35180270366064c12a4027812600bc3cc8333014a1d640658053026a094a003c1e903ae001a009c253095d002e00586e50026103c37340138026050c00a811107d60a940a180150222028c21c849105de1b1200cc1430a2606c40b3400b802610ec00980ef0dd2011400c800b0cca065422d81430e7a093c3e283510d89006607786e90026122c25480cf0e4d002e07786e900161b740df80130876028c0228019028603543aa83ef049e065424782d308c60d341a8820b020e009c01c82d480330a8c136823a8017002c30887550025002e0df869501de1ba4435800b037e21ac34a867d00321d042a982b281df1a5433e81ef03da004c1168001030e03bc258814304ae063c13f890b033108b6077801303da12c40a183ef04ae221c0c7418783b6061a0f6c43b0025061e3aa861081df00fc009c2af0dce0ab4009869503b6075c308801b0cca1ba405581e3015a07b2009c0ef056208b415786e7055a061c0f380130d2908b607782af055a1a5400d822d0dd103be17182ad055e08b437486e708de1b8434a86310cfa09e407780e50cca099608c814b029204e2116c4a1030e00940c28271045a14bc13242e3855e1b9c15686950c6219f402e86e9030e0b6e0f380c08477098411d40eb836203aa158c2b10dd10ace31887d90cf90ac600d8694855f1b8420586e6855b1b9c37284150dc10a460ad8127042106660cc81bc84f318c400082730036076c24985d30aba20d433e4277854e0b02139c0a3108d09be13f826e84cb09ac14880570d8a117421b847884772154362422f84da130a0b3c1670056144a116c27b097a0896297847c819f10d421e86c480b70b9402d40438086033a032c04300c904de02181368437010c39140038086000a0fcc04303f108360218786840309ac15440a382860b34051818b80021a82051c1bd0916049422080a3059a062c33e869501aa005437282250b82076c0ccc08d0c21062e24581250882028c16680ed01aa0054207869e8147128c25289130916050c05183ec82fb0d6c1ae849082e71804004864482c3050c328414f8f260b02095c26d0995045e088872681bb0c9400b816b031620640b840db86ae086a063c26b04ca0b0202dc16b0419012616280710581010e36a869101b6031c06e86d10086094c08b823b0db209b442a404381b61a44063804304da1b6411d80db018e010c15380dd0da2016c172812b008f080411b8437095d010e06d80dd0da2053c063805b058a0b04038827f01f20c7c07f804305ca0c0404981308087036c06e86d1029e0b0413f86b100b61a4413c827704e601240238043081a1aa411d8864829f1a4406d80c7053e0a84116411781b6039613082da81bb103c02d40db8d221b54063805b04f209dc1398049008e010c15882b3055e036c0eb81db0cc2183406e879b0d8618a40a280e50ee60bb4166859f092216b41e583fa81b7124c2e885a501b5031e36a805b04f2))) (q (q (ReplayFast.packedGroup 6 0x17634f80650e1e1a1c071811300ba0454337405d8e1e1c0c31d81250c36076c041805d0e21020e387863b015e03040f381dd0106073a092c70f12ba0ccc48c41138e1e038c34f80650dca002430d81150cde029c09481e281c71a7c3bc86e500120502032c69f024a1b9400480ed0c361c440be8687024a1b9434f80ed0e22002430d8187022619bc0da869f00ca127c24e80e282271bc4026829f04da08bc0b084bf0e5609840ce816f00ae0014083819305b9038e004861b0e1e00f431d812b0cde075c0f480e310a2171c2e981a3034e1d042ae81c50226085c04a86ab021e064c1b786bd04521ff2095c1470e210196388869f0e1e002430d85f9028e19bc03286f1053e04aa032c1e9036a075c17080e30b8e174c3a0820f00ca0fcc0e141478e1e144c01582b50eaa0a5c48d41258112186c0a382530e22128409287e0828f1a7c31d870f03b61a1c0f787ad0aae1dbc249870e82831d5430d411f8942211400941178bfe026c31940db812601aa06bc1e90a19031613f829704a6024c06682c1013a04b41d340a184a60b94050408b8e821dc414384b5028a050203cc0790c3901f6006860680f3181c006861f00f21f1410480c50c3614bc03e808b0286182c0e38616818b03143a584150c2d031639f840f029101f610480c50116182a03cc00d0c3e07740e888d5094201a426084c3021201e422d85bd00ee0b243a5811f01b501e625084c30982051c0f982850516035c25782d305ca0b22034c06900ce187c16680790982045c30181d111aa07740a3807d01ad045e30e86070c0a075c0f4811680f3079c3038067059a187c30e8069022e075c301820702d201e449181a501ca051c25784bf088209c4146407980f21d2a0b4c0690c36185c20a861c824b0ba424884270ef2084c221411780d2186c01e860703520adc30e40c9854e0b12034c0690c3e019e033860680d301a4072857b04fa2152034c61d0fc210fc21b828d04e2049430382c10192128401288470c2e11bc08b86030832130c30587c504a20a6403480fb1189049621f8437051a09c4250817a822f186c0eb81170926174c2ae85ff0512181208bc43b0c2e10dc21f828d001a187c25082710365022e3e284190c2e10ec39e400d80ce12c42ff800d02d2185a033c0670002028c30b808b046e05c2033c08b04a6019c30b88470c360004092840f022d04960bf808b04a6019c30b88470c36000421c8441051a04940b9417f8116094c0338617108e186c000825102e7106c30540678002019c0b8c4190c15019e045825300ce186c0098437087e0a3417382510a15003630f8001011600340eb86030816105420c814903ba186c305818911b20a44048891d027a0ba4490400d8002048c24985d30aba003410b41698ef2022a0b0c26d02d1057e1be87e082b30a8c13088e8824b0b9c38d40f98012185a055c61300121b72052c1b503fa05fa050c27f04ee011a04bc125002501fe49782ce80db00643384043811a010a01ec03d0c8901ae17282a1060100f632180ab0c82195c01e85570ede038a022c093014900f605586410cae075c01e82890c4100f60b881a1008a0a8c130825311da1934076865900da01ac328807f0caa00f422d827f08f501fe20a865680d7128c32b843900d601fc207865480ff09fc47f406d80da050c11e80a080db195c0ac8646808b011432c806d0caa09cc03f864d011f002400d407f80da195432b80ab0c8207a40eb80f90c8e085c08780cc80db011432c8097036e1932022c171034202ac32081e9036a195c0eb84a1008a11bc0db864d02e601fc10b8297021e124c32385c70e82070c0a284af083219440b0808f0882057c03680c880ff06dc32681730cae011423784a1015619040f481d7042e043c15482c5070209b4327894d012a12bc0c9807f03c106de32b80ab0c8207a40eb86210f5a022430040458942195402286510fc200f413886570367102c01241718156190443a865681f3195c07c841b0ca903e613986510832195a055c0f90c8e195c05580a302b102ae055864d05d203e432381710cae03e420986468333124412980130122074c1f2830482e3195c0d281598832194207cc6450156193406c80f88277094c128825881f318043108091037a058407c840b0cad03e632b82db03b90366199895c8157195c0b980ab011a1d2c328840b029102ae39d8172811f10e40db406b895e01ac151826111d901d61ba856480d712b403a404181f213da00cc0190c3a1a8400486e70eee023c03586a100021c4c00c861d00121b9c020814303761f0417481b309420b4424881d30025023e00c861d0d42002437380010e2602440de80af0032187435080090dce000438980410286020e17484a10922047c14580d90f6e072c06b406b8d42000438988d500d62364402805680d7010400c861d011e1afc350800100121c4c37380ab0106235438783e7028601aa047c0190c3a1a8400486e701562364047852f0e1d02ae0ac8776811f1044020c0190c3a010423786a10002002438986e703c6128409d8705011e105c35f408f8d42000403e81df0dae115411a8171088623c2020c70f02921f0435080010e260104041824c803306643878019029206fa00cc1990e1e079435f81bf02a2013418480fb00321a8400087130156023c297805703db) (ReplayFast.packedGroup 6 0xafc069401181920044003409992360aea02dc0a10191000603f800100b6075c0ed807d01260ba404c8333008a00bc06c83011142094c2568135003e1c5a04cc00103b601f404c80a7032a078a04cc00103ae219c1f0405b802e038c02d80010132004c48d40e589a6085400981a900b9038e02d88f903ce000402581dc80b70004071805b002e02640f7840b0d05016e071807f00020394073866b004e016c37640e78002039c03e83330126011401782e9060222842568135082a007c02e40e791f2242c00040e581c607740f38099002d038e09d807e801b0034070c0090015037e023800681b701ec1b4860681af185c0ed869a80eb096c12f807480b70c9402d40d388660db401b822b05350336050813c80470e0404a802280b70b94069805b03fe042404e80cc819f12c410840cd89620b2a003c4bf000d032e26180068193130400340c7898a001a062c27b000d03060a68006817b081c00340bb8412001a05ac39f000d02ce0aa80068163118c00340ad88b6001a050c127000d026e2538006812f06c40f6408f83aa033a033c36b00cd01660da80588117075c1444087800202ea040c1b10161007e0d8801e80f7021c03d407f811e002a03dc65d03b21a82037c01300b901ae00984090e1d019e042811d01cd01660f481c280930c94172805b02d605e41c08095076a02f415e8822808f09b4003404181521bca01fc07f08ed00960ad819b027900760c18181006e04fa00dc48f0936022a009c025000e062c00982a304e6006c00e82a3054e1294175835f0506010401f82a105320154005808f0075010605b80fd010204c402a800b0092023c14c803b88321a3a00ec01b016e004c1518017004a001c0c582730076002c04780850cea1a5c00e838101c2043c020809b0105010600984a5054600741c0803b00b209cc012800700aa087c0c5401d8076004c1518273004a001c005808f0d2e129433a801b002e021402a80b7003a062c059865d0082038402c81e3039a011c347405980f60bbc1af404784fe078c0f880eb016901060128013054609cc003818b00760154005808f04ea007420580df03ba1a3c148827f08f900ee00982a304e60a0c0b3401b80260a8c139802500d2006c173825501b60314063401b80d2004c1518025000e09cc02a801b00760a9c14f84ca8077007406f868f015a03ec13f80ad005e11f40b68164803b004c15184a5003a12bc23a82c704ea14ba00ec06f0f8e0094003818b00260a8c13984a5002e0074033813101fa03fc081835f0aa20b7c17580550016023c04286750d2e02841e6803b03a2197201dc0070936076406b81fa803b06bc0c740138496011c129809704d601ac020806f003a004c02c80c100de04c407e87a105fa00ec15540c18fd60b02009c24b008e004c12982550126166200ec06b008200743e3852f01fe06aa05ac0510261010601280070496011c009849504a6025c13580c100820aa416382550702019c23b80070316111403b84b303b6215a03bc69b01be1a3a035c24b008e025c135847e80b303fc03b806b0169011e023828d04d611fc012800700820154023828d01ca002c04780c900d209ac0d881af00760164155829704810326064868f004a001c20c818a8193005c042867504d6007423b847f02b6016414c8697004a001c0c5826b003a028416380cb0702077432e80b381ae06d40ec88588143043c3e381dd0cba026e04d80d7036a07643c4405984d6053c1004047803a052c10e8479032205d2020c01d04e610ec088826104a60394020872e803b0074139805901c9007601280b304fe032412980cd04a2011c16080a100390326012800700aa102c0c540c1846e004a059c025000e012c0c540558d36023c370404184fe091a012c04101820092020c43f004b009402a84a1051a09c415182c5009205ba012c055004a09c4124802504ba1f82012c4a1004a0a4c25f84730fc1009625084c30942009402a846f01c603d406482c7025e1f1c020869501da047a020c2f109420094059872b02260a64020411381f607b419d40f581c6015407a800900d204bc07282c681eb015407a8113001503d6250802500aa10fc14680ed8942002c173819881c7015407284a102de0b1a064c2a304c216ea059c0550942211c07180b280ab116c25084bf086e116c02a40ab81561a5a02ac7e1086e09ec13e820480a7027c0d682f2807f0a8c06440178c7a00fc31b840b002d00fe02a87790c61005e31380550c62014c31d8625007e188c0ee814903c6099406a810705220ae409c813d002e0c5c131403f807e18dc02a86310c7a075c0f481b50926171c3a081c5012a10643158941022e034e17280f480a70154318863d082a106c31b80530c550156092863d0c4e00242ff805503ae04aa02ac2f10c4e03b431f80090bfe061c3108625024a18f424985c70ba61d042ae81470c4607a40da8055038618ec0a280d3030a082c092819f0c6e18f4077802f083218aa0a3c627001217fc09281ea828312742b1412b83d6188a094c38306c5049631e81250c4e00243a985fe824b050c0fb4115833a063a063c2ff047e0a0c13580c710e20aa2089c4b111e2057c14640f982ae0592071c441018309843f040b3854616ea057c0b31041020e32e86650012180a032c6e101f21a6a002c2dd0009)) (q (ReplayFast.packedGroup 6 0x1a7c02a8011004a04cc00c8021004600ac02b82d301760d341a9810c800701bc000869f001a181c01e80050016189c3508021003200b4042811d0bda1a34008801b005619d411382d30f760d342bb857f0826001c065874109c2145c34780b1017e019c00f8057006a00cc05d80290cba139c001400d8002062c006840f00b90036237806f0002001400c818b001a1a34005807d08de004400d8227007a005c08e800f010a0dac057807b0f7602ac2bb857f013e19d43b885170b46126c1a58067076e16f401980370826079c0b181368003009c00a802d0e92000200ac011002900060828000805b028c000402b849e000200ac0150001009e0888000804b1d2c00040238e7a0002010c2730001006e1f78000803310ec000401182860002004c755000100163bc8001807a006401f805d0026017400480b70036001400080190016004432e82e9005a07740a4826501aa23643258291019e04f40278091124200c2008c00500021a3400d800b002e002408e80190022076401380e90d2e171c2e985d10b9e151c3b884e10b4a00b4024868f01a6008433a4009800a000400d800b0032004403e80090075008607881b5014a02e41c280730b65003e042811d001d006e00282f100fe004400c801708321a3c010811d06d602140578697016e19d4011816b0036078c0ee8107004a033a00dc2f101b6006c04140238022102c00c4021800a01f400c800505e201fc00884190d1e00bc01680a90d2e009c06a865c80370014178807f004e1a5c008841909261a3c2e3816b0ee21d040fe80f100be006c011401983160012001c1b503f2000a002c00500ee00140088063000a017401586070032008402e80a1059a016c040800703ce042c1c0852f00ae089423c80bd03360094422865d0cea065c03a81b50d2e2164005402b80ba00bc00c804101de0234166805b00b2082a00cc005005a1a82004c02f00ba024c0228333013a22844228050800b004400c841500320044205801900ba002401c82cd000a005c091803d0142016c00381e70702042c072852f0ab601c42d282bd076900260048005003200ac008404181aa077402a80bb126d00ae166840b0142016c003810b0a5e01c448082cf0056013439540098012006401fc415002100b620580108013001400c80110012005a010c0db00aa00b2004c05d00420024005840b059a028402d800701020244085805700a608940128075059100e60ed807901b50026166812305e2002403c80830392079c205805a80430b34010852f0816028402d810b000d008601782cd02ca102c050814900b603bc02340198032007630e804300d9006600e801908de026200ec03d003200140088017005e007400587a70126011406c875911421b5c09a872b081200fa00ec1a9002210c4091836b00da1ab42fd8689036a07a410c85530aaa156c2c0852d0e621694204804105c2012c3d58129102208c40a082330072007200cc0210d7e017400282cd00320184206801080b3041c08080c280430174002802f0042002c3d38093008a027445084df00a3007c09a402180ba0014166801900c2005c091802100b20dac0178019116203e40dd804f00a202c409a8225018e21fc06182bd07021e5c04a88bb075d00860178019004201660d7815700b1008601080f880c3028402d80070e56042c297805700e224040a987ff059d016601781650a5e018408181010195013602d80bb037100b606a81dd005a0132029c2e5064a063406e8302809703dc1c482f8808f24ec003403f813603040644005802200fc0368047000a01a4021c1d5010d0016044801300ba004420a80470016002403482cd00320014023800b001201a41668011011e176c021806b00a5010e017829700860a3c025818f005e01940a987c702c9014e1668065000e014c0968058811f004c04c4065859a032c06480c500a50016032800480e3028423e4063882a1a82023c6a1002200fe009841500b9001600982cd008e0a7c01f80df019609840ce80630e560012032c04701be032c0ce806304160166083819280ab05440754053852e02cc060818f00ae0564090404d8176015a025c0fb04d100fe166804701be0b1408a80ca80231a6c3828683002e00f4008866b03ae07a43e980e48023004403287750022019402a80bb017a015c015803f031e03ca01fc0170022002c0328055017a02ec02b803f0aae00ac0f3804d061200f4091821903521c0c06a80fb012e05da01fc02b009a0b8418480a701e6078c0c7807101f606541b58052802300f400b80ad007e185c08d895f00961bb400b803f0c2e046c008866b011e1a0a008c703009600fc000801105d202442858305016a0b4413382cd00b2070406a40b580261c0a025c0010022012c05a80e7122e0166166815d095d012e000801101221fe4166804b01c6246a01fc01101a2024c0568001002e0ba4182830106660954126803f0cd61a0c04585530e8201640a2804b019a246a056c01103ae035c335809305d20364182803f847e0a0c05387a30f5e0742008c253002e048c01f80d700020dd41be828d059a0d8417484910852004201fc37506fa0a3400082cd012600fc381841b0d72103c01781190baa1e6201fc37d086e02b401f8479005e0ccc11040eb817a073a073c32504b1038e050800681a7) (ReplayFast.packedGroup 1 0x24000801d000600e40004003800a00040708069092601e42e980830aba005c04586048003000c000840f0d41000e34f80130006181c03d800d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h62 h64 h73 h84 h90 h92 h94 h122 h123 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1569,(R (R Z2642 u116 116) u123 123),(R Z3941 u86 86)⟩,⟨Z440,(R u101 Z1889 101),(R u57 Z2924 57),(R Z4058 u93 93)⟩,⟨(R u71 Z739 71),(R Z2166 u122 122),Z3427,Z4153⟩,⟨(R Z1098 u30 30),Z2382,Z3716,(R Z1098 u30 30)⟩⟩,⟨⟨Z152,(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),(R (R Z3961 u78 78) u86 86)⟩,⟨(R Z515 u9 9),(R u101 Z1934 101),(R u126 (R u121 Z3132 121) 126),(R (R Z4076 u96 96) u124 124)⟩,⟨Z773,(R Z2222 u123 123),Z3477,Z773⟩,⟨Z1182,Z2427,Z3759,Z1182⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1762 u66 66) u97 97),(R u126 Z2796 126),(R Z4000 u86 86)⟩,⟨Z587,Z2025,(R (R Z3259 u123 123) u128 128),Z4113⟩,⟨Z883,Z2276,Z3577,Z883⟩,⟨Z1347,(R Z2482 u128 128),Z3837,Z1347⟩⟩,⟨⟨(R u7 Z340 7),Z1851,Z2839,Z4039⟩,⟨(R Z673 u30 30),(R u57 Z2067 57),Z3339,Z4134⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2329,Z3644,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1463,(R u52 Z2557 52),Z3883,Z1463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1598,(R u52 Z2648 52),Z3946⟩,⟨Z458,(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4062 u93 93) u124 124)⟩,⟨(R u71 Z749 71),Z2170,Z3437,Z4158⟩,⟨(R u7 Z1139 7),Z2389,Z3724,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z164 u20 20),Z1723,(R u101 Z2738 101),(R Z3966 u78 78)⟩,⟨(R u73 Z523 73),(R u101 Z1940 101),(R u121 Z3143 121),Z4091⟩,⟨Z778,Z2254,Z3506,Z778⟩,⟨Z1197,Z2435,Z3764,Z1197⟩⟩,⟨⟨(R u7 Z316 7),Z1788,Z2810,(R Z4006 u86 86)⟩,⟨(R Z597 u92 92),Z2031,Z3319,Z4118⟩,⟨Z930,(R u37 Z2294 37),Z3591,Z930⟩,⟨(R Z1367 u59 59),(R Z2487 u128 128),Z3859,(R Z1367 u59 59)⟩⟩,⟨⟨(R u71 Z365 71),Z1866,Z2855,Z4043⟩,⟨Z705,(R u121 (R u73 Z2100 73) 121),Z3359,Z4139⟩,⟨Z1025,Z2340,Z3665,Z1025⟩,⟨Z1554,(R (R Z2589 u116 116) u122 122),Z3895,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1603 u93 93) u96 96),(R u52 Z2653 52),Z3951⟩,⟨(R u90 (R u73 Z476 73) 90),(R u37 Z1906 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4068 u96 96)⟩,⟨Z759,(R (R Z2194 u44 44) u59 59),Z3454,Z4164⟩,⟨(R u71 Z1158 71),Z2404,Z3746,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1730,Z2766,(R Z3971 u78 78)⟩,⟨(R u73 Z535 73),(R u37 (R u7 Z1973 7) 37),Z3211,Z4103⟩,⟨(R (R Z805 u78 78) u96 96),Z2262,Z3531,(R (R Z805 u78 78) u96 96)⟩,⟨(R u84 Z1227 84),(R (R Z2458 u44 44) u64 64),Z3806,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1817 u67 67) u97 97),Z2817,(R Z4011 u86 86)⟩,⟨Z609,Z2052,Z3323,Z4124⟩,⟨(R u84 Z948 84),(R u101 Z2310 101),Z3613,(R u84 Z948 84)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2497 57),Z3863,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1870 u116 116),(R u52 Z2865 52),(R Z4047 u124 124)⟩,⟨(R u7 Z714 7),Z2117,Z3385,Z4143⟩,⟨(R Z1046 u5 5),(R Z2353 u62 62),Z3689,(R Z1046 u5 5)⟩,⟨Z1558,Z2594,Z3921,Z1558⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1630 u30 30) u64 64),(R u52 Z2661 52),Z3955⟩,⟨Z500,(R u37 Z1913 37),(R u57 Z3117 57),(R Z4072 u96 96)⟩,⟨Z768,(R Z2217 u123 123),Z3463,Z768⟩,⟨(R u71 Z1169 71),Z2412,Z3755,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z270 u5 5),Z1752,(R u126 Z2784 126),(R Z3975 u78 78)⟩,⟨(R Z568 u44 44),(R u101 (R u71 Z1999 71) 101),(R (R Z3236 u59 59) u64 64),Z4108⟩,⟨(R u1 Z823 1),(R Z2272 u124 124),Z3548,(R u1 Z823 1)⟩,⟨(R u57 Z1253 57),Z2462,Z3825,(R u57 Z1253 57)⟩⟩,⟨⟨Z334,Z1831,Z2833,(R Z4016 u86 86)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z2057,Z3331,Z4130⟩,⟨(R u84 Z997 84),(R u101 Z2317 101),Z3617,(R u84 Z997 84)⟩,⟨Z1404,(R u121 Z2516 121),Z3875,Z1404⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R u37 Z1880 37),(R (R Z2907 u116 116) u128 128),(R Z4054 u93 93)⟩,⟨(R u7 Z725 7),(R Z2142 u58 58),Z3395,Z4148⟩,⟨Z1079,(R u126 Z2367 126),Z3708,Z1079⟩,⟨Z1564,Z2613,Z3931,Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1571,(R (R Z2644 u116 116) u123 123),Z3943⟩,⟨Z451,(R u101 Z1891 101),(R u57 Z2925 57),(R Z4059 u93 93)⟩,⟨(R u71 Z740 71),(R Z2167 u122 122),Z3432,Z4154⟩,⟨(R Z1102 u30 30),Z2383,Z3718,(R Z1102 u30 30)⟩⟩,⟨⟨Z154,(R u37 (R u1 Z1677 1) 37),Z2722,(R Z3963 u78 78)⟩,⟨(R Z519 u9 9),(R u101 Z1936 101),(R u126 (R u121 Z3136 121) 126),(R Z4078 u96 96)⟩,⟨Z774,Z2250,Z3500,Z774⟩,⟨Z1184,Z2430,Z3760,Z1184⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1763 u66 66) u97 97),(R Z2802 u86 86),(R (R Z4001 u86 86) u93 93)⟩,⟨(R Z593 u92 92),Z2026,(R (R Z3260 u123 123) u128 128),Z4114⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 Z2278 37),Z3578,(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z1363 u59 59),(R Z2484 u128 128),Z3841,(R Z1363 u59 59)⟩⟩,⟨⟨(R u7 Z341 7),Z1853,Z2841,Z4040⟩,⟨(R Z675 u30 30),(R u57 Z2070 57),Z3341,Z4135⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2330,Z3645,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z1469 u30 30),(R Z2566 u58 58),Z3884,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1600 u93 93) u96 96),(R u52 Z2649 52),Z3948⟩,⟨(R (R Z461 u9 9) u26 26),(R u101 Z1901 101),(R u121 Z2939 121),(R Z4064 u93 93)⟩,⟨(R u71 Z751 71),(R (R Z2191 u44 44) u59 59),Z3439,(R Z4159 u124 124)⟩,⟨(R u7 Z1145 7),Z2392,Z3733,(R u7 Z1145 7)⟩⟩,⟨⟨(R u84 Z184 84),Z1724,Z2748,(R Z3968 u78 78)⟩,⟨Z525,Z1957,(R u126 (R u94 Z3194 94) 126),Z4095⟩,⟨Z780,Z2256,Z3519,Z780⟩,⟨Z1202,Z2439,Z3778,Z1202⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1799,Z2811,(R Z4007 u86 86)⟩,⟨(R Z598 u92 92),Z2034,Z3320,Z4120⟩,⟨Z932,Z2299,Z3593,Z932⟩,⟨Z1384,Z2488,Z3860,Z1384⟩⟩,⟨⟨(R u71 Z366 71),(R Z1867 u116 116),Z2856,Z4044⟩,⟨(R u7 Z707 7),(R u121 Z2102 121),Z3373,Z4140⟩,⟨Z1028,Z2342,Z3666,Z1028⟩,⟨Z1555,(R (R Z2591 u116 116) u122 122),(R Z3897 u78 78),Z1555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1627 u30 30),(R u52 Z2655 52),Z3952⟩,⟨(R u90 Z482 90),(R u37 Z1907 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4069 u96 96)⟩,⟨Z761,(R (R Z2195 u44 44) u59 59),Z3455,(R Z4166 u124 124)⟩,⟨(R u71 Z1161 71),Z2408,Z3752,(R u71 Z1161 71)⟩⟩,⟨⟨Z261,Z1732,Z2772,(R Z3972 u78 78)⟩,⟨Z538,(R u37 (R u7 Z1974 7) 37),(R (R Z3232 u59 59) u64 64),Z4105⟩,⟨(R (R Z807 u78 78) u96 96),Z2264,Z3534,(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z2459 u64 64),Z3808,(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z331 71),Z1818,Z2821,(R Z4012 u86 86)⟩,⟨(R (R Z621 u5 5) u9 9),Z2054,Z3324,Z4125⟩,⟨(R u84 Z950 84),(R u101 Z2311 101),Z3614,(R u84 Z950 84)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2499 57),Z3864,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1873 37),Z2888,Z4049⟩,⟨(R u7 Z716 7),(R (R Z2138 u44 44) u58 58),Z3386,(R Z4144 u124 124)⟩,⟨(R Z1049 u5 5),(R u126 Z2358 126),Z3690,(R Z1049 u5 5)⟩,⟨Z1559,(R u52 Z2598 52),Z3923,Z1559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1631 u64 64),(R u52 Z2664 52),Z3956⟩,⟨Z503,Z1931,(R u57 Z3118 57),(R Z4073 u96 96)⟩,⟨Z770,(R Z2219 u123 123),Z3465,Z770⟩,⟨(R u71 Z1172 71),Z2414,Z3756,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),Z1755,(R u126 Z2790 126),(R Z3976 u78 78)⟩,⟨(R Z569 u44 44),(R u101 (R u71 Z2000 71) 101),(R Z3237 u59 59),Z4109⟩,⟨Z833,(R Z2273 u124 124),Z3572,Z833⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2463,Z3830,(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u7 Z335 7),Z1845,Z2834,(R Z4034 u93 93)⟩,⟨Z656,Z2059,Z3332,Z4131⟩,⟨(R u84 Z999 84),(R u101 Z2320 101),Z3618,(R u84 Z999 84)⟩,⟨Z1413,(R u121 Z2519 121),Z3880,Z1413⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1882 37),(R Z2909 u128 128),(R Z4055 u93 93)⟩,⟨Z728,(R (R Z2143 u44 44) u58 58),Z3413,Z4149⟩,⟨Z1088,(R u126 Z2369 126),Z3710,Z1088⟩,⟨Z1565,(R Z2620 u59 59),(R Z3933 u124 124),Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1572,(R (R Z2645 u116 116) u123 123),(R Z3944 u93 93)⟩,⟨Z453,(R u101 Z1892 101),(R u57 Z2926 57),(R Z4060 u93 93)⟩,⟨(R u71 Z745 71),(R Z2168 u122 122),Z3433,(R Z4155 u124 124)⟩,⟨Z1129,Z2385,Z3719,Z1129⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),(R (R Z3964 u78 78) u93 93)⟩,⟨(R u73 Z520 73),(R u101 Z1937 101),(R u126 (R u121 Z3137 121) 126),Z4085⟩,⟨Z775,Z2251,Z3501,Z775⟩,⟨Z1191,Z2432,Z3762,Z1191⟩⟩,⟨⟨(R u7 Z314 7),Z1765,Z2806,(R (R Z4002 u86 86) u96 96)⟩,⟨(R Z595 u92 92),Z2028,(R (R Z3262 u123 123) u128 128),Z4115⟩,⟨Z917,(R u37 Z2285 37),Z3579,Z917⟩,⟨(R Z1364 u59 59),(R Z2485 u128 128),Z3854,(R Z1364 u59 59)⟩⟩,⟨⟨(R u7 Z342 7),Z1855,Z2843,Z4041⟩,⟨(R Z676 u30 30),(R u121 Z2093 121),Z3351,Z4136⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2333,Z3661,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z1470 u30 30),Z2573,Z3885,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1601 u93 93) u96 96),(R u52 Z2650 52),Z3949⟩,⟨(R u90 (R u73 Z469 73) 90),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2940 121),(R Z4065 u96 96)⟩,⟨Z754,(R Z2192 u44 44),Z3443,Z4161⟩,⟨(R u7 Z1148 7),Z2394,Z3742,(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z186 84),Z1726,Z2753,(R Z3969 u78 78)⟩,⟨Z529,(R u37 (R u7 Z1962 7) 37),(R u126 (R u94 Z3204 94) 126),(R Z4097 u124 124)⟩,⟨Z791,Z2258,Z3528,Z791⟩,⟨(R Z1205 u20 20),(R (R Z2456 u44 44) u64 64),Z3784,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1813 u67 67) u97 97),Z2813,(R Z4008 u86 86)⟩,⟨Z599,Z2049,Z3321,Z4121⟩,⟨Z935,(R u101 Z2304 101),Z3595,Z935⟩,⟨(R (R Z1388 u89 89) u92 92),(R u57 Z2490 57),Z3861,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1868 u116 116),Z2858,Z4045⟩,⟨(R u7 Z710 7),(R u121 (R u73 Z2106 73) 121),Z3382,Z4141⟩,⟨Z1030,Z2344,Z3670,Z1030⟩,⟨Z1556,(R Z2592 u122 122),(R Z3909 u96 96),Z1556⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1628 u30 30) u64 64),(R u52 Z2658 52),Z3953⟩,⟨Z493,(R u37 Z1910 37),Z3105,(R Z4070 u96 96)⟩,⟨Z762,(R Z2196 u59 59),Z3456,Z762⟩,⟨(R u71 Z1163 71),Z2409,Z3753,(R u71 Z1163 71)⟩⟩,⟨⟨Z264,Z1749,Z2780,(R Z3973 u78 78)⟩,⟨(R Z544 u67 67),(R u101 (R u71 Z1988 71) 101),(R (R Z3233 u59 59) u64 64),Z4106⟩,⟨(R (R Z808 u78 78) u96 96),Z2267,Z3540,(R (R Z808 u78 78) u96 96)⟩,⟨(R u57 Z1248 57),(R (R Z2460 u44 44) u64 64),Z3820,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z332 71),Z1819,Z2824,(R Z4013 u86 86)⟩,⟨(R (R Z625 u5 5) u9 9),Z2055,Z3327,(R Z4126 u124 124)⟩,⟨(R u84 Z952 84),(R u101 Z2313 101),Z3615,(R u84 Z952 84)⟩,⟨Z1400,(R u57 Z2503 57),Z3866,Z1400⟩⟩,⟨⟨Z386,(R u37 Z1874 37),Z2901,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u7 Z722 7),(R (R Z2140 u44 44) u58 58),Z3388,Z4146⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),(R u126 Z2361 126),Z3696,(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93)⟩,⟨Z1560,(R u52 Z2601 52),Z3925,Z1560⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1632 u30 30) u64 64),Z2700,(R Z3957 u124 124)⟩,⟨Z512,(R u101 Z1932 101),(R u57 Z3123 57),(R Z4074 u96 96)⟩,⟨Z771,(R Z2220 u123 123),Z3469,Z771⟩,⟨(R u71 Z1175 71),Z2418,Z3757,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R Z1760 u66 66) u97 97),Z2791,(R (R Z3977 u78 78) u124 124)⟩,⟨(R Z571 u44 44),Z2011,Z3257,Z4110⟩,⟨Z864,(R Z2274 u124 124),Z3574,Z864⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2470,Z3833,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z1846,Z2836,(R Z4035 u96 96)⟩,⟨Z659,Z2060,Z3333,Z4132⟩,⟨(R u84 Z1008 84),(R u101 Z2322 101),Z3619,(R u84 Z1008 84)⟩,⟨Z1459,(R u121 Z2525 121),Z3881,Z1459⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R u37 Z1885 37),(R (R Z2910 u116 116) u128 128),(R Z4056 u93 93)⟩,⟨(R u71 Z733 71),Z2158,Z3424,(R Z4150 u124 124)⟩,⟨Z1092,(R u126 Z2372 126),Z3712,Z1092⟩,⟨Z1566,Z2639,Z3937,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1597,(R Z2646 u123 123),(R Z3945 u96 96)⟩,⟨Z455,(R u101 Z1895 101),(R u57 Z2928 57),(R Z4061 u93 93)⟩,⟨(R u71 Z748 71),(R Z2169 u122 122),Z3434,Z4157⟩,⟨(R u7 Z1135 7),Z2388,Z3722,(R u7 Z1135 7)⟩⟩,⟨⟨Z159,Z1712,(R u101 Z2732 101),(R (R Z3965 u78 78) u96 96)⟩,⟨(R u73 Z522 73),(R u101 Z1939 101),(R u121 Z3142 121),Z4087⟩,⟨Z777,Z2253,Z3505,Z777⟩,⟨Z1196,Z2434,Z3763,Z1196⟩⟩,⟨⟨(R u7 Z315 7),Z1773,Z2808,(R Z4005 u86 86)⟩,⟨(R Z596 u92 92),Z2029,Z3318,Z4116⟩,⟨Z928,(R u37 Z2291 37),Z3589,Z928⟩,⟨(R Z1366 u59 59),(R Z2486 u128 128),Z3858,(R Z1366 u59 59)⟩⟩,⟨⟨Z360,Z1859,Z2850,Z4042⟩,⟨(R Z678 u30 30),(R u121 Z2096 121),Z3353,(R Z4137 u124 124)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2336,Z3663,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1553,(R (R Z2588 u116 116) u122 122),Z3886,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1602 u93 93) u96 96),(R u52 Z2652 52),Z3950⟩,⟨(R u73 Z470 73),Z1905,(R u121 Z2942 121),(R Z4067 u96 96)⟩,⟨Z758,(R (R Z2193 u44 44) u59 59),Z3452,(R Z4162 u124 124)⟩,⟨Z1151,Z2401,Z3743,Z1151⟩⟩,⟨⟨(R u84 Z187 84),Z1729,Z2760,(R Z3970 u78 78)⟩,⟨(R u73 Z531 73),(R u37 (R u7 Z1971 7) 37),(R (R u126 (R Z3205 u122 122) 126) u128 128),Z4101⟩,⟨Z802,Z2260,Z3530,Z802⟩,⟨(R u84 Z1215 84),(R Z2457 u44 44),Z3789,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1814 u67 67) u97 97),Z2815,(R Z4009 u86 86)⟩,⟨Z602,Z2051,Z3322,Z4123⟩,⟨(R Z940 u20 20),(R u101 Z2307 101),Z3596,(R Z940 u20 20)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2493 57),Z3862,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1869 u116 116),Z2859,Z4046⟩,⟨(R u7 Z713 7),(R u121 (R u73 Z2109 73) 121),Z3384,Z4142⟩,⟨Z1032,Z2347,Z3675,Z1032⟩,⟨Z1557,(R (R Z2593 u116 116) u122 122),Z3915,Z1557⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1629 u30 30) u64 64),(R u52 Z2659 52),Z3954⟩,⟨Z499,(R u37 Z1912 37),(R u57 Z3116 57),(R Z4071 u96 96)⟩,⟨Z764,Z2205,Z3458,Z764⟩,⟨(R u71 Z1165 71),Z2411,Z3754,(R u71 Z1165 71)⟩⟩,⟨⟨Z267,Z1750,(R u126 Z2781 126),(R Z3974 u78 78)⟩,⟨Z546,(R u101 (R u71 Z1997 71) 101),(R (R Z3234 u59 59) u64 64),Z4107⟩,⟨(R (R Z810 u78 78) u96 96),(R Z2270 u124 124),Z3545,(R (R Z810 u78 78) u96 96)⟩,⟨(R u57 Z1250 57),(R (R Z2461 u44 44) u64 64),Z3823,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u52 Z1830 52),Z2829,(R (R Z4014 u86 86) u124 124)⟩,⟨(R u73 Z638 73),Z2056,Z3328,(R Z4127 u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z2316 101),Z3616,(R (R Z969 u67 67) u81 81)⟩,⟨Z1401,(R u57 Z2506 57),Z3868,Z1401⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u37 Z1879 37),(R (R Z2906 u116 116) u128 128),(R Z4053 u93 93)⟩,⟨(R u7 Z723 7),(R (R Z2141 u44 44) u58 58),Z3390,Z4147⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93),Z2366,Z3707,(R (R (R (R Z1074 u69 69) u81 81) u86 86) u93 93)⟩,⟨Z1562,Z2607,Z3927,Z1562⟩⟩⟩,⟨⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3959⟩,⟨(R Z514 u9 9),(R u101 Z1933 101),(R u57 Z3124 57),(R Z4075 u96 96)⟩,⟨Z772,(R Z2221 u123 123),Z3472,Z772⟩,⟨Z1177,Z2420,Z3758,Z1177⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1761 u66 66) u97 97),(R u126 Z2793 126),(R Z3979 u78 78)⟩,⟨(R Z572 u44 44),Z2022,(R (R Z3258 u123 123) u128 128),(R Z4111 u124 124)⟩,⟨Z871,(R Z2275 u124 124),Z3575,Z871⟩,⟨Z1341,Z2472,Z3835,Z1341⟩⟩,⟨⟨(R u7 Z339 7),Z1849,Z2837,Z4038⟩,⟨Z661,Z2064,Z3337,Z4133⟩,⟨(R (R u84 Z1017 84) u92 92),Z2325,Z3620,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1461,(R (R Z2537 u81 81) u97 97),Z3882,Z1461⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u37 (R Z1888 u5 5) 37),(R (R Z2911 u116 116) u128 128),(R Z4057 u93 93)⟩,⟨(R u71 Z736 71),(R Z2164 u122 122),Z3425,Z4152⟩,⟨(R Z1097 u30 30),(R Z2377 u78 78),Z3715,(R Z1097 u30 30)⟩,⟨Z1568,(R (R Z2641 u116 116) u123 123),(R Z3939 u78 78),Z1568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
