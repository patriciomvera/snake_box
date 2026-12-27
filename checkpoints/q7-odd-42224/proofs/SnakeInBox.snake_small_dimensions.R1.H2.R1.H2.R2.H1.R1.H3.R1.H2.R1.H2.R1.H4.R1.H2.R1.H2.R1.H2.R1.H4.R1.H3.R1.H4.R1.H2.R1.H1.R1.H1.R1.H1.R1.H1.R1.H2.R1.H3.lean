import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1718816 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449468971) (lf 53332555817045) (lf 3522845)) (node (lf 11879456905) (lf 1581241) (lf 13134568224772871192612) (lf 3539301)) (node (lf 10478164982626875818004) (lf 869299194305118368) (lf 13503584176538449985582) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 647239) (lf 139105000063196) (lf 13893107776))) (node (node (lf 4630618117) (lf 35737416572945) (lf 139103053766813) (lf 3506485)) (node (lf 29139004465171) (lf 106115557187741) (lf 57731273498665) (lf 3391869)) (node (lf 4228112407) (lf 11953940561512599404548) (lf 974931) (lf 123155772080156)) (node (lf 56627600613411) (lf 5704933395) (lf 140204511707358) (lf 16912449603))) (node (node (lf 1122313) (lf 1482931) (lf 17114603743) (lf 3260743)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 7315742763) (lf 11543830572)) (node (lf 35736342732817) (lf 8560262142083443753096) (lf 8523800679) (lf 98967589650476)) (node (lf 1400875) (lf 990910679573217476) (lf 3293443) (lf 15302516836))) (node (node (lf 9961593105864873607174) (lf 846777897163571348) (lf 1013431976714764448) (lf 3539285)) (node (lf 10330573015638421438472) (lf 12953575583) (lf 139104127639725) (lf 15435874311)) (node (lf 15235063971) (lf 7315529805) (lf 8255135803) (lf 12080242740)) (node (lf 11068532859376786243596) (lf 1777865) (lf 3326223) (lf 138553766936676)))) (node (node (node (lf 1204357) (lf 12819243183) (lf 53332555767885) (lf 3522857)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 1044961022799544484) (lf 3309933)) (node (lf 103914654638229) (lf 565315) (lf 16040960233) (lf 138548666662936)) (node (lf 125905692565667) (lf 1695943) (lf 139104060407996) (lf 138551351017536))) (node (node (lf 10000375941) (lf 12953460911) (lf 139103322218701) (lf 3277119)) (node (lf 29138736029701) (lf 139100906021045) (lf 15638257833) (lf 3506557)) (node (lf 12819112095) (lf 125908377247941) (lf 1007667) (lf 94569274638376)) (node (lf 15503532199) (lf 14295916691) (lf 1148555359906676926) (lf 1695944))) (node (node (lf 92918464454789) (lf 1532083) (lf 9371954918371161129118) (lf 3260747)) (node (lf 17044108140563) (lf 35738356244527) (lf 16040943787) (lf 12886007872)) (node (lf 53330676293657) (lf 1679555) (lf 1769656) (lf 13087637548)) (node (lf 10994736874783114616866) (lf 990910679573102740) (lf 3482023) (lf 16913129596))) (node (node (lf 1302663) (lf 12416606359) (lf 7181475939) (lf 3318163)) (node (lf 1269787) (lf 17114325179) (lf 16980484301) (lf 17046757502)) (node (lf 1351717) (lf 5167947789) (lf 16980598971) (lf 125356405981236)) (node (lf 130303739125925) (lf 15101272265) (lf 3227927) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 68725987057693) (lf 3522861)) (node (lf 3422773267) (lf 11585104751532957909018) (lf 108203214782563847118798886) (lf 3482023)) (node (lf 8117414155484147122316) (lf 1614019) (lf 15906709681) (lf 98966515908636)) (node (lf 99517145063557) (lf 1513254010252525584) (lf 69826975096895) (lf 14227767363))) (node (node (lf 13221798021) (lf 11879653521) (lf 139103053717661) (lf 3440961)) (node (lf 46732801187861) (lf 106115557138605) (lf 15638241481) (lf 3408255)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 13651140118577370775602) (lf 13423149096)) (node (lf 22542605918217) (lf 51133264076869) (lf 70926889394241) (lf 15436677222))) (node (node (lf 24740957921293) (lf 12550824083) (lf 53332690018337) (lf 3211601)) (node (lf 1237139) (lf 69823350956063) (lf 68726792478765) (lf 1638535)) (node (lf 123705863938193) (lf 1925327) (lf 8523849851) (lf 116559775957036)) (node (lf 129205167038635) (lf 122060287918278) (lf 3178765) (lf 126458065109076))) (node (node (lf 1187857) (lf 104465954128038) (lf 15772459235) (lf 3440993)) (node (lf 10404368998033204142098) (lf 1581121) (lf 139104127590573) (lf 98966247473176)) (node (lf 29140078370853) (lf 15906513101) (lf 16846250171) (lf 13087752250)) (node (lf 130304812916909) (lf 6376087579) (lf 3424537) (lf 130304812916909)))) (node (node (node (lf 873787397950718084) (lf 35737416622121) (lf 123709890978005) (lf 3375413)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 1071984270166999206) (lf 3449251)) (node (lf 6375612447) (lf 1613893) (lf 130857454665904) (lf 13423050780)) (node (lf 6641602578041397330052) (lf 15101206729) (lf 115457138711704186634616894) (lf 15301640259))) (node (node (lf 1122439) (lf 3959857203) (lf 69825498701915) (lf 3547567)) (node (lf 99516339658901) (lf 139101174472861) (lf 15638012073) (lf 10469212167)) (node (lf 35736342749209) (lf 8486430125394151096454) (lf 1859795) (lf 125355600674856)) (node (lf 10920940892388331913224) (lf 12544200349672429617172) (lf 3227907) (lf 14228774996))) (node (node (lf 95117487743109) (lf 169328347856916) (lf 106390194929471084095471648) (lf 3227987)) (node (lf 10330320810210796666888) (lf 12953575611) (lf 13429788191944845393964) (lf 15033171975)) (node (lf 8265006124671490523280) (lf 1053962173398220994) (lf 8523833451) (lf 138550008840236)) (node (lf 1417261) (lf 53332287332377) (lf 3211535) (lf 126458870415456))) (node (node (lf 5436219409) (lf 104465551376534) (lf 1876069) (lf 3391845)) (node (lf 120409073885339) (lf 1441222253865320480) (lf 1957999) (lf 13087473688)) (node (lf 55528088969221) (lf 15906611405) (lf 1711438235534573676) (lf 123157785346106)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3277083) (lf 8707709976289488437388))))) (node (node (node (node (lf 286739) (lf 4228243495) (lf 68725987057755) (lf 3178789)) (node (lf 11879587985) (lf 1515689) (lf 130307766132901) (lf 3359079)) (node (lf 10478164982626875768844) (lf 869299194036617376) (lf 17114718443) (lf 123155503644696)) (node (lf 95119098552483) (lf 778319) (lf 139105000063164) (lf 116561118134336))) (node (node (lf 4630814725) (lf 11215841098488869093392) (lf 123709890928845) (lf 3522869)) (node (lf 46732801122323) (lf 139101174472891) (lf 15638257893) (lf 3416479)) (node (lf 6375596055) (lf 117111747322053) (lf 974899) (lf 125354795368476)) (node (lf 56628003282983) (lf 12470404363979179180050) (lf 140204511707326) (lf 16913031292))) (node (node (lf 22541666164741) (lf 12550840499) (lf 140202833862815) (lf 3162443)) (node (lf 7822122132367603810436) (lf 7084401006900703232156) (lf 7449960491) (lf 12080021511)) (node (lf 53330676293661) (lf 876621) (lf 15638143161) (lf 102266124582956)) (node (lf 32438747504683) (lf 990910679573217428) (lf 3326211) (lf 15435874383))) (node (node (lf 1302673) (lf 828761849185206420) (lf 1013431976446263456) (lf 3359067)) (node (lf 101715631349911) (lf 17114341567) (lf 16980484325) (lf 15436144742)) (node (lf 11476983971) (lf 5436448781) (lf 17114833147) (lf 13893009460)) (node (lf 97318390292645) (lf 1777817) (lf 3457297) (lf 139653278580836)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 68725987057749) (lf 3309867)) (node (lf 3422724115) (lf 12416622745) (lf 1062977070777794724) (lf 3342701)) (node (lf 8117288054694580748428) (lf 581699) (lf 16040927441) (lf 139648178307096)) (node (lf 125906229436579) (lf 1827023) (lf 2089087) (lf 1638467))) (node (node (lf 13221601413) (lf 11879686313) (lf 139103322218653) (lf 3350935)) (node (lf 46730922074117) (lf 103916399599773) (lf 15638257865) (lf 3539325)) (node (lf 14966595743) (lf 117111747289221) (lf 811091) (lf 98967321215016)) (node (lf 15503515811) (lf 1728659) (lf 70927023841377) (lf 14228717652))) (node (node (lf 6198790635083801870468) (lf 1466531) (lf 1843297) (lf 3293515)) (node (lf 1252017190627065862) (lf 35738356244511) (lf 1941613) (lf 1105987)) (node (lf 53330676293649) (lf 1794253) (lf 15571026104) (lf 13423181868)) (node (lf 10994736881380184383522) (lf 14564352151) (lf 3514795) (lf 17047347326))) (node (node (lf 1433735) (lf 12819308711) (lf 7181492323) (lf 3342687)) (node (lf 32437673631771) (lf 17114325167) (lf 16980484269) (lf 85772107743256)) (node (lf 29139809902627) (lf 7315628109) (lf 17114816747) (lf 126455917625396)) (node (lf 130304812884139) (lf 15101272217) (lf 3277079) (lf 130304812884139)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 68725718556749) (lf 3457327)) (node (lf 82814444134824463330082835) (lf 11585104751532957843482) (lf 108203214755541699262988326) (lf 3359091)) (node (lf 8117414157133615890572) (lf 1630403) (lf 130857723298000) (lf 102265050841116)) (node (lf 99517413499013) (lf 14027432137) (lf 69826438225983) (lf 14228676692))) (node (node (lf 73735) (lf 12953460881) (lf 139103053652125) (lf 3473729)) (node (lf 46732801122309) (lf 106115557138589) (lf 15638241449) (lf 3473791)) (node (lf 1318945) (lf 8412670172895966150788) (lf 2056419) (lf 13892911144)) (node (lf 26940786663433) (lf 12544200349672429731908) (lf 3162371) (lf 16913072252))) (node (node (lf 9887797112474236461060) (lf 1482805) (lf 106390194929471084095537232) (lf 3244369)) (node (lf 1302679) (lf 69823216705583) (lf 68726792429645) (lf 1695879)) (node (lf 7084274890716363292816) (lf 1794243) (lf 8389615723) (lf 123156845821996)) (node (lf 1053937981860438178) (lf 118761350283414) (lf 3195149) (lf 138552693194836))) (node (node (lf 5435957261) (lf 104465954128022) (lf 15369789603) (lf 3490145)) (node (lf 10404369013426501148690) (lf 70922862583857) (lf 130307497500845) (lf 102264782405656)) (node (lf 55528357437477) (lf 14832738501) (lf 16846119099) (lf 13423296570)) (node (lf 6936768500368374268044) (lf 104576584825608357357961242) (lf 3490073) (lf 6936768500368374268044)))) (node (node (node (lf 1089541) (lf 35737416605737) (lf 139103322218715) (lf 3391797)) (node (lf 1220629) (lf 9224227824150619963546) (lf 1044962122311188646) (lf 3187075)) (node (lf 2080595991) (lf 55531042086981) (lf 129757943038128) (lf 10469629980)) (node (lf 8412490009117514285188) (lf 15101206673) (lf 115457138711704186097745982) (lf 15302418532))) (node (node (lf 1237127) (lf 3557187619) (lf 69825498701855) (lf 3178821)) (node (lf 99516339626117) (lf 103915996946589) (lf 1925227) (lf 10470088732)) (node (lf 53330676293663) (lf 119311039013063) (lf 1859763) (lf 126455112319016)) (node (lf 101716705222823) (lf 121510599237843) (lf 3252619) (lf 15033172047))) (node (node (lf 95118293082253) (lf 1387137825643986964) (lf 106390194929471083827036192) (lf 3391829)) (node (lf 10330573015638421454868) (lf 106115691405487) (lf 15906726117) (lf 15033491552)) (node (lf 11208532131) (lf 1679437) (lf 8523833435) (lf 102266661453876)) (node (lf 59926672416811) (lf 15101272277) (lf 3244303) (lf 138553498501216))) (node (node (lf 82209907429036952849055752) (lf 12953526453) (lf 59930430971941) (lf 3424613)) (node (lf 981871590655615122) (lf 11806492703664705503264) (lf 69826438324327) (lf 13423018008)) (node (lf 29140078338053) (lf 14832738445) (lf 1711438235534573660) (lf 125356808634426)) (node (lf 3288719399) (lf 16846151899) (lf 3326235) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 91277957943850287122169894) (lf 68725718605909) (lf 3424553)) (node (lf 14027071633) (lf 1515673) (lf 1062977070778040516) (lf 3408231)) (node (lf 121506840682651) (lf 869298094524989600) (lf 17114718439) (lf 125354526933016)) (node (lf 99517145063587) (lf 909391) (lf 139104999932092) (lf 125357211287616))) (node (node (lf 11074084997) (lf 11879702701) (lf 139103322218709) (lf 3359035)) (node (lf 29139004497941) (lf 103916399665325) (lf 15638257893) (lf 3441021)) (node (lf 6375858207) (lf 125908377215173) (lf 1007715) (lf 126454307012636)) (node (lf 11342766243) (lf 1745107) (lf 140204511576254) (lf 17047249022))) (node (node (lf 22541666230281) (lf 12148170915) (lf 17114587355) (lf 3195211)) (node (lf 7822230218758660702340) (lf 9298010295745849426076) (lf 16040960235) (lf 12080701492)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 1900760) (lf 105564659515436)) (node (lf 32438613270563) (lf 972894631594852500) (lf 3350935) (lf 15436734566))) (node (node (lf 1433745) (lf 846776247694688404) (lf 1013430876934635680) (lf 3277149)) (node (lf 119307817394325) (lf 12819325103) (lf 15906676941) (lf 16912449543)) (node (lf 15235113123) (lf 6241755205) (lf 16980599019) (lf 116560312827956)) (node (lf 130304007577771) (lf 15101272277) (lf 3490067) (lf 138553901154406)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 53332555767837) (lf 3440941)) (node (lf 1812127763) (lf 12953526441) (lf 1892455) (lf 3162479)) (node (lf 8117414157133615939732) (lf 680003) (lf 16040927409) (lf 92369446043676)) (node (lf 99517413531813) (lf 1958095) (lf 70927023726655) (lf 1638595))) (node (node (lf 11074183301) (lf 12953460909) (lf 139103053717709) (lf 3375425)) (node (lf 46732801155093) (lf 139100906021037) (lf 15638257833) (lf 3359103)) (node (lf 12819095707) (lf 125907840311429) (lf 811059) (lf 105564391079976)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 70927023841345) (lf 15034024032))) (node (node (lf 7379454317793297612932) (lf 1466515) (lf 53332690051161) (lf 3342667)) (node (lf 10268893331) (lf 69823350956091) (lf 68726792478821) (lf 1597575)) (node (lf 106113677910173) (lf 1925325) (lf 15571026104) (lf 11543371820)) (node (lf 102816082665643) (lf 14967054535) (lf 3547567) (lf 123159530176596))) (node (node (lf 1695919) (lf 12819308695) (lf 6913024035) (lf 3375457)) (node (lf 32437539397651) (lf 17114325151) (lf 15906480301) (lf 92369177608216)) (node (lf 29140078338083) (lf 14027432133) (lf 17114816731) (lf 138550545711156)) (node (lf 103915728511141) (lf 14564270233) (lf 3326231) (lf 103915728511141)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 68725718556701) (lf 3178801)) (node (lf 10134659219) (lf 7010609527555859234970) (lf 131407277777063) (lf 3539315)) (node (lf 1302559) (lf 1728707) (lf 130857723297968) (lf 10469531676)) (node (lf 125906229502117) (lf 15101206733) (lf 115457138711704186634747998) (lf 15033172035))) (node (node (lf 188423) (lf 7084346957107568115856) (lf 9298167940976811278492) (lf 3506497)) (node (lf 99516339626131) (lf 139101174472885) (lf 1908937) (lf 10200743943)) (node (lf 18144022470681) (lf 1468216364241534982) (lf 2056403) (lf 116559507521576)) (node (lf 26940786647049) (lf 12544200349672429731860) (lf 3187075) (lf 17047289982))) (node (node (lf 9887797121270329483268) (lf 1387137825643986964) (lf 106389051217826615441096736) (lf 3260753)) (node (lf 1253401) (lf 69823216705567) (lf 68726792429613) (lf 14227767303)) (node (lf 8265006124671624773784) (lf 1925315) (lf 8389615707) (lf 125355869110316)) (node (lf 1053944579064430763) (lf 122060287819926) (lf 3244301) (lf 139652204838996))) (node (node (lf 3288473609) (lf 101167016493206) (lf 15772442787) (lf 3514795)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 139104127393965) (lf 105563317338136)) (node (lf 29139809902597) (lf 15906480325) (lf 2072701) (lf 13893058618)) (node (lf 8707655931444491223180) (lf 14967087323) (lf 3522841) (lf 8707655931444491223180)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 139103053766869) (lf 3424565)) (node (lf 29138736029715) (lf 9224218816401005428890) (lf 1071984270166769830) (lf 3219847)) (node (lf 4228112411) (lf 55531042021381) (lf 1007735) (lf 13892812828)) (node (lf 8412526037914533249156) (lf 8265082710607389065360) (lf 115457138711701987074490430) (lf 15435874371))) (node (node (lf 1368199) (lf 3557187603) (lf 12913153249393756454942) (lf 3162439)) (node (lf 117108525670533) (lf 139100905971885) (lf 7449976939) (lf 11275395112)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 1728691) (lf 138549740404776)) (node (lf 8560118009301034123428) (lf 117112149942421) (lf 3260675) (lf 15034081376))) (node (node (lf 112710479126669) (lf 169328347742228) (lf 106390194929469984315408416) (lf 3424597)) (node (lf 10330573011789929414664) (lf 106115691405471) (lf 16980484331) (lf 15301640199)) (node (lf 11476967587) (lf 5436448837) (lf 8523833403) (lf 13087703092)) (node (lf 26941055082509) (lf 1777877) (lf 3260687) (lf 139653010145376))) (node (node (lf 10805715085) (lf 12416622745) (lf 13134568226422340206628) (lf 3457381)) (node (lf 1286173) (lf 1441222253865205792) (lf 69826438324271) (lf 10201194520)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 1711436586065690716) (lf 13087801408)) (node (lf 4228259887) (lf 14967070875) (lf 3391773) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 68725718605853) (lf 3457321)) (node (lf 14027202705) (lf 12953526453) (lf 1062977070778040484) (lf 3457383)) (node (lf 121508719730843) (lf 1597507) (lf 17114718383) (lf 126454038577176)) (node (lf 99517413499043) (lf 1712335) (lf 1139548160517701820) (lf 126456722931776))) (node (node (lf 13221568645) (lf 11879702697) (lf 123709890928797) (lf 3391803)) (node (lf 46731190542357) (lf 103916399665309) (lf 1908967) (lf 3473789)) (node (lf 10805829783) (lf 117111478853765) (lf 1007699) (lf 138548935098396)) (node (lf 11745435815) (lf 14698586323) (lf 140203706269886) (lf 1638479))) (node (node (lf 9740061023700435124228) (lf 12148170899) (lf 17114587295) (lf 3244363)) (node (lf 1237015) (lf 1564735) (lf 16040943843) (lf 12483354682)) (node (lf 53328528744465) (lf 1695949) (lf 1900728) (lf 11543273516)) (node (lf 58827831877675) (lf 990909030104334484) (lf 3449251) (lf 16912449615))) (node (node (lf 1695889) (lf 846777897163456660) (lf 6913040483) (lf 3244383)) (node (lf 101715631349897) (lf 12819325087) (lf 15906676909) (lf 16912539772)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 16980599003) (lf 123157382692916)) (node (lf 103915460059301) (lf 14564368585) (lf 3211543) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 68725987057741) (lf 3457325)) (node (lf 5570224147) (lf 11585104751532957909034) (lf 108203214782563847118798918) (lf 3285391)) (node (lf 8117414157133615939724) (lf 811075) (lf 15906709713) (lf 94568469331996)) (node (lf 95119098552453) (lf 1712209) (lf 69826975227999) (lf 1695939))) (node (node (lf 13221666949) (lf 11879686289) (lf 121510330736797) (lf 3408193)) (node (lf 29139004465157) (lf 139100906021021) (lf 1908965) (lf 3383707)) (node (lf 14966579355) (lf 125908377182341) (lf 679987) (lf 13087604776)) (node (lf 1384489) (lf 1744981) (lf 70927023611969) (lf 15302459492))) (node (node (lf 1155085) (lf 12550824099) (lf 53332690051153) (lf 3178833)) (node (lf 1253527) (lf 69823350956079) (lf 59930565189677) (lf 1638407)) (node (lf 106113677893777) (lf 1794255) (lf 2056315) (lf 13892943916)) (node (lf 102815948431523) (lf 14967054487) (lf 3227913) (lf 125358553464916))) (node (node (lf 927837191354318982) (lf 855785096216887446) (lf 15504023779) (lf 3408225)) (node (lf 10404224882845128286226) (lf 9371810785588751483038) (lf 139104127590605) (lf 94568200896536)) (node (lf 55528894275619) (lf 14832771277) (lf 17114816699) (lf 139650057355316)) (node (lf 130304007577765) (lf 6241869851) (lf 3408153) (lf 130304007577765)))) (node (node (node (lf 1597603) (lf 1450033) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 10403094675) (lf 9224227824150620029098) (lf 1071984270166999238) (lf 3252619)) (node (lf 4228128799) (lf 1859779) (lf 130857723101360) (lf 13087506460)) (node (lf 125905692565637) (lf 14027432081) (lf 115457138711704186634747966) (lf 15033983072))) (node (node (lf 581639) (lf 1466419) (lf 1826911) (lf 3522881)) (node (lf 117108525670547) (lf 139101174472877) (lf 1908905) (lf 10201653272)) (node (lf 35736342749213) (lf 15503794375) (lf 2056371) (lf 123156577386536)) (node (lf 10920940892388331929636) (lf 12544182333624451366932) (lf 3195139) (lf 14227767375))) (node (node (lf 9887797121271134789636) (lf 169328347856932) (lf 106390194929471084095537184) (lf 3342673)) (node (lf 48930482233365) (lf 11732696719070832476190) (lf 13429720636300764741676) (lf 14228185172)) (node (lf 8265006124671624741008) (lf 1925339) (lf 8389615675) (lf 126455380754476)) (node (lf 1053944579064422562) (lf 1777753) (lf 3162383) (lf 125359358771296))) (node (node (lf 5435957257) (lf 104465954029718) (lf 8634112179769926238370) (lf 3539297)) (node (lf 102814874558611) (lf 1441222253865320496) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 55528894308389) (lf 13758931085) (lf 14020102025499227553884) (lf 116560715481146)) (node (lf 8707709976289488486540) (lf 16846135515) (lf 3195163) (lf 8707709976289488486540)))) (node (node (node (lf 4630585349) (lf 35737416605713) (lf 121510733455517) (lf 3473717)) (node (lf 46730922074131) (lf 9224227823600260169882) (lf 1908841) (lf 3375485)) (node (lf 6375596059) (lf 11953868503918561476612) (lf 974947) (lf 116558702215196)) (node (lf 1368103) (lf 6107603027) (lf 140203773386943) (lf 15436636262))) (node (node (lf 1630343) (lf 3959840787) (lf 140202833862875) (lf 3227975)) (node (lf 117110136348821) (lf 139100905971869) (lf 7315742819) (lf 11543085063)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 137454121795762) (lf 139649252048936)) (node (lf 8560118009301034107016) (lf 121510599237829) (lf 3285391) (lf 15301640271))) (node (node (lf 112711552966797) (lf 846777897163571364) (lf 1013431976714764496) (lf 3490133)) (node (lf 10330573015638421454856) (lf 12953575599) (lf 15906726061) (lf 15301927012)) (node (lf 12013838499) (lf 6241787981) (lf 8255266875) (lf 13423247412)) (node (lf 11068532859376786292772) (lf 1843417) (lf 3293455) (lf 126459138850916))) (node (node (lf 10805715081) (lf 1515701) (lf 13134550210374361710628) (lf 3506533)) (node (lf 18143888187405) (lf 869299194305118384) (lf 69826438291503) (lf 13892780056)) (node (lf 55528894275589) (lf 663631) (lf 1711438235534458972) (lf 13423345728)) (node (lf 7449485359) (lf 1810525) (lf 3490077) (lf 7449485359))))))
set_option maxRecDepth 524288 in
private def p1718816 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19641d143458c960d12102c6130409024e2f2809280f7178c03d40618bbe01822ebc5d700c117062ed8060800b170400245bd8b7a00122e1c5c300091fee47a88f88bff00543fd45a9849217fa0aac31102a9140621188d087470c341d1443d870a14021c8c37f07210c861848320866b0e0c21e431f86120c7a023c033008d00de01b8334819700d4065420b85d216a2025c38d041500e601c804a873b0e1c1ce41ad807a06b2224c38b08910cc6188833088ef0c5c23b433986260ce2026c039009904be1c5812e922f0b8c1814885888211822eec5dd00c1179e00288850bcd16a62b785a88b6f16dc00246258d5e1892094c08302511a4e3578692844b08bc112806e922b073c14b49138ae20a5a488c6a50af5243e0698272921b14dc2d243f787ee0fd42d2485b90b60962485c37906f607da432c03b007a09e230ec8650af509be30e806f049200ec01e826e8c3b1dd430e490784920aac48349098492241e2b881d1052d241628185a291df1bb40bb870486df0dbc1bc8516913715442bd45dd8d1e177214dc505113623ba14ac29b0a6e0a52481c1770ea90fe61fb83f9053124062a8859891f323e4480433386220cca303c25b0c0e06da0acc55102b1240628c851b06f213141ac48ff86e60dbc19e48fd85c20b7c03748fb82fa05c439c48f986220c4c19e48f785d60bb403748f5871a0e1c28c46c78a461484474461d8d8e01ba0acc61d02b215ea479c183039e07ca2bbc6a50aed23c62a885ab0b3116ce34d85b30009173e34b85ce91df141424b48ed8512099a475c4ad0a8d23a612c881f903e0ed2473c55711cb10442bd464d8c9a0d12471c3d9015a186a470c4b507d21512413c27f104d237e1ff85848c37038430d825891bb19c422e48db8a5214b42be85f508f9236620583b48a9b12d41f4854c91af149c1da489584b6216e29783b48c0f216c3034865912a0ed234cc3df0a9119f609f845c8beb219433e45f387ca1522104c2090be517c634c85f08b9b17342fa45d98bb2018246ac3dd0a89234e05f826091a314d4232836d078112ae2558544919f158c45d45c98b92181a466c28b0a911fee29b8013012a1fec13a821304e5232e143825e91930a1c463c4b50a8d181634c8604918b128c24348c381a209d2323c6470689208609e82f88cb7208432d40cf819e0f4a460c041037122fe1ec814901b522f6142854891771ed445cc4b5116f0f842a248b585021522459c36d0a3522c61f18548915f12bc456c3df0a8922ae1f484b189621512454c28507d61522453c2b70b11229605683b68c9313d42c441a5834a09c22dfc3450b7e1922451c05f03f1228633a85f28b7709d413880c7058e036c17a85bb0be1227e0678274910f11f4292857882ab05542c18373110d20ae2d88149105615e244ec0ad04b918a61fc80fa85af018416b85dd0d1e18a2113c22700dd136e26d84710909226e29985a290e3158c4384643846608a4037420b8106082c03745b58b6a190c1a248998472095a442c69d0b6d16762a8857882b31a6435241558b12161426e84e91109018e0aa806302b104be09783fd0891166e2ce851d0b35225e2ae828e8feb1fd412b48958d4a197634c865c912714a42bd45ff8bfe01bc07a82e7053117fe0e685fe91230c9424246458c8a0d122ffc2e5052d172e2e585fe911f11042d2488d839e0a7216ec431074a0f0a16dc2db05b9222e1578584911312d42a248878aca22162b383589107207c1db488190a20bf243fc46f090917f635185fc90fb0bf443dc85104b9054e22f84650256054a43cc22b037d21de1ba83730b0121d615e825e90e7158c2c048718a0a168a320c68f0c8121be2b7829e90db0cdc1e9486b8aa213542bc48698aae15ea433c5270af5219634886a690c70694125827490c30b8c2d1485f84b621763fa847e85bb0b7403742098cea1aa2094c209025201ba42dc5c90c3d21661c38389067d0fb61f6854c8c031734300460f8d22183a33cc6a30cf1215e0c2825e90ab13ac2c148538bce17de34e85f684ab0bd412a88518fda18ba404c8090bf912e625c854c8f271e4c00c484f8dae1ee4037484d87520262306c60d0cf71a6433d47718ee21b1c00c484b84fe1522424c4b30a99211e356866c908b04bc07d484380c20d142ec869d0c8921063d8883f894e151241ec4730a7d20ee21383c290730f9441bc4af0a8920c61f28830906b15a4218858490671ff40cd4831884a0f0a417c7af105b12bc2a3482b900a0bf2339c6750ce51a8622b86a10d4619ba414c3a507a51ab635786ac904f09041394825874e14fa411c3a507ba0f42311c5cd0c45186e30d88218d4617ba40fc65f0c4120760b481be8d271a4c298481b82d2121a132c0bf04c9178602d81f88b8b01842e285e0903305c412b481782fa095a146c28d0fed205625784e7090d204e0a482f89023171c352465f8b96197a3fec4b70ff9203e11c8258901b07e40fb815d03ad202e40282f890131a8c317480782920be42bd88058c5e200e35186a090030f742a447ff84fe151a3fec2890a8d1a0e35786828ff700640d6809504e91fe6004801303351fde25b85468b771a6431845b9800a16ec2dc47f58c3e1fce348867c8c6f173431b47f18d46196a3f7c4250b01171e2e3861c8fdb1a8c30d435586aa00623f5c3250781) (q (ReplayFast.packedGroup 6 0x1604299854f0aca159c4678487090a0b3401881c50ea20b0c0cc85df0026005c07480c506ee042a0e2c0310f7207b40c4851b0cb20db400a419b84fe151c0cbc4b50f5503b615f85848127244c0cd819701da07140648093095e13c2049c0930c55067e23f86810cfe188c32f825b0a5e2292049c4b504721e3c30c86250c3e12bc3f98093042e08e424f874b0f5e129c14087b10606245c23382c70f6a11f40ed8896812708e43c7861f0fe6172430c86250c46188424f80ad0372181c0198043008a067c3a587af0f4e1e2c25382810f62119c23f847d0636132c2c48581057214dc2a788cf0e3209c42a082c70a620a3c1cf8092838b15141f0868c80a707840ef8053038e16d42e840ed8c9621bc064c4b50efd024e0568239038a070c0e386470c9a16e42e283a101da0324049468d8a1e1dfa325c64b056e1e5c2a2464b8d1a143e1408546832f065c287864b043612d43a5464b815a12bc278889d0fda18bc3bd82f702920b1c32582cd0c55192e46784b50f6a223c3d6450f815a143c2758581119e1814315c4b50ee5181640782cd0f79143e09e84eb0b120b0425a8718832f065c10b821b0a1e15141f0874a8a1f143c302877509d6160428d85650ace1ba41c987728c0b02b440787ed0c5e0be416687928a1f04f427585890b020b042b28567125e1c7428d8395001a1b8a0cbc197015a1dec0a48779015a203c3f6862f05ee0b3446785810a8a0f8428787ac89e305c448141978c0a085c10d862b09e2160429985650ace121c2428169113a1fb431781970eea22cc374462b8e9e138c28d85810a6615942b3848506da18aa0cbc4f10b12160416085330aca159c4678487059a065c0c482f91042192c497871d002a0e5428d4605815a18140a488a70ef322b43bc48a7815a203c3f6862f05ee0b34440c8cf1037138c2c040dd806a00cc06e477b91021dec0bb887c8c0b220430284f10b0221f4299881a9103220440747bd90a20be23a1c92b07a5189e3138697006e096c24785db0c3d18163a1851182e221f2241c2cf05a217020cdc19b03dd0af623384a108f907be0f784b50ebd07be2a283e10ebd066e15e827f0a92066c15a8796833709fc2a3824103de16242c2892104c2144426e84e90ace120c016830503361e0400b42bd857a244a2ddc4eb114d0af613f854907ae151c1ef83e10b760af415f892f0c0a086c3a54605893e090413f82fd0c62181425789228b7709fc2a483df07ae151c12085890b0a248413085650ace120c04d802d09d613a4453819b0436056c00b85bb02921ef23cdc7630f3524b60b9847c92471c64491813d014e24b2497c149027a1c82496c1b7033e16ea495c0d308920f42494c3d9014e10341da4927842606b2462c46f1189249613f854a924705a43af87af04fe09040b988750e95248613f824104bd244e4898545123f12d437d491d88021024326491b84fe24662a4891387c21bea47cc8b90f6523761f084b08dd3003437448d1887210ec421421d808a051c0704051843a01440f0488587c21eb2287c3df0a1e15123aec3df11091b5e3ae86d6914f1d3c274862b801a18aa437c4eb114d1e9600a86448f470e841da479f8ec616242c284dd09d2159c3cdc017002a0034331479787c21dfa0f7c2bd0b12161429b868d050e0c140f788748d1b16142b3858909ea13843c0875d002e1a323c9c8cf09d616023c7c0ad04b11e361ef883e8efb14cc2d04771848e02d413041c9800a182c0e4475d8b0a16242b2856709ea0032287c50f08c91d2625385468c57005400b862a8bbf086c17b82910bbe18ba397c21b05ed1c5e1f087188df3005c00a86748dd3005c00a87708dc7005c00a864a8dbf20fc3e846d78b0a16242b2856709ea180e00b86028da70f7c38146cd87be1f6a365c4370b491b262f888dc8d8320fc38346bd850e152235dc28704c107ce155805b03e5178615585e08d5f073c48980168d4711c429f469d84920ba4437469b84a2093c1a94697847608f42dc42e781ea0b9c14a4695849e0a72348c7b9039e07440068603802a19621e3c311078d06062d985b90c06191c26981808d1f07dc0f984df09ce005c006819c8d1b005433445ff801e17fa2d4c2ab0b51006636d80188d0f1b9c34646758d6e1a1a334c6c90ce9198e36286688cb31b5c3c946558dc6198a325c6bb0cb1191636f86548c7f1ba4325463d8d7a1912315c6c10c7d0e06368863c86b31b4c1ac4313807e0c4a183c6cb060d0ce61c4833886171b4c315403787020c2c01b43598d9a0d6200bc01706b100360068358802b00541ac40198f2e0062346c7a300311a1e37c80188ceb1df400c46698eba0062331c79f0031196638b80188cab1e6c00c464b8f4a0062322c72f003118fe3a480188c7b1e3400c462b8f1e00621a9c35300310c4e1898018860f0c1c00c4315862a00621a4c34900310c461888018862f0c5c00c45c38c56170a2fdc62b0bf517b631585ec868b19a41a240618cd20182002c669000916f634785bc8c731a3c32a43a38d2e0e8a2f4c6970bd1189e34b863e8c271a7432245b78d3a16da2e9c69d0ba5175e34d85d68c231a6c34646098d3618f22f2c6390c11178e31c86108bbf1a8c31340938cea024a102c691040901ee348807a8bb71a4434343f38d5e0fca298c6950a610fce33183f28747) (ReplayFast.packedGroup 6 0x24562b7856b0ada1ba2472c389071a1272190c5e7064104963258124900f16c440348d18706234229cc53913551c6e15589148d131c6c3444093835e024a357c24f0d5d1fee2d887fa829b13b40a6407f896a01fa2ffc03f1299002600485fe8dc7239442c40b981721b8a453c4eb114d1ba63ba86e8841f15c41074339807e0ce20f1c7cb001a078a2f2c163035915f62f281b6853b074414e44e189c2160a0f3c5f50af9078e3e58017002a18fa082c3d90b6203ee205881e80b318c417d402580b20024018802503ce078c0f4829901120df408280fa85b30b641248270935b02141be48fd83ae07d2172c8fd121e01ba0d3c249034e0b9413849ab87820f0c0178095062d26a615c84330b11251e02481be86970d2c1fa8946934f0aac07b8110934b25f44bd49a38ade0ba42d149a183ea0b121b9c3c507860dcc198499f807600f413a499d848e02d413144c7898e14fa0d2c24b0349266e04a827293330c643f888a489ff150416784ff0b2d215e122885691db02ec47649978ad2090c154829891db0644476499585b20bfa4c9c38d07161682472c347070e0e24013833c8667102c2bd4027804e0cca0cec00900260672058c0b1014a1c02461c55111c9093612688c29323206c1ff88e884270e941ed8425128d083e2b485730dfd059e107821302cd263e00a800d0181263617182fe84cb0aec132498b82ee08f404e825a92fb154c2668578880f101c4be485d87860f0404d831910ba0972092c1fd08ba115c03c81250b8107ee0ff81fb092102860508258931310cc27485868257053c095414d8456228a095c14d00dd012e171830105fe04ac0254987874a0f741e144d18aa613442bc4985829216c417e498387ca2602433c8030fe2102c2d8886711b1260625b854492ff100c20786128ff70524040c3d90816115a03fc3e907320cf419f8027007201fc040846508c60fd43fd48478b32211c22b444987ea11224bec5550af525ee2bd857906d6100c32349798442052c17e4977894e23524bac2830fed25ce12e825712e302a434b496f87ce2222486c5d90b8216dc34b809d04b104ae093812b12191b2636480e089670a0c25948eb850623aa40fc0ad103e1aac35286230cba216a40fc0ad112615ec3c78527103d25b616782d110851a86350857a92d71ab447844b98c46095a08cc3e10971035e34f86ab0d5a18dc311892b09ae25b40ba816b01ae096429186970b82120c08c82f881af027406b85b912d525b612e82570152035c34b896b89060be21f6c28b07d92436486827292d314cc243496392c6204a2adc5590ab6210a295c52b0901259e28285a30b4209ac1e6849c8ee722e43b942bd82ee0af24b2c3e3107d22c614288b092c7214412c4961856a1aea16ec3dd05b9257e1d283c0833f02b40cf495d8d2618624adc5630a7d256609f80da82ab138c2c1815512af14cc24244b38966151a4aac4af0ffd254e143882c92a304ec17c48e38292238a441c213072708542d1423187260df200fc20d04610076054801d01c217bc3f687f104b6008c452401d803a007c4414915929e1a1c1278914929f094407b82988463058c0e942278462089a4a6c545094e12d419c48138b5e204a4a5c02d0185067e0bb819f0a5a14ac441c88304b525260808103023a01542e985d8833f05dc0cf494787820f0c499c02f0661133e2678932928b090413e82749287092c126831092830a1c49e493f925a1354353c7f30d4e15e249ec22d05620c12496c4d5125911961cc83e908c917ee1478291098203c42fd864c90db02ec1c043ab81a20eac436493b84fe0904131413581d604d4080493985020b8c18048d987b22362403c40b100d24de401857a92631eec4984935866e1eb2499c46912591ae6281856b0b411a2635c87151085135e10c82cf05ed0d1626b83450d1113f627e859692631b643ca8842925708840a282fc92470b8c139490386fe0e0c22948b381ba179c42142d58e9a1afc3a3884284f709ec18282d50601124e01b849282f3010c0bc81b889b30c6c26c46ff8f92005c00680150d0d07163dc81c48df3159c2b286ff001a1be23d2c4e30f8213a400b800d0f49229e2718754904315942b3879a8f7b031c13947938d2e191a3bdc24111951de611d823d02ea16e4241474f808a051407046f98dfe15942b386f88e3b050c17c45bf86ca16fa371c0b5017619d236bc2cd0e5d10062008456806700d401980de8d77090435d468d86be0d741dc467f862a0c5c29f464b86fe0e0c22d4365876a0d941db45bf8b7e199420b45e7861a0c241db41238272048c06d45df8bce032a190c5d70bb218ec2db83a1076a0edc1b283208233045c08c8598861f0c341878692832f157421d81968127024c2ef45d18e661742315c0ad0c09181e2da85468c07132c2c045df91721cc22e8c00d002e005431e45b5896a1cc2049c09311f114c613f8303918e1eca170c4b50f650b56170864283db08e43c7419b873e10041da419785aa1662074c31906f9024e049819b01d21e0c085c1970a1d03a63bb876504721c0407487cf021605dc0edc85104ad042e3dc810b0ea2086c39782fd058e0b340a488cf0faa1f342c085a509ba13a421f81c5801a180a085c7b90dae13ac16085810e3e233c166882081d30bc43bb876504721ee425784e30b12))) (q (q (ReplayFast.packedGroup 6 0x148c30d414783e2148c0a381b511c5051e29181470c5e1fb43c741478b5e052417e400583e205242d7852107fe051c00280ad0eee198432e86370b9a19c40708457036a07e20a3c1f10292148c0528146800b05241ff80050b5e1474350857b0b22202a002c3ff03e205242918005028f186c12c81b5041500160f8817502d6087c0a485af013602740f5800510260bf41688591036a115c33b85cd0066177c06f400582d605d40b8862f0c6218cc31a87ed0be219cc019864b08ba115c2d980050b7a16442c7843b0c9e182c2f580cb028e037c48681b1036a0e4410283430395087e0a485af0a3a148c30282cd03a6026c04e862d0c6218d40f586250be219cc148803308ae0fc42de843b0bf203c20f8c1490b5e07c40ed420b8b5e18842e386730c62115c0fcc59105f5076e29181db05f907c60f881490b5e148c12b86210b8e19cc31888130b22115c1af845a83e3088410c81490b5e148c12b86210b8e228433986310066192c40982d10b22175c22d864f072107ae38a879105ba1e820f4c7d30e4e10bc20f86fe83cb261c3e941df8ad2229c2c341d78c4618dc291881304ae24ac26b82d102ea05ac48641d3859a0be20c7c24904e9059e141854a815f02bc12e406d935e1a5c051825880131ea40048387071a12d4289406784362612014c18f005207e201cc2b50ef6252c35d400983a600243e084e7095e00e2004c1d30012075c01cc1af00da019c1c3838d0a32143c11a400983a6059c2658389069e0e3427589ab03ca002401c87c5094e125c47285330a76143c3c087ff0a8e1d8c135817703e60a5c35587750c46226201cc4cb08f206bc0ef87630f5212d41f6803907c21b8a01cc38900ce0e1c1f3833d10b20c9c01c41df80120e1c1c682bd0cf61a940f98781045a077a004c3470f96264c48a81e90f8a00242a941e98f96264c2998389071a129c24b40098f96264c0d7848d0a6e248413f8193030e0984004830a83cb0e1c1c681f103bf14640ebc4b50f51075617185a683a725d439941c1843e210a0b3c34f00da0d440e081d709d616ec3d281d503a6007c0ae897503be059c0368067070e0e3410541df8e66132c25387c503ca077c15e89210ec5077e34081df02ce1e020efc5e302e6086c0ef41e585460aa43c08763057a18340f541d786a20d1c0eb81e509ee0d4400f816703d1082e11a851883d312bc0f441eb843605c40ef41bd850606f20f4c06d00ce23d44ba823483cb079447a87c909ce07ac0f281e903ae0a54265838b071a082c3e584a30f020a044ca44a38aa21f042d684b70e6624843b186a705790a563e2829506a20d1c27b81e5094e23d214ac35109ce128c00f88e483af01b41a881d703aa05740b181e503d6139c3e0877509960a543e289210ec60e1c1c682e70e6612dc28c45538ec60b9e11c82d982ee1fd415e4295894e2392132c2f7100a21aa127c28910ad07de09080da839f1f3c056870480b70aac00881cf00b6093c173822509da07da127c2ab0022002c34d81cf00b6005c2a980f5104a0044005869b09be005a0f9c5ad0b3906e63ef81770ed5060e30f85c70fe61a94443416785020b62096c54108ce06e40bc80450c4e120a094c285113d043e1278265039e0044005869b0556043c357829500be03d411288f30d1d043e008805b02ce04a4087812d0449043e0e7801100161a6c155810f0aa610bc00b416780b6093c13281cf0022002c34d82ab02ce1a3a02dc01100161a6c02f805b002e15c42d44167839e0044005869b0556093c0c188f303e6017c00b84750aa6059c096806e8d1f07dc276868e84cb061c132484f839e0044005869b05561abc14a842f00be03d41e08375104b08940fb47eb814a04f443e43798b060de42c247bf8fda200c4498258815f02bc34b469b855603e42b9869b11191ee61f387ea8eef02b41da409f813e1e8a1b8c51906e2145239cc17b0d2d051e0a3804501bd1a562b589048d231fc444a45538ae21a5229cc57301f20a6211bc4210b0907362ee85eb019504be409896b0c59047638287bf0f321b743f0873901ae15ea08ac249074a20a44118743007604bc2b9882507ea0a7c0b285388003000402180a901960362012c5b10f221edc36a8177004a25c411b862f059e0b4449585c109361aac3118972804b05dc23c85b1035e052406a87910f6e1b54294854f0aae154c2aa82570eee18842e385cb0c621a944c2892b042e086410d8751004a210c269840f0afd009612982c7022a047412481cd0e3e0aac4838297053203e40e2802509da228a012c1cf033a009432c41cd882202c40804025839a213c0e88025038908de3ea81770b620b1c3c887b90f6e1b544b8862f130a24ac10b821904361d4411b85c70d4a25f42bc857b0996134c20884030e3e210c08a82cb0eee09242b782ab10ca0a642d4894f052e03e42f081cf0d22009432c42378faa05dc16380d50f721edc36a825d1132095c058877705ae08dc38f856f022a219415582990b52253c14b80f9039e1a4432c84ed114600961cb8024893715444be859d0af6134c2018842835705840d5849b066e1eaa4b8c7ed1006097412b8971134926be0ba816b0b71230617085448683128423381770b921fcc15e847f09960c6428d8341042e23024d5c4ed09be1bfa4a6c8cf083a1602418c3a51061) (ReplayFast.packedGroup 6 0x51c0cd8053020a16c439a87b70f221b543e7802502ee0be44b8862e80a7148429187310f561ebc3d887b3015a23a416c83ff00a50b6e3d988550e95066e00e8800828f0074463411d87c21ed206bc01d105903263a4801d850603242a1801d116e1cc200ec0c90a86007445b82da803b0c9c0648543003a15d406b810507c222b40a340d781ae148c3e78177115a095c19687cc803b007419380c907be14841a183d70a4602b447483ff03e20f843d8811d0f5e0b64029c4cb10e5007614080c90a86035c0f88523003a1cb439a878f0b8e18c439883e90e6e0524082873d05361414438833b058e146410b82f4803b0a040648797068e03241eb8521015a148c474854303e20074205829b07be24d200ec0c907be0d1c06483270a8607c402a80ad0a461e3c31088a107ae1d3c290865f06ca179c2e386310c3e183c0a489290336007414d850500a60cec08e83cd0ac61682029c5050a261464265821705ea0b1c43885a30f8e1f842b7856d02ee1dcc4d580530eb10d1e19382810192035c29187830f9e05dc12b85c70c620d1c1ef87cd029200942d882f8868f035c064854303e21f4c2b18966864f03241eb85210a460d0c05688e9064e102c02a4327868602b41eb854303e222dc19343438a86035c45b87aa864f148429187b30ac6264216ac505093103262a28281019215142da854501ae07c425382d50aea12bc1938105096a0ce41918147828e1f5a193c5230f9e12d40bb833904ae0c9c196c5c7029216c4012863105f10c9e3e6832388820f441ea853504da223a16ac545094e07c42908523106e0c9c3c786210c3e197c3f984b511820ce42b182d507fe1ddc1ec832285ab158c24f851f10e6132c28484dd09d6168416a844508fa1e92193c0d711121eaa191c7ad0882223c13683d481af035c4b782db85021dfa0d8c4250371035e1ee828305b607c406b85b1107e25bc19c83a507a211043d640d792de1cc44b788370a8a127c16d87af0a3a148c0bb825701ae06c216dc3dd05b50c4e39882dd89421ec20b0c3bf091612140b0853b08e200541ac800d0cfd0b6e00081f101aa094c16e8563106e20fc444833905b620a413685a286170e9c0dc42e588820f4216ec3dd11810a6e14d850504d6127216dc5450ac625bc28185090b0225342168431002a0a54006801706b20c541b942d591f613c439442a392de1ed202dc4af11a90026004805a821f002408742958012263a13dc00905c904ae004812a82ab00240aa42278012089a137c00904f50036004800c802b002400a40178012005a11ac00911ed0896004826e843f0024112420b8012190a102c0090b5107e600482da80df002403741f1800222ea0f4c4f303d107ae05e832b079107a6196848a83bf00241fc8015001a0d6433f41db815a22fa0ebc2af1069073e1e0802f078506e61e083c310ee24ca000c5410372000439d84b70a8206e4000873b0506151a0dcc8eb037200041f0873083970f643d641b98002150441f89810e75059e256816682b3056412b41b187ba0e9428f8523130e0f0404d831910bd04760a387e0800300042a0811d0f0e1e5c41f41ab815a102c363411d8a8204720a3c1770a42148c056825b0f661eb4310865f11b1047608e88b507c21ec208ec4a70a1d045604680f110a6032a06bc5c707fe2442002c6cd118100062a080d700021f641ef800481af000441f805587be2212002c83f11c21ec2000c541000a0f5c1ec86df01ae00141ec83d7089615042c5811507fe000408e83a500a904761ab841d03d101560a384310fca04743d94001829216bc29180a512c616440008259059e05c40ba86210b8e22842e586730c62040c22c82fd12560d8c1bf81b5129200d406c40018a4602944b1859105a205242d7825b03b6188410d82211142172c339810308b20d8c1c886530ca217a42e9800100a9051e3928719023b0cdc3a141158a8200141eb80d7029216bc1d288410a821ee41e083c306320c8c04d86050ee6083c41f82530a3e148c0dc87e50fbe096c30f87f30c06120206bc009000a0f641eb81490b5e112c2a0858b01aa035c08e83ff081e100c20881470b8e18c435281d305fa24ac26b88130ee6086c16382d1035625f401282d50d12016c4c380b7017a0c4c08a41ab8fbe1f3c3d783370229051e291825704b205dc0e7411d8aea06bc28e85230af6047435581770971035e00283d90b5e150428e81470f861e7437087d10f62035c1d2889b07fe1ee20a3c009000a0f641eb81490b5e112c2c580d504a6148c252846f0396095c0ed85c7043618c435281d3102607cc44d8773058e132c1ff8411118a12140188147035622441de874b0e32213c08a80b7062506ae06283ab0f55051e4c387ab03560eac32c4005829216bc2a080d50a3a148c0f8816902ee00140a381b103be20ac17e84cb0c5e1fb412c809b039e23140eb41df828e00140f8817102ee05242d7854103d61f943ab81d7013618143b982ad03bd07ae0a381f102ee07ac4bb87ce83d705c40bb8169118a079645384e70eb106c60a3800503e205c40bb81690a8203540da81b10136073c0eb81eb118a229c0f241eb83e205dc0028147036a06c404d854101aa073c0e581d7930e1f420e7c09b130e073a0e5c17102d216bc46284cb09ce07cc3a687470d7e075c35541b18292)) (q (ReplayFast.packedGroup 6 0x1bf4376897900d907262d7840b11361aa433986a50cba1aac31b869f0d5a154435a86f70dfa24042cb843b039206bc22482f709ee052c0ff808b0bb2175c30a8451044507262d7840b11361a7c356890108761aa433986ab0c6e1ad437b86fd0dda135c224814b00d902c63f687bf04b210143c9406d811605d40364087916202c438087cd029216bc1f787730aba0b3411c81d30c5a18bc31a86250d5a1fb433988970b2e080426184f9039212bc27188dd0a8a144c28a83d7071e021c22e839d07fe0db44ab881a83931e4436a87cf101e22640b7817f013a05f40e443ef8f9a16bc0a484f10e3e029420b82ad07dd105e278871f014a15a42d7814910aa0fbe3a8838b12ea1cd21b2c21b02e221ec17a40f1873e0e8407840b181620d3e45c87ac86370d941f78416824b1e3c39c889c816322c42d780b1015a0f640a4862b0ee615a418d82d1024a0ab4157851d0c5e17bc33782fd097222fc070864b00ea120c2f4834f0e1e0e2c4ba870c8a3b0f6405687ed04f222741ff840d0e1e206c0be8722891717a41a7412586360b4405885af029218ac3b9856907b202b445888df04f218bc2f7866f05fa12e409288be869f103428e431b816222c4011c14907b202b42d782f912c618b431786310a5214bc11d823d0d5a1fb43f885f10b32229444e830d097222fc21d80230bbd06f618d83b8835312b40d481bc816322c41a782cd0ee616bc24582ad055e02c4377448b859a1dcc2b488550b5e1bbc24580b18dd602c40a1838b0a55122e16685230ee50d3e29d88b109160b0415686eb069e1bca245c53b1162122c379834f0dd62154275858908661be21a7c5af01620d3a245c48b0a7722c4377853b0dd6150c157854a8a8722c437785430a971bcc2d780b30a5514ee2d7853a8a8722c437785af0a461bac29dc0b108b214ae37682830233046437d45238ad226242c28583084213741b1451f8fda1a42092c1250bd2147606580a3847a028a28cc91d0bda032a186c30d06121e4445286f6871b0f6405681490b5e04ec1c685e90a32198404f88950196188445081da8a33188c2e6898b0196076a25cc0350daa076c35a445182f605b42db44498b5e1a7c35586ad0c6e114448043b38cf6197429583b2870b04643af413b887604ea051c0a30971052e0a582fb00f21172192c3850706166a0f5c3e31199074641b87d68263261c1e283250672208c1e981310891043e08782ab0a7a14d41d383a9062a0a5c0f581d10019144638e871089e7050c2d784f289ef028c3d144f385f218bc40188c2877b15a41de44f1855e15a42c283790b06108426e81c4890312043cf44ef857e0b043a0429d931216142c1842109ba1e6a128c25101ee0a7400a40f981f20032036c5af0aa2102c2bd86ab0c6e135c31185c100da022a1f6c4b507d912e61d088e880c3018430b8222894701dc22e4155895e0552198c80b113500ae015833084cb086c13244978d5618dc397448b8ad22152240c43310410bbe2c283790b06108426e85d0831f25fc2ec414782fa0972035c4b710f101a601d803d00d201ac0a3818f05dd11f63908471882a02bc355889a87f308e41fc445b8b5e230c35580af8c6e188c057445982e221ec39741418b5e1f4c0a086ab1185050631186370f6e1b543c880af826e0286057823d014104de26b813705f2050417e445788ce128449643ab8552097a12bc5af04ae135c2a8889b0af2103c20183451086052c1d541638492058a228c45105f1100621c8400837f12dc0df43c7862a0f1a229c92712890fe64ae889887930b0442a84eb0aca159c2c48433064d0ef6156885484f31fb43f8885a841b08342f24163877a09e40b18296877b09e414b820d03590eae10d82fc828308842414137826e05042e040af935e02ba12bc2d112a102be0578256871b1704241821905f504ee09d8456835724fc26a852d03550e2e10d8510816705c41c5408b8aa216bc205857b0d56188c34f86ad04ae0974045823b016616dc2dc85d9090610ec478438b9132214436b4389894e24921c3c1490b6214741ec840b100e16443504373894e1ffa1b1c00d002e005433a435f883e09ea199c51d0b620cca1abc5630b450d4634c83df0bfe0c8a14dc29b0a8d000600088b1123e000445b8547050a1bea1a7c1430c090d1e38585410e0d0d0e45080da8677003c00380110dce0414334432f85220cb608d8114865315ac351412785d2092413c410d821a0444093807d02ad0c9e00a800d002e00620ccc01703310b961c8845284f70cbc1948359002a005c18841f1885a13bc43941eb885e07aa0d5c18304ad03262b780c88337005c1c040c9849214fa029c3df05c9012e01d803f07a5007611a85a50b46111c283806e800300742a4805503360324029801d0a920f5c2a38253100200040d5804b0fee0b8c10385370ade267c1398271079e169c10a827b035a1794119815b0a12245c0a7807d134106ae3c481ab0f05000600087e903561f520a3c03b028d066e00e87f7033607c400088cf019200742a4820785c616941e7827304ee092c44181ac8337014c00e87970a91047608e854880970b8c49c82ff0106012c29b899f04e2081c13d404b85c621842d2804b079e051e01e827681af14244304053803a152402a801d0fee03240a4801d0a920f5c28e80d703e2) (ReplayFast.packedGroup 6 0x65c200824104fe0104490809b01b6031c08a827505220a4c0ad852f047e071c05a8519076904961ec85af0ad2010404d87fd024a01640a485690b5e086c17d88df018b18d4339814907b216bc0a680c4824b0bbc3864097810e0494034c2c7059a1dcc2b48243132e0a5c020809704fe2484034802d02ba19fa02cc149043a08842f88058816b1c5405a80bb060d04960358087024a0ffc2c285670aca16ec2c441378c6218d42f8867309460382092c14907b216bc09b8125029a050403c80750d9105362d7843b0276211c33787f111ad05060a086770c6e204a0a0c125029216bc40980c587b21174200862d0c5e18c435687f10be2031209bc14907b216bc17d862d0c5e18c431a86ad0fe217c4339813b08ba04dc03b812501c104de1ec845d08020494062c3d900660c941dc868d06120312092c09b0081048e17e8809020103661ae8361076503161c886510c9e184c2eb855909f9023e4ba872a8043029c2f785f10bfa1fc4318810307720bf417c84d7125600841b4821b1291021e00181ee80f7120414e406d849a030a035c8b1122501863fe86ec808706140c886748083090413f826080531714468865705c9000e0018022804b15a4445402391721dfa001c8b1010e000c38087cd0daa1e443db87d30b5e052402182c7059a0b441678773049200a40b480230e6a0a0c0d38273018e00943a8817d02da05ec3e7884907ae0104241890d0b72188404e834280831dcc124806c804b09241418273018e01ac02080250e3e0294461820901b1009612489070556053429c81c4804705a41668773058e1f4c0d78141004a05c438f87cf0ea212bc15584e7118a121c299802300af00ec0b140298e021f3412987d300860b343b98249059e0b4416385af0f6e1e4436a80570e6a0a0c0d3827300f6171c31886a5130a230c0f9889b042e1c7c26583ff081e100c047875100c20aac01480950189023e26881c080c31edc36a875100c20aac038810d01ea089203dc2cd058e1c043db87910daa25cc241806d80e2243c112405785a21f4c2a881490b5e1edc3c886d50282009402286190c42171c35688a10c621a944bc81f31136095c2418403097e12f42f48595089a015c06d80cb011e08f434940578152027434b83a30d2501162a881490b5e25cc12e85d5090602a44958221008a18b4317863310561ab4401889b12f6103c26884bd00ae1654227807a808715442d787b70f221b54409812f0c5a18bc21c86ad0fda200c2cb81f3113612f41b5864d0c8e25cc021816d02f601b42e140438086191c1a2816f02fe0604036c697013a258a021c17702e20d12001c08700da02b400187bb0f2a1b643ed85ad00860b1c16682d1059e1dcc124812502d204dc39b828304e6031c0d4875302fa05b40bd87d710920f5c40f8413039217bc06d8145024624320e4c80309a202c20d4c249050609cc06380ad00d601040d48721125e105406c87bf0bdd06a612482ab120e053429c8326826f05a42d686db0db21e543dd817702e21f5c3a984af09ce121c299802308f90496166877304920b1c2d680ad113a18842e388a10c62048c0a2892b10fa1cdc03a82830f7a0362091c5ad0b8e1a9444d840503e60dac30c86ad059e0b442a886d90f761714498866b097a03e619a8594808715442d686db0db21e543dd80ad008603e439b84b7026e07b444e878f0ee605a429681230ea608ac0d487d9024a0be417b81450272018427f86b10d66200c2ed81f303f6132c23d802312d21f5a092c5510b5a18b431786ad10061efc2cb81f3080a104c27d834502fe02c2091c0ad026e0a0c3c7823b113a15442d686d90f2a1eec0be812502f61f5c42483d7103e1014209864709a21a7c35586ad0c6e1734480859705f20bdc09181ff028a243209bc5510b5a18642e386ad0c621a942cb82f905ee07cc44d81ff028a04e41b584bd080a24c207cc0430b5a1b6c36c87950f7602b422c801b0ea607b444e877302d205dc3eb808b895e139c24385330045010e2d68721125e10541984023840a08bc2f0401b8aa216b430c85c70d5a18c4352859705f2135c49581f3113604e42ec836b097a10143094003810e01b445885af020a052419d862b0ee6008c163824900061cf425b8283034e069413980c703b617bc2f887ed0c62227417e890f01a205a410b806f128e1a1a001c2d1020a1f1c37283d90b5e02b40018727081a09e431785ef026e122c0ed4003820a02b42d7814907161d64315877305560b1c2d781490c561dcc08289090492000c0b481770fc2079425784870a661c6c14c81e901f1000e08285af029218ac3b983d9015a000c038821d040a17bc10787ed0fe2147c276805f04b60ffc29788a5063208c43d94003820a0b3c16882c70b5e052431587730f8e1b943d083d9015a120c2f4801b04b62144001401b8dca1e84056852f01161a5c3f081e50036010c257871b01c214cc2f789990909000e2e2814907b202b412d86190c42228432f867303b603840218003071a102448e855b08d2032c1d0869280070c8400180ca811702b4297869700860c74070865b114901b645887030e12072416382d1059e01b425b828300d2022c16687728117069435a86f70dfa09240d38273121e034403782270cea01c4024881d011501b62d7840b11361aac31b86b50dee)))) (q (q (ReplayFast.packedGroup 6 0x1864312808b0ee615741668239051e0a4430f87f30d9e1e9c0568575027a03ac03d8255043208842e2868b0f1a05dc3d8831308ce0b9c23f84c109b1022e0018005011e15d42b4801b0e3204f403d82db055a1d2a03dc003011e021c3d78177113a187c2e480ad04360d941c5858d0f1a05dc367878b0f4e02b43d88313025900962ba82db0e9615942b3802500c30054006819a80931e343d840258852192200dc42b00490016001801b0896001200dc003003623843984047800622a4376401b8036238400140278bfe0e641f484b50a9a0cf419f80e7004e23fc232401b80c2023c03d85ad0f4e1e2c36787b1008e05dc18984670122227430f801b0fe601241d8847e808f1b442d6878b0d9e1e9c2388719015a1ebc023801b08b207b444e874b0ee605a404540918b5a207c2028413015a05dc189889d0c42006c0c188a10cbe0b3c16884cd0e9e22ca047c00311521bea030c06101aa000c043808d87d217fc03f40878ebe0164001407b894e22b400140618006016445486f080b309fc34c40478aa2000c22582cf05a201242098405008e0884241896d0b8a13ec235866b010e02b42a88060808f0124202841305a20b3c2a8804700b20514241896d0b8a11ac335807b010f05d40b589af0d2e24341d0895c80f702b42a880030896018612e86190d5a03e202cc049080a0b4405685510006112c17e887d0c5a18bc0ba86ad0fda16543c786970cce0cd2023c049082613ec2c98046809302b42a8857b0f7e1aac317862312561e3c3bc889c808f0b4416782cd015a11c42a88047028a25b42ec8405073e17dc2bd869f0d560fcc31180ef01221e3a023c2fd10fa18bc0ba80b08067119c49f400380060bc42c583af010d008607b810d134e026402f8535075a0942001c2f10b160ebc0018049011e0bc42c588b1075e000c0198049008e1db401086f100b21c4403084ef02e605ea030c0490b160bc41d78003008e1db445886f10066008402c807b0e2101661ec85af01fa029c206851100b20312010c6f1011e0b343ad82d1059e0f640a487610d8616bc03082af055a1c443a080a7081a008410d8123043a036c034c08d00850186030817302aa1da2030c2cd0eb615a442a8740809309fc01981690126012412f8267048e091403080bb0ffa18f2030c8b100d21dcc0498061012e04da024c03302d2011c02480690ee6024c4588061024a025c39e8727133a24ec04d80b51026218c31880c70be222fa049c069012602aa05ac1630e4d024e1ec8049008e00cc0b485af05e222c41d789211276026c4098059018a0ffc049810900c502ae45880470e1200cc0b4824110ea1bbc0b9882d0e0901a60248047006605a4458824300d2097c38482a7016a1c9a024c047006622c4024406984860eaa024c2cd058e16bc3b9827f048605a4131825f01360aa415282a70e121d644978727104e103406388bf0bde17c42fe86310206077417e4047808e0bc42c588b1075e000c3788551100e011c2c582f1075e000c16882cf00d21d8445886f100660a0c024872a80d301a4178858b11620ebc001804702d901a62c582f1075e000c023803311621bc403483850e5501a616882cf0ec201261ec8149081616bc44d86ab0d4a18dc2e6865d1256261404f81b50086037a023c27f0aa200cc0b48047100e0f640a4840b0aa216bc16682cf05a21dcc121818104c6192c22e809b10ce187431785ef0742261445f80790085011e45889188067162c17883af000601a40b7827f0b160bc41d7806900660c0a021c035039900ce20585510b160bc41d7800300d205bc2d788b102320b1c1668773048600cc0bf8289133e09cc13881a7034a02e42bd86eb0d56050c48780d10c6e01bc021867505fa012410b81be8067162c17883af0232102c2a8800300d205bc2d7814907b209fc0c0845d006601e40a640338b5e0f6420581490c960b442a880d90af61aac35286370b9a19744c28033013e086c24185cf0bd2032c45f80df0156011a06cc0d9030b231c3a540d9859a1dcc12182a504c2097c0168195030e061404d81490b5e0f6432582d1059e036443385ef01b90616163899b0c8905362bd8805130904662c582f1075e000c034816f116205340bf8289023105fe001806902de16bc45887090dda102c0bf82c7059a1dcc120827f104e09c444d86ab01a218dc05c86eb02860bf410d86ef054a01044a5892081730a9c020892102b602e20bfc069000605bc45887090b5e102c27986eb030a09fc27986eb0b5e05fa0c2c7090576226c24b86ee82ff090412f80410172061c0c586ef04ca1c120b7c8b102de25d40bf876d0303102c2a885af126e19ba0bfc6f10eda0f640a4840b0b5e1cac16782d10ec21b0c44d86ab0c6e25e406c817b8ed223743af416f91621db40b6c551100e1bc20b1c0bb0d0d03662e286570816154422e839109a603642bb415d8b8a195c1c8414d8aa2201a0a0c90b06f60dbc108880c80d301a4043c08704fe22142a4406b8b7e235a034c08700d601a41548773024b049404bc40d014e0b3404b41378ffa1c32092c27f057e045638b8548816b1034053809782920f642d7811480d301ac043809700d205241ec85af016a029c20681158e3a04dc06240b582920f642d781250ee6157417c862d0c5e18c431a86250d5a1fc42f88673064a) (q (ReplayFast.packedGroup 6 0x742d185030b4a1114193805d011a00840b8889d0c42228403885050fb21b643dd80ad005e0bcc041820300a60b5a046c397045e02aa02ec4b50f5900be023806b020a0b1c4ba87370db600742d185030b4a1114193839700e214143ec87730db21eec0568003103e0ffc20a872100ba023431785ef00a60b5c10181fd05fa04cc048875300120aac276894f02260df401780188123041402380838106023e3eb88dd0f59023640f83ff015a1fb43f888030f1e14a42978579076e132c074406b80ca011c3b3840b07b216c40a486c5058e16942d1801d086e111422385030f3601ac2ab86a080d70e5c03282c70b4614143b5807109f2169421b80470ece1fec33788030cee173431b866d0d06102c1ec85b10292019436187610d8a000c4c286a1066615fc10b81fd0a4a132c16b806b0a360484395849f01be06cc2484053822e07da023c2c7111e14d4023805280d7089c25b851a80cb01ac032407b84fe1ff403d40838942115c0b9857d0d0101ae3fe806b0ad615b429b82c7075e035413f807b84e2209c06887ff10960f841e785a7042a12540d680270016056c00b83970a1a0134490893b0186042402e808880d7015c032c00304fe047202bc2c700a3209c2d283cf1095012e447834e8067030c49d402b87fa2112014c6390bf1007e264801e8043223c3a940039172000a00dc17704b9000e4ba800300b600cc4aa80038b16006c00183dd107e0ce40464003806602643d580030a820dcc3d8401b8052008406a82f107be0164019801b005500ce019875e80570e944188213084a06e40e783c1069a14041ba802b06da162408480c102a60b0c009819d00ca020c47e404982ee226200dc56901aa0f94212801b0fde06c41d483a709d213741ac8295001a005c1e340298f6600a42598051009200a4010807b011e1dcc16685ad0b160e940258091067211bc1c4875f000201ac0498813025e0e0c02b4093847216b439b80b30125015e2d6806b047200042a8862d061e015a049c7210ea620540b4818902b20ffc0224091874a012c41488230e8603441fa83fb12be073c18889431079023e2c58249074a023c252846f071214fc2b8857304f621fc1e2848909ca139c0168198811f0e940258249067204c441488230e8602541fa857312be073c29f8473062101ee1ee804880d704f4052860480af08e416680010aa216b4316862f0c4a1ab43f688030522240440781f310d2047c1f8809d0121014602488390051012602880210f5601240014051915e00a601487b2808b025c1e140298f5e00a4047804507ba162c035808d0672059c39840458aa200840bb804500a21e9c3c586cf00f61eb2028c0210b5a05dc05883a507ba1c64049842705ba02843d8404582ee0f742a885ad0042000416882cf00a21e9c3c586cf0f5a01bc22d862f008a24ac02b405181260142055c4ed0a3501ee037862f102501ae4c1873080af204403d40518f62014426684d30b5a154416e806b0e961b3c3c587a702ee06bc01082c7059a1dcc057871900ae02aa057c5ad0fd602bc11086ab080e25b2058c13d014a21ec17c40ab884e20ec42e81cf016e119c32a80090ead0286233885c812f0f040e780b70621023e04787b10ebe00a42c58093012d026613f8800812f0f7404683890671024e1f2883e811f123419c80290b161d7c13f85f3011b0f741d2882306961d0a02fc24104fe234a014c02900670004019405183e617d415e4029805200cc3af87ab0a8201441b987e480a30084024c3870f5900ce00187aa805300a42a080590f1a1daa014c00300b21d92010c8b1011e0084376809713010086378809700421c2441b883f0092000400187010b161c1c019841d12de0ce401440338e0a1284000800300661c02024c545093e20dc00080030e02109436080338e0a06bc47780930dfa1bdc35a846710ba14d42c084cb057a0b9c34086f30c6e188c2f181d7055a097437586ef0142086c02881e1090603fc17a4021812e1bc401084ab0df50086046800100061c0401084b10df500a61d2874280431c1c35a86f70dfa1c0c22d86eb0aa216b40d780010e0a23bc250846700661bbc010805f07fe10bc20f81590af60d8c46d869f0d561aa422484bb09a61ab431b86730296012427f802880bf0e9442e402185e20b1c16686f30492008402f408d835e023437d4057855614d402b810e812f1bc4000800307ba1c0202fc2490556241c29c83628043002404b82ab09da10bc02f80210222044c33a80f5065626b40ab4097816e02f433a408f84fe023a049c5850b1214d437c83750781023e4588253011e2004380409186d617ea019c4a10065023e0018541011e1bc44b2876a811f000c2c5837303d60d1a034c11b00d1022e00680170cfd021e15782ad0e1d01ee2d5849a80df16c44b84029920600a2035c17d035501262d7813a808f0f7c2ff402b86ee00aa013c03b01a601ba012c13d014e036a002c52700d5000e0018005096e22b2002c0050006009406a808d0e6100960238005800600144558003000a0fa41d780270119001600188af00060014043808f01161dcc03d871900921d2c16080248093000c3d78177113a1864312855d059a08e414782910d9e1e9c0568365038604e40a285dd0bf203c41fc8467009101ee0018005010e023c3d78177113a) (ReplayFast.packedGroup 6 0x23615988d281170f7403d4039856a232c14387f9100200e2038c03d0b4100260458008800f001c0384009800e0022045c007021d0226003812a80eb001c1374037800e08d201ac007043d00ce003820a806300d42ef4025814a256200cc007000a196400c868701aa0c5418880030c7e009403a8431018202241e24025800618fc00c86870ac600ca00cc007000618fc00286590032198c2ba834906a60d5413f80310be610d40454019800a19641ee8007000618fc002865904a6035418a831706920c441a98355078a00dc04d80c107fe109c00c85b1004a03243744075800e0d241a9835500ea19a40028659011700dc044c3e7070101d6439856301ae143a009c48d0025016602c8074808f011c03a40878e9201d2041c48d040d01fe246820c80f720fc03a405d895a01d201fc48d035900f628280748077123423b4011891a0ce2007c4a700e9001e01f803d0022001c007803b0cb2017428784b50da10176334800500ba1ada01dc03f00760f744144079856e138203bc2cb0592063c4344071854201dc0a7812b03f201c203bc301060a08cc0fc407591721ec2038c22905fd01ae206867c80d303942a4401384fa090400980cd08a609ca031c45709aa079a02fc2b710a9015e2b584c70b4500de1ac8017001a005418883150781000610d800500ae187c3f985c90c321a0c0be82390002119c25082d908fe133c0bc81b706ce068c18f863b0c12184421e8037091d01761f181290a7a033a02cc5051345002e257800a80af08e440b405187b203ea027c0030faa0014385404d85a60a3c1008596808f12a416a4031817e00c44c3404592fa13443aa403180620eec42540338482013c33f403180be0aec217841f017e00cc0238241009a15ac29f847500a224ec018804480a3090418b804f84fe267a026c00d002e20cc49d4033848202fc19483dd0065011e02f8107048202fc068884c808b0f741e2404382b6057c138402b80260594015829e8013092400482ab120e011421781de80670f141af83c2805f063449d402590d22044407400b8a8a07c42b1858b09c6002c4a68160803b00144ba873512de1cc200dc6470aaa25ea005c5631035001600188bb000a129c02e883f008e14142a383cd04d6169a002c351000a029c09e801b12ea22e40e5800b0f5a103400e82f5004a18ba00ec40d1172029c00e802584f21d7a00ec8b9014e04f42f7802501c201d43af87310f4e06d410c889d00d218842e5802080170d4445c81cb12ea0bc400280fd01aa018c00180a7027a006c1d7884b0ffe090413f802f095e267c06383cf0796009435c85ef0be217f431882f5042e1eb4206886702060b8402788cf12b600742d084770a16002c0268088805f09fc120882704ea0bac0d680130016056c0194005808600bc02880050e4224bc00d83d9015a000c46789750e1a0d94387885509d6021c2c0871307fe07b411c827911d218642f78527073e189419781da800b00bc00188cf00ae0144021877303da188432f88a10c32189411c80ad0aea006c1d780d500d6016406e830d07fe23a446b839f05220cb40ed80db0f760f243a98139028a001202bc2af05d2092402b40598006233c2c282c100b101ae45c81ca80b302b400d88b912ea1eb40a4874b06ca1cc2028c05111c21c62002c239000a0a3c14881c30bba17e433280f1063623a2028c02f0006233c2158059111e1d7401f8050800b157c2b0800480cb10240de404383de010c13f8114808700bc12082bf0006233c076858306f2108426e8052805f23e40218351005e006c3b381490b62201c17c854f0aae18d43b9867305d21b2c3fd405d894e0a6a02cc69907be0c8a028c1510469011e41f84a70a0a127424c83cd0ef9010e298805904fe006c2a384b5003e1dcc2ab88070f59007e2b782e900a1006e00188bb058e006c00f814906ae000c46785a5111e1114497850300ba0c9a00fc047003e1dcc0f686210ce6228411c82cb0592000c163801b119e169421b806507b2238c0ed804307fe161443982c706ae13142658773047211143d2806b001a005400b887112ea195416c863c80d701ac2dd4043814611541bf8077008501ae12982f103b2017416140658006019200fc2c7008e006c03583d90006233c2d28447088a092402b82ad055e0d5c056887112ea141c281805309d216041ff82790bde076c0638127003e06b434e80130c5101ae00182c700360196467804a8037006c47c405d89d210cc43940578b4616141fb83790b061314029c35900ad011e02381ef058e014a02bc0150115014e00188cf00a1011e00d876d008e15ac2b682c7075e0354120807a808f006c02b876c80431034080401b80060084032876f020a1f741ef80ad0006035445787e313021cfc3da801b073201fc25a83370c3e0d043f34021808e0084017c105069d008603280210ade15ac2b6854f008e1d8436187670eb61e6c0a485b107b2102c16482cb06b615ec35586a90c6e19cc22e85b102920bf403c815c8043011c163806b005e07b430f87f3020a1b6c2d185050a06169400e89750fb2111439b832700ba02340108457011d00be023806b020a1b6c16385a30a0a140c2d2801d0fb2111419389750e6e0174046802102e2227430f87f3005e115c1eb81d0805f01ac0238105058e25d439b80030db6))) (q (q (ReplayFast.packedGroup 5 0xf542a2850b01c602ea00bc6ed00aa2602007c00f0a6e153c2b1828d002e004c14389531192021c3d787310f66018c05e87b3019a10440468718802f003c2b182f10b16005a007c00f03de0a1c04386bd0ffa020a007c281051a094c00c8563001d0066043828d00d1005e00b8019001f143c00782e30502009c4918277005a14dc1c940278a1e0a040698033122e263403685070a12009c044807d007d01b614081d5079e152201fc2e3050200fc034c0830a9100fe29b856f04e2030c03f80c1018900b6171803e80330a0408e4017851a008a006c0170019004e009802d00320a1c03480d1003100b648d8099003202ac14380d50ffa021c05980d7005a0bfa017c05710d90066011809900da00140f5891a8027004c05586ba802b024c3e74013813201b40118015003224ec05a80bf035e0a2c1f6808700260e0200cc00512350056011800503d600bc376400d802a003400c867481b714d406340cf84fe0242049c0cf0f0901e62b2807880bb01740494035806a024a056c0ad0125002600480928073076401c407980f2024a022c1d90089017e02f8092805f00bc04940d9877a024a06bc93d012503464a08092818b07d404940c383b20b1205fc187012502d60c9809281570ac404940978ace08da038c0c30cad017627a82b7045a05044374047808e1c2c00186f50da622d2023c0c5008e158c43984e909ba14241b180ab0b41011e05f8096807b00f402e80a500e21ae4299856d06c6011c0dd8370812f02d404b8362819f001438240cd8f56102c3d940cb803a1bb2018c0cb006217ac23681a10c82124a01fc03f124502ce1168092810b02ac0598085006e1692056c4df0159028639882d90f5d010e01680428127033406a80cf0142024a067c281030900e61208038819b1bbc1f188bd0ddd02c620e85670615010605883a50081031e052805507a102b628186b9015a00d2036c8b90f55010605283d0806b00d428b403f84ee092c01f402d850e0b7c4908041011200b4060806c818b01542a2405785661dc200dc057003501de02b807680df015c03740c380ae1712060c15b007d02e615a877a816f015403d40a18dde00143a2409b8142026c05b40858172021405b40bf814a1ae205ec287012301542a4404d8aba0132005c00b012102ee231834e817311841a740b788be0d3a05ac41b069d02ce20c834e81630f6c1a740af87360d3a056c443069d02ae21f834e814b11041a740a1872a0d3a04dc423069d025e214834e812b0fac1a7405791721e9a029c1b9085a09a4136805700a5024e3a8896f0e95024641b8881095e10b420e83bf09b6078a047c2a3009d) (ReplayFast.packedGroup 4 0x15040028023021606bc23c88b101fa00340f7803900250036053840d027e12841ec878b02ee00340cf851f028e0c7434285ef0c42028c01285cb0062046c010400d81b2017c03c856700ba0182005c8010215002600088ba800b00044588801009d000645888b9001e008c002809911721bec02d800b03de0004007802312ea032c0048773011622e41ee88c10aae16c40a482390d9e1e2c3d780a102ee0124266806f0b8e18bc352892b00ee0be2004c00b1172000400780230ade0ba402c82490d2a1694489805b003e0034004802b074a0322004c2e90ade0022006c1ef0f6616c40a4801d00ce0e2c31780a9013a1fb433c88031032115c022823b11261b743cc840f0b72006a004c3dd0011002e45c800f0046001445c808b0022162c005856310020e941ee83d30162014a000c8b9001e006405b801100aa20dc000804100290006067800f002e006405b802d05d21dcc0f780230b160b9c0068001008e1354384400d801e008c06781ef002e006405b802d05da0ba43b98037015e015400282e7099602b401a80270b3e021404d800c805b004401640058df600143d5402b805600ea016c0db0095009e00880da80330a140484017802e02440078023003a01ec04a803d0dd9005e048800f004600740088017012a031c05285350b42)) (q (ReplayFast.packedGroup 3 0x43da809100121c642d580130566015c043886b0d4a19ec22b873111da093c1c040098012104409f85ab0aa215ec35586a50d522004300865d0ce6042c1ec80a700ca027c040806b08020084081843b00e60e4401480f28013104409f85ab0d9e239c34f86ab0d4a1aa431286ad0c021974339880102160f6449480a700ca01ac2978521026a040c0398391009a01c2003c54900aa001c41688c70f5d001e3fb86071162244c0d78479001200140118801118e1ecc043800d0e32001c15c80970ee6003c11c80a1099626a42c1856500c1003e00280230e320ae404381af116207bc05c896100ea010c017400d810e) (ReplayFast.packedGroup 1 0xa22c400082810046000c0474005918e20bc00087b5000e02442d588b10df60014011800903de01440054009800e001401188b10df6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1718816 : (runProg 6 (evenMask 217) (s1718816,get4 s1718816 0) p1718816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h36 h43 h58 h91 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1718816 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1145 7),Z2330,Z3458⟩,⟨(R u71 Z366 71),(R u124 (R u91 Z1427 91) 124),(R Z2566 u58 58),Z3783⟩,⟨(R Z675 u30 30),(R Z1655 u128 128),(R Z2830 u56 56),Z3951⟩,⟨Z887,(R u37 (R u7 Z1971 7) 37),(R (R Z3205 u122 122) u128 128),Z4069⟩⟩,⟨⟨(R u1 Z42 1),Z1199,Z2365,Z3569⟩,⟨Z446,Z1529,Z2651,Z3874⟩,⟨(R u7 Z722 7),(R Z1735 u36 36),(R u57 Z2921 57),Z3973⟩,⟨Z921,(R u57 Z2074 57),(R (R Z3258 u123 123) u128 128),Z4099⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1265 91) 121),(R u107 Z2414 107),Z3647⟩,⟨Z487,Z1546,(R u37 Z2710 37),Z3902⟩,⟨Z772,Z1870,(R u57 Z3010 57),Z3999⟩,⟨Z1023,(R Z2164 u122 122),Z3325,Z4121⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1337 u122 122),(R Z2484 u128 128),Z3715⟩,⟨(R Z572 u28 28),(R u91 Z1585 91),Z2788,Z3929⟩,⟨(R u65 Z847 65),(R u37 Z1908 37),(R u57 Z3124 57),Z4023⟩,⟨(R Z1102 u30 30),(R u124 (R u107 Z2257 107) 124),Z3390,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z1163 71),Z2340,Z3515⟩,⟨Z386,(R u124 Z1435 124),(R Z2591 u122 122),Z3816⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),(R u120 Z2886 120),Z3958⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),(R (R Z3210 u122 122) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1217 120),Z2369,Z3610⟩,⟨Z454,Z1533,(R u120 Z2680 120),Z3878⟩,⟨(R u71 Z739 71),Z1755,(R u57 Z2925 57),Z3980⟩,⟨(R u91 Z952 91),(R u121 Z2100 121),(R Z3263 u123 123),(R Z4104 u36 36)⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1274 91) 121),Z2432,Z3666⟩,⟨Z494,Z1555,(R u101 Z2742 101),Z3910⟩,⟨Z777,(R u101 Z1890 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4004⟩,⟨(R Z1046 u5 5),(R Z2169 u122 122),Z3335,Z4129⟩⟩,⟨⟨(R u71 Z327 71),(R u91 Z1370 91),(R u57 Z2493 57),Z3756⟩,⟨Z599,(R u91 Z1592 91),(R u120 Z2793 120),Z3938⟩,⟨Z864,(R u37 Z1912 37),(R u121 Z3138 121),Z4028⟩,⟨Z1109,(R u124 Z2266 124),Z3425,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1171 71),Z2345,Z3534⟩,⟨(R u1 Z404 1),(R Z1470 u30 30),Z2616,Z3830⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R u120 Z2898 120),Z3962⟩,⟨Z904,(R (R Z2034 u36 36) u56 56),Z3230,Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1227 120),Z2374,Z3616⟩,⟨Z459,Z1537,(R u124 Z2687 124),Z3882⟩,⟨(R u71 Z749 71),Z1761,(R (R u57 Z2929 57) u58 58),(R Z3987 u36 36)⟩,⟨Z973,Z2128,Z3280,(R Z4109 u36 36)⟩⟩,⟨⟨Z261,(R u121 Z1280 121),Z2442,Z3690⟩,⟨(R u107 (R u91 Z535 91) 107),Z1563,Z2762,(R Z3916 u36 36)⟩,⟨Z799,(R u101 Z1896 101),(R u57 Z3106 57),Z4008⟩,⟨Z1058,(R (R u107 Z2217 107) u123 123),Z3372,Z4135⟩⟩,⟨⟨Z334,(R (R u91 Z1389 91) u123 123),(R u121 Z2519 121),Z3760⟩,⟨(R Z621 u5 5),Z1606,Z2797,Z3942⟩,⟨Z875,(R u101 Z1934 101),(R u121 Z3149 121),Z4052⟩,⟨Z1117,(R u37 Z2291 37),Z3434,Z1117⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1187,Z2356,Z3563⟩,⟨Z436,Z1496,(R Z2642 u123 123),Z3861⟩,⟨(R u7 Z714 7),Z1712,(R (R u120 Z2910 120) u128 128),(R Z3968 u36 36)⟩,⟨Z911,(R u120 Z2054 120),Z3234,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1242 57),Z2385,Z3620⟩,⟨Z478,Z1542,(R u124 Z2693 124),Z3897⟩,⟨Z764,Z1814,(R u121 Z2942 121),Z3993⟩,⟨(R Z996 u28 28),(R Z2143 u58 58),Z3321,Z4115⟩⟩,⟨⟨Z285,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2459,Z3701⟩,⟨(R Z567 u28 28),(R u91 Z1580 91),(R Z2777 u56 56),Z3925⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R u57 Z3116 57),Z4015⟩,⟨Z1076,Z2236,Z3384,Z4148⟩⟩,⟨⟨(R u7 Z344 7),(R (R u91 Z1393 91) u123 123),Z2541,Z3776⟩,⟨Z635,(R (R Z1629 u28 28) u30 30),Z2806,Z3947⟩,⟨Z880,(R u101 Z1939 101),(R (R Z3180 u30 30) u58 58),Z4058⟩,⟨Z1128,(R u101 Z2311 101),Z3446,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1146 7),Z2332,Z3488⟩,⟨(R u71 Z368 71),(R u124 (R u91 Z1429 91) 124),Z2580,Z3784⟩,⟨(R Z678 u30 30),(R Z1657 u128 128),(R u120 Z2834 120),Z3953⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R (R Z3206 u122 122) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z45 1),(R Z1205 u56 56),Z2366,Z3570⟩,⟨Z450,Z1530,(R u120 Z2674 120),Z3875⟩,⟨(R u7 Z723 7),Z1749,(R u57 Z2922 57),Z3974⟩,⟨Z924,(R Z2086 u43 43),(R (R Z3259 u123 123) u128 128),Z4100⟩⟩,⟨⟨Z155,(R u121 Z1268 121),Z2418,Z3661⟩,⟨Z488,Z1547,(R u37 Z2716 37),Z3903⟩,⟨Z774,(R u37 Z1876 37),(R u124 Z3098 124),Z4001⟩,⟨Z1025,(R Z2166 u122 122),Z3327,Z4122⟩⟩,⟨⟨(R u71 Z320 71),(R Z1338 u122 122),(R Z2486 u128 128),Z3733⟩,⟨Z578,(R u91 Z1586 91),(R u120 Z2790 120),Z3930⟩,⟨(R u65 Z849 65),(R u37 Z1909 37),(R u121 Z3132 121),Z4024⟩,⟨Z1103,(R u124 (R u107 Z2259 107) 124),Z3395,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2341,Z3524⟩,⟨(R u1 Z395 1),(R u124 Z1436 124),(R Z2593 u122 122),Z3817⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),(R u120 Z2891 120),Z3959⟩,⟨Z899,(R u101 (R u71 Z1999 71) 101),Z3211,(R Z4079 u36 36)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1221 120),Z2371,Z3613⟩,⟨Z455,Z1534,(R u124 Z2681 124),Z3879⟩,⟨(R u71 Z740 71),Z1756,(R u57 Z2926 57),Z3981⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2106 107) 121),Z3267,(R Z4105 u36 36)⟩⟩,⟨⟨Z188,(R u121 (R u91 Z1276 91) 121),Z2435,Z3668⟩,⟨(R (R Z519 u27 27) u43 43),Z1556,Z2753,Z3913⟩,⟨Z778,(R u101 Z1891 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z4005 u36 36)⟩,⟨(R Z1048 u5 5),(R u107 Z2200 107),Z3337,Z4131⟩⟩,⟨⟨(R u71 Z328 71),(R u91 Z1372 91),(R u57 Z2499 57),Z3757⟩,⟨Z602,(R u91 Z1597 91),(R u120 Z2794 120),Z3939⟩,⟨Z866,(R u37 Z1913 37),(R u121 Z3142 121),Z4029⟩,⟨Z1111,(R u124 Z2268 124),Z3427,Z1111⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),Z2346,Z3540⟩,⟨Z410,(R Z1471 u30 30),Z2618,Z3833⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2906 120) u128 128),Z3964⟩,⟨Z907,(R u120 Z2049 120),Z3231,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1228 120),Z2375,Z3617⟩,⟨Z460,Z1538,(R u124 Z2688 124),Z3884⟩,⟨Z758,Z1763,(R u121 Z2939 121),Z3989⟩,⟨Z976,(R Z2138 u58 58),Z3317,(R Z4112 u36 36)⟩⟩,⟨⟨(R Z269 u5 5),Z1288,Z2456,Z3691⟩,⟨(R u107 (R u91 Z538 91) 107),Z1568,Z2770,Z3920⟩,⟨Z805,(R u101 Z1898 101),(R u57 Z3110 57),Z4010⟩,⟨(R Z1072 u69 69),(R (R u107 Z2220 107) u123 123),Z3373,Z4138⟩⟩,⟨⟨(R u7 Z338 7),(R (R u91 Z1390 91) u123 123),(R u121 Z2523 121),Z3762⟩,⟨(R Z625 u5 5),Z1615,Z2798,Z3944⟩,⟨Z877,(R u101 Z1936 101),(R u121 Z3150 121),(R Z4053 u36 36)⟩,⟨Z1123,Z2299,Z3437,Z1123⟩⟩⟩,⟨⟨⟨Z35,Z1193,Z2358,Z3564⟩,⟨Z440,Z1497,(R Z2644 u123 123),Z3866⟩,⟨(R u7 Z716 7),Z1729,(R (R u120 Z2911 120) u128 128),Z3969⟩,⟨Z913,(R u120 Z2057 120),Z3235,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1244 57),Z2392,Z3632⟩,⟨Z483,Z1543,Z2700,Z3898⟩,⟨Z768,Z1849,(R u121 Z2943 121),Z3994⟩,⟨Z1001,Z2144,Z3322,Z4118⟩⟩,⟨⟨Z287,(R (R Z1312 u28 28) u58 58),Z2460,Z3708⟩,⟨(R Z569 u28 28),Z1581,(R u120 Z2780 120),Z3926⟩,⟨(R u65 Z840 65),Z1905,(R u57 Z3117 57),Z4018⟩,⟨Z1080,(R u107 Z2250 107),Z3385,Z4151⟩⟩,⟨⟨Z360,(R u91 Z1421 91),Z2554,Z3778⟩,⟨(R Z647 u69 69),(R Z1631 u28 28),Z2817,(R Z3948 u36 36)⟩,⟨Z881,(R u101 Z1940 101),(R (R Z3181 u30 30) u58 58),Z4059⟩,⟨(R u7 Z1135 7),(R u101 Z2316 101),Z3449,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1151,Z2335,Z3510⟩,⟨(R u71 Z369 71),(R u124 (R u91 Z1430 91) 124),(R Z2588 u122 122),Z3786⟩,⟨Z682,(R Z1658 u128 128),(R u120 Z2837 120),Z3954⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),(R (R Z3207 u122 122) u128 128),Z4073⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1212 120),Z2367,Z3589⟩,⟨Z452,Z1531,(R u124 Z2675 124),Z3876⟩,⟨(R u7 Z725 7),Z1752,(R u57 Z2923 57),Z3975⟩,⟨(R u91 Z945 91),(R u121 (R u107 Z2093 107) 121),(R (R Z3260 u123 123) u128 128),Z4102⟩⟩,⟨⟨Z158,(R u121 Z1270 121),(R u107 Z2420 107),Z3663⟩,⟨Z490,Z1551,(R u101 Z2729 101),Z3904⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4002⟩,⟨Z1028,(R Z2167 u122 122),Z3328,Z4123⟩⟩,⟨⟨(R u71 Z321 71),(R Z1339 u122 122),(R Z2487 u128 128),Z3746⟩,⟨Z585,(R u91 Z1590 91),(R u120 Z2791 120),Z3935⟩,⟨(R u65 Z856 65),(R u37 Z1910 37),(R u121 Z3136 121),Z4025⟩,⟨Z1106,(R u124 Z2261 124),Z3408,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),Z2342,Z3530⟩,⟨(R u1 Z398 1),(R u124 Z1438 124),Z2594,Z3818⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),(R u120 Z2892 120),Z3960⟩,⟨Z901,(R u101 (R u71 Z2000 71) 101),Z3220,(R Z4080 u36 36)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1223 120),Z2372,Z3614⟩,⟨Z456,Z1535,(R u124 Z2682 124),Z3880⟩,⟨(R u71 Z745 71),Z1757,(R u57 Z2927 57),Z3984⟩,⟨Z966,(R u121 Z2109 121),Z3268,(R Z4107 u36 36)⟩⟩,⟨⟨Z191,(R u121 (R u91 Z1277 91) 121),Z2436,Z3670⟩,⟨(R u91 Z522 91),Z1557,Z2758,Z3914⟩,⟨Z787,(R u101 Z1892 101),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4006⟩,⟨Z1051,(R u107 Z2201 107),Z3339,Z4133⟩⟩,⟨⟨(R u71 Z332 71),(R u91 Z1373 91),(R u57 Z2503 57),Z3758⟩,⟨Z605,(R u91 Z1598 91),(R u120 Z2795 120),Z3940⟩,⟨Z869,(R u101 Z1932 101),(R u121 Z3143 121),Z4032⟩,⟨Z1113,(R u124 Z2269 124),Z3430,Z1113⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1174 71),Z2348,Z3545⟩,⟨(R u65 Z415 65),Z1494,Z2627,Z3841⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2907 120) u128 128),Z3966⟩,⟨Z908,(R u120 Z2051 120),Z3232,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1229,Z2379,Z3618⟩,⟨Z472,Z1539,(R u124 (R u120 Z2690 120) 124),Z3895⟩,⟨Z759,(R (R Z1787 u36 36) u43 43),(R u121 Z2940 121),Z3990⟩,⟨Z982,(R Z2140 u58 58),Z3318,(R Z4113 u36 36)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1309 u28 28) u30 30),Z2457,Z3692⟩,⟨Z546,Z1569,Z2771,Z3921⟩,⟨Z807,(R u101 Z1899 101),(R u57 Z3111 57),Z4011⟩,⟨(R Z1073 u69 69),(R (R u107 Z2221 107) u123 123),Z3375,Z4139⟩⟩,⟨⟨(R u7 Z340 7),(R (R u91 Z1391 91) u123 123),(R u121 Z2532 121),Z3763⟩,⟨Z628,(R (R Z1627 u28 28) u30 30),Z2799,Z3945⟩,⟨Z878,(R u101 Z1937 101),Z3158,Z4055⟩,⟨Z1125,(R u101 Z2304 101),Z3439,Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,Z2361,Z3566⟩,⟨Z443,Z1498,(R Z2645 u123 123),Z3868⟩,⟨(R u7 Z719 7),Z1732,(R u57 Z2919 57),Z3970⟩,⟨Z914,Z2059,Z3236,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1245 57),(R Z2404 u43 43),Z3642⟩,⟨Z484,Z1544,(R u37 Z2703 37),Z3900⟩,⟨Z770,Z1865,(R u121 Z2944 121),Z3997⟩,⟨Z1018,Z2152,Z3323,Z4119⟩⟩,⟨⟨Z288,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2461,Z3710⟩,⟨(R Z570 u28 28),Z1582,(R u120 Z2781 120),Z3927⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u57 Z3118 57),Z4021⟩,⟨Z1088,(R u124 (R u107 Z2252 107) 124),Z3386,Z4152⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1423 91),(R Z2563 u58 58),Z3780⟩,⟨Z652,(R (R Z1632 u28 28) u30 30),Z2821,Z3949⟩,⟨Z882,Z1957,(R (R Z3183 u30 30) u58 58),Z4066⟩,⟨(R u7 Z1137 7),(R u101 Z2317 101),Z3452,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1161 71),Z2339,Z3512⟩,⟨(R u71 Z370 71),(R u124 Z1433 124),(R Z2589 u122 122),Z3789⟩,⟨Z688,Z1659,(R u120 Z2841 120),Z3955⟩,⟨Z895,(R u101 (R u71 Z1988 71) 101),(R Z3209 u122 122),Z4074⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1215 120),Z2368,Z3591⟩,⟨Z453,Z1532,(R u124 (R u120 Z2678 120) 124),Z3877⟩,⟨(R u71 Z736 71),Z1753,(R u57 Z2924 57),Z3978⟩,⟨(R u91 Z948 91),(R u121 Z2096 121),(R (R Z3262 u123 123) u128 128),(R Z4103 u36 36)⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1271 121),(R u107 Z2427 107),Z3665⟩,⟨Z493,Z1553,(R u101 Z2738 101),Z3908⟩,⟨Z776,(R u101 Z1889 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4003⟩,⟨Z1032,(R Z2168 u122 122),Z3333,Z4128⟩⟩,⟨⟨(R u71 Z322 71),(R Z1340 u122 122),(R u57 Z2490 57),Z3753⟩,⟨Z589,(R u91 Z1591 91),(R u120 Z2792 120),Z3936⟩,⟨Z859,(R u37 Z1911 37),(R u121 Z3137 121),Z4027⟩,⟨Z1107,(R u124 Z2263 124),Z3424,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1169 71),Z2343,Z3531⟩,⟨(R u1 Z402 1),(R Z1469 u30 30),Z2615,Z3823⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),(R u120 Z2897 120),Z3961⟩,⟨Z902,Z2011,Z3228,Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1224 120),Z2373,Z3615⟩,⟨Z457,Z1536,(R u124 (R u120 Z2684 120) 124),Z3881⟩,⟨(R u71 Z746 71),Z1758,(R u57 Z2928 57),Z3986⟩,⟨Z970,Z2117,Z3274,(R Z4108 u36 36)⟩⟩,⟨⟨Z247,(R u121 Z1279 121),Z2437,Z3689⟩,⟨(R u107 (R u91 Z529 91) 107),Z1562,Z2760,(R Z3915 u36 36)⟩,⟨Z798,(R u101 Z1895 101),Z3105,Z4007⟩,⟨Z1054,(R u107 Z2203 107),Z3353,Z4134⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u91 Z1388 91),(R u121 Z2516 121),Z3759⟩,⟨(R Z620 u5 5),Z1603,Z2796,Z3941⟩,⟨Z873,(R u101 Z1933 101),(R u121 Z3144 121),Z4033⟩,⟨Z1115,(R u37 Z2285 37),Z3433,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,Z2353,Z3550⟩,⟨(R u65 Z418 65),Z1495,(R Z2641 u123 123),Z3854⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2909 120) u128 128),Z3967⟩,⟨Z909,(R u120 Z2053 120),Z3233,Z4090⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1235,Z2382,Z3619⟩,⟨Z473,Z1541,(R u124 (R u120 Z2691 120) 124),Z3896⟩,⟨Z761,(R u107 Z1799 107),(R u121 Z2941 121),Z3992⟩,⟨(R Z992 u28 28),(R Z2141 u58 58),Z3319,Z4114⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2458,Z3696⟩,⟨Z559,(R Z1579 u27 27),(R Z2776 u56 56),Z3922⟩,⟨Z809,(R u101 Z1901 101),(R u57 Z3112 57),Z4012⟩,⟨(R Z1075 u69 69),Z2223,Z3382,Z4147⟩⟩,⟨⟨(R u7 Z341 7),(R (R u91 Z1392 91) u123 123),Z2537,Z3764⟩,⟨Z631,(R (R Z1628 u28 28) u30 30),Z2804,Z3946⟩,⟨Z879,(R u101 Z1938 101),(R Z3179 u58 58),Z4056⟩,⟨Z1126,(R u101 Z2310 101),Z3443,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1196,Z2362,Z3568⟩,⟨Z444,Z1499,Z2647,Z3873⟩,⟨(R u7 Z720 7),(R Z1734 u36 36),(R u57 Z2920 57),Z3971⟩,⟨Z917,(R u57 Z2070 57),Z3257,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1254 57),Z2411,Z3645⟩,⟨Z485,Z1545,(R u37 Z2706 37),Z3901⟩,⟨Z771,Z1869,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3998⟩,⟨Z1022,Z2154,Z3324,Z4120⟩⟩,⟨⟨Z293,(R Z1336 u122 122),(R Z2482 u128 128),Z3713⟩,⟨(R Z571 u28 28),(R u91 Z1584 91),(R u120 Z2783 120),Z3928⟩,⟨(R u65 Z845 65),(R u37 Z1907 37),(R u57 Z3123 57),(R Z4022 u36 36)⟩,⟨(R Z1098 u30 30),(R u124 (R u107 Z2255 107) 124),Z3388,Z4153⟩⟩,⟨⟨(R u71 Z365 71),(R u124 (R u91 Z1424 91) 124),(R Z2565 u58 58),Z3782⟩,⟨Z663,(R Z1654 u128 128),Z2824,Z3950⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R (R Z3184 u30 30) u58 58),(R Z4067 u36 36)⟩,⟨(R u7 Z1139 7),Z2329,Z3456,(R u7 Z1139 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1718816 ok1718816)
