import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 12396716465226540220432) (lf 1728691)) (node (node (lf 927837191354318982) (lf 126455917625396) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 68725718556749) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 131955623329876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220062870) (lf 108203214782563847118798886) (lf 3457325)) (node (lf 106113677861009) (lf 1859779) (lf 139104396091627) (lf 3424613))) (node (node (node (lf 78582687194285503361908741) (lf 16644243480) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331913224) (lf 8043744303020015894674) (lf 8389615723)) (node (node (lf 5570207763) (lf 105565599039546) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 122610245099679) (lf 3326217)) (node (node (lf 10404369013426501148690) (lf 138553766936676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953493677) (lf 132506789404901) (lf 3440955)) (node (lf 29139809902627) (lf 8412670172895966150788) (lf 7449960551) (lf 3441009))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 16711950551) (lf 208915598884956)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 6778806307) (lf 3277079)) (node (lf 6375858207) (lf 4362592311) (lf 16712081641) (lf 3195211)) (node (lf 99517145063587) (lf 1925325) (lf 13577312605488510992464) (lf 3539325))) (node (node (node (lf 24740957888517) (lf 11543371820) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 8255135771) (lf 1720442135247568958)) (node (node (lf 7822122132367603810436) (lf 16912449603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 169328347856916) (lf 59930162274341) (lf 3178785)) (node (lf 53330676293663) (lf 1581121) (lf 68727060930667) (lf 3490133)) (node (lf 1368103) (lf 15906611405) (lf 1007715) (lf 12885426183)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 16174948497) (lf 974903)) (node (node (lf 3288473609) (lf 12214362166) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 139103053766869) (lf 3285391)) (node (node (lf 10330320810210796666888) (lf 15302574180) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104749883086422042) (lf 9076870068535266394310) (lf 3178801)) (node (lf 8265006124671624773784) (lf 55530505150469) (lf 132507057823917) (lf 3359079))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 1531274456545771540) (lf 1007707)) (node (node (lf 10134659219) (lf 14362820666) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 53332689952801) (lf 3326221)) (node (node (lf 10478164982626875818004) (lf 138554572243056) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16980123821) (lf 136905372803303) (lf 3375425)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 132507192090855) (lf 3391859))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318601250) (lf 16711868569) (lf 141304224768237)) (node (node (lf 46732801155093) (lf 16644571200) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 15772459235) (lf 3424537)) (node (lf 12819112095) (lf 34638576148511) (lf 1925227) (lf 3342667)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 3441023))) (node (node (node (lf 9887797121271134814221) (lf 123156845821996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7449468971) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 17044108140563) (lf 1753167) (lf 17044108140563) (lf 17044108140563)) (lf 99517749035156) (lf 13134568224772871192612) (lf 3178789)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 68726792478765) (lf 3244383)) (node (lf 56628003282983) (lf 647239) (lf 811059) (lf 14227767303)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 57727649128487) (lf 6107603027) (lf 16712130743)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 121510330736797) (lf 3424517)) (node (node (lf 1261025489527668744) (lf 16913186940) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953542813) (lf 9076870068535266164902) (lf 3473717)) (node (lf 2886000675) (lf 14295867589) (lf 139104127590573) (lf 3441003))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 990909030104334484) (lf 16980599019)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 1585320401457250336) (lf 3260687)) (node (lf 2214846487) (lf 16980025501) (lf 136904835915945) (lf 3506497)) (node (lf 29139809902597) (lf 1630345) (lf 1974385) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 26941055131685) (lf 2040033) (lf 17249050845)) (node (node (lf 46732801122309) (lf 1753155) (lf 46732801122309) (lf 46732801122309)) (lf 12550856883) (lf 1876069) (lf 3195163)) (node (lf 12819095703) (lf 4228309039) (lf 109412288176133265261609002) (lf 3293521)) (node (lf 125906229469349) (lf 5436448781) (lf 9445818464107210014928) (lf 10470088732))) (node (node (node (lf 253969) (lf 16644407340) (lf 253969) (lf 253969)) (lf 91277957943850287122169894) (lf 51133398294557) (lf 141304224555201)) (node (node (lf 10256524826167014998022) (lf 16107823216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11437512784544503578646) (lf 1062977070778040484) (lf 3424553)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 68727060930637) (lf 3342687)) (node (lf 56628540203047) (lf 1695943) (lf 2023651) (lf 15033171975)))) (node (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929636) (lf 14698586323) (lf 17249018089)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 6510338139) (lf 3514795)) (node (node (lf 50031738724379) (lf 16644833376) (lf 50031738724379) (lf 50031738724379)) (lf 16980074677) (lf 57731273498665) (lf 3408183)) (node (lf 11476983971) (lf 14295801989) (lf 7584211051) (lf 3260783))) (node (node (node (lf 319495) (lf 14362574876) (lf 319495) (lf 319495)) (lf 25841543503907) (lf 15101255893) (lf 1135045110511911098)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 9445746397716005126304) (lf 3358995)) (node (lf 4228112411) (lf 35738356244535) (lf 132506789388457) (lf 3227973)) (node (lf 55528894341157) (lf 745549) (lf 62129856913457) (lf 3416479))) (node (node (node (lf 11342651529) (lf 100067101294636) (lf 11342651529) (lf 11342651529)) (lf 11068532857727317475340) (lf 1794139) (lf 7449862207)) (node (node (lf 99516071190661) (lf 16107044931) (lf 99516071190661) (lf 99516071190661)) (lf 6863008549520194945170) (lf 55531981545509) (lf 3490077)) (node (lf 35736342749213) (lf 106115691372719) (lf 16846282987) (lf 3342675)) (node (lf 125906229436549) (lf 14027432133) (lf 1007735) (lf 12214255623))) (node (node (node (lf 1433745) (lf 13893009460) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 53332555767837) (lf 141303419248833)) (node (node (lf 118209782161559) (lf 14363033684) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 1892455) (lf 3244331)) (node (lf 106113677910173) (lf 811075) (lf 68726792429613) (lf 3490145)) (node (lf 127004935774371) (lf 62128917192781) (lf 2056403) (lf 2031623))))) (node (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 16644472884) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 51132995575837) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 16644735060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584834533905444192282) (lf 108203214755541699262988326) (lf 3522861)) (node (lf 123708011454617) (lf 1613893) (lf 139104127639781) (lf 3457381))) (node (node (node (lf 9463472261) (lf 138548666662936) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 1744981) (lf 8389615707)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1008928926708908190) (lf 3178765)) (node (node (lf 120407194820755) (lf 16644882534) (lf 120407194820755) (lf 120407194820755)) (lf 12953493661) (lf 136904835916005) (lf 3522875)) (node (lf 55528088969251) (lf 1630279) (lf 7449960495) (lf 3457393))) (node (node (node (lf 1630343) (lf 16644276252) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 15101255833) (lf 1711436586065690716)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 7181492323) (lf 3326231)) (node (lf 86441664369572614550798358) (lf 4362592303) (lf 136905372803241) (lf 3244363)) (node (lf 125905424130211) (lf 1794243) (lf 13577312605488510992432) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 13892943916) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 104576584825608357357961242) (lf 1720439936224313406)) (node (node (lf 7822230220957885309074) (lf 16913031292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3359011)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 62129722712109) (lf 3539285)) (node (lf 30239321546787) (lf 15906480269) (lf 1007699) (lf 12886007872)))) (node (node (node (node (lf 1597573) (lf 102264782405656) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 132506252353681) (lf 7986798647)) (node (node (lf 5435957257) (lf 13087719478) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 139103322218709) (lf 3293443)) (node (node (lf 1261025489527685140) (lf 15436791910) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9224227823600260169882) (lf 9076870068535266394278) (lf 3375413)) (node (lf 8265006124671490523280) (lf 55531042021381) (lf 139104396091597) (lf 3457383))) (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (lf 128104984289447) (lf 1531270608053633044) (lf 1007675)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 1585320401457348688) (lf 3162383)) (node (node (lf 10478164982626875768844) (lf 16913465468) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980123805) (lf 16175145191) (lf 3408193)) (node (lf 29140078370853) (lf 1630405) (lf 132507192058031) (lf 3539315))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 837765199746654370) (lf 1843413) (lf 17249050875)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 15369789603) (lf 3473689)) (node (lf 14966595743) (lf 4228341815) (lf 7449976939) (lf 3178833)) (node (lf 95119098552453) (lf 5436448837) (lf 132507192107217) (lf 3539327))) (node (node (node (lf 9887797121271134789636) (lf 125355869110316) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243495) (lf 68725987057755) (lf 141304224751809)) (node (node (lf 30238247673875) (lf 1753295) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 13134568226422339960868) (lf 3211559)) (node (lf 53328528777233) (lf 175926222913568) (lf 68727060930661) (lf 3277151)) (node (lf 56628540153895) (lf 778319) (lf 679987) (lf 14228185172)))) (node (node (node (node (lf 1597603) (lf 10201194520) (lf 1597603) (lf 1597603)) (lf 57727112241161) (lf 5704933395) (lf 16577781975)) (node (node (lf 82209907429036952849055752) (lf 14362787894) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 139103053717661) (lf 3449251)) (node (node (lf 10268876937) (lf 125359358771296) (lf 10268876937) (lf 10268876937)) (lf 16980123835) (lf 9076870067985174806694) (lf 3506485)) (node (lf 87650737709102135901454371) (lf 15369609413) (lf 9298240007368015970476) (lf 3457387))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044928033423917192) (lf 14430036119) (lf 16980599003)) (node (node (lf 15944596496403) (lf 16644522042) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 1585320401323032608) (lf 3293455)) (node (lf 4228128799) (lf 16979959965) (lf 15638257833) (lf 3522881)) (node (lf 55528894308389) (lf 1712325) (lf 62129856946281) (lf 3219847))) (node (node (node (lf 11342520453) (lf 131952670539816) (lf 11342520453) (lf 11342520453)) (lf 59926403964941) (lf 1843353) (lf 16980484317)) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (lf 12282388643) (lf 57731139264581) (lf 3244315)) (node (lf 14966579351) (lf 4228309023) (lf 16040960235) (lf 3342673)) (node (lf 125905424130181) (lf 6241755205) (lf 9445818464107210014896) (lf 11543085063))) (node (node (node (lf 385041) (lf 138550008840236) (lf 385041) (lf 385041)) (lf 12819243183) (lf 68725718605853) (lf 141303956250849)) (node (node (lf 10256632915856606773254) (lf 2031695) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437512780695877238806) (lf 1044961022799544484) (lf 3457321)) (node (lf 53330676293657) (lf 565315) (lf 68727060930605) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 1827023) (lf 2023635) (lf 15301927012)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 89464347790445215167578120) (lf 14698602707) (lf 140754200477928)) (node (node (lf 1204243) (lf 131953610063926) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 6510338079) (lf 3547567)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 12550774941) (lf 62129454243881) (lf 3424567)) (node (lf 8338730055520019054755) (lf 15369543813) (lf 7584211047) (lf 3285391))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 32438747504683) (lf 1761493) (lf 2072701)) (node (node (lf 46731190509587) (lf 12885549120) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 1859683) (lf 3490067)) (node (lf 6375596059) (lf 35738356244511) (lf 16712016101) (lf 3211591)) (node (lf 55528357404677) (lf 876621) (lf 62129856716849) (lf 3441021))) (node (node (node (lf 6198790635083801870468) (lf 102266124582956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11068532859376786243596) (lf 6376104027) (lf 1720442135784570974)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 59930430971973) (lf 3522845)) (node (lf 53328528793629) (lf 106115691372703) (lf 9224444023324234498218) (lf 3375445)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 974947) (lf 12214919222))) (node (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 68725987057741) (lf 1157563658807279808)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161190) (lf 61029808365607) (lf 3309867)) (node (lf 106113677910169) (lf 1614019) (lf 59930162339885) (lf 3514795)) (node (lf 100617059377319) (lf 62127843418129) (lf 2056371) (lf 2031751))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 16174948557) (lf 2023543)) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (lf 62125695688749) (lf 68725718556701) (lf 3252619)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 11585104751532957909034) (lf 108203214782563847118569510) (lf 3359023)) (node (lf 123708011454609) (lf 55531042086981) (lf 139104396091621) (lf 3506533))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 51132995624981) (lf 8389615675)) (node (node (lf 5570224147) (lf 13893058618) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 1843297) (lf 3195149)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 16980123829) (lf 15638257893) (lf 3277119)) (node (lf 29140078338083) (lf 1468216364241534982) (lf 7449927727) (lf 3482023))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 2040023) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 126456722931776) (lf 29138736029701) (lf 29138736029701)) (lf 3691405347) (lf 6913024035) (lf 3375385)) (node (lf 10805829787) (lf 4362592287) (lf 16175145129) (lf 3260747)) (node (lf 125905692565667) (lf 1925315) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 9887797112474236461060) (lf 116559775957036) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 9224371956933029675162) (lf 14093861976347205419070)) (node (node (lf 7822230220957885309060) (lf 14227767375) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3391779)) (node (lf 35736342732825) (lf 175926223028272) (lf 68726792478821) (lf 3359067)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 1007667) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 8855446076609906966672) (lf 16712130791)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 26941055115281) (lf 139103322218701) (lf 3326211)) (node (node (lf 1261021641035644936) (lf 16107880560) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953542837) (lf 8781695141208057757862) (lf 3391797)) (node (lf 1335331) (lf 11953868503918561476612) (lf 139104396091565) (lf 3178857))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 12544200348022960848916) (lf 8255266875)) (node (node (lf 14161207443) (lf 125356808634426) (lf 14161207443) (lf 14161207443)) (lf 106114751733905) (lf 12986944728738600452128) (lf 3211535)) (node (lf 10537312397) (lf 12148121757) (lf 132506789404841) (lf 3440961)) (node (lf 24741763391493) (lf 1712327) (lf 1080995317913600174) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 14362673192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944578930204834) (lf 2040021) (lf 16980599021)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 15772475619) (lf 3490073)) (node (lf 10671579287) (lf 4228341807) (lf 7315742819) (lf 3211601)) (node (lf 125905692598437) (lf 6241787981) (lf 132507192107185) (lf 10200743943))) (node (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468967) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 30238650343447) (lf 15033172047) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 130307766132901) (lf 3227943)) (node (lf 53330676293661) (lf 17248559295) (lf 62129722662989) (lf 3293535)) (node (lf 30239724199971) (lf 909391) (lf 13651140118577370775602) (lf 1753095)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 12470404363979179180050) (lf 16577781943)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 62125695672337) (lf 8265136760400524181660) (lf 3457285)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 12550840493) (lf 1908841) (lf 3522869)) (node (lf 11208532131) (lf 13758931077) (lf 1957999) (lf 3309933))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 1044931881915957384) (lf 118211661586583) (lf 16980598971)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 17248821469) (lf 3326223)) (node (lf 6375612447) (lf 1135009372759752860) (lf 136905372803301) (lf 3547567)) (node (lf 55528088969221) (lf 1908945) (lf 62129856946225) (lf 3375485))) (node (node (node (lf 10268844169) (lf 16644374568) (lf 10268844169) (lf 10268844169)) (lf 26941055082509) (lf 2039961) (lf 1153060609606910172)) (node (node (lf 99516339626131) (lf 15301640259) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 59930162520133) (lf 3277083)) (node (lf 1318945) (lf 96111964126363120197550110) (lf 15906726115) (lf 3227987)) (node (lf 125906229502117) (lf 5167947789) (lf 9445818464106941382832) (lf 11543830572))) (node (node (node (lf 9961593105864873607174) (lf 100067638165556) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 53332555767885) (lf 141303956250817)) (node (node (lf 100615582834835) (lf 2031823) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 1062975421309026468) (lf 3522857)) (node (lf 53330676293649) (lf 581699) (lf 62129722466349) (lf 3408225)) (node (lf 88859811120685952352403462) (lf 1958095) (lf 2023603) (lf 16107044871)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 10920940888539839889416) (lf 14430134419) (lf 2056315)) (node (node (lf 1543675923) (lf 16644489270) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 12913153249393756454942) (lf 3178761)) (node (node (lf 10404368998033204142098) (lf 131956697071716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980074669) (lf 62129454227497) (lf 3522871)) (node (lf 1351717) (lf 125908377247941) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (lf 58827026571307) (lf 16711868629) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 6913040483) (lf 3211543)) (node (lf 4228112407) (lf 4362592315) (lf 136904835899561) (lf 3342663)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 62129722499121) (lf 3473789))) (node (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (lf 11611185293) (lf 6241869907) (lf 1720442135784570942)) (node (node (lf 117110136283269) (lf 2031683) (lf 117110136283269) (lf 117110136283269)) (lf 1387137825643986964) (lf 59930430971941) (lf 3440927)) (node (lf 35736342749209) (lf 105015911309487) (lf 1941613) (lf 3391829)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 974931) (lf 12482723847))) (node (node (node (lf 1433735) (lf 14362771508) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 53332555702301) (lf 3162371)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220161174) (lf 65428391780391) (lf 3391789)) (node (lf 123708011454623) (lf 1630403) (lf 68726792233005) (lf 3375461)) (node (lf 127005338443943) (lf 62128917192721) (lf 1859795) (lf 16912449543))))) (node (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 132506252353741) (lf 974951)) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 35737416622121) (lf 139103322218715) (lf 3260675)) (node (node (lf 10330320810210796666888) (lf 15034138720) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957909018) (lf 131407143526599) (lf 3408175)) (node (lf 8264866511433774596240) (lf 46734412128261) (lf 132507057823949) (lf 3539301))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 1531274456545771588) (lf 1007723)) (node (node (lf 82814444134824463330082835) (lf 116560715481146) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 53332690051153) (lf 3244301)) (node (node (lf 15944730714125) (lf 16644964464) (lf 15944730714125) (lf 15944730714125)) (lf 12953428125) (lf 128108608659625) (lf 3350935)) (node (lf 55528357404707) (lf 15503909063) (lf 110620845065368920025317422) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 94569274638376) (lf 13745036271621) (lf 13745036271621)) (lf 10994736874783114616866) (lf 1761433) (lf 208915598770268)) (node (node (lf 46730922074117) (lf 131954281152576) (lf 46730922074117) (lf 46730922074117)) (lf 3691405331) (lf 15504023779) (lf 3408153)) (node (lf 10805829783) (lf 34638576148527) (lf 16712016041) (lf 3293515)) (node (lf 125906229436579) (lf 1925339) (lf 13577312605488242360368) (lf 3408255))) (node (node (node (lf 9887797121270329483268) (lf 14362705964) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243499) (lf 1810525) (lf 141304224751857)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 169328347742228) (lf 13134550210374361710628) (lf 3457315)) (node (lf 53328528777241) (lf 175926223028256) (lf 59930565189677) (lf 3211615)) (node (lf 30239724216359) (lf 663631) (lf 811091) (lf 1695879)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 1728595) (lf 16712130775)) (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 62125695672361) (lf 139103053717709) (lf 3350935)) (node (node (lf 1261025489527685128) (lf 2031830) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953542829) (lf 9076843046387410583718) (lf 3424565)) (node (lf 2617548835) (lf 11953940561512599404548) (lf 139104127590605) (lf 3359083))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 1531274456545656852) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 1585320401457348640) (lf 3244303)) (node (lf 2214846491) (lf 16980025517) (lf 16712016103) (lf 3473729)) (node (lf 55528357437477) (lf 14027382921) (lf 1076488969238724782) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 1745049) (lf 17249050861)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 15504007331) (lf 3522841)) (node (lf 12819095707) (lf 4228341791) (lf 7449960491) (lf 3244369)) (node (lf 99517145063557) (lf 7315529805) (lf 141303419363505) (lf 10201653272))) (node (node (node (lf 918828892453707908) (lf 131952938975276) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 68725718605909) (lf 141304224686273)) (node (node (lf 30238650327059) (lf 15302516836) (lf 30238650327059) (lf 30238650327059)) (lf 11437512784544503578662) (lf 1062977070778040516) (lf 3309863)) (node (lf 35736342700049) (lf 141300197744817) (lf 62129722662957) (lf 3318163)) (node (lf 56628540137507) (lf 1712335) (lf 2056439) (lf 1753223)))) (node (node (node (node (lf 2483101701) (lf 14362542104) (lf 2483101701) (lf 2483101701)) (lf 57727649128457) (lf 14430150867) (lf 16577650871)) (node (node (lf 14027071633) (lf 125356540198966) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 1826911) (lf 3482023)) (node (node (lf 32437539397651) (lf 131956428636256) (lf 32437539397651) (lf 32437539397651)) (lf 12550840477) (lf 62129454243941) (lf 3359031)) (node (lf 12013838499) (lf 15369674949) (lf 62129856929895) (lf 3211631))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (lf 1044931881915941000) (lf 9076798001593970114710) (lf 16846250171)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 15101304993) (lf 3457297)) (node (lf 2080595991) (lf 1564735) (lf 16175145189) (lf 3178821)) (node (lf 29140078338053) (lf 1044949476048404616) (lf 62129856913489) (lf 3391869))) (node (node (node (lf 11342585993) (lf 138549740404776) (lf 11342585993) (lf 11342585993)) (lf 11068532859376786292772) (lf 1117015867253227672) (lf 7986733119)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 59930162520101) (lf 3391773)) (node (lf 18144022470681) (lf 106115691405495) (lf 15906726059) (lf 3277139)) (node (lf 125905692565637) (lf 7315628109) (lf 9445818463007429755056) (lf 12080701492))) (node (node (node (lf 1302673) (lf 13087703092) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 68725987057749) (lf 141303956119745)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 135801968320663) (lf 1062977070777794724) (lf 3195179)) (node (lf 87046200935750735069642768) (lf 680003) (lf 68726792429645) (lf 3440993)) (node (lf 100616656707747) (lf 1712209) (lf 2056419) (lf 16107233392)))) (node (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929608) (lf 14698569875) (lf 1024123)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 123710025195679) (lf 3227913)) (node (node (lf 10404369013426501156891) (lf 16644866148) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16980074653) (lf 1621357445551800420) (lf 3359035)) (node (lf 24741763391523) (lf 125908377182341) (lf 7584210991) (lf 3408241))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 1843415) (lf 208915598884972)) (node (node (lf 15944596496389) (lf 14362869824) (lf 15944596496389) (lf 15944596496389)) (lf 3557187619) (lf 7181475939) (lf 3227927)) (node (lf 6375596055) (lf 35738356211759) (lf 15638241449) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 1679555) (lf 62129454063665) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 6376087579) (lf 1720442135784439870)) (node (node (lf 6641530511650192507012) (lf 2031811) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 169328347856932) (lf 57731139018789) (lf 3522847)) (node (lf 53328528793625) (lf 864796144299262110) (lf 62129722712165) (lf 3424597)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 974899) (lf 12483354682))) (node (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 68725987057693) (lf 3187075)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 1107986125593821334) (lf 108203214782563847118798918) (lf 3440941)) (node (lf 106113677893777) (lf 1728707) (lf 110016382146554406048989228) (lf 3391845)) (node (lf 127005875314855) (lf 12396644407632502292496) (lf 1859763) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd4264440d8c2225d202dc03d00b50fbe1f7840c820700fc08142078082081a102c04104090826020820887e70fcc251442186fe10822d6c3f50b590ea61be83a88b5f0fd42d740ab807e02aa54aca550c8127de30987df874e1422358c6b100e91af600289f70d791c9624287de86ab1c941aa46818d020012549c051045d1c8e39a87228e3f1f1438f419b8996066a548c5e909c92a3e07e82fc8f4f0aa404046f78f8a1e9a341c11d000a1a0c36946d18f661b4437b811d0006091a546c61701fe0bf24d8c9b105c12a2e3208a8992b20b9a524ca490c811c3e387808105a200fc02082f88e1f229438746e180ea1aac3d886e08fbf033c3ef4a878c3e1902392c72500e91ac63cd86b0950b06cc4354a838576284a1d0c37b07412a0617186f3043129fe1fa83f10a2129f60fd82fa8317187c0c54a7b86b60d640404a798082010c2884a778576257a4d6c2ad135929d62ee84288a6f14dc2774a0380a6280a3efc18b05c11c3e3ef808083171c3c0c586408993131c26485ae94e70ac4538c057046929be15e82e494db1eec31e4a6b8c3e197a33ec7b10cfa001239cc7ad0e7129a613085c28d3f1eb434f4a6785c229964b4842894c7189423f86408e931d241de4a618192297a4b5c1b30a3a0882386c0c908ee04444b5870c94bf04444b682e094bb0aec179414985fe0bf413b814894b71e0c2724a598986131449b4a5788ee10a252ac5e30851294e15d82de94a303b40758942949f06cc3aec2bb05c51c36386875d149b0b8c4d8c5eb08511bce4d886f294971914524c9e90851291e31f897f0b9126f60b384b2936718f43c1c9bd0f051b364d986cc8d9f15ac31f46c98f5e1b2234dc69b0d9d1ab63568074948b0af40d982dd148725b40884a4187b2175a51fc4bd09fd24fe49f82e48d2f1a5c3794a3d83fe0bea51dc5ef147319ac30d46f18f5e1bc251bc52109e128d63338948946703f417f47438e860ef2518c16506cd28be0b9810a945b03e417e4a2b833a0b8a514c52709e1289e064842a944b0e4c2774a23855e175a510c5450bad00ae1ca802b07c91d160fb82fa835b06b41104689877a1a243a24a1f8ef61b32246c5f70992123432a4a1d873613ca50dc10b06c6251e4a386c894330af44af4a1781f20bfa50ac4c70c260e9c292850e9427182c0f582ee90db145427184eb097a06e40d9886d0a62211a508c5270461283e4a78364941b00dc01c82f2941714640f58218941314d433a861a930705cc4c1863e940f0324173467f811e086413580750d5619fc3a583fe8e4b1ac43cd8724940b14f4501c1d304650e5e26383970a4a13ca500c5810ba127fe1a0836493fb25644f947c38f861f1438545598ab2180a151c2a3010127ee15982a501011cfe33f873f077927e625e84e493ef1ecc34049f587fa17224f9c61f0c7d198e15e82e512b218fa0c5c7af0f7506260c480770315198633185d90cc127c6315830493df177c2f2865e93db24fc16f49eb84f209d411a49e98f761d7e3d7875e93cf18241a582f093cb179432049e3882211bc21649e18b3617024efc61705f91d061d384368db31d041de46998d321b62347c6c3077a1a3c3a449dd8c2e243a4edc9770f69276611a8195046d275e23b84b293ab142c46249d386ae0bf24e8c9690855273e1518234939b26741b549cb898e13ba36bc7b90dad27261b5899d05cd0aae1558236938f187c2bc863e938b189432049c38bc619024e0c5f109e126fe2b989af84b626bc31f49bd8f4a1ef24ddc445102d26e61cb84f2936f0b8c49f84e6860317d418049b583ee0b4c17c49b38ef61efa0a4c149010126c634b87108db71a6c36d49af8f7a1c063d28700935b0a8404049ab8f3e1dfe3dc877e935308dc11a819503bd269e192892a934b121432249a3874e143a4d0c7b30da11bf63dc86fc933f1c3c3d786fe933b24cc395499b8f661bda4a9c9530dad233e467801488a7115422989189333115422789028f031ebc3c048a391461f7c00a499788aa2656223890e932714fc0e88232932322fc192887c931f13ec32e498d92ee1dca4c5c34b0cbd262603a83bd0d5a1ecc3a0498785f60bfc0a88102930b1834291861a9307253c1b547798ef61de23dbc4af0f6e1ee43ba498186820d9a4bfc94d0f3d25f64bb879c92f725bc32e497986d225be4b787c28e3b1a6c38e49778f8a1f0a4bac2cb05f9040626385270a1502ae0a680ab020125ce2cd85c292e305941b5471b8f921ebc38d44198832180a4b7c7c50e511c5634d871492db1c344b5c7b90d8d25a63b0871292cf12143204965833a08da3d3c7a70bd9258e0ce84f08d3b01d402786ab0f621a7235ac0750d1e1ad24b0c47f095d257e0d582de92bb06e416f495b83660b7a4acc6930f751d8634c876092af0af4170495182e625424aac94f06cd254e3dc872a92a30d9c320894f8e5625363dc87b69297102c25c47898f8a1e2238bc7c50e2d25262a1861a928f1ebc3964945825604a40308117022a250e00280750d021ecc3564685800a1a0e34286829283139449fc711127b1e943c1493b85760b82399c69b0e6524e63dc875c891b121c24683c8926f00141de86830f5a1d0a349c6930e1d24d6312863e92671ee438649318a5a07fc11a43c5878a00522cec1f10b3a1402497c3f908fa12ca496c29306c9) (ReplayFast.packedGroup 6 0x104c2144339802600440058754860719ac3e842dd8c12079c2cf82ef02b71c6c32e40d5901a0c941a5880706522014161881512be1c2c38f871710261f34407879b0656200406780d502b611e4078415b8e261a64385871f025204ac08a811900be018c35a89450e9208fc316830481ab0ca440282c312be0354078c7d51031035638587170e3e0ca4402879b10261f340b5815b0d621b04161862b0b4e0c1c08b80f080e301c44958903104222cc19c80d50192255c499872b146221dc06dc843066621c206ac0711042240c495888301aa21c4198830281ab01c442f407381b603543b240718d0601c44828823116a032419c895712661cac1b3891102e6110448d4071857601c4453880b00e6216c419828b12661cac4ff407385760ccc419882d12660594395898080e30aec19c80730f7220a441987e9119a2394432887703561ca416e87170e3e25dc06080c500e120a619c89330e5621dc1b3886702e6110443447b9900a21dc395893312bd01ce15d824f0f720ccc4148833106e030416e81b100e520ce06482e090530ce4499872b14620d9c41c8173088220ea3dcc339057620541998801019e0b8438589330e2e1cac509836706ca20740b682990c1a206440f866911711a0e3dc87ae80e3169c075868300e220ca3dcc7b9066620a246fc445120d236e297850a91af0fe44c4407386720b0c3f488cd11ca20dc51886090c561ca438b871f12ee169c41982ef13e21974075807303c600162a780050df6091a414c8290f7120c641886828f731ee419888a2919f199c45cc5290c350fa6008801307d121de14583648f730bac3dc48338696182416185a709060bba414c85f106621dc3d7882911171114454482991160cbc414488b86720b0c0b28a310e521cac39687310e2e24e436487791115228e222887c911711443f9487790f60cbc482485f92560cbc441483390460cbc40348118026004445147f78026004439347f381860444085804900961fcc23c84b3085e0f9c1b9848314ea0bba3f9c8d311da120c3d146e980261ba23dcc7b90fd721543f3c44510991ee63dc87e590e21f8e22288668f731ee444e87db888a224a3dcc7b90faf26ec41047d58882205a3dcc7a906061f543dc448383ce120a3eac7cf0f5d1f4622288be8f9f11144c846b392361104488430385160c0c46e88f31166210c19c80c302ca0d94394872b0e5a243c49c86c9087e044408589190f6211e453a430388a2111441c828b018605941b587290e561cb4398871f12721b243bc81110216012402588a911a223a448382c306720c0c3d881e3033e08fc35946838586182431589f1060e197c11f845f0d051f1600980110ec91ee6464892b064a220a3d9c23b12851ec6025804905861c5c38f82ef0f36120e0f189e6868f06bc4fc4303818611e4217837309660f9c01b8483068e0c0a3d7c44512211eb6306860f1215120e0618479096610bc1f3837313cd118611f89f0860703ac06182c30d1a279c11d8303060a11842f1862d0852120c3a447ab928e0442359c5db0d651ea648187a5888a23e23d1c60905dd1e6e16181e704760bbc2ec83048f33234c47687f112851e4e144856113111e4615d877b05c21e3e49987188f170afc16086848c031804218477b85760bc23a8c2bb05dd143628685f10a211ba60088750837f19f434286e90e8615dc0df467f826619fa331c6250cc500563fb80148edf1ffc3bd476d8f9e1dba3b2c7fb0ed91d663ed87648eaf1f8c3ac47558fae1d5a3a8c7eb119d1c9e3e8875487e31fcc3a843e98faa1c9a1e4c7e707910df6021837c87530fc41d443a587d20dd41d243c98fca0f22009c0130791002e00583c8802300441e4401591b600523bdc8e300291dbe40880148edb237c00a4765911600523acc8b900291d5e43b80148eab20cc00a475191ae0052393c85f00290f0e1e1801486fb0df400a437f86fe00521dfc3bf00290dee1bd801487030e0400a468d8e4e1a32361c7270d851aa639386a88d431c9c35043bd8ede0ef203ac76f00e900163b780048e8f1dbc3a847358ede1db2343c79b0d0d1c1e3cd8798882b1eb420a46ed8f5a1bb235fc7ad0d7d1b663d986d88d031ecc34046a58f661a9234ac7b10d29050e39a81428deb1cd437a47038e6a1c0a010c7af00411b963dc86e48d671ee435946ab8ef61aaa36fc7a50dbd1ade3d286b681271e94049468b8f4a1a2a382c7a50f451b9e3d2878a8dc71f1437144638f8a118a35cc7c50d71064e3e28192814f1f1405345ed8f5617b2372c7a90bd915463c885508dc71e3c2a846df8f261542231c76508c510563aa84148dbb1d6420a46bb8eae10521dec747077909c638382708d731c1413841938dc6064a35bc6e703251ace372819282871b7c0a146af8dba050a053c6b9014d1aae35d80a681271adc04940758d6601d234ac6ab00e91a46357807480431a44010468b8d2a0082002c68b00091a1e34380048d1b1a34002467f87ce19fa4f3c03714a1264e1bc8a588d3b00d434e448d870212322cec60b0b3925d62a28a728b4f0b0c4f344c980b2264a0fac03903e907ce01c81f2882b0ddc20a440187ce10021c7c373071d128e1f685a6893b0fac24e438d86e60e32027c035009d013601a804c874b00ec1d243ff87ce0ffa079c03701e503c601b80f087eb)) (q (ReplayFast.packedGroup 6 0x19a408b8308842f085c2288a4502ce225227ec1ab140e1c4438087130e0e096c12b806300c219a227dc41108e210a2199c33307b2226c2c2834794761952199c8c70b0a0cca16ec9bb01aa075c16e828f0fc50b764dd80c9060603540eb87990e4e0b9c3888705127a1c0434b87150e261c2c33f851505ba22b442d856f09ca14bc25e88ae85bb1c9c28a82210096012410c82dd065614bc2228867068e15bc484434790ce1c9c2e485c3068e0f9c48584fd09f6139446a42dd85ba230a3ccc30303ae14ec33f4759866e22a227ec039057a096c12b85c300c619a427d84fd0c5e10442f6467f81921f8c0d5867f140e1c4c3888761127a1c143cc88a1057a1d623ccc1ab06560f6441588970a3a15bc27285e710be114444a4759851e06ac44388c30c2214742b785c309ca2a042ca84bb097a07844ea46ab87b2224a33fc67f06670ccc32a467f8fc60a3c0d5855d0b1e160c50387130e221c0412d82570fa20cac1ec88890fb2223441587590e0e018c0308459110a19a606482bd047e08ec12187430e921a1435a84130b8f045c07486aa87b3184430d43338bde186a16ec97703660af445d88b70fc214540648a8112d60124025852f118a12f40f481e509ca15742b6855f0caa18742cd86071152171c32d86f7069e0fdc24b879b082612e43cc41d786521f4206ac67f01aa075c16e828b0a8221ba16ec53b0e4e281c499872b06ca0cf416e41d78192075c1ec82dd8a8222c20ebc1650666150442040d58606035413f828b0fc6075c20388a51162163432a85d70c6218cc20282dc880f03241ecc95712661cac19e836683af05941ec8655066618c4319888f108220d42eb840700161fda06ac30303ae032406a86688e4f06ac54243d98666163442041d790da09fc14583d90b2219542fb86310c6613c4277819d140e24cc39581d7114a22c452082dc87b321bc43185850bae19542fb86310c6613bc1ec83e883af164432a83330bee18c431984f1067a075c0e2836714621c9c4478841106a004420385d690db03244b180d582e626ac06a47dd8e261d84513467f81920a6450c85150a7619a40b9816514261f74456882d03660ccc42d8a070ade1c4449986970e0224f4382872b04b621b42e4836507aa19fa528c037006a043250cc2990192294450c86698cd222b40d989c894a30a6418180c912c628660b980d514270a644d5c0c9100d258e33489ab0b2219544e485f712c519a64e689568607032433586690cce0c0c45888c7122e283619e895702e626741b343038606032414c8807111527e637387109357216c4bcc1ab139120fe1a183450d21201e403895683bb01c40ee883f12f1264625e851909c91cfe200873f0e9525e63ed86110c3621e62228541121920fe0ee8071114620fc2228325117d20fe445883f0fb50ce62c7858310f20ce241fc44512f10d1e413883f068e20f24c0c1af09c925e6308861b05322004297890a911f05cc0b2883a8eb3223c009800b00221d620eec66703ba25ce222890c83bb0774445494788f21de425748e39272217a0eec66b00e207743e848999356170a42fc0c308f210a20eec66913760a640ee860d0c22226444a8173067a25e445441dd93761f6c222887d0596077442f819d065e0ba4327833111c614ec27884f709960e6c07080a905fa0bfc13b820690bf0cf442f851b12150776222887d03ba0674197864f116a238e48481af10cd22d6263852309e1077614c8445116a0cf414c887d06ca1cb437882cb0fde242428e821903c2261c17f8009001e02a4174832f03b922d619e887d0a460b2c1b2872b1272131c325864f0662180c277840f070610ac061883890bf217c16582990cd20d94394872d12ee1b24378821903c20bfc07388a9122a28bc0618331107d22a631587de90bf0a64400888090630cbc43448298a12143c408c2790b5920361d384c7142a142413c85ad040a154c0ca84f0901714d430d480792661cac402c33d06c92006315833d06ca25bc3ef47f38efe1e7c4b947df8c0e166c32e407180e21ec63d7892a80e301c42d9c88b1165035606a88aa85bb002c40840d5888222a2038c07101aa0d2c46488211206182431582dd065221c4192888314321c2c38987170e3e25dc50f87610ef2197c2d9865c85bb18ac304882111e6240c46e82c3065221c41478325110603240d58a190f221c2c388871712ee1ec434b890f142619744b582211246165448f84c705b91f5621f890e8f8b002c3e2478f8f1e0b8a3e7c32b10851ee619488708f37126424d89888eab012c0b8811085bb184c28a87de81ab01c406a87cf06960b72262c23f098a064a053c41301d6029a16ec2dd0fa11c1e146805f04b50b763d2862b0c120b0c19488330e161c4c38b871f12ee287c3b087790cbe197416e87e30b6718243a881e70b4e03b407582c3142618ac4f883070486128c383845f0ed61b5424e875502390b76315860905860ca4419870b12ee197c1f587170ea2078c2d380ed01d6197450687110e021a5c38987790ec2287c38f82dd0b320cac4f8830708be1e6c24e87670ed626844cd86b1023a091c146804b00be06ac11085b304b51e6e31586090cbe0b0c183845f07d6169c07680eb141a1d54413811d10621b5402486b102e229823aac4a502ce1fca1f4c00b07d10fc600883f08d07) (ReplayFast.packedGroup 6 0x254614c897092970ff40b889d6928f04540ab8128923b11dc4a848f182321bc2477c7bb0ebe10ba457c8ed115d22c614c88b10b85239e25f89808f2f125c535433b826204fc257412f867604bc1b344a38f2e128a462c26d04ca0862461c62512cd04be097830686930b0c0768348891b1b6443b848d131122ee143834306c922de2958615099e080428548b1915a18fc323836b06ca1884311848102ba09bc4c44795869619722bfc57f077a1e5208ec309060a04e408e45a38b461972457c7f111a62622456c29702de0daa452c15f01da043a44bc4810ae218f2446c3e707d612aa0d1c4c103452226263852509e1221e52887991311211e14988468e83184c3a0488585860d2c17781e1142a24420d6c049035915b60cf81e30431120e177848305e1132e0b786908703132c1c0434986920bc2038c55f00e215b436c486f82e60d9a402c29906c9075e47381d687e3161432a4015802a0fc2146c28d044100562c2858f11e2004c005801100290fc648e88ef0b16004c00583f08b1b1634402486b90de1614435487981ce0bf243bc35306a21ab2436c78b0e85068e0d184e490b7012c0b7811082d705ac259416d82da0d9a41ac219002e087a234c469095d203601b8035021d201e1e683cb085d20162c8891c8fef0dfc1c086028fc30f9c1f584b088b7116c24e47b188221bda3ccc37706e610aa3bfc6130a4a203237ec15d027e042a22dc41108b610a2378c41108d2126423146bd88261a3e35e80f287a71a5435687370d02104c214842b07a60e3a336c133026a197a2e3c3ed07d6196a199c62b09360cca25cc62b069a12362cf865c80e3157c27583850db1017603887ea806704ac217805d070600ca1b6c5950a150ad619e88a883bb18ac37b407180e21ec2074c4510cf5036e165836d05f5035615e883280e301c406a88b301d2077444182bd1042240c064848d05c224cc39582b511920cf41458a3101b512360ee8883057a208448180c905c224cc395848d100a2322246c82112060ad615e832910e20ad4201c7d512310ad6195884301920b8438987790ec21a6450f84030eaa217c0b384790936104c085812b0b8e12ca0eec8211206220c06482b503ba2322201c0c906560b84421871302ce251a15ac66d1042240c34786f1123218ac44182bd01920ca419582e110e2210c3858977056a247c37e88f5091a195431886330f8a100c1e884b91246125c393c59b0c0e196a37ec8f511e61fe446e855d0b1e160c27e84590f890ad617087110e0a24f438081ab0a3a15bc27584e50b921c1c1c284bd09820ad41ff87470ddd1a3e34786f1851e1ee2347c9031042220c15e80c911e61fe446e832906560b8443888430d1e1c4a336c8211206220c06486f1124e19bc33688c9141a2462378c883057a208448180c911e61fe446e81dd119219c448c832906560b8443888430e260a3c347c16708f2287c34c87610ef224bc08581290c96045408b84fd01e6158c347467f872613d22afc55f097e1392325c41108d210a229bc5990abe170a199c34f0cbd0ad617187110e0a170c540826d03e9077614c880681d322cc47a88f30ff2208448188dd03ba0ccc4938325065e0cc4464887110860a2c0b280c306d61ca4395872d12ee1b5c37e89390d921bc407485f70bde187431886330c9a1f1419e840509f6247c0d782b5043208840f0804b0cfe248c30381e903ca197c4a2849708f212e448c42b58a2a14642e885d7124616542d582b50cc2197424b85dd1296217c48c44fb872614da074c0c311ea23cc3fc88dd0caa15742c285810b16247c3e281af08b2096c12b870700c6018411f823b04861d2434686b501d2042a199c1dd116623d44108903066617dc31886330f8a0c9419783310c9a2324438884305320cf44008a3112461cac39786fd0efe1c141e8891f0a3a15bc0d785c904b613ec2754333913a0b2c47987f911ba1954192832f06621574464887110860a640b280c306d61cac396872f0dae1bf43bf86f10e0a0ccc48f851d035e170c383825b04ae139410c826d00c608fc12184bd03ea251437584710db10cce46482990caa23d42c785830f8a0ccc46482990c96131c181860283bb0774361c32511910f461c9852509dd0776459882112060f44493866d12320cbc43881dd0e561cb439886d70d921de436186e98662210a33fc52b0cfd1b0e0b980c308f228bc3aa8129025612cc08a81170b8f018c20080f30d861d4a27dc05d07060fdc1f243d19042227445988f30ff2240c46e829909f6247c28e832f10e207742b781af0e561cb439787310dfa1dfc378870504b6095c27284eb043217241e88087047e08ec2f485e7097a0e2c0fa86eb0dde1a94340807500ca02cc2e3467f8a1e0e9c487466992fa170a27dc4fb1165193e022811089f70a6432584fb0a4a0cca325c615066513ee165864b0c9e0d1c49184c709e2180c0ec81c70eca1074487434785322002199c80112450c0e20d890e81ab03543d242dd933a0b7a0eec33d10ed075e00586e881ab01c44dd81dd0606035416e887903ad085e27387870f0a1c543b082e30bd6289a0ebc1d701921f8c0d58a070e161c4c388871f0ec21c0449e83330fa20f6444487d9111a221444b832b105613ec1a3855d0e0e13f410b84e509d6178425f84c1070a1d0c1c582bd0d0a))) (q (q (ReplayFast.packedGroup 6 0x7fc299879d1345280e29f8a028f3b17fc2f881ff0a661e72595c56f050a170a4bfc52712fd2ca62ff8b2681cb15bc0728b24964f29ec546808086bb0b440fd835d05f52c960dc856f14652c8e1568b2180a208da58fc2430dc5053e0a7835e963b107407e843686031844180459795722b8a0a8c2ff02a20bea24ac597048615421e0c3c109292c6e014822e88431084301493f8ade06e449f8a32963306e41724b17807e010417f4a458ad6291453f4b158462009c11a474585a61d12589c05307360eda074c0e914910dbe15e836e962315cc4f94b0f87062af61fb8045076d0dbe064847706dd1e7655e82fb046a015c53d46698c0e166c2b585170cd2170c19b879d05f61e240f088b2961b014c0e982368cd3187c2b586689617113447c4495878e1252584c56b14e52aee061848515752c1e48d8667122d2c161ee83a095bb24143338900959b1d843dd8afe919715ac5668a7e8763111441c40e98bd60dba056c5470c2207fc11a83b10a1a02b407448c7918e19d43358928918f231c33388ca91831114460436f86de0b9255fc7bb138d2af601e804104692aee30f8a4a94ff15ac5194a798c1221dc3568a638936197a519c4bd0a2e1392502c60f102d27ae2b5861f13d522f645e8675120119ce16a867293d718f4498c607126123ae22288ea8ce729ec33980808d9b1b3408449878aa616ba498c59b11af1ed43c488b2918322fc33a890c916712f428b85008ce703ec17e45cf80b208da2ddc057046d16b646b85bb0dc5156618c832511660cf4464436f8e261a4c3b087bb15290ade169837c812b08c404a823281b707fc2988aad01b611142ac85ad06de0bec17c85ff05720b4c168850f06fa222c1d88455089a1144119823513d6040c0ce81cb0b9e01dc15b866b140a20e4339887d0f4e0b9434987bb14c624423d3c0cf01822052339c81910d2246c489887f122e03042b7866286df14c42d68aad03fe09ec283850f00860ec422a8233046a261c2e7836e8a0f2ab40ff85310a0e2afc07485cf046916b60ff85310a1629e42ff8455130d156606d853103fe29fc004800d001e0b5417f82fb02a2156455e850b0762131c119823503be09cc3d3455983fe0b5417d833705fe03d40a880e7001a111406d8531155a29fc05686730cea199c1518931008a20e42ac8819118221fc118819d15b9156643e881702ce030408486c70d922534396816706ce2adc46540ad85aa0bec13d82ff015a2afc2ac85ac88670b54519436f85a60b441b7837d1576072c03b82b6860307fc2988abd0a1610cc2ff82fe81d300f40ff853114fe2af428785f70bfe133c17f82fb0fee054413d80510101036e0ff82cb05f60bfc0a8803f0a622ab453f80db01d208d41d88abd157614c40ff82cb05fe00fc53f8aad01b60bec074823502a20d7402b808081d30b2c0ff82fb05fe05441518273155a0d7c18c80e885f30c0417c4b0391ea160c2c787c4960323d42c585810f8914463098533074e144216cc01305b1216642c81ab10910b66008800b07920b643fb4aff94aa18f239bc1b3058202d4171467d8856179c271438d8cfa1cdc1c64afd84c612cc257809102821a42376c6ed0d212bee13282610a012be60d481bd0f161a0457bc0b905c12bd60d486848a4314844e5417f836613aa0bcc17f02f202022e4c08901161722579c6210ad218fa578c17306d519a628b866895df15ac4f94aed88ee2b3a4e1c94d127211dc4e18a568f270a6c2b8879295d7079c0f189429413183c5044ae988ee12ba4c6c65f131a12ba573c10d016e031c3404ae588de2622334c7df0b3619a20adc6090a1e14240f0859502b61d42571c6410c7e0f5c235874295c3157445a4adf852e05d41b54add81820594521ca4305cd2b6e17382df15b303143c54ad78d5a1a443408ad58f1602d41704a9195220b7a569c61115a314f430d4acf81922b3c3e087bb0e2a1d7c4d84acf8192279432088330bc62992458c51d11612b363c087bb13e52b2e28e81b304312b261a1834513112b162b08ac4958f0a243c98989158b188431f4ac38b3e16644c447b78f6e1902560c97714d52afe26685ac92c3059c4b04abd8a62144255dc27b06bd2ae62b289f2947f145c303859b147d2ade23f8a86933b267443746a3888a0ea2032c6950d46019255ac4330a1d2ace313862913112ac6314865a91af0ff446b49498c222522557c5e709d109d62eb85d104ea16ba4c8c1b3132122e630688b8955b1834298861a933b26741704aab8ade170a4adc2bb12b527860b9836881cb1e043d089e081c7038c00480e49553267441942178192085a553c65d0bc6289a552c53b09dd2a8e0b3810a92ff131c28746438c8625fc2e24aa182c20d9a54fc17314c12a7620283e48f5703144e4836b002e1eaa54dc1bd05c50a8e15882a293a70aec1a082f093a30b444e942178366085c2f485e713a20b8a10bc1b3042d2a662ee885e952f012405f811091cf159c4734a8585a60b541bd42c5858a0b1c340482d864620b2539c9f312fe170a458c56b0366281c38889330d261c1439587bb116129664d58579148b24f43de863e948318fc4bf85c0943315ac0d98a138c7e256416f48ef8186121447788c293ab03544ac89c4935715e44c0420584f208124bec573051e291a4b8c47711de18f24b1c2cb05d1) (ReplayFast.packedGroup 6 0x21c40dc82dd06cd141e244848f0f8902b605682878c121f6a056c6070b1a114415480ad088a03242ee85d9120e0a1c48842a9889a1e92143c477149102b6302863b0fba14c430d8667089a02b456e890d160e231c1548173050d02b622280ac855307fc21983010a620b441ae85070fa502b647586050fba14c451c81ff0c36199c22687a50bbe241c45f80ad02e6101c35985b310ce0b441ae82a9162e054404047dd80861f9a359c293139a20ca2edc9e914ad062e0c582de87bb18c431987c480870f7402185898876243a1eec44d0087181c1ee858d07ba010c3d2443d833a2b82021c0430b1216c41ee85dd0bbe181406485db098e148c359843d105214242a988b509de06741c187dd05c510f6304843d0a46131c06485dd0bbe0e9c4888a570ec60eac38a8a2b09e51ace1cb83dc8bb70324021858907ba182442c843d0d66176c48484411225176e2ed85df036614742b5894105c5216606483dd0bbe216417181b310bb111448448598192010c1ee86090bba1c4c3b08a57087a1eba021c3dd00861f422c4c3dd00861f441ee86070b1a18241ee87db12e60f7433a85888fa72ad417f46ab92d20b8a2c6c4451215162629483d8887b19ac29784450d550f7602185dd0bbe232448180c907ba24ac3ea8919087a21c40d582e30e261d8442f87ce87d3176c1f4443d8086232448183dd065224aa20cc51d09c90fa62b7851d13010f762ee80c90bbe20cc389876114ae100a10ac44111bd010e10a8043072f11142288906850f101c2d94215921e010c21f8918808705cc30381050bb2177c143819d03662a7c10a83970086260c1b5855d0e5624cc170885d116a21821cbca9f050e06cc0ce86071246240c1cb891e80872a7c3038861153e0a1c0d986090c0a010c484843b11f9010e0d581b3033a082c29184c7116a13cc1ee843d0b621ebc2c8858310ca21641f48829073e18cc20c8043150910f62c688730b1224a210aca9f050e06ac0d9819d0c0e041414c821516ba1f4c42e8861087a22d42c68b588fa7248c43889271552247a21ec28703662a7c14c821516ba181c082885d10c21f4c486843d12012186485843d11fd217659c843d12111f4e0d5819d0de215742c489f310c221743e98b570f812d760b985df14bd2aa62c486f0953f0a1c2ef8aa9042a2a7a554c5df15522bc2143c173050e177c16e836a942b248c4878a15123d2d6e48783cd8876240a143c28702e6177c16f87130d261de4396886f0cae12bc1e684b0850f0a5c14c828702e6177c16f87130d26287c3bc872d101a1f8443783450cae1a54258874b08012d66488843d12092d5e38a87330bbe21bc16f88ad11760d140d881a115ad2d5616882fe945b185c1688a2c96a705d45a8c29b06d505ae1fe816a969f02d4062868c9667145c5994b4985262d224a1c18f12852b662b9863e8ddb2b6417341f58dda07d25a6c6e10f1602f417041138ad6044a5a5c59b0a360a3c5a4c57314e527a64f4863c968f06ac1734b45809a1a7c3484afd85862bf2013c02700620eda47ac67507b108760d9821c91d723ac47a4b43852226223d1c2bb06821e8a089c9ff129e27ca02dc113004a016a5a0c1b313da264244cc56f164a145c44c4b3f82a20d740404b3d8cf62ab259dc13d02151fce3f98a32967323f4064881a962714740da838b162510861d3842092f7187c4bd8804966f1f1c32e4a4d819211dc31e87c10f761c543af8a4c92db25b408548db8c1a236a59ac0c910412cce2cd8b089653247c493856b12552c764278299122d2c4e2b584ea95ff176431f4afd86961e8a4f2c933129a27941704ad981961e2a563c0b70d051bae37581f493ab11dc4ea4ac1836e1e2a55fc693157d1b0623b86c0957311dc21749fd93fa0b9a4fcc2bd1631274e2bc81af135d229e32f826f0cb51fde49c894d15fd1e6649c8a4c8d8315e40dc862514de256432246398d62188636080f2878b21bc56087288273233447287e9036604e41e2872b06860d1445686910b2e1f0438a8ada827306cc0b98105119a23943f485e50c4a188431182df114e1c4c34986990e5a1eec57888ad050e0a2c4328139131215dc23d8646827304e431c831b106d18e623f87a70251165e30f8ab913e619042bb846b13110f16499894d05ce0b7c56c859687871fdc1e283c30c711b860d881a10d0905de37081768c6f146431b46bd8c12274a31bc4bd0c1607ac52789f90a050db60f0836c861718dc2ab830a891b182424645c786ee1af2053c0b7014d036e30a80da8b5b0a6c56343d38f320f4a246c5c709190f9e1f385ac910b18244424aeb8fc22bf23cec6150f392b0e1f68ac28f3700e4575467387d61e6a006c00d0ce50e361b9838c8d7b00dc35e48f1841601720a4cb17029118be31788f0898b0b2426240a7858e029a586c2a91651299629f8b12946f14fc58646f1898e28da2c3c6290de10f4626383d089f7161c27d486b8c222772219c6170865218e30b8b1c8a431614290458d8b1a21aa1f4c86307d11f1647a87c48d47010c35143a980860ea23c7c2bb01921e3c17945bd819e11e453282e48b5b16f42d64b3185aa1d92597c61711ea1fec29f8b2f0ce62c9c3b285ff14392cbe15685ba95270ab45494b2d86ae0b4417d4b2983962a4a4d1c5330c2a07fc1d3879d0a1e0ab41508b288f3b)) (q (ReplayFast.packedGroup 6 0x1f0439985b510062d4c21ec43d013d16d63088ad3155a206c17d881d03c227aa21ec1b1167d0c063768629132e02343d18997011a03242d8867b1236187c180884f087a225449d870b0d2625dc39687bb0cba0d942da89f2887b187c5698aad122624542b587df13b627ca180c7f111a623b440288b112f61cac489859b1266253448a8a07087a27ca046c813101e1f3440c88230c3e11dc40b8a870f6a1f0438b89770e661c5432e865f0fbe20142ca849b103a200c18088091276023452946ed8c521e9415cc6290572237a333c0d5067a1a4c396892c8bdb20cc5608a06863f1ad43b8849c859f1d8c38a875c857318a44cb86ed019205cc203888b0c6a250c1a08345063a0c7c15c883d0e561b1c3ba836b059e28bc08887e1011220fc35f85ed108220ac413866712f22524412483d819224cc02a8a0708ce11e442088270cce0fc40dc883c85730d141a0833702e6032415c872b0d8e1dd45a987db059e28bc3f0883f104e263e35f85ec857303244998055106611e415c882b104e1f6c39686c9131d17b623c85ec931f184443c8a2e92871bb44cb87a382e603241b3899d0e521cac39685e50bd60aec15f82c112ee24cc49c86c90cbe289c5038377059e28bc24d801f0d1d1e661c2842e8e37126c56146ed941a18a2372c9330f3118a64818629132e24644108aed1255040630a81ff020118a64cb88211232240c0b984070b6618a423c86bd863e210a314c9971042246448180c902e61fe402a872b0d8e1dd4550886f06d628bc1a08aeb0d7e17b607984f785822ce21c0c6290932197a1bbc37706e62334513880e859f00dc3f480430f99098629d84f709e20e6c1c0408d80361dec04e836506ce1d44046826112850a0e30f82bb0e4a0d0437282cf0e161ca43da8a5312760a0c4f98a87003602f42378481037e264c0c785ed0e3a1e8a167c2bb06821c5c4bb86f7131e1e8a141c34106ce0a0c098866d0e361af20acc1590dd904be31582b510021f2c14d82890e661c54391836705c204bc57c40d3859e034c1744af9819e05da55fcabf12b91bb6356869115f21bb2557c1b7034a1a02213c7810ebe2abc21341618936058254dc0d107162a6c4b4c969085d2ce605e8b3882eb05d41b4809109652a6e0688a9a87d70fb41f586609133166c44c41138532044a5abc39b09ed2d565618ab30cb91a0e05e8682969b0c6c4454b3f8c3e11dc32087c10e6622ec38a8691169a027a59cc41314cd2cde0f58afc96630c642d948358b66139e18a8870836b06d4273421f843e20d40264b27811612ca583c31911152556067893a919f2554543460d8c1a233a102c50f0a12065410247dd811e05da273c38b09cd0aae0ec81c70ec901f60dc82e680f7150c1554041807e010403d807d0fba2d541af4af790762b762428add0f822a1a056c5e50bc202b256ec7330e2a2b72570c90515c21f0455b4ae18e2a1ccc47287e9119a2b760b48add05822bda0b4c8bb02d20d9c570836a848f12f428c89aa831b0634123463f954222ec30f8a870c7e11ec235857f131205d45834469893211a2141c36706ca0234141817681b303641744aa98b4219ca372c4c30b421b9459b49b1890a2aa202ac933127226c201ec03d00a92c1e145836a95c30a5c41f416982b205a43484add8dc21bb2550c34515411bb637682de87e70fcc21b416182c212ba06cc0d301b21d9255ac6670c3525e614589789553033c30f87250bd6292204fc61f08ee19043e087150f6a25dc16f82e7013e0afc06886810d0a1ab441f849b14d52a7e4b482e6950b07040e787648caf05cc2ec8477123a195c3db4a57899e295a294c5290cce0f62501c33110fb001c43e48c783fe280c46341f5807207d2159c57500c6096a0c0c2b30bad05ee0c0817b010129ee07c89d08387074c0e18764867f0cfc144836494af0804287405580aa0202515c609112528362228455102d27ee4108443121d268e19e85b2800f268c00389e9932e20824d1c4551345273622289ad8c0e242a4d1c007137525fe42c8a8f0ec9250650f810a8fff2bb43ff42b78bfe07fc2878b15056d23ae2ae857309e2073443848c783fe25fc15bc2d5056d22fe00581da87931004255439d873e0e741e488618022004c1bd485985a62cc22e8c58b080a17422edc4770bb51f7601f804105f11f6e1498af08fa7079435b479d91d62cfa387c8eb13451ace47589ac85b323ac16c400d91d600322efc8eb164d05e64758178854723ac151400b91d6002a008c8eb0021004e4758012886b23ac53d43cd91d61c3a0a4c8eb02910b7647589fa810323ac04040ad92820b7a021c0c9145d001e056890f087e02b448780071256246457683cc800f02b4487843f11d61f4c0648609015a22743038923008621544878919000e249c16e85b3141a2324157879c85bb010c05688550c0e248c00389270a5a2464304889d03fe243c30282d105ba0bfc2fe84350a1d001e47580ad121e182444e86071246010c42a81ff0866177c46486b305a61d9400389a28d6723ac30480ad113a181c491804310aa243c3028b171345177e05689190fa603242ef81730d662834438831d0b651f4e0568b5a85bb23ac056890f0c1222743038923008621540ff84330bbe18141688635165a2c5c59f82fb0c06232419b84c7099e05cc48f8765161a) (ReplayFast.packedGroup 6 0x213c14583630e561b5c39489770fe2234c31d805d0cba119c3288355128e04ac1ec811900be018c2a08ac3122d0f3e0b682cf066220ea13bc91902db0b3c135831902da222c021c27708f2030c19e804284ef0cc41d8416d859e05b4135414f85960ba40e781c1150a25fc07e841d086602bc13b814e82db0cc4421855902c311e4061804382e605b41e787310ef205cc0b0804287af111446843cf8e5a1cc43648779164e04420b0c49b02c226343ba893914a9010e25984690e521cac396897712721b2440683eb085e2954403837300850b16162848286ab0dac4a981288087010c1aa43c986f20dcc27488d4878b0f2c1e7842686ab10043a6874b0db21a5431385a2859f010445182ce8603010445142cf8082220a14bc803140a28d2148c33d160d09ae50689e884cb20743bf881684c3032423b86e50eea05c4593870c827326241aa82cf0c95027e35a86730ea60f22046c26b0a01022e29d84f080f712cc088808b100e100402786a10ea50106020806b8fa22322021c65d0e36197a020c9970c521bb4021881511f61fa446688e5120a05cc30f808d066e0d0419e834506862244445861105a2027c480806b033a04e4425835d00820bf4073807b10ca06e40d281b711fa098441f8ad70d0a1c4c05a894084c3184444582d105fa020c14883cd130603ec2ae826080f7184416882fd01ce01ec022831b106e03040dfc6cd156d04e619e888b15c206ac0df883680d7205447d8905011a0d04448833d11160b443088343068a239446687e900d6212c1ae81390d261cb43dd8af1156e2a1c41b847b08d606fc5798b42837f0c6c43241398682224419e8337102a239446687e915b620fc04183cd151a23e2035c3450682241430f817311ca23343f48ae1027201ac38587130d26287c39687bb15be27cc543863f107e11ac2a686bf037e042c07980a505821bda0dfc0c5016a024e3c584150ded01ae30f817315b60b9c353883f018a22b414b804b0e521cac397898312ee25345438ae308f62bcc2a5806b0cb6129c049409f808618a43768997102a23ec482808d0682224419e888b05a2184419b861f11ca23343f485b10cf6027c0df884b15a60bec47e8aad03c215ac41388fe837f0a640d88af113061cac2b08933129a2b8c56a86e0813f0d044488343068a187c47288cd0fd2027c14c829b109620fc5698adb11fa1a4c3dd8596813f2bc44c1872b0ac224cc4a68adb15c5023630f88e5119a1fa443783c50e521cac24c89771266253432e89f3150e152c1eb87490e862b6c0ce808d013e06940db82650d19027e04f87430afe06a40de81bf04cb1e2c05a899c813f06cc0d5857e811b157430f87df0ad623fc45a88fc80871bb4314808d013e032402188ed11a61fc448d891704ca0cdc1a0833d068a0d0c44a888b0c220b4421e819d0a86213c17e80e70b6a21a40d281b7159e12042f686c7021605bc1808ad68bdb253457987aa8b6b184416882fd01ce032403d8045063620ec4478485020e279436345438fe2234c47681ab10d20c6c57b443d8682225419e888b05a2184419b80c9140e1c4c50f830102de27240448879020d0c0634987bb150e11bc4f983d70e1625dc1a183450c3e1fc447686b5115e1dc42a5849d0cb50996180843d01aa222c132831b10d10996064843d10660afc503861f0fe2234c47685ed036e2b3c23784810e862bcc3da87c112ee1ccc34d8a6b0cba0d9c1b286fd04ca05bc56b443d8c3e1c2c34989770e5a1eec32e836706ca27cc543826502de05741eb854b08de22ba180c83b111e0a7624288ce808718a4376808d013e265c57681730ffe24a4203888b0f460cdc1a0889f0c220b4414e88570a860d743a282fd01ce010c36386c912661cb44888a0706d62a3407e819d04fe0204590876e853b0d141a08aed11ee1ff4064829d108a11e402a872b0d8e05a44c78042853b2bb4064817312f221cc2038b4c82eb104c37b400387a6000c079409f932e2064411881f102e183c0ba833706820d141a18809053a150c020809f067a222a04fc745102e1f34407881305a20d7417e8a8d01fa0204151876d010601444b2809e853b11dc54387c10e661f34407881310062b7c21e417588ee2a1c3df87790f761d7c3e087330f6a25dc30f87cd101e204c535865d09360c0410583650d0605d4132809f0d5a1a543848aaf05390c0623b8a870f6a25dc535849b0f7e1de43e087330f9a203c4098803117605d421e408d8dda18a44cb8301111618ac19e808d080e03543d1816f02ba1c2c34988ed11a61fc448d89770f76271425c889708de2d52180c6ed0c520c0419b8341068a0d0c36585b50b6219ec48d88950c220b444128ad3155a244c17d89150ad60784413c59b11ae27ca412c7f111a623b42d8884f163a068637381a1036220944f987c10e661c544568ad6904b03242b885610f561cac4568ad713121a4c23787bb150d1eae49989e505c211bc43646e78c3e032450389c90d2605bc3dd8a87112e2b1457246cb8c521bb4180833706820d141a185b5019216c433d8aed11c21ff447b889f0c220b44373885715a62ab449082fd05f61b2c49246e782e60a6457889c90f561cac39681a112661b243aa8ad68d97039c0f0859b008622cc37386ca8b6b16c433d89971026203c3e688191046202423b82d1150e)))) (q (q (q (ReplayFast.packedGroup 6 0x248c2ca810080030d141a18341017a021417f8003094a23743fc88f3113a03644108001124607fc07a89f31652041e29384c711d503d647987f911ba1f0439987151066281c07a81bd142903d615f81f281b30cf42d982ff068205b444e40bd817a036414e80d105fe095444140d9817a0cf430f82ff110616cc06c8317108503660b289670f821ccc1b5829309cd03461498a0f162102f617f89fb0005021617f892b01b20bfc49382ff010a215430f82ff00061294402897b0e521cac1f6859912ee25345358a87112e11bc46e87f90db202f43b3866d0939021617f885505fe021446e87f911e60682042c299068a0d0c19e861f05fe000c25288dd0ff223cc2d98add108602f40bb8085063621c40d589be817b0a6430f836b0e5625345628a87112e06c423780d1017a1d0c370810681b30bfc49582ff124e0bfc42a80d90c3e0dd414c82ff1106210c08983650e56253458880f48227220c30f83750789036617f8855062a0a6408982ff1106208449180d905fe220c30f83650e5625344b38b1104a903d6196887081b30cdc19e83410b662274166861505fa0bec07a820105560362089c31505fe000c2528883123e2ca4491851d11e61fe414c861f1612044c4f98a470b3e22743e0861505961ccc1b2836b066e0d1404782fb0fba20fc0f084850d3e05ba18ac2ff12560bfc49382ff10aa166c17f851b1692220c4388315068e16ca19fc617142d0c7e1a0861f0fbe1f0c49d429b8f5a186a00bc61f002e1f7c144c7c301a9091649d86930e5a1eec19f40178192187c2cd87df0f961f1c399894d13ca0d9400b83668147057405141f38f162b5c0f98b5082b31ccc38a836506ce0a6c144815883e705742654191860a06440f9421f8c3e1ed43e089770e661974535836506ce167c09a829b02ed05be2b5863d0f821bd410f41079266253416f8ac510d9005e44b846f0512057408340018c3e0d0c1a28001053620fc35a8771002e1e4c4f987b512ee127439341078f260a6c356899b052616b436c87b50f82130c3718715048a0afc4194017819211bc1e68a8a80030d141a180c90b36187c00083b9090215c44f286430f8e0fec18f872680030d141a186e701920f3c0b7836b0e561cb44a6837913ca1b245628001002e11bc3448621020d0f3e1a283430dce166c30f883f0d6a1d4c1e68ac90ac22b143de870507fe17121e6c0c908de19043e087bb0e2a1d7c41989e3003e1e2a19fc61f112e0d044ff833f06ce1904562829b02ba2b920d8c36b13921cac0d887aa83430a641a1834503410de64a68ac50f550a760b2829c82d3146c0b4437592a2253c4b3412f857a0cf409742ff88a2000a139c5d50bae16042d740a985960bec17f815101522a1418c833106be0384139836d804a08ba1b1c16106bb10cc48742a38a8a0a8c18081fb04610c062a282a30b760202162c6170e8a25fa145c533012909de228890e84ab21c41968842846f0dd41bc84fe82e70cb4433416d866e28b44874169835e15bc3f94161950a2152087c4bd0a322602079c6151479000e00189190006237a051c16f0d59013e38b897715fa0db432e400386c2108c020800311060d8421180410006228a021c0a301e5000e02780030086043c495833102c2210a087c9e90087013c087888b132e26ec02187ae821f000c02789970632208c18b81611089000e4cb8003009e043c19e85b3063224aa087c341067a0cdc44582cd033a0ba40588319062a0c5c411889f10e6223c422840d08f2039c51786c70d921b5c396812b04aa0daa027c361084601040278883009e0d84211830080bb01cc421404f8006013c02e40918636210a027c19d0c3e013a02ec9e90c3e000c0ce8a0d009f24740b984770c3e0cf41a08343068a16cc166823705d21f8425980b11386292439586c708262bc4517809101e5000e1b0842300ba000c02787ae81e700dc31c404f86c2108c001899713760d84211800302da11dc30f8041114605cc11b84b3009e024413b404f88ee05cc3f083450682187c0b486410f821eec399869b0ebe2bc44068ac7051620fc34f86bf01e628bc08780c7009d05a63f1833d02d109de320894f15e105b61b084230006265c0b689ba846f11dc30f8775129a1902001c99700820174441800304ee0cdc1a0833d068a0d0c162882102e61fe44958477150e2274479890f0b661f043df886b05962a34399877906ba0bf41e6836b0fb603f4041805704fe249c5428363046e14e448f42c5867a20d20b4c3150b65000e4cb804100ba220c162882110aa05cc3fc8343068a0d041e280c312562adc4e187bb11e61cac36387750ebe05a456f8951152e28bc35f836300050f1619e8843062e16ca1b1c6b50ea611dc30f84b3080215dc1e28a6c859f185430b890a858b265c02e8277904224ac0b6c61f123901764cb826b059e05b413b83cf024a0624148805d106205941b3872912ee1c7c38b82c5112a082c213891706320d8a213ca350c1e241a1b1c8ab0c560b0c57e834913e20ad425c83070cbe08fc08c81f306ab127439a86ee858b0494308832f01b628d44348915122e0a4c4008b0680bb213c0b2805d112a0cbc434828b06c60594061872d0d921cac49c872912ee1c5c3f888d311da216c54b8a1b058a120c076876708b627ba02ec0c310620c64455862b02ca) (ReplayFast.packedGroup 6 0x4aa1b2c47913790b360d782cc86bf1634491421f869e087a0d0c167034100fe05a803e86ab131c51443478a7e2d5a016c02d07be0e820eec007057a0772080c52d020203ca0c7c1ab051e0b944cf825a81b711fc06d409d8c560c1c4f88115022e1eca00dc2470af226ca002c26900360d2c2d38afd13e2197404e818f00090d161cc839110c10d0e0f080bc868315ec12d83d509d50cf63158794843306ac10c4331890a18f43df80c30ec210ba197c6250ded0cb615d8abe863f113422883c0863b1a4c18e4317862e20ba18ec7bb156d0c6639c874e862b24e44a68a9485ff10242ea413b869e0c1c09d865e85e30af44ae40418af2271c3e087bb0e2a1e0402082de85df003c267842084d30d3418282690cb90b8617287810bd21062166c16708fe15e431286450f821b6c3818707128a0b0611d828104ad0ae615d8724856f196c3308263156503f616580fc832f051c081413f832a065c17d40d9827e036215ac2d5151d0a7e4b6893a853b27144ac895685330f842c941bd837a2bd2149c55d0fed0a4631e85e108310a2e2048a20850f11d43cc428384761ae213dc057076d09de15e8a66833f067c135c1e50989091623c812883e704cc59d40fd81fa277a0d8c3d711b906961648460831309b432e4165836e0b9a0aec6850f16069416f414f85de0bc40f881ef13cd01062f484e8800705740208903029e000c44180070faa0ae2001c0411206053c0c486e9008209ac0b283670e5624e43ea89191532000a0c4c1b1029d05760208588829f01042c48041120624ac135814f1232195c001414f887e243c020c445008228ac17f8b0a808301042a382450c222ad4226814e80831134122845103e606241b0887d008205720c4c451120e09ac08282450c760d8418c83310522062443788f10e5623e441c846712720bfc0618a7483e707cc4254255956e03045444245889a1114488845104d623e417f8657120d087e3158115093627bc183412d873a0f94096843083e7000417f88530c0e18244288529109106860608a42815710dc055846481bb037406b8764832315f42b4874882e711bc2088a48809f1824027415d90f621f417f414f91f20004486414980620dea09ac7c50c621952089c1b30c3e147450c856b0bd2296c4f940db8ae6191a068c03b0072140a054c81f08922432051c0af0be60522000c0a9000e0bfc068800104d616cc3fc88f301aa101c3158667057a1c2c0b2815d0e3e25dc4f883070972197432f845f0146166436840a98152220c0f982fe81a300044d1409192762272000c0a9022600040484043826e010a000c0d1024a02a4000842301b6001c0b982b881b7220c17f86070c1221d406d888081a309ac05480c302ca000418e80d10e5624e409a82ff0bba001c43e885f088221fa09ac88310aa25e443840d182ca2544423836a81530004054814f0dd2068427c80a9029e22743048003094a0d0413580d1026a16cc161862b14621ca438b871f12ee0d2418384b90cbe04641aa8190834302a40a780010dd202a40a78923113a0d0413581350b660ad44b78a30829f0a1c17f40a984d6068400080d110aa0cc4421816503620cbc4388293020a108c1b08369121e1ca430b8977043e07fc0548319029d087e49188a9166106c619e8b308343034400082ff088a21344d68a0301b505ce17f87d481a30a64000826b01a206842ee8173036224644f0872b1272217c37441b181a21f520d0c0d1121e10fc0014173867a16cc09ac31900010346222826b00020bfc18c85b3067a1774501883914621cac47181b0800316c400080d1022721f40038445110503462d880010c12087c2d880010c0e18141b082cb02e6243c49180d110aa07fc21982fb02a22a14089835f04f61442089c1ff051604d2068c5b10002181c0b9892312560a6408985b3067a03441b288710e56253457f855d16520754444411382e624ac08980d109cd044e13585b1000224ac003811282e716c41b08173048a06843f342458b62273400041738b6200042ec826b048a095422285b3067a244441c80d102e5091613585b100021114122425586ea1eba122c5d912220dd418b8838843f28ac222889c83e7111443e41b184ee241a0d0c451167904c6098866d0bca0bc20c8c2c30c56064457e417783c228520b7c9770e2e04ec09b89ef05e102462d8809082d30a3c0b4413585a204d2097c563025d05b630b8a7a813f223404f415987d62d5209acb170f3904be316849481cb145c0724107800e1e42080c5f5056d03d6003878e81b3001c3bd40bd800e1d4204ac61514ad024600082ff0d7902162f3842c807f0b041704017807e03fc040400185fe24ac17f8927017a0bfc46e87f911e602440648001048a2272000c2ff0ff223cc00080bd11ba024400b8923010a07fc04a89f30ad6285204ac2ff0ff223cc46e80170c3e1ed43e089770e6629ac32e8367026a167c07a409180020bfc47987f9017a187c042820b00061294048889d05761c9410f89f3150e2ca404a81071245025617f88f30ff2237400184a50506109418f409185fe0004068887111e61fe43fd80bd010a000c25280d913e62ca40e680910b6604bc49181ff0c2a149c46381511422025414f80808123187c4b3809081b323cc3fc88dd0c3e1ed43e0821f12ee05643ef865d123e)) (q (ReplayFast.packedGroup 6 0x27408b84730cb2118a08bc11702320f420c2c1d508c105f60be81850101003e00783f084eb0ecc13a43c18baa175c2a983c08167045c0598128838f057c15541c58e7204b209ec68501f1022e27784f10706067454f842e800317bc00780010a7a1492000c08b027a071c000413d811612440e28001801e000404586330c6217dc29d813d09de00440a44491811618cc318852f027b003c00085f70279003e00783dd80062322179c49105e50226248808881eb124407a431d89220c720fac49103e90b3624882cc856f124415b409d892202721e9c4910e7d0646248819087a3124449b414f8922053a021c491008504e62488138877f124455943bd892229e21dac4910f3501962488064874712441e9439d892221da19fc49109f90ce6248898880e3124403842ab8922221a12ec491077908862488688840f124436c41db89221ad20ebc4910d6106b624886ac80eb124403a419589221a52096c4910e8503e6248869081bf12444f340d789221a7203fc4911289005659a8902801f005410580d7064a0004045819d0c6618c431a832b065214bc2d989031106210c15e80cf05ca1c2c38b800f113a2cdc1e8400f864a022c19486310c660054105852f00020f4406b8325110618d42d982bd0116067419588431206033c172870b0f1218c4319801504160ca4297800101be001c2fc85f7072613ec27789270a2a166c09681e1001e141403f83a301f2243a096c5fb067e243a06fc0d7064a220c31a85b3057a022c0ce832b1086240c06782e50e221a5c385871f065221c43188633002a082c29780010bde17ec2fb882109220af43fc88dd072613ec27789270a2a0a3c10c81ad044207840f2804b05f60cdc04e400f832a081a004c009001e076a00ac3dd10aa14fc00085f714490006318863309a2005404584ed0b1e0044005801301ae075c000875701be0ce451d82aa81bf022c2f786330c62163c00580130b22192416d81db15a22c0a045c6330c6217dc06f808b0b1e0044009800b06f614ec279408b81be17dc04540df8c6617dc581867f07b9035e3188633073a17dc29885430c6218cc1ce85f709ea09742fc80d7001e071c009848f0862113c1da812d01bd097631986310bf200bc005848f0861035e31985f90c6214ec2fb839d09ea14cc1ee848f077e10c41da80d707ca09740ed45438c6614ec58145338a7e18c4319839d0bee14c6277844d0c662c0a297c013117d143606183231081070616581c103ee1d140a884350a16015c11740d383a2034a248c8e9088a23ca148c7ad080e28e207ac51901e9053e305814e825b124409642698ad60a4209dc62b04d104ce315813a826304cc098416f8c1205ba19ec60906790dae304836a894b19bc2904457894a115a0c3c4a5030d0fbe25283ee830b0614286417d82fa1432243c4870a1912de25b850c8307060c28644398872143221fc43f0a19102e205850c893f127c286452d8cf2143225ac4b50a19122e245850c8a5719dc28645298ce21432225c44b0a19149e2208a0087af109c1d383d68a4b28e429045238de60862290c00300d507ce0f98a62809f0d2c027429d8e161c5c57e4005857a189400389c5053a062c3da87170e3e25dc0024513859e2cb21f5c59507d5144629f8a1c865f0b0c197410183fe0abc4ba84350201143e1e286028a1b237c48c446f8b0a11ba1e6c631079a11042ad43a182922c6a179c1a5013908763288370817b0d442cf8a69017908661478218827b0e4c552408983d60aec00382f3150604f4505821d04c602245a240f583d612f415d8007019203d43ae8637150203b43858711074a1e2434b873d15f6087402586b48313062405e434587420d120a4c3a102910c061d0830085470e84151417b874205ea259c3a10965142e1d086b287870e841e145098742177a0bcc3a102f10dee1d0837a86ff0e841bf43bf87420efa21ac3a108690b761d082dc81030e840404503878a10b427944ff806e1a3a27cc49b0cda12ba221c6750c3211ea1f9c0c1154503e630b80f908860fca13dc545081209ea273c485019e133c17287130d262b32267c5e50bd6292a266c30d0b6501e627c807886bf22e41af435586aa0d7a080c10106bd0bbe177835e809f013c1af427389f209ca079c0f306bd0816102835e899718341af4095812a0d7a263c8db06bd12ce387835e894f1d041af44958a220d7a13ac4f904e9120e27c86a282b7056c1af448193ee0d7a23dc82906bd11d64e5835e88df1bc41af446b8a420d7a1e8c3d106bd1186444835e88bf22d41af445b916e0d7a228c88506bd080e101835e83fb07f41af41f983f20d7a100c20106bd0e9e1d3835e889316ac1af44418b520d7a21ec4cf06bd07fe0ff835e885b148c1af44278c260d7a212c52d06bd1086298835e881b14cc1af44078a5e0d7a1fdc52506bd0fb6295835e840f13e4103420989f208221f5c51306bd0f86286835e87bf142c1af43d78a1e0d7a1e7c50906bd0f36266835e878b131c1af43a989f20ea21e0c4f90b5d0ee64c2835e87431fbc22287fa808306e402043918c4a2b62148c7bf0f0a0a421bcc76114a90c763488989037a157a0b9c62302e50b7e18e82de80f3102403c85450baa261c1454093800e024a1bac28f03590dae315898a86d3045c053436781da055c085416382c6) (ReplayFast.packedGroup 6 0x20c1b68607004a07dc0f0899710421fe446e8033033a07240e8816110e2247c04d80fd138e12f42bc83370f6a1eec4bb84c50f020ccc535865d09d212642d285a101f20ce41c4868480670b2c0ea807701ba240c23b8a870f6a25dc01982c50eb201461518926806711dc54387bf0ef21eec3af87b512ee1e2438f862b01061fe446e8051164600cc28a80b100ba29244b083650bd6179c403813b1552140203cc029061a0f72019c7bb0ebe1f0436d83231086030c0b38032805321544cb836d001a0f74012802916b50196030809c80a724c45774029910607dc0fd81e110420324014892b00a6249c48780650b6601e419388710ae6118c331891f033a2cba03cc92b10860cd424289eb123e0734597406586ae0c441628843146e12144f5891e80a700a4495882111060194296805306b60d5c2d9836f033a0a8a029c0291256019429684771042220c06481f703f62a1c074890f0f821eec0ce82c50db61d7c0298843062216cc19388710d8201ce597891e80a711dc0648423024a059c071805300650196014892b1042220c064842303f601cc23b806506e205540bc8a87062a03a442180e3121e1f043dd8775033a0b1436d875f06ca00cc1fb822d078101ce0be806506e100a62118883104200a419580e30192129418985b3065221c42a281fb00e609cc1b880970102051c0a58093123e161403c81c305aa028a049c4bd037229bc385890f03ba185c20783ad086d01ce252806580ca10d2014c02900af0c4c2d940299106249c4108029066e015c162890e80af032451b80e1123d00a6410888301fe249a012c3dd001a0db44cb882110aa01cc4418025002a00a404983570b66015c05a80fb123e14fc24840ff851222a207dc9271106038623187b8816b25d421a405786ae10d4041849112ea015c28a853f124e08bc594819d07e902760318116805301cc0128883132e005442a800d00520db2017c1b9136d00a642c8b1505a216cc18080530a8a247c11789270396118c438402580e621541ee800d06da265c4108025125600a417c809d016a0b54169885901c203fc1d0802f043a124c0c3848a81c3216416a82f9032e08741cc802e816b0754487409d904200a417c807701260b5421d81028127277417d4029886a25d444183570b6624ac49387590f961c5439187b906ae16cc21a8083066e24ac3fc88dd0f9e0af4060816505e50096039888310aa0f74006836d132e00940148337086a0d5c0498439121d024e438809308fe02d2049c871161a020c2d982bd0c3e216431d80070ff227143da871f12ee04cc182813b0cba153c487807510d610cc37d818d078500a601288711106208417c80e713ba0bec42c81cb045e0114014802f0126027405ac32710850276060809c812712d425b8370804b024c48f890f049e18ec30b8433082e2cb40e185b3046208bc29c89270ae624d43da89770eb20be416282fb01fe00941cf8a930bfe020427a84310532155c2a9827c8127220c211800710421fe446e84bd0af2243c30b8b2d0b660af431280e10efa1e1c3c0871f0dee1c543dd89f90c8a030406280b508ba024c36e86d3169e08fc08e40e1910606e425e84d1049e139428a8231162a124409f81de815f14b4465892680e70d8c1658855001a265c11780af05d20374039802506ba0382057c3dd10aa27740e0409d82ce06fa006c3dd04fe0db44cb8855055e0a9c28582a1055a249c438819b013a07dc114822304560c944418899123e0c040a88765001a03ec2f885f3138209e45818123015e0cac071415186b62cbc180800107360d1c0e983a9076e163c58185f10bfa0fbc24f82fd090e05360a68464813b21541b6819b0a160d6c1538871055e249c13f809d05f2054c0a683251106226448f853f060200040e181510be62704581865308c9066e285835b055e0a8413f819b136a0be41118233123e2cbc487423392562ccc493419b92560abc493859b054e21c42b9850b06b609fc07d80ff029a0ea40cd81f704460bd417b87650cd2247c532834707ee17143cf894d07b6164c18583910b65066e07d892b124e2ccc48f81c30a7e0c04119815100a617c44e0876509e6066c1c985570b25037606e896286db0f742598854805f2164300802f06d912ce259890e89230d6c21a850b14e10fd648f88830b660af400385b10ff22374495849113e60fd426087b5018a02d438f89770d0a04ec09980f889571c4c3888761127a19f2248c91f0b6224ac59484e50f0624d2180c5ff03a621620a2c58f0b060042051c077028a028a018c27b00620c02239c119022a0ce2074c61f01d1118e15e893e887b121418a43f5910616cc4958b290cc504864d0812087c710f40fc83d6862f0f8c186831687c720b445041d383a61442047c08f095d0d7e00083f0811f023c25541838a5a060c1b841b58cea0d7a066c1ff0a2501be04c85d707c601ba042c0cd071602140da437988ee032452685e50d562952134c477019206cc2b5826906f229321efc42d078a0f7a1d9c00714b9037e06f8ae7035909e629f89b883ab185c21a8a7d0a11007e0fe89ce803b007c00e82e6813b0d6c07d82f880f313c42e9827907e901961588078803325dc38f861f0ade06bc147851d12fa29644e983e911ce068c1a084eb14e617a42f38087097200640998ac300ca))) (q (q (ReplayFast.packedGroup 6 0x130411f82c90346064c1088256805b00b41db404f809e07aa106c16701860cc43fb83830d8e1dd40888abd012d073e4bb862b041a084c19c8673039d084e140823b069a09c2106c567163d08262b989fc824304841ce4181881206020ffc15d1206243c099882115da10fa0fdc3f3104103ee07d813283ef0c8c0bb41ed874e243a0f5c29d12b505762268588818f239c1e840c58be617f431580c6807f00fc17380c502b9077e22485d28297052c13e41d98186030443d41d581ea243a0e7c34f0cc907361a781c2839703d420141c9897e159c27241c3860a0c1c11d8472838317ec32a41858656061449d41478c3e051a0dfc0f501e1060e22a8802827f0b740c141158c4a1c843dd8305060e191411d8119022a04fa0dac5e709a610aa03ec0cf00f906c638a8a6e8337098c2e1419784a2126c1f34191862205da0c6c177062216ca0c5c1ab031503fe07f8176830f05c42e48110828305040bb4185818205da0bec2bd0c4a051a0bcc28f03560aca0bbc3b1108504763d683c50772110c08e845e82e707b435b413f83b6064207ac0f500061f4422687a5072e111409f8a0d13aa222c4d88311107104fe2d880030fa211343d28397088a150407a867508aa228c0b283d9036a28ac0b98817027e20e20b9c00306461f4209fc61f08ee059c0618ab70f6e292421e81730fda23443da87c10f76126c2f387750f8e1b6c3af8097025610bc1e5808708020f4c3a585a10ad21b8c0ca82670cb903d61cb80f5027e217400187d1036a19d429a880b00020fc42c285f1065613bc18f8274827f000c3e880f51242282448840f585521ebc0bb80f500061f4409f8325114504fe00187d101fa132c00187d10a82111447a813f00061f4419583b0827f06e4064816708f201f452180550e260114363869907e60914095813700c2017c42680d7055e097c09f417781ea115414b882281eb283422281771146000c3e881b50a8223d422687a501ea224a0bbc0030fa205d6192891082df0594451413f827e08d207ac0c90c6e00ec0d980f4806301dc145827b00622c12050c0a10d7502ee20980bb085105960a785208013093c0044159849e26a2036c24f00d90546127824a8297093c1264143849e0cd20a0c31b0fc9043608689268263012c146408d8f12231414081e9011a0a0a086c215121903c64b9892681b3050406c40eb865203ac29187e481d70ca44af87e4818f1c5c4bb8afd0cba07841f540b7851e2aaa054c29504b501a60788820805f0af4017405383b20fec50e405192ee1c5c24d8353067605bc0988142809f14540f5814b0f5a05441b081650c36014c42e87a5015205440a58069114607ac0da805106c21eb428a861b0a1a030c18b81e10c5602dc063852b1472084c1e283df009e16543628773021a22943e5871d03620ed44a5845080a71474460405183d6052c3d6851502a2186c0b2836103c2014445e851d01d501460f5814b0f5a01a4451851502a2111430d852b147206d40f082eb04162434488851d08ee24241ef80530b2a0eac086805105261f1a086c33d099903ae28a88fd078a0f5c47c406982ca02a40a58177029607ac03481e10f5a0f7c2ca84d102ea05940548105042608340f380390eba1c2c3898977143e1d8408688a50eaa0ddc17680eb076a1e940ca878d000e192c0bc838702b2147a0bcc007154d01a60ba814b10ba08343ae8711127a1c4c3b08a1f02ca02a4082814b0426079c01c87a50c960444086828706ee22943aa816701d60aac0d683b5097e1a941c584e90d16159c034417781921e920bac39702950596226814a82a305540a540a982a2052c054815103d6052c105851d02ca115440d416588aa0bac1324151829605440aac0030fa105460f58515029619d414d414b841a052c3f281551106000c4648329064e24ac42181510805055600188c90296053e19087e48297052c0aa8039041a08441098883123e000c46488dd02ca210c192830d125616cc2bc81751042114c23f814e82eb243c21d8903087e030c23b8167062a1b1c08841659106000c19188c882c3000c36141558296247c00188c90a2a07ac0f082bb02aa24ac48783a707c216544ae870b12ee0cf402b4155865a247a0a8c2bb05bd053e1a586470f6a1f0438f87030052096a0a5c4d103d605da0a3c573142500460c287e48017004c005801106f904fe4ec8208825f130c09741339146220a091c2c3069627c2047c8a7011e06b208ec553079d045e23b863c82070c3c3f240ff864e1f9207ec3290fc903ee060807c81c7126455840e188220f42046c26f011903763158307034a045a05ac29513e902c62fc86310c660d1421840af88421492052c00d1139028e315804e813b192c1e8409b81ae0d440a7409382be0d4c049409788fe26f2049c0ed02de126c0a14079858e05d2039c0010a1d01be0ff840d0921017620683e280a70f141e7847b040a154c22f4051885a11d200ccaef0f6a1f043dd87030f020062019c0a5082900a6030805f004b0b0c179400d90aa0db400683dd004a07ec014803302fa01440ce81c9044a089c0e881cf123e269c05788cb06e2249c21a8323081601ba028c3dd10aa00940fd802903ee07841b6832512560b2c48781d500ee01cc02980508067243c01483dd134e01e42d9862b00520b2c42a83dd03aa) (ReplayFast.packedGroup 6 0xc342d9834b01660e0401481a5025602fc0208687097a0284197404f8c1200ac01e8033138e1efc3bc87bb0ebe1f0436d87b512ee1ef423f8997011a059c30f8579039a01fc0618abb00720d942348ac709f2133c14385e700c2017c20083d30e9e1d2c3428195034e09040b940418c12073403f85b3058604ea01ec00300d6003c1928076803f007c0154033801e007600181f700d5006e2a780dc801f06fc007861f005615e4099801d0066010400d808d01f61a4c3dd89a500b5006e001806b124e04cc00e800f0066010400d861f0c7600ac01e804f057600bc02dc44b120500f6167803d06ae0492020cab70f821c5410889e88037187c015824700361e1c23f8715042200fe22988208067003c0158133065a0292017c579019e26944ac8b18801f06fc01780770266007401581b9000601ac49389030cde002c18985b300662664007403b805606e44c8803b03621e1a01dc0b901960af4315802b037226443be87870e3e067c381805b0d0a1c1c11d82f3069e03e2019c13300ee000c035802f062616cc15e862b0056249c00584bd1206072c00e81cd00fe02941a5844f011a03040c28167020e1c2c389871f03ba1a640918029060e090c095811908fa00cc096402f80ee06fc099801d005606e40e6807f000601ac49381cb001611e425e803f0a3200bc2d9807d0e261c4434c8761127a043c04288e7121e15ec01d808d0072217c03682530bd61f4a01dc10502da00ec027402f8056146425e80cf037229bc017870b0e220e141c5819f03ba18bc49e8413018d00fe0158927039604cc00e800300d6002c23c80cf037201fc05282bb0eba1c2c3898717143e1a644cb808d06ce00e454d81a100be026a00ec09902660224041802b0af206e40e6807f138e1f0438a87031332023439b803f157e010417886f9057e00741c683bb07aa096c12c828104910266099808901320e5c576845501190266099808908062bb44f44089800601ac0bb8076810704cc0408077037e029415d8abf00550206001817700d500ee0678519149e18dc38587130e2200ec38b87610d2e24f4042808880ef24ac07a8928804f059c23f80c31576275c574842f081e0fdc487849707060e9c2538027076d01be0dc84e70f5d01b623c80c301760272032c133014a00543ae402781ce009a02dc259024e0c2202cc0d701bd013e44e80f5113501162bc82c30c4a030c24281150c8a1d7c3da871f060a090c3cc81c2807b04fc09280f713a100c62aa8553090100b601480388057217448f4027808a0422012c06f01e5008e20e81d306fd007e1a580250712070a00bc6930f022a42009c1030b65002e33783ed0026002c2e8801701ea084c09a40178016004c111832501fa0c4c1f6866f078e005c16e82250baa020401183ed004e07f41f083af003d009e1f680f5121e0e9c1f081e103d5008e101845b06b2052a00bc633002603d40118303002d008e011841b03a9008e0ea84a1094d005e0a9814c801719bc0098441001610142e5802301ea1f12005c00b01ea1622005c0f503da00ac080800b0b9a19342c584490882004c111832501fa0c4c1f681cb0cde03d401880170b9e01640138158802f115c00b842705b100ae07a800b0b9a19342c5855d089211042ca801304460fb40e587c508b200ac0418229005a0c940bb80fd0626072c07a85b111ba1fe448f89030b6604cc42a808d01f6033c03282bd000e0cfc0b3870b0e2624cc530820f0ec20a1c0e7402d80ee05ec01e802d013100ae0f68995002f020422b84270836128400b80aa80171104009866f01ea002c3e280238c661952005c66f07da03f40bb801308820604113800b089207041118325062603d42d881ed121e1424011806d153a0e0c223891f120616cc0998855113a0234027821680470e541f28023076d002e32a863301620d1402d83b700160f94015806c80270fb433780f50ca6035408580130a4e141a085c2a503bd004e06a80fd062603d40098151043a141a009c0d50912123c1f68013088208740cc83ad07c103561928177062603d406a846f08d606741c18467120616cc09980cf12d229ba06ac32501ea119c0bb80fd06260fb40e585b103aa0e9c223808d123e240c2d9813302ce076406a82bd037209dc52f86e50e26103c02286c70eea1d84085842f01ce0e0c25383b7092e04a2115c64f076d005e00b84a683d7247c42a85b3113a07ac099422981ea07b209dc34b0e3e25dc09d8123034a0cf412186810945089e2128a22844b0fb417f42238cde0d7a0d9c49701ce129a0bfc1b313da05fa0a1c56f037212ac3ae4125824a050a036c12500d905de1958176811f13e4047408983660222028c60900a100c61588030807311e401c411d885a047205bc51d016d014e1e28052803f109400f421d8b020f3210ac617056903ce16580f2842703d458041cd8ff203d43fa412987ee12b2046c82101ea207a03fc8dd01ea2362032c5e70bd203f419581b90b7a05da007c2bd000e03d40e588dd0ff22084060816704221c2c38987110e3e09ac34c8697127a0194007891f0a3212f44738b410af604c4046855d00fe1954236861d039a0ce2032c8dd0ff2119c28381290256152403240398186059c0954037806e00e41d987d8842303045a34091812204ca0b1c2c30052058c1794193835e)) (q (ReplayFast.packedGroup 6 0x11dc30f802b06f21b942b284d50e321f1c01383510311009e23b802b05762a6c304861f070a009c0d484e1022e1ed437b807901c1009e23b861f04c21b9436387750f8e07cc04f4021804225c455c84dd0d55008626f84db06f1007e010801f0f5d00960a78132804324ac00fc00300d6003c07e4019801e03fa00bc23d048204f2007c00f089a005a007c01700b200ac007856f003e187c36787b50f821eec3de87bf12ee1c0c37a87810e0a1de40108025035e0a3c28e870707d226ac0d188e7016e095c1e48341097616542cf84c703c2086c01a801904920e5c4cd847f0ce6023a012c017072e005c001806b003e008422a861f001e00ac02c86cf0f7e1de43e086db0d361ed42b7847f00da1fac01284451126014447c88d108fe05ac4bb861f13762aec3f68167018600e42f38411125e04440308ac3091a035c11e86e28043187c007802b0d9e1ef438287bb0f021ed44bb8789002e15bc2cd84bd0a2e181c5228b330e4e034452082371656138c14a825107961b7c3398396803f005c1cb87a9002e000c035802700b211e400b800300d6003c00f802b02d2115428e828f035e15bc06780770eee1e8437f85c3016a14dc0bc859f05221ff447088230ce6059c257401f802e0e5c00b800300d6008400b801f0f5a003c02c802b0ade04cc04087e70f5a02bc037401f802e000c035801f004f04cc010c44502e9007e303802b009e003a00bc589002e187c007802b00b21b3c3de87050f761e043e087030f6a1fe446e856f1206007c0d7828f0a3a00644be87071626068c05b8257068207242cf82490df21bec342874700ea097408d858707fd007e02c80171206187c01587f911ba000c03580a5003e009c09984531042133406184850c3e003c01586cf0f821b6c3da871f0f760d2c0b18045005206ec1c580470041009e15d802e803f029442a8903002e187c007802b00b21b3c3df87790f761d7c3e0869b0ff223742b7805b081a009c4f44017800601ac49583250076112c01e803b1256000c0358057001e0a3c01581331132016446e87f90846007c003851d035e15bc15e89951042030407d8a81002e063c38887210f92017c49e821f0972068c0fa401f8056003c28e828f035e15bc53b82bb003e005c0bf8711019602e437f869702f215b41c6403b80b204cc01e892b000601ac481803b00ae016446e87f9019e007c015800f0ade06bc14780770dfe096c03082570e0e1c8415e8a6f047608fc1798711069e1a5c0fa8aca803f00ac007856f035e0a3c03b86ff04b6018412b870702f21c8428e8a7705762a04056817f0e161c440f381e30e2e1a5c49e896b11ce007c12486f90df6266c34f868500ea09741ce804d01de046c0ab80d90d5d00ee007802b0ade04cc3fc88dd000601ac01d805680ef1a4c170403d8b1224ac001806b064a00f2020c16708f2030c362875b0ee604442178b0f06c900f62018855001e00ac0998059014a0aec0dc8903019e0b94388893d164a243c0208133120600f4041405980b20e5c03b405980ee113402c807d00fe0074099407f801e044c015407d80ee0164001806b03ee01b6007861f005604cc0dc86cf148a1f0438a807d10962bb4036407d800601ac22a817d14a608242d980cd112203244044077801e0164015800300d623743fc80770032063203bc059000601ac05281f700560cb40994071867a16ca02dc6090f7a1c143dd87810f6a25dc3c4800f0c3e00ac2b7859b097a145c53f87270b3a170c2e080e3032d016602c839700ed00c6240803110220f5a02cc059089a01da027c0e50b3612f428b8899009e2c9202cc00300d607dc03b87a500fe003c03e802b026606e4003856f0192020c02c8169042e0dcc1c2807105c617942f484190efa1e1c3c2878112ee1a6c3b087a103e61d54528864b158602da02cc07f00ee016c3d680588107032401581b9001e15bc175875d02861c2c389871106e61c5c4bb8a1f0ec224f43828037010501c60dc856f0e261c443b08697127a1c143258219034602dc038826d0dd5020e32584e5030e02f403885e10779020648280af109501fe03e802b001e145c01e87ad0a3a0166222884d015e244201ec02b001e145c28e8515020a04cc0dc8007000615bc46e87f912060054052806510aa1c2c38987110d26243c38b8977143e1d843bc893d0e0a0e9c14381b5007a13a41c1838b00fe016404085c507ee12a4115407f800e01fc04185b707fa196c330862706a20d4c09c40838c961714258859f0b3205c40e340818b2a19641a1849480b3126c14282950b7219cc02c83bf0482154203fc2950b7e16e4258815f056d01f63eb845500ef0204495406d8306215202dc02b026606e4003800f0ade03942cd84bd14662264027c3fd07f21df4142878912ee28fc068823701c60e9439d873d040e076c313849b0e4d01062138997104202bc411400f8082003c0864041801e072a00dc2c30696048c00d833c807b25dc38b834b06d6169c06281b2806708841e886d5023e029a007c0f1132e02340e6807f000601ac007803d00660104266802b138e1f043818579035e1c1c3dd87810db61ed44bb871f08fe059c0c9821f01660b3405f8681058206b2020c02b007a00cc4e387c10db61ed44bb871f132e023423f816701ea073403f800300d6003c0528609009e) (q (ReplayFast.packedGroup 6 0xa3c5a380eb0e261c440f481e50d321d8434b8375026200bc4a3846708e219542ae833e800f000c099800500120c4c2d982bd02ee03f4003844b1206072c49388dd0ff201a40ec889d01221c2c38886930e2e1c7c4bb83690e0204bc57e83490b3618ac1a581f103de19940148307023212743b487670ed61a1410381d7036e15d4054400980120c9400240098b12002417587d70266003448180150016000c23c816711ba001407e8313168e06ac2d9805509ee290c38587130d8e01240cf869903f6251c27f400f800611e40b382bb0b36255402a84f714ce0a7c38987750f8e178c20880ed0d3205ac19e80170fbd002e0bb80048013162400280fd062605dc3fc88dd104204cc44e89030b6606141a5870b0e261c7c34c802c800b00141cb8403000b002c22a80050f5e002a002c0030016004c07a800508fe00240b784450906113430f80f10ae623e4106881680130024005c90f088e243c49580050016003c21d8821029e0bac05289030006030c23f8b4b156e10f43e087bb0eea1b6c3af8097007210bc4038061010e004200bc1210489003e21d800b000a0c343fc88dd1042227448185b30186230c477843d0f6a1f043ba87c70e3e1b6c0a7836500720f2c030801a801710ec099802b104100160028455000a0e5c0fb80050f5e00144518009888a113440b8aed11f10016201899703ee06445ad892b1042008c099400380060554001829100060554001800f072e03d4078816500121114005819d00321fac147801f122211e4001845502ca001430f80db135e1f043dd87bf00be018403187030ebe1de446888170fda095c42f80bb12c20cc4208849b0042005c0e2400f80060e5c451800902ba1154222800b0f4e0674007847901d22442007c00902ba241412a88148013007400181550012101c1ec852b11461154222800f12222bb440b401f8552000a007c15d11f1002e005800280130074001800f00120e5a007c45500050026004800f000611144dd800311462bb4488400f8006055445180f502ba224448289010576051c0ce800b806a0eac0324009800603fc0aa400380120584201892b07ba002400181f700a605744818ab70f6a1eec487800f12ee1d7c4cb83a7040220843b2885f0bba009a004c3dd0086011c001800d0062002c0e58927051e04cc0ae890311ba1fe429483130b6600242ae803308b20cfc01f40098006003410580470062002401d800b00020b3c0ae8045007a195400f8487004a052442c82ef0129010e018817707b9002e1ee8997008e000c00680310016249c14781330356057448182eb008a208400a804d042211e40b381a100761c4c38880510096012450f86990ec21c042ae81fb048a217c12b81370b8e08e4021404d82ee00c2023c3dd01fa00c64cb81ff125500ae5768902804727542d94009859e0b540048059007a107c02d401188020c6401040058aba15cc008400388060f740028325113a04cc022803b000616cc1a5862b121e109c1d3815a800700141ee800b0006008c4874003800a243c022804d084e017400180310ec900161ee80051256243c0ae890308ee227454387b512ee011401d8481061a165403840058056215444e813305760574481892b08ee062c49588dd113a1fe40ae890308ee00142d9861f05720502015c15d120624ac23b8045081a015c1868019008e07dc01585b3009e15741c186251042191406187bb0ebe2ae202bc92b0c3e04cc206815d120611dc44e804505722a1c48787b5084e028c0c6403185ae0162011c0310045013e022804f00ae00640fc802b00a60dea023c019008d00c6022803b0061008e213804500760e9c102803c8007008c0014065823a000a029c0530005016e0a2800280b301cc00140018002000a02bc0d300050146045800280230044001404f8992000a026c1d30005011e1aa8002808b0f14001403d88c2000a01dc3fb000500d62818002801f003c50a40339606000a017c00f074500ae2798002804b0e6c0014021801e0e3a00fc4ef000500660e88002802714ec001400f89a2000e001815d0f51000e00f8003005e003c00c87d102ca228c01089d50025008600c89bb08aa00662908997005e11dc30f802b001e208400c80c3006600842d88641087a1f043dd87750db61d7c1b28039085e021c20087530d520e2c0334021932e2084017802b0042003c4938269004900ce017861f005615dc1c289708043108c010802f872e100a013c21510c60cdc3cb4021804206fc0078165132e007c09987a5000e00ac2b5861f1376045c06487b50f821eec3de837912e2176c4bb869b0f021c1426f8373070a10442098a5103e6061c561831d03361972010c00300d6003c00f861f132e00ac48180a508ee1824013856b022e1ed43df89770ef213e40128903104215ac08b87bf0ef2252c23b87bb0ebe2b1c3de87050f021ed438b87f911ba005415d82870c96008405e831c804f000c035800f004a265c41080a512061fe446e801f002a009c00f890308ee00ac4cb8821014a0aec54d800f0ff22374002861f0e4a005416d860912e22ae42b285770eb61d8c38a809300ca06a426b87b10065009e23b802b05762a6c304861f004e06a427084d9022e1fdc3da87c10f761c6436387750f8e01e4049875f00f606f4340817101f20e740c440278c12) (ReplayFast.packedGroup 2 0x1484002832500020e5c00088a300060004002866b088a0ea40098455089a001c00483d90016205c3d380410e2e00dc007889280130aa40004007837e00064878447000a0c94001800908960014294817701fa01a40e5800103b21fe446e8133124e240c18985b3057a001c00681ab0a36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R Z2034 u36 36),(R u121 Z2944 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4029,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1183,Z2346,Z3319⟩,⟨⟨Z540,Z4136,Z540,Z540⟩,(R Z1392 u92 92),Z2616,Z3531⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),Z2781,Z3778⟩⟩,⟨⟨⟨Z61,(R Z3957 u60 60),Z61,Z61⟩,(R Z996 u28 28),Z2112,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z396 1),Z4050,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1213,Z2421,Z3359⟩,⟨⟨(R Z625 u5 5),Z4156,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1537 94),Z2674,Z3593⟩,⟨Z866,Z1763,(R u63 Z2817 63),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,(R u108 Z2255 108),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,Z4072,Z452,Z452⟩,(R u57 Z1245 57),(R u57 Z2497 57),Z3427⟩,⟨(R u7 Z725 7),(R u63 Z1560 63),(R u100 Z2690 100),Z3663⟩,⟨Z892,(R u101 Z1892 101),(R Z2880 u64 64),Z3879⟩⟩,⟨⟨⟨Z264,Z4006,Z264,Z264⟩,(R u7 Z1135 7),(R u37 Z2296 37),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2560,Z3469⟩,⟨Z768,Z1606,Z2755,Z3713⟩,⟨Z917,(R u101 Z1939 101),(R u57 Z2923 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u100 Z2056 100),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u7 Z340 7),Z4036,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2361,Z3324⟩,⟨⟨(R Z568 u44 44),(R Z4141 u43 43),(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1472 u30 30),Z2641,Z3545⟩,⟨Z807,Z1731,Z2792,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3962,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1002,(R (R Z2140 u44 44) u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z415 65),(R Z4057 u43 43),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1220,Z2444,Z3380⟩,⟨⟨(R Z675 u30 30),Z4163,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1541 94),Z2678,Z3614⟩,⟨Z873,Z1817,Z2833,Z3835⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,(R Z1049 u5 5),(R u108 Z2259 108),Z3186⟩,⟨⟨Z456,(R Z4076 u60 60),Z456,Z456⟩,(R u57 Z1253 57),(R u121 Z2519 121),Z3434⟩,⟨(R u71 Z739 71),Z1565,Z2700,Z3670⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3883⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4010,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1145 7),Z2330,Z3302⟩,⟨⟨Z494,(R Z4116 u43 43),Z494,Z494⟩,(R (R Z1338 u92 92) u122 122),(R Z2566 u58 58),Z3488⟩,⟨Z772,(R (R Z1631 u28 28) u64 64),Z2762,Z3753⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z977,(R u57 Z2070 57),(R u121 Z3029 121)⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1196,Z2373,Z3332⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4145 u43 43),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u94 Z1529 94),Z2645,Z3568⟩,⟨(R u1 Z823 1),(R u100 Z1749 100),Z2797,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3966,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1018 u92 92),(R Z2168 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z440,Z4061,Z440,Z440⟩,Z1227,(R (R Z2460 u44 44) u64 64),Z3386⟩,⟨(R u7 Z710 7),(R u94 Z1545 94),Z2682,Z3618⟩,⟨Z878,(R u108 (R u100 Z1853 100) 108),Z2859,Z3866⟩⟩,⟨⟨⟨Z179,Z3994,Z179,Z179⟩,Z1077,(R u108 (R u100 Z2266 100) 108),(R u94 Z3200 94)⟩,⟨⟨Z460,(R Z4087 u43 43),Z460,Z460⟩,(R u121 Z1274 121),Z2541,Z3443⟩,⟨(R u71 Z748 71),(R u63 Z1571 63),Z2722,Z3694⟩,⟨Z905,(R u37 Z1909 37),Z2906,Z3898⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4014 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1151,Z2336,Z3306⟩,⟨⟨(R Z515 u43 43),Z4125,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1364 u28 28),(R Z2589 u122 122),Z3510⟩,⟨Z776,(R Z1657 u92 92),Z2767,Z3757⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3953,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z992 u28 28),(R u121 Z2096 121),(R u108 Z3095 108)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,Z1200,(R u63 Z2385 63),Z3337⟩,⟨⟨Z609,(R Z4150 u60 60),Z609,Z609⟩,(R u94 Z1533 94),Z2651,Z3574⟩,⟨(R u65 Z849 65),(R u100 Z1753 100),(R u63 Z2808 63),Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3972 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1024,(R u108 Z2250 108),(R Z3155 u127 127)⟩,⟨⟨Z446,Z4066,Z446,Z446⟩,Z1235,Z2485,Z3401⟩,⟨(R u7 Z719 7),Z1554,Z2686,Z3635⟩,⟨Z882,(R u37 Z1875 37),Z2866,Z3875⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4000,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1101 u30 30),Z2276,(R u63 Z3231 63)⟩,⟨⟨Z480,Z4095,Z480,Z480⟩,Z1282,Z2551,Z3456⟩,⟨Z761,Z1584,(R u101 Z2740 101),Z3706⟩,⟨Z910,(R u101 Z1932 101),(R u57 Z2919 57),Z3905⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4024,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2342,Z3310⟩,⟨⟨Z529,(R Z4132 u43 43),Z529,Z529⟩,(R Z1388 u92 92),Z2594,Z3521⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2771,Z3762⟩,⟨Z947,Z2025,(R u121 Z2940 121),(R Z3933 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3940,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,(R u100 Z2048 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z334,(R Z4031 u60 60),Z334,Z334⟩,Z1184,Z2347,Z3321⟩,⟨⟨Z541,(R Z4137 u60 60),Z541,Z541⟩,(R Z1468 u30 30),Z2618,Z3534⟩,⟨Z803,Z1712,Z2784,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R u65 Z62 65),(R u65 Z62 65)⟩,Z997,Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,(R Z2432 u127 127),Z3372⟩,⟨⟨Z638,(R Z4159 u60 60),Z638,Z638⟩,(R u94 Z1538 94),Z2675,Z3596⟩,⟨Z868,Z1765,(R u63 Z2821 63),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3977 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u108 Z2256 108),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z453,Z4073,Z453,Z453⟩,(R u57 Z1248 57),(R u57 Z2499 57),Z3430⟩,⟨Z728,(R u63 Z1562 63),Z2691,Z3665⟩,⟨Z894,(R u101 Z1898 101),(R Z2881 u64 64),Z3880⟩⟩,⟨⟨⟨Z267,Z4007,Z267,Z267⟩,(R u7 Z1137 7),Z2299,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3477⟩,⟨Z769,(R (R Z1627 u28 28) u30 30),Z2757,Z3715⟩,⟨Z919,(R u101 Z1941 101),(R u57 Z2924 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z2057,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z341 7),Z4037,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2367,Z3325⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4142 u43 43),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1499,Z2642,Z3563⟩,⟨Z810,Z1732,Z2793,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1003,(R (R Z2141 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,(R (R Z2456 u44 44) u64 64),Z3382⟩,⟨⟨(R Z678 u30 30),(R Z4165 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1542 94),(R u100 Z2679 100),Z3615⟩,⟨Z875,(R u108 (R u100 Z1846 100) 108),Z2839,Z3841⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,(R Z1070 u69 69),(R u108 (R u100 Z2260 100) 108),(R u94 Z3188 94)⟩,⟨⟨Z457,Z4077,Z457,Z457⟩,(R u121 Z1265 121),(R u121 Z2523 121),Z3436⟩,⟨(R u71 Z740 71),(R u63 Z1566 63),(R u37 Z2703 37),Z3689⟩,⟨Z902,(R u37 Z1906 37),Z2888,Z3886⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4011,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1146 7),Z2332,Z3303⟩,⟨⟨Z496,(R Z4117 u43 43),Z496,Z496⟩,Z1341,(R Z2567 u58 58),Z3500⟩,⟨Z773,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2764,Z3754⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3949,(R u65 Z33 65),(R u65 Z33 65)⟩,Z980,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z360,(R Z4042 u43 43),Z360,Z360⟩,Z1197,Z2374,Z3333⟩,⟨⟨(R u108 Z587 108),Z4147,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u94 Z1530 94),Z2646,Z3569⟩,⟨Z833,(R u100 Z1750 100),Z2803,Z3806⟩⟩,⟨⟨⟨Z87,Z3967,Z87,Z87⟩,(R Z1020 u92 92),(R u108 Z2205 108),(R u121 Z3137 121)⟩,⟨⟨Z441,(R Z4062 u60 60),Z441,Z441⟩,Z1228,(R (R Z2461 u44 44) u64 64),Z3388⟩,⟨(R u7 Z713 7),(R u94 Z1546 94),(R u100 Z2683 100),Z3619⟩,⟨Z879,(R u108 (R u100 Z1855 100) 108),Z2860,Z3868⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3995,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1086,(R u108 (R u100 Z2267 100) 108),(R u94 Z3204 94)⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,(R u121 Z1276 121),Z2544,Z3445⟩,⟨(R u71 Z749 71),(R u63 Z1572 63),(R u101 Z2729 101),Z3696⟩,⟨Z906,(R u37 Z1910 37),Z2907,Z3901⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4015,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),Z2339,Z3307⟩,⟨⟨(R Z519 u43 43),(R Z4126 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1365 u28 28),(R Z2591 u122 122),Z3512⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2768,Z3758⟩,⟨Z940,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z993,(R u121 Z2102 121),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z387,Z4046,Z387,Z387⟩,Z1202,(R u63 Z2392 63),Z3339⟩,⟨⟨Z612,Z4151,Z612,Z612⟩,(R u94 Z1534 94),Z2654,Z3575⟩,⟨Z859,(R u100 Z1754 100),(R u63 Z2811 63),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1025,(R u108 (R u100 Z2251 100) 108),Z3158⟩,⟨⟨Z447,Z4068,Z447,Z447⟩,(R u57 Z1239 57),Z2488,Z3408⟩,⟨(R u7 Z720 7),Z1556,(R u100 Z2687 100),Z3644⟩,⟨Z883,(R u37 Z1876 37),Z2869,Z3876⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,(R Z1102 u30 30),(R u37 Z2278 37),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z483,Z4096,Z483,Z483⟩,Z1288,Z2553,Z3458⟩,⟨Z762,Z1585,Z2748,Z3707⟩,⟨Z911,(R u101 Z1934 101),(R u57 Z2920 57),Z3906⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4025,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2343,(R Z3314 u127 127)⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R Z1389 u92 92),Z2607,Z3524⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2772,Z3763⟩,⟨Z948,Z2027,(R u121 Z2941 121),(R Z3934 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u100 Z2049 100),Z2999⟩,⟨⟨(R u7 Z336 7),Z4034,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1186,Z2348,Z3322⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,(R Z1469 u30 30),Z2619,Z3536⟩,⟨Z804,Z1729,Z2790,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,Z2124,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z402 1),Z4055,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1217,Z2435,Z3373⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,(R u94 Z1539 94),(R u100 Z2676 100),Z3610⟩,⟨Z869,(R (R Z1787 u36 36) u43 43),(R u63 Z2824 63),Z3830⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R Z1044 u5 5),(R u108 (R u100 Z2257 100) 108),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z454,Z4074,Z454,Z454⟩,(R u57 Z1250 57),(R u57 Z2503 57),Z3432⟩,⟨(R u71 Z733 71),(R u63 Z1563 63),(R u100 Z2692 100),Z3666⟩,⟨Z897,(R u101 Z1899 101),(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4008,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),Z2325,(R u63 Z3237 63)⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,(R (R Z1313 u30 30) u58 58),(R Z2563 u58 58),Z3479⟩,⟨Z770,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2758,Z3733⟩,⟨Z921,Z1957,(R u57 Z2925 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z974,Z2061,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1194,Z2369,Z3327⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4143 u43 43),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u94 Z1527 94),Z2643,Z3564⟩,⟨Z811,(R Z1734 u36 36),Z2794,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1006,(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z428 65),Z4059,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1225,(R Z2457 u44 44),Z3384⟩,⟨(R u94 Z695 94),(R u94 Z1543 94),Z2680,Z3616⟩,⟨Z876,(R u108 (R u100 Z1849 100) 108),(R Z2856 u127 127),Z3854⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3991 u43 43),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1074 u69 69),(R u108 (R u100 Z2263 100) 108),(R u94 Z3193 94)⟩,⟨⟨Z458,Z4085,Z458,Z458⟩,(R u121 Z1268 121),(R u121 Z2525 121),Z3437⟩,⟨(R u71 Z742 71),(R u63 Z1568 63),(R u37 Z2706 37),Z3690⟩,⟨Z903,(R u37 Z1907 37),Z2889,Z3895⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4012,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u7 Z1148 7),Z2333,Z3304⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,Z1358,Z2580,Z3501⟩,⟨Z774,(R u94 Z1636 94),Z2765,Z3755⟩,⟨Z928,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58),(R Z3923 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R Z2086 u43 43),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1198,Z2377,Z3334⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,(R u94 Z1531 94),Z2647,Z3570⟩,⟨(R u65 Z840 65),(R u100 Z1751 100),Z2806,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1021 u92 92),Z2211,(R u121 Z3138 121)⟩,⟨⟨Z443,Z4063,Z443,Z443⟩,Z1229,(R u108 Z2473 108),Z3390⟩,⟨(R u7 Z714 7),(R u94 Z1551 94),Z2684,Z3620⟩,⟨Z880,(R u108 (R u100 Z1861 100) 108),Z2863,Z3873⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3996 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1088,(R u108 (R u100 Z2269 100) 108),(R Z3205 u122 122)⟩,⟨⟨Z472,Z4091,Z472,Z472⟩,(R u121 Z1277 121),Z2547,Z3446⟩,⟨Z758,Z1574,(R u101 Z2732 101),Z3701⟩,⟨Z908,(R u37 Z1912 37),Z2910,Z3902⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4017,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),Z2340,Z3308⟩,⟨⟨Z522,(R Z4127 u60 60),Z522,Z522⟩,Z1381,(R Z2592 u122 122),Z3515⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2769,Z3759⟩,⟨Z943,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z994 u28 28),(R u121 Z2106 121),Z3105⟩,⟨⟨(R u1 Z389 1),(R Z4047 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1205,(R Z2404 u43 43),Z3351⟩,⟨⟨(R Z621 u5 5),Z4154,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1535 94),Z2660,Z3579⟩,⟨Z864,Z1755,Z2813,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1027,(R u108 Z2252 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z450,Z4070,Z450,Z450⟩,(R u57 Z1242 57),(R u57 Z2490 57),Z3424⟩,⟨(R u7 Z722 7),(R u63 Z1557 63),Z2688,Z3651⟩,⟨Z884,(R u37 (R Z1888 u5 5) 37),Z2875,Z3877⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,(R u94 Z1119 94),(R u37 Z2281 37),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z486,(R Z4097 u60 60),Z486,Z486⟩,(R (R Z1309 u28 28) u30 30),Z2554,Z3463⟩,⟨Z764,Z1590,Z2753,Z3708⟩,⟨Z913,(R u101 Z1937 101),(R u57 Z2921 57),Z3907⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4026 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2344,Z3317⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,(R Z1390 u92 92),Z2612,Z3528⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),Z2773,Z3775⟩,⟨Z950,Z2031,(R u121 Z2942 121),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,Z2051,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1187,Z2358,Z3323⟩,⟨⟨(R Z567 u28 28),(R Z4140 u43 43),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1470 u30 30),Z2632,Z3538⟩,⟨Z806,Z1730,Z2791,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3961,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,(R (R Z2138 u44 44) u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z410,Z4056,Z410,Z410⟩,Z1219,Z2437,Z3375⟩,⟨⟨Z657,(R Z4162 u60 60),Z657,Z657⟩,(R u94 Z1540 94),Z2677,Z3613⟩,⟨Z871,(R u100 Z1799 100),Z2829,Z3833⟩⟩,⟨⟨⟨Z152,Z3980,Z152,Z152⟩,(R Z1046 u5 5),(R u108 (R u100 Z2258 100) 108),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u57 Z1251 57),(R u121 Z2516 121),Z3433⟩,⟨(R u71 Z736 71),Z1564,(R u100 Z2693 100),Z3668⟩,⟨Z899,(R u101 Z1901 101),(R Z2884 u64 64),Z3882⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4009 u43 43),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1143 7),Z2329,Z3301⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2565 u58 58),Z3483⟩,⟨Z771,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2760,Z3752⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,Z2064,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1195,Z2372,Z3328⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4144 u43 43) u60 60),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u94 Z1528 94),Z2644,Z3566⟩,⟨(R u1 Z814 1),(R Z1735 u36 36),Z2796,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1017 u92 92),(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z436,Z4060,Z436,Z436⟩,Z1226,(R (R Z2458 u44 44) u64 64),Z3385⟩,⟨(R u7 Z707 7),(R u94 Z1544 94),(R u100 Z2681 100),Z3617⟩,⟨Z877,(R u100 Z1851 100),(R Z2858 u127 127),Z3861⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3992,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1076,(R u108 (R u100 Z2264 100) 108),(R u94 Z3199 94)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R u121 Z1271 121),(R u121 Z2529 121),Z3439⟩,⟨(R u71 Z745 71),(R u63 Z1569 63),(R u37 Z2716 37),Z3691⟩,⟨Z904,(R u37 Z1908 37),Z2894,Z3896⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1149 7),Z2335,Z3305⟩,⟨⟨Z505,Z4121,Z505,Z505⟩,(R Z1363 u28 28),(R Z2588 u122 122),Z3505⟩,⟨Z775,Z1641,Z2766,Z3756⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),(R Z3924 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3952 u43 43),(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z369 71),Z4044,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,Z2382,Z3335⟩,⟨⟨Z605,Z4149,Z605,Z605⟩,(R u94 Z1532 94),Z2648,Z3572⟩,⟨(R u65 Z845 65),(R u100 Z1752 100),Z2807,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1022 u92 92),Z2222,(R u121 Z3149 121)⟩,⟨⟨Z444,Z4065,Z444,Z444⟩,Z1232,(R u108 Z2474 108),Z3395⟩,⟨(R u7 Z716 7),Z1553,(R u100 Z2685 100),Z3632⟩,⟨Z881,(R u100 Z1867 100),Z2865,Z3874⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3997,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1098 u30 30),(R u108 Z2272 108),(R u63 Z3230 63)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,(R u121 Z1280 121),Z2548,Z3452⟩,⟨Z759,Z1580,(R u101 Z2736 101),Z3703⟩,⟨Z909,(R u37 Z1913 37),Z2911,Z3904⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4021,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2341,Z3309⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,Z1387,(R Z2593 u122 122),Z3519⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),Z2770,Z3760⟩,⟨Z945,Z2011,(R u121 Z2939 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z995 u28 28),(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z395 1),Z4048,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1209,Z2412,Z3353⟩,⟨⟨(R Z623 u5 5),(R Z4155 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u94 Z1536 94),(R (R Z2668 u36 36) u60 60),Z3589⟩,⟨Z865,Z1758,(R u63 Z2815 63),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u108 (R u100 Z2254 100) 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z451,(R Z4071 u43 43),Z451,Z451⟩,(R u57 Z1244 57),(R u57 Z2493 57),Z3425⟩,⟨(R u7 Z723 7),Z1558,(R u100 Z2689 100),Z3661⟩,⟨Z887,(R u101 Z1890 101),Z2878,Z3878⟩⟩,⟨⟨⟨Z261,Z4004,Z261,Z261⟩,Z1129,(R u37 Z2291 37),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z487,(R Z4098 u60 60),Z487,Z487⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2557,Z3467⟩,⟨Z765,(R Z1603 u127 127),Z2754,Z3710⟩,⟨Z915,(R u101 Z1938 101),(R u57 Z2922 57),Z3908⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4027,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2345,Z3318⟩,⟨⟨Z538,Z4135,Z538,Z538⟩,(R Z1391 u92 92),Z2615,Z3530⟩,⟨Z798,(R u101 (R u65 Z1703 65) 101),Z2776,Z3776⟩,⟨Z952,(R Z2033 u36 36),(R u121 Z2943 121),Z3936⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
