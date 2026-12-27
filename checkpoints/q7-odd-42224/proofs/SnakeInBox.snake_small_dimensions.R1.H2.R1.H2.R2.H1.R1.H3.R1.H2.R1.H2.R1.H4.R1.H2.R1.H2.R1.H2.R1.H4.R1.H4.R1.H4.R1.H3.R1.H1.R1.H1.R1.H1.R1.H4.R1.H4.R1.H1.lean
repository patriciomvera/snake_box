import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 5436448837) (lf 136904835899593)) (node (node (lf 1433735) (lf 11543830572) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 118761551593620) (lf 1974385)) (node (node (lf 100615582834835) (lf 102266124582956) (lf 100615582834835) (lf 100615582834835)) (lf 104466155389082) (lf 68725718556701) (lf 3252619)) (node (node (lf 12819112095) (lf 14228676692) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 6778806307) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (lf 1908901) (lf 1695823) (lf 1941613)) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 1261025489527668744) (lf 102266795671606) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11658900736126495326236) (lf 69825498701915) (lf 3244303)) (node (node (lf 35736342700049) (lf 125357748158536) (lf 35736342700049) (lf 35736342700049)) (lf 125908377247941) (lf 13134568224772871192612) (lf 3440961))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 62128917192721) (lf 132507057873069)) (node (node (lf 46731190509587) (lf 102264782405656) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 136904298930377) (lf 2089147)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3195163)) (node (node (lf 123708011454621) (lf 17046683727) (lf 123708011454621) (lf 123708011454621)) (lf 44535120453701) (lf 13208337187768711561254) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 6107619411) (lf 61030076833839)) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (lf 1581239) (lf 14967070875) (lf 141304358969537)) (node (node (lf 121506572181645) (lf 13893107776) (lf 121506572181645) (lf 121506572181645)) (lf 1441187619047604256) (lf 141302345490641) (lf 3195179)) (node (node (lf 55528357404707) (lf 139653010145376) (lf 55528357404707) (lf 55528357404707)) (lf 8560262138234951729288) (lf 62129454227529) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 11745419427) (lf 7315497029) (lf 16712081641)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 52232641470535) (lf 13577312605488510992432)) (node (node (lf 118209782145171) (lf 109962706092076) (lf 118209782145171) (lf 118209782145171)) (lf 1024059) (lf 123709890977949) (lf 3326211)) (node (node (lf 14966579355) (lf 15302418532) (lf 14966579355) (lf 14966579355)) (lf 46734143692805) (lf 57731139264581) (lf 3195197))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 58827026554915) (lf 909391) (lf 68726792478821)) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (lf 16174686381) (lf 119311441764505) (lf 679987)) (node (node (lf 14563942553) (lf 109963377180726) (lf 14563942553) (lf 14563942553)) (lf 69823350956079) (lf 69825364451415) (lf 3440913)) (node (node (lf 87045020344130017658339344) (lf 13422788680) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8412634141899923931268) (lf 129757943210148) (lf 3195205))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 1677893637) (lf 109961363914776) (lf 1677893637) (lf 1677893637)) (lf 417829) (lf 9150562459341049888920) (lf 208915598770268)) (node (node (lf 18143888236565) (lf 117660227125306) (lf 18143888236565) (lf 18143888236565)) (lf 140200686117039) (lf 53332690051105) (lf 3178785)) (node (node (lf 8264866511433774596240) (lf 125358553464916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12101532526851584983048) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1744981) (lf 110621361574202983892762670)) (node (node (lf 954848893111279748) (lf 10469629980) (lf 954848893111279748) (lf 954848893111279748)) (lf 1581209) (lf 68725987057755) (lf 141303956250849)) (node (node (lf 990878240020267148) (lf 125357211287616) (lf 990878240020267148) (lf 990878240020267148)) (lf 141300197744801) (lf 141302345474265) (lf 3309873)) (node (node (lf 55528357404677) (lf 15301836900) (lf 55528357404677) (lf 55528357404677)) (lf 12175328519692063703106) (lf 136904835916005) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 15503646887) (lf 14832771277) (lf 1925227)) (node (node (lf 3288604689) (lf 1105987) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 1253401) (lf 117659287601196) (lf 1253401) (lf 1253401)) (lf 532509) (lf 123709890863261) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 16107724912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3326269))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (lf 102816082665643) (lf 1958095) (lf 62129722662957)) (node (node (lf 82814444134824463330082835) (lf 16643981319) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460881) (lf 136903762043081) (lf 25233924200)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705591) (lf 123710025195735) (lf 3277079)) (node (node (lf 123705863954589) (lf 15302516836) (lf 123705863954589) (lf 123705863954589)) (lf 98530627489893313900199942) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 9740205138888510980100) (lf 3473785) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318390292621) (lf 123709085524113) (lf 1067481769849749676)) (node (node (lf 5704491029) (lf 125354526933016) (lf 5704491029) (lf 5704491029)) (lf 1499191) (lf 6376104027) (lf 210015244632126)) (node (node (lf 88521223397525) (lf 131953878499386) (lf 88521223397525) (lf 88521223397525)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3457315)) (node (node (lf 6644080675) (lf 14228095060) (lf 6644080675) (lf 6644080675)) (lf 110514274869385) (lf 1908841) (lf 3227987))) (node (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (lf 4228243495) (lf 1531274456545771588) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 53332555767885) (lf 1157564758855909600)) (node (node (lf 6375612447) (lf 12885917760) (lf 6375612447) (lf 6375612447)) (lf 1153027620231053472) (lf 9445746397716005191888) (lf 3424565)) (node (node (lf 15369281699) (lf 136355548954736) (lf 15369281699) (lf 15369281699)) (lf 1925325) (lf 132506789404873) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 11208532105) (lf 15906480325) (lf 16040960235)) (node (node (lf 9731940489) (lf 1105999) (lf 9731940489) (lf 9731940489)) (lf 11879702701) (lf 999917878962077846) (lf 9445818464107210014928)) (node (node (lf 18143619751945) (lf 131952938975276) (lf 18143619751945) (lf 18143619751945)) (lf 8389140509) (lf 995415378645057692) (lf 3211529)) (node (node (lf 53328528793625) (lf 1597564) (lf 53328528793625) (lf 53328528793625)) (lf 125907840344261) (lf 59930162274341) (lf 3326271))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 53331750395921) (lf 68726792429645)) (node (node (lf 84672462880915) (lf 17046757502) (lf 84672462880915) (lf 84672462880915)) (lf 450611) (lf 123709622493337) (lf 17249018073)) (node (node (lf 120407194837147) (lf 12214829110) (lf 120407194837147) (lf 120407194837147)) (lf 96114251527134608856825886) (lf 123710025162911) (lf 3424537)) (node (node (lf 106113677893785) (lf 16643981391) (lf 106113677893785) (lf 106113677893785)) (lf 7896134315035445444742) (lf 61029808365607) (lf 3424585))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (lf 130304007577741) (lf 8855378520966094717072) (lf 69826572574823)) (node (node (lf 117108525670547) (lf 10201563160) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036711958) (lf 14967087323) (lf 17114587327)) (node (node (lf 121506572230797) (lf 12885450816) (lf 121506572230797) (lf 121506572230797)) (lf 1581121) (lf 123710025212121) (lf 3211559)) (node (node (lf 11476983971) (lf 14362312790) (lf 11476983971) (lf 11476983971)) (lf 119311039013001) (lf 66528037642343) (lf 3391829))) (node (node (node (lf 1302673) (lf 10201653272) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 105015911211163) (lf 53332555702301) (lf 3162371)) (node (node (lf 6375858207) (lf 1695811) (lf 6375858207) (lf 6375858207)) (lf 680003) (lf 9445746397715736690848) (lf 3359031)) (node (node (lf 15369281669) (lf 139654620758136) (lf 15369281669) (lf 15369281669)) (lf 1925315) (lf 15638257865) (lf 3162463))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 6241787981) (lf 16712016101)) (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 120960574849172) (lf 62129856946257)) (node (node (lf 118207768879251) (lf 105564659515436) (lf 118207768879251) (lf 118207768879251)) (lf 532539) (lf 105180088500219139439820828) (lf 3260675)) (node (node (lf 14966595743) (lf 14362001475) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 7181492323) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (lf 1908873) (lf 663631) (lf 62129722712165)) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 123709622509781) (lf 9445818463007429755056)) (node (node (lf 10268893333) (lf 105565330604086) (lf 10268893333) (lf 10268893333)) (lf 1564735) (lf 69825498701911) (lf 3260687)) (node (node (lf 53328528744465) (lf 126457259802696) (lf 53328528744465) (lf 53328528744465)) (lf 117111747289221) (lf 13134568226422339960868) (lf 3522881))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 101553901283135817486237712) (lf 130307900350637)) (node (node (lf 5704425491) (lf 105563317338136) (lf 5704425491) (lf 5704425491)) (lf 3691405347) (lf 123709622395033) (lf 1925307)) (node (node (lf 981871590655615122) (lf 12482895930) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372719) (lf 9371950412022486253726) (lf 3244315)) (node (node (lf 106113677861009) (lf 17047347326) (lf 106113677861009) (lf 106113677861009)) (lf 40136939708425) (lf 13208364209916567142438) (lf 3244363))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 1062944631225090188) (lf 5839151123) (lf 69826438324271)) (node (node (lf 702645114753925252) (lf 10469531676) (lf 702645114753925252) (lf 702645114753925252)) (lf 16711688375) (lf 1794203) (lf 141304358904033)) (node (node (lf 720662262378037388) (lf 116561118134336) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953575601) (lf 123710025113761) (lf 3440943)) (node (node (lf 6778298403) (lf 126459138850916) (lf 6778298403) (lf 6778298403)) (lf 8560262142083443769480) (lf 66527500738633) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 15503515811) (lf 7315628109) (lf 16175145161)) (node (node (lf 2214731785) (lf 12885426183) (lf 2214731785) (lf 2214731785)) (lf 62125695688749) (lf 52232641470487) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 11543371820) (lf 118209782210711) (lf 118209782210711)) (lf 8389091373) (lf 121510733455517) (lf 3350935)) (node (node (lf 12819095703) (lf 15435874371) (lf 12819095703) (lf 12819095703)) (lf 55530236715013) (lf 57731139264549) (lf 3244349))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (lf 10994520702001000833058) (lf 1712335) (lf 59930565189677)) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 123709622509769) (lf 203416228479026)) (node (node (lf 7969714099905612644488) (lf 13893025846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956063) (lf 69825364418591) (lf 3358995)) (node (node (lf 87046201075363972919820304) (lf 14228774996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (lf 3020201997) (lf 123709085556881) (lf 130307497500845)) (node (node (lf 46730922074117) (lf 13892780056) (lf 46730922074117) (lf 46730922074117)) (lf 417813) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 2214830101) (lf 123157785346106) (lf 2214830101) (lf 2214830101)) (lf 140200686117023) (lf 53332689952801) (lf 3277089)) (node (node (lf 8265006124671624741008) (lf 126458065109076) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12101532530700077023240) (lf 127558852591782) (lf 3391821))) (node (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 51132995625029) (lf 132507192090855)) (node (node (lf 1237015) (lf 13892812828) (lf 1237015) (lf 1237015)) (lf 2040001) (lf 53332555816989) (lf 141303956250817)) (node (node (lf 990879889489035404) (lf 126456722931776) (lf 990879889489035404) (lf 990879889489035404)) (lf 17248559281) (lf 123709890961569) (lf 3326257)) (node (node (lf 6778298373) (lf 131956831289446) (lf 6778298373) (lf 6778298373)) (lf 1695949) (lf 128108608659657) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 15906513101) (lf 7449976939)) (node (node (lf 5436088337) (lf 1597575) (lf 5436088337) (lf 5436088337)) (lf 11215908654132681342992) (lf 1540278906820018198) (lf 132507192107185)) (node (node (lf 18143619768341) (lf 123156845821996) (lf 18143619768341) (lf 18143619768341)) (lf 1024065) (lf 121510330736797) (lf 3547567)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 97926681079912863791333380) (lf 59930430971973) (lf 3211583))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (lf 129204361732267) (lf 1712209) (lf 68727060930637)) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (lf 16174817457) (lf 119311441666201) (lf 3080313)) (node (node (lf 10404369013426501156891) (lf 125356540198966) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823216672815) (lf 140202833862875) (lf 3326231)) (node (node (lf 106113677910169) (lf 15435874383) (lf 106113677910169) (lf 106113677910169)) (lf 98531217785703672605851654) (lf 1892455) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 132505178546321) (lf 1957999)) (node (node (lf 5704425477) (lf 126454038577176) (lf 5704425477) (lf 5704425477)) (lf 34638307680279) (lf 6241869907) (lf 210015244501054)) (node (node (lf 88521223397517) (lf 136351925076026) (lf 88521223397517) (lf 88521223397517)) (lf 140200551866527) (lf 1585320401457348640) (lf 3178789)) (node (node (lf 6644097059) (lf 139652204838996) (lf 6644097059) (lf 6644097059)) (lf 128107668906183) (lf 62129454243941) (lf 3277139))) (node (node (node (lf 385041) (lf 3506559) (lf 385041) (lf 385041)) (lf 7449468967) (lf 1531274456545771540) (lf 132507192058031)) (node (node (lf 47830836387863) (lf 125354795368476) (lf 47830836387863) (lf 47830836387863)) (lf 4228341803) (lf 68725987057749) (lf 1157564758855909568)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (lf 1597507) (lf 8302034753247350751392) (lf 3473717)) (node (node (lf 125905692565667) (lf 16107143280) (lf 125905692565667) (lf 125905692565667)) (lf 1794255) (lf 16175145191) (lf 3195229)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 1450151) (lf 13758931085) (lf 1941739)) (node (node (lf 10805715085) (lf 1695879) (lf 10805715085) (lf 10805715085)) (lf 106114751783085) (lf 122060287959190) (lf 9445818464107210014896)) (node (node (lf 1261025489527685140) (lf 136350985551916) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 368669) (lf 1008927826794610844) (lf 3326217)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 125908377215173) (lf 13134568226422340206660) (lf 3350935))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 62128917192777) (lf 59930162339885)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (lf 483379) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405495) (lf 140202833862815) (lf 3473689)) (node (node (lf 123705863938201) (lf 16644694136) (lf 123705863938201) (lf 123705863938201)) (lf 8486430125394151096454) (lf 61029808136231) (lf 3457353))) (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (lf 792728653582860428) (lf 5839167571) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 94568469331996) (lf 86321931657349) (lf 86321931657349)) (lf 1396146124410372118) (lf 1810651) (lf 1153061708313116862)) (node (node (lf 88521223348365) (lf 13087801408) (lf 88521223348365) (lf 88521223348365)) (lf 4362592305) (lf 123710025212113) (lf 3227943)) (node (node (lf 93469629776035) (lf 126458870415456) (lf 93469629776035) (lf 93469629776035)) (lf 8560262142083443769540) (lf 62129454243913) (lf 3424597))) (node (node (node (lf 1433745) (lf 10469212167) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 121510599237781) (lf 140203773452463)) (node (node (lf 84023517438318590189256710) (lf 10469998620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819325099) (lf 68725987057693) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 1597519) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 811075) (lf 9445746396616225063072) (lf 3408183)) (node (node (lf 125905692565637) (lf 17046683772) (lf 125905692565637) (lf 125905692565637)) (lf 1925339) (lf 136905372803301) (lf 3211615))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 10846928735012479320070) (lf 7315529805) (lf 15638241481)) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 990910679573102740) (lf 62129856716849)) (node (node (lf 118208171548823) (lf 11543273516) (lf 118208171548823) (lf 118208171548823)) (lf 483373) (lf 105181121531399715726917660) (lf 3285391)) (node (node (lf 10671579287) (lf 14362894422) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 6913024035) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 1044931881714614408) (lf 647239) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460909) (lf 119311441764553) (lf 811091)) (node (node (lf 10268876937) (lf 12214362166) (lf 10268876937) (lf 10268876937)) (lf 69823350956091) (lf 53332690001951) (lf 3293455)) (node (node (lf 53330676293657) (lf 131954818023496) (lf 53330676293657) (lf 53330676293657)) (lf 125908377182341) (lf 130307766132933) (lf 3547567))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 1946361877) (lf 10201096216) (lf 1946361877) (lf 1946361877)) (lf 3691405331) (lf 8265118743802991411352) (lf 1794235)) (node (node (lf 981886983952621714) (lf 13893058618) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372703) (lf 1843297) (lf 3277083)) (node (node (lf 123708011454617) (lf 117661971955796) (lf 123708011454617) (lf 123708011454617)) (lf 44535120437257) (lf 130857454854342) (lf 3260747))) (node (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693858444) (lf 6107586579) (lf 69826438291503)) (node (node (lf 954848893111279762) (lf 13087506460) (lf 954848893111279762) (lf 954848893111279762)) (lf 1499289) (lf 1810525) (lf 141304358904001)) (node (node (lf 990879889489084564) (lf 117660629778496) (lf 990879889489084564) (lf 990879889489084564)) (lf 12953575585) (lf 141302345490593) (lf 3178801)) (node (node (lf 3020201989) (lf 131956697071716) (lf 3020201989) (lf 3020201989)) (lf 8560262142083443753096) (lf 66528037642313) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 12282355879) (lf 100344827939109294114897932) (lf 16712016073)) (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 47834326425623) (lf 13577312605488242360368)) (node (node (lf 6715326495144419672198) (lf 13892943916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389091357) (lf 123709890928845) (lf 3416479)) (node (node (lf 14966579351) (lf 15436636262) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609451) (lf 1695943) (lf 68727060930661)) (node (node (lf 5570207763) (lf 16107044871) (lf 5570207763) (lf 5570207763)) (lf 132504104607917) (lf 136904298930391) (lf 2039929)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3211543)) (node (node (lf 88521357631641) (lf 14362992726) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 127558718357668) (lf 3260741))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 132505178579089) (lf 1080994218402152652)) (node (node (lf 5704458261) (lf 116558433779736) (lf 5704458261) (lf 5704458261)) (lf 303125) (lf 9150593986187708924056) (lf 69826438225983)) (node (node (lf 6241394717) (lf 125356808634426) (lf 6241394717) (lf 6241394717)) (lf 105015911309487) (lf 53332555735073) (lf 3359011)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (lf 12101532530700077006856) (lf 1071984270166769830) (lf 3178833))) (node (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 46734814781461) (lf 140203907735787)) (node (node (lf 30238247673875) (lf 116558702215196) (lf 30238247673875) (lf 30238247673875)) (lf 2039961) (lf 68725718605909) (lf 141303956119745)) (node (node (lf 2214846487) (lf 131954281152576) (lf 2214846487) (lf 2214846487)) (lf 17248559265) (lf 141302345474257) (lf 3375413)) (node (node (lf 10773348923200854310916) (lf 136354877866086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1679555) (lf 15638257893) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 14027432077) (lf 7449960547)) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (lf 11216124826914795126800) (lf 1540282755446259734) (lf 141303419363537)) (node (node (lf 13745439023113) (lf 125355869110316) (lf 13745439023113) (lf 13745439023113)) (lf 4362444829) (lf 1008927827197329612) (lf 3383707)) (node (node (lf 18144022470681) (lf 16644595832) (lf 18144022470681) (lf 18144022470681)) (lf 97926681115943859833552900) (lf 59930430971941) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102815948431523) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 10403094675) (lf 1015815) (lf 10403094675) (lf 10403094675)) (lf 16174686353) (lf 123709622493385) (lf 25233924200)) (node (node (lf 87421711769747) (lf 131953610063926) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 123710025195679) (lf 3375385)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 98531217821735768159698950) (lf 61029942616135) (lf 3293511))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (lf 95119232770189) (lf 132506252353681) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (lf 34638307581975) (lf 6376087635) (lf 1720444884026638398)) (node (node (lf 121506840682651) (lf 12483264570) (lf 121506840682651) (lf 121506840682651)) (lf 140200551833759) (lf 1585320401457250336) (lf 3227941)) (node (node (lf 87650737709102135901454371) (lf 125358687682646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 114912455598217) (lf 66527500755045) (lf 3342675))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 4228341787) (lf 53332555767837) (lf 1157564758855778496)) (node (node (lf 4228112407) (lf 13422362691) (lf 4228112407) (lf 4228112407)) (lf 565315) (lf 9445746397716005191840) (lf 3506485)) (node (node (lf 11611185285) (lf 139654083887216) (lf 11611185285) (lf 11611185285)) (lf 1925327) (lf 136904835915977) (lf 3244381)))) (node (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 1908903) (lf 15906611405) (lf 15906726059)) (node (node (lf 14026940557) (lf 14227767303) (lf 14026940557) (lf 14026940557)) (lf 132503030849709) (lf 118761685827734) (lf 8892402629997261095088)) (node (node (lf 1261021641035644936) (lf 11543740460) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1024045) (lf 1826911) (lf 3162383)) (node (node (lf 18143888220177) (lf 13893173320) (lf 18143888220177) (lf 18143888220177)) (lf 117111478853765) (lf 13134568226422340206628) (lf 3375425))) (node (node (node (lf 319495) (lf 3539313) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 53331750363153) (lf 110016382146554406048989228)) (node (node (lf 1677893651) (lf 94568200896536) (lf 1677893651) (lf 1677893651)) (lf 417827) (lf 119311307448473) (lf 2089195)) (node (node (lf 120407060603027) (lf 12482797626) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405487) (lf 140202699612375) (lf 3490073)) (node (node (lf 106113677893777) (lf 1015887) (lf 106113677893777) (lf 106113677893777)) (lf 8486466157489704943750) (lf 13208364209916567371846) (lf 3490121))) (node (node (node (lf 13490069641) (lf 3391869) (lf 13490069641) (lf 13490069641)) (lf 1062946280693907620) (lf 6107603027) (lf 69826572574767)) (node (node (lf 117108525703317) (lf 100066027552796) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973036613654) (lf 14832853147) (lf 141304358969585)) (node (node (lf 121506840682645) (lf 109964048269376) (lf 121506840682645) (lf 121506840682645)) (lf 4362592289) (lf 141302345490653) (lf 3309863)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 66527500755017) (lf 3473749))) (node (node (node (lf 1695889) (lf 10470088732) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 120960776315076) (lf 9372026984762365821102)) (node (node (lf 84023517546408279781031942) (lf 139648446742556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819325083) (lf 68725718556749) (lf 3195139)) (node (node (lf 10805829787) (lf 1695939) (lf 10805829787) (lf 10805829787)) (lf 1614019) (lf 6913040483) (lf 3424567)) (node (lf 1368103) (lf 1053962173398220994) (lf 132506789388489) (lf 3244383))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 10847144907794593103878) (lf 6241755205) (lf 136905372803273)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 118208171532435) (lf 13087637548) (lf 118208171532435) (lf 118208171532435)) (lf 483357) (lf 123709890978005) (lf 3293443)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 1876069) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 778319) (lf 62129722712109)) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 136903762043093) (lf 811059)) (node (node (lf 14563877013) (lf 13087719478) (lf 14563877013) (lf 14563877013)) (lf 69823350956087) (lf 69825498701855) (lf 3326223)) (node (node (lf 53330676293649) (lf 136352864600136) (lf 53330676293649) (lf 53330676293649)) (lf 7822338331541218279556) (lf 129757943210180) (lf 3178821))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 9150593986187843240088) (lf 8389501021)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 140200686117047) (lf 53332690051153) (lf 3522847)) (node (node (lf 123708011454609) (lf 123159530176596) (lf 123708011454609) (lf 123708011454609)) (lf 12101532530700077023300) (lf 130857454854310) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 102157552558725185994768402) (lf 110620845065368920025317422)) (node (node (lf 954846693886673028) (lf 109961632350236) (lf 954846693886673028) (lf 954846693886673028)) (lf 2039991) (lf 53332555817045) (lf 141304358772929)) (node (node (lf 990879889489084556) (lf 123158187999296) (lf 990879889489084556) (lf 990879889489084556)) (lf 17248559295) (lf 123709890961617) (lf 3211569)) (node (node (lf 6778363941) (lf 136354743648356) (lf 6778363941) (lf 6778363941)) (lf 745549) (lf 132506789404901) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 14027432133) (lf 9150666052579048063176)) (node (node (lf 5435957257) (lf 1597447) (lf 5435957257) (lf 5435957257)) (lf 62125695672337) (lf 1540282755446358086) (lf 13577312604388730732592)) (node (node (lf 7895918115861830975622) (lf 116559775957036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 532525) (lf 123709890928797) (lf 3449251)) (node (node (lf 14966841503) (lf 16107044931) (lf 14966841503) (lf 14966841503)) (lf 55531042021381) (lf 59930162520101) (lf 3309885))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 96218878664867) (lf 1827023) (lf 62129722662989)) (node (node (lf 5570224147) (lf 16107233392) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 123709622509721) (lf 25233924200)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3227927)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 129757741613220) (lf 3293509))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 97318390292645) (lf 132506252353737) (lf 1080994218401956012)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (lf 169328146415636) (lf 1794139) (lf 210015244632158)) (node (node (lf 6241361941) (lf 126456320278586) (lf 6241361941) (lf 6241361941)) (lf 105015911309471) (lf 1585320401457348688) (lf 3391779)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 119310502125765) (lf 130857387475110) (lf 3342673))) (node (node (node (lf 918820095555379332) (lf 3441023) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243499) (lf 51132995510293) (lf 132507192090799)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 136352328237208) (lf 51133398294557) (lf 141303419248833)) (node (node (lf 4228128799) (lf 136352327729216) (lf 4228128799) (lf 4228128799)) (lf 141300197630113) (lf 141302345441441) (lf 3391797)) (node (node (lf 11611185315) (lf 15436054630) (lf 11611185315) (lf 11611185315)) (lf 1794253) (lf 136905372803303) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 1368229) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 82209907429036952849055752) (lf 1695751) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11216124835161333661712) (lf 122060287959238) (lf 141303419347177)) (node (node (lf 18143619768329) (lf 126455380754476) (lf 18143619768329) (lf 18143619768329)) (lf 8389140525) (lf 1008927827197329564) (lf 3178761)) (node (node (lf 35736342749209) (lf 1015875) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 57731139018789) (lf 3309887))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 62128917192781) (lf 62129722466349)) (node (node (lf 10403111059) (lf 1106044) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 136904298930389) (lf 25233924200)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 96111964126363120197550110) (lf 140202833862871) (lf 3408153)) (node (node (lf 88521223381137) (lf 16107823216) (lf 88521223381137) (lf 88521223381137)) (lf 127008023060679) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (lf 130303739125901) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711974) (lf 12765570287955625000986) (lf 141304358887647)) (node (node (lf 86322065875085) (lf 139650460008506) (lf 86322065875085) (lf 86322065875085)) (lf 9371806279240076607646) (lf 1585320401323032608) (lf 3162407)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 128107668971721) (lf 57731273498697) (lf 3375445))) (node (node (node (lf 1187975) (lf 10200743943) (lf 1187975) (lf 1187975)) (lf 91277957943850287122169894) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 131951865233436) (lf 47832446984211) (lf 47832446984211)) (lf 11584834533905444192282) (lf 68725987057741) (lf 1157564758318907584)) (node (node (lf 6375596055) (lf 13423370312) (lf 6375596055) (lf 6375596055)) (lf 581699) (lf 9445746397716005126304) (lf 3522869)) (node (node (lf 15369347237) (lf 16644014200) (lf 15369347237) (lf 15369347237)) (lf 1794243) (lf 16712016103) (lf 3277149)))) (node (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 1351817) (lf 14832738445) (lf 16040943787)) (node (node (lf 11879456905) (lf 14228185172) (lf 11879456905) (lf 11879456905)) (lf 12953460911) (lf 999917878962077846) (lf 9445818464107209818288)) (node (node (lf 1261025489527685128) (lf 139649520484396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1024029) (lf 53332690034775) (lf 3211535)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 125907571875973) (lf 13134550210374361710628) (lf 3408193))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 62127843385361) (lf 132507057873125)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 136903762026649) (lf 2089179)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405471) (lf 140202699579551) (lf 3522841)) (node (node (lf 123705863938193) (lf 1695868) (lf 123705863938193) (lf 123705863938193)) (lf 1646665) (lf 13208364209916567371814) (lf 3162443))) (node (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (lf 8707655931444491223180) (lf 5704933395) (lf 69826438324327)) (node (node (lf 117108257235077) (lf 102265050841116) (lf 117108257235077) (lf 117108257235077)) (lf 104465886920854) (lf 1827035) (lf 141304358969569)) (node (node (lf 121506840682637) (lf 12885549120) (lf 121506840682637) (lf 121506840682637)) (lf 4362477601) (lf 123710025212065) (lf 3326247)) (node (node (lf 3020202019) (lf 15033401440) (lf 3020202019) (lf 3020202019)) (lf 8560226109437932765320) (lf 66528037642341) (lf 3490133))) (node (node (node (lf 1302663) (lf 11543085063) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 120960776315028) (lf 9372022478413690945710)) (node (node (lf 87421443301523) (lf 100067101294636) (lf 87421443301523) (lf 87421443301523)) (lf 12550758555) (lf 51132995575837) (lf 3227907)) (node (node (lf 10805829783) (lf 14227767363) (lf 10805829783) (lf 10805829783)) (lf 1630403) (lf 7181475939) (lf 3473719)) (node (lf 30239724199971) (lf 1679437) (lf 16175145189) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124a5e4c3ed07ee14525e3c43b0d1d146e04386750d361a7c2fe841108ad145e28d83ef0a2d2f164448086941b1b0449f8a0c978703ac28e849a9783116c5a34bbf83f216a25dec0671776005402a81f5014a096c225823907f92eee0f78bb9846a096a5dbc23503b52ed60ee81ef03ea2af400a80bb176704ec0b2451f88c2147c2474bb190c21b225d7c067036e05aa5d6c8570df2000a3d5c8470f552eae13482d6975309a43444ba7819a03440d44ba581ea04725d1c84d109e20d25d0c0ed02392e7e2798b1c973b2a3423847e78aa61c3e38787e694e729cc03a4b9b8f920fa2527c0cd09e60484527876e97330ae416d4b97887a0f2a42ec70d10b92dd65ba89fa972b10ec35b8aad955a21325c9c0cd02412e4606d80d500290e262ed8389171e17042de82010caa28725c7c5830b0a28725c6c4f308e52e2e1db85c4971303c40768a2496bb0e1c5ae4b8788760f325c2c7d910ba11e436483810c4216ba3b7c76f0fb22e0e16786a908e52e0628e84a096ff1b0c5bec6c507f92dee07a82d896f30ebc2e04b7785560a6c0434b75862625ca508c293142201d240ac8150b352b0e0cf8556902b2b0c40a4b7390122a8239cc84f0e712dc62fb86ba8e271c4c39f4b6f8e3e01d25b6c3af16d715f42de4b69831205122fac5f50d751c563bc871516cf21243594b658d4a16725b1c45b0d6a2a342394aa18876155a51fca3f15412d863e183e895431f644088aa096bf293c3ec4b5d8afa166a5adc54902352d661c385e10b452d5e0d2811a96a303445a84aa19542167a5aac51d0aa12d4e1c38aa896a313d45a7c38708f12d360fb85a896970e0423c4b498c0a16a25a3c0cd08e92d162ee86b495c3130c5704b43874216ba3e2c7f70e0b0fa438287c4968301b41324b3f872e129423e4b3d8d6e046c429873d901a1cf259dc39f0b592ce621d83ca966f0edc2f585ca966b00ec01e82da966721ac3f147958e4620ac3ca4b318142021a597c1fb03e60052596c3a108f92cae1cd85eb0b592ca60fc83a50b592c9e298849685430a840434b2581be1202591c60b0d452c861cb847c963f0adc151808684f7028413d8086963b217436447bf87261efc42b87a68df71bec3df83e896371aac235859a963315f42ce4b1790b21bf258ac4410d1d2c4e1de85f907712c461be85ae961f02340458360961b184c30a859a9617062427085408793116c24840998792023c1e34023844a0b94011809900c12c260dc81bb12cd2c1e43087db909e1f6a582c33105b12c0e2618aea95db08c45764b018612230257fc39b0b4d2bf632c868695f70edc2504af98462021a57bc7c107d12bd612b816695e70ba44464af192420c1447f4aef86a20d4c0434aed826e021a575c1bb02552ba609f83fc95cf1b044fd4ab5867a2ad2572c5230da52b8e14c808695c311142bd4adf8e1a1f6256ec30f0606240256dc3490696021a56cc4f30aad2b5e526847495ab0c4c46c4ad3862623ea568c30f06262472567c31313ed2b361db849c959719cc34e4a8b95162aea564cabd158f1dbc386c70d10961aca562c31f11b12b0e41c886295830e6c2d6420983de0a641048224957f0ae4518ca31059d2af615c82ce957715f42ea859e957300541be837f07c12ade18f89d0956b0cfc0434ab384f206040434a1b94362042558c29f010d2abe42f8810953f2a7c5494aad8aae1c3e3878808955707140954aa988b611d2553c647055a113c37786a295172044386884b15152a96387884d0d612a8e2ef86b08e8321643a04aa18d4a11d254fca8d0d692a7654e82a5055225b254ec9030566246254dca3f10212a661528a9783ee18141124a9585d2240a549c4f508f11d8642c876095230ba44b44a8f88ea2a3650f884a95171754358498193020052544c2ed05d225ba543c5d90d612a1644f89ab010d204e4278812950724fc444801495031c3c3ed847894ff0acc34d4a7d85661a820a1c189028529ee19886d294f3046c53bc77910d61cd232dc65b0caa29d603a83e914e71c7c538c8590f8129be287847e901720344054a6d90ba217c4034a6b945a20ca534ca6510612076427881c94cf0e9424147838e261e0a532c86b10d1298e427884c94c317b42e34a5f9452212252ec185016e043252dc5230aa5296628e86ce94af21bc3bec84f0ef92956437884f0fcd294e288850907f929463898776949f217c39b4a4d8e221dd2525c0d708fd292618989a8948f20fc3554a4588b614042394a4380ea014438e88570e2d29063db870b80ea1c2c3934a3f8e1a28f642586b094770c244a04a3980ce029207fc0ff017128de0ec8214946b0ab41b84a33836a071c0434a318eee1ad438988548fbf17ec3ef4a2f870211d23efc6470b511c4638887de83af099413081d7048128b642f885c9457289c4244a2990d62062513c86b0ef1289600180750dfa216438f4a2380061c0638086fe944320e440a47a38e261e8a50fc85f0fb1287600183e90dfe211c3e147718e1e1dc2384c0030e161c2250dc85f109528664258a1790be1dba50ac2a90d35284e03a829514231c7442b8764941f0be41304a0d8d7a1afc1fe4a0b837e06c40434a0983820dc2503c0f509252816101865b0b7d280e24886a905b1280621b84f90aad27fe1cd847c93fb27f44f185d913c927f62ef85d513d5) (ReplayFast.packedGroup 6 0x21845ebc76f04720774604825c97632134130884f0c422ec22b4c4e508d22f5c2b486b3109a212c427885f10c21f6418488c112a203343b784790d9207741c086210c5a2534609c6050b61304632c894e97af10ac21689b711960334359884d1096213c42f88610fb211cc23c845b07021b244d6862d095626c430283da8ad314240e08c110ad22ad4504856d17d60df41bf8bd704460f72608c451182115a60e085090ace15a41b88ab51823017428c4105820a14e424c4c0f863e301618488de82bb0c7424f851b077e1394608815d120a242c47f8919117a1acc066884d10962b24427885f10c21f64239847908ba008436485990c4a1efe31987bf07d12c7626d851482bb0a942348517180a05740af8c1b09ca307460c84e50d660c24425885f08d2303446080cd0ede07746098b1c980b0a9460c8c1b09ca0c2423485170ad630746078c030ba218146024c1d8082011445288af110a2a5c45385df173d306e2348517037a0aac033805d0ad6058c05284dd0822145260cc6b31096217c3ec884d109e2024430884910d621a43bc846917f213941918c1718362ad41a080371132224445288af110a21e445c82b905ae0b640668c1898370c8c18487d9111223044a88921129624f4443894315b6033415c82d705b2255c60cc76f08f21b4401081cf0d921a0c32e8ad903462e2260bc4690a2e01ec0de82ab00ce15ac0b184dd0a2a0fc420e8a0f03ad2e4609b8301046a09445c8816298230ba424f4c0786721e563ca80748e4720ac391456b82c21aca28dc4e50a360ba4603856b0082304402e82ad0c16303a608c4e50a360ba4603856b008201242348bf90646304455a8adb0d66212442a884b10d61e9442f877910d21cfc3ec8309124223044a5893d110e250c4ab82b905ae0b640668b930da22b2423c81a304e630560e780211711304627282e9180e01742b54c0791fe22f435980cd109a212c564884f10be077443087d908f20e0436486210b3224542fe85b08ad7146c174846917f2145c2b58c071821304e3108264982311a428b856b055a139430586b3181e212c022887910be089406681dd0edd303e234851709ca1acc426884b109e217c43087d90612058460688c112420334564847903ba0e0436486210b3216c44a64c0d8a2e2fe46018155035e021c118830082c3212c42f884d109e218427280bb02c21dbc0ee8c0b84ca302631086c8980f0ab43058c07008a221443c8225019a0774564456b855a06f42b54c0786462ad4359884910d61de418488c11242033415c82d7159207f40ee82249807136c601841d0a2930164a58921173e2532601cbf90a2e136c28a841f02c62ff6576826097f30fac1f985149473252c4ab8523129115ae2298a388a3715ac28d4bf78c921a7a558c3230da622e455a89568cdb2f5c5ec4519814a107c03385188ad711a43778bfd055a113c30586a30c8219b45fb8041089e1bbc2b58bd7156115ae2b5831f06120dc455a8bf897ef1bbc22782ad17fa182c5538bf700162ac25fbc44f0c161a8c20e846907562fdc1ef4c01819a22ea1d5c37d07552fde1bf8ab189b62f62336c41d038e0174052806709b6146228dc51b123e23fc15c890d1102241c482844f0dde1a041df84e50d662124426831f10d6213c46d886910c2070452986c90c2219b448884ab0af2147429c86d3163e208e19183708cdb1acc425885f0fb22124435883f08b62fc4355847308121634069863d07261eac411451b8dde146c336855f863e236a28dc6ef17fa1bbc22782ad17ee11a42a286cb0a361394359884d1096213c42f88610fb20c242af876f08f20c7c5fc86c90682166450488f28abf1bbc22782ad17ee02ec06880cd1562157c5fc8bff86820dc25fcc93f14a6237a558c043008221f458188788cdb113c4868881120e1424529866d17f20adc5584bf9921a241c5fc4bfd855a182c5e64bfb80ba02925fcc60b17b12fde33686410d3d157e2af81c714662b6c33a86da97eb022c521451b855a191c2fe86a3179a2a9c2298517114a278456d851b035e0dc25f9c3b7092d2fc622d8b9d0d652fb63168be297cb0e042d8449f9246139424f831f11c20c2449d8be5063a240c5f68967173e25a45f7c1f716912fb64b0895b17d714442848be98d860ff25f3c3090d8224ea5cfc6b11096217c3ec884d109e2184424886b107e0ae45cf8abf08f216643644b9f859a20443ec846d173e11c42c686aa88db1a94236859e97cb18842728be38d6221344278bb0893f248c2e884e50d66213442a884b109e1e9442f88610eee1f6424f88c3019a2af423c81dd0b2e0e044b486c917c318842d8449f861224ec18e849e97ab07dc2d6449f80be1acc425885f0fb2213442788610ba2240c446896112b6139423486c90c422f8424f896508b611c41c0859312d216ae0fb85aa893f127c5ea4be1920622344b585d90baa2a744b481f7152e09741188a3697bf116c2394bdd83ba2f6e2ff85b097b31a84351841d0c320ff25eac4b3076e296428a84d9092d127e26183b7164e29641f18b8b07fa156c228867917aa127a52cc41708220f6a1a2c3b70b8a127c3298a5886870d141a1808697af0df41bf83da95632c7c56d853b0db50ac61588ab097ab04140434bd3966621225e8c5ff179f18fc2d44bcd886210ac3504bcb88b6)) (q (ReplayFast.packedGroup 6 0x14740c786d312e60d442998087177a03545d745698aea15dc2618127175e05940b5813f05f201b412e83fd0c821162083c31d020e15a417089029623147424b4569820e0b842b4441f883a107c1304a53895e126a2b4c56912170c7c4704569820e0b842b44819928a2f122b4c56912c2256c606476f8c5a177c5f14569820e0b842b447278612255a386c0cd0ad71c343b745698dfe11a4083888d0d8225cc393896712be25644458bf909ca1acc424884d10d6213c43488610d92188431686330c4a25a42b4856b09b6145420b841f0f260554180824f0b5d1e4e359884d109e2184364862d12d2188441a884b10be1e4c5f7895c8f8708d400a47938512179421d8b1d0d1a16c432c85ed12d515ae191834d069e1b4c36880870a4e148432e808914e915a639384e508d22234359884d109e2184364862d12d21884425885f17f22f242b584db0a2a107c5a0890b03ba15a2393c6ff17ce1ab437a896d063a1394359884d109e218436486210e4e257454e846917f22f2426d851507e2104420f8bd90d3e09842f882810cfd1c9e18e8a9d09ca1acc426884f10c21b24310884b10be22342348bf909b6145420f8b4103ba2c742b4c76f0ad2033446146ff861224ea0aec6470b61041e18e815d0abe0c740ae890d120e041c52983090d86240228dc7d905720c8c55a872705b20b5c3688089019a09cc3b78c1508f10e262f186b482bb041c0ae831f0612237460e892082bb139460c815d020e305c28d83090d660c7c424884d10aa212c45d88e710d6213c3d2885f019a1de440c88610e7e1f643b7847903ba0e041c386c911e618842d883890bfe23da1c4c4e5019a1dbc0ee87d908f20e041c388f30c4216c42e8838308e6117422f86a5004223a4471887b057218941f487c30f8217b4423885911ea1bfc3c98a050712000c1e182011726047416b85bf02da196419c451b8a3628ec27286b31096217c3ec8309118203343b7847903ba0e1c5c2894c8a37146c4ce897717d5146e15c84e50d6621244268855109621ac42787a510be1de440c88610e7e1f6459a851b085e10b446580cd0ede11cc23c81dd08b6117c22e8381070e1b244d689b10c4216c458880eb09412c461c389b1070625e4210811d078617fc2f689b7071226d228dc2a50d66212c42f884d109e2184272851b112621e452980cd17ad146e2b586b31096217c3ec884d109e2184272851b17d6264446385e5019a2afc23c81dd070e1b244c486211621146e0e086ef1806146a60fc5e50d5d3076495892717d5306e42f88110b4530661748c168f9314ac2948a748e4f0ae459a8323156a0b6436886d3011219740bb80750e4e1c843cd88470f921cbc1f4845d0a5211cc06180fa8a370ab41b8851b00ce2ad4218842b0d3d305e083895b12c20c7c4708c0d94a60c24361893a963b20443ec888d12b607743b780bb02c604ec59789690bc60e1c539c46d08e1041e0ae831d09ca1ab42348bc917f2041c47f891312121acc426884b163a213c42f891510c220243ec8a73099a22f40668ac9171a11e40ee845b07021b2448886210b62242444085ff0bda24641dd843b092e14742a74a73863a2a5228bc6e50ce21a6a0b0c3091241041e08382a502c213940ae86b3109a213c43083091282252c4908b1d129a212c42f84690a2e2fe45e486ad14e62304066876f03ba1b243108b410a2a13643ec83091182033423c83810ede077423986c90c4216c422d894908d213344448b9f8bda0eec24b47498e9201d258ec5e3173d058608382a502c12be6451851d093105860ae86b31096217c3ec810708d21ab453984cd02c2010c02388a510f203345c6845b093a228a0b0c4690a2e15ac5e48161181a06f403384db02c6145409d8bbb083a2d040fa801494e70ba4083451996820e9c2d8416188d22fe460b8ab4820f057418e84e5111a248c4ae89670d662124426884b10d6213c42f881910c21f64184893b0a32230c0668b4f15922e3423c896903ba1a9422d845d07020e0c36489650c4216c408385d112be25644458a9d0bda2e54312896b0332068c1f48a0514e5041e234851717f22f240b0826504ba019c0ac806b046208d400a8087020e02e228cc96709ca1acc426884f061224ec41a884910d61de415c84690a2e2fe45e4851912da179421d8b95173e064c4b48af905122c7434641a980ea06a43a4c71d10ae1d2258ec653111a0a64153808717220d4c191897305ae19640fe8a6112d52be623485170d6621344278861061224ec4468bc902c2300c57c8b2f0276058c20f8b1c980713946044af98a2e2fe45e4826504ba019c0ac806b046208d400a80ff010d146618e8681153a1462485c16304ca04ec597451988d2145c359884d109e2184184893b02c214623dfc6470b55146628b888d17f2139436486210a3215a60af81b7035a2be41304519911a300c26d805b0a2a104428c451b941e058a24fc5d10bfe2e7c4b4415d863a13941df849f0a3605741748569120a242c483890d123222f406686b3182621344258a53109e217c30888610fb21dbc239847908ba0084364862d0f7d15a6272856918271acc18f884d109622ec47b884f10be033443087d90ede11e40ee83810d9218843168c1311e515a615284e50ad2224c44d887914a60334359884d10960c24427885f1112) (ReplayFast.packedGroup 6 0x11e457083870c4215aa1fcc90b0f0a028408384690f860dc437386ef0d660fe4493870087f30ae4234810701421e143e182431092213442a886b109e1e943bc88350eee2cd45be837d07da00441fc800b12f6231c4cd899101ce0334584816b02ca2af4033813703ba021c133823104ba18843268bb1172217442d64bb18ca61964143820f13192e463448687170b0254508490b8f0a028408386ad08d2242c359884b10be1f64184893f1182252c06684f301fe2e3423c81dd08b60e0452989490c4216645a0826504ba2534033806b026a16c40b285ed0c0a039c26683bb0166127250cc24104b515ae2b5869a921711a43e18b8508d2249c45f8931143203344854b8588d21acc42a87a50eee2df4008800b130e231c07384f302d605943868067026e0774043823104ba2dfe3108a5296fb2ed450c47c38f862ad2559c4fd07d104d609a8ab3010d2cbe1848950963b14d40c84b0990d21de419a82d902ee1b4a576c0bb157904d609c813507fa00545978ae3846e0972559c233045e0ff409e801494a713cc570490b83ba03fa3c2c2e9014109fe1848951129a18b42ef86b117c6212c2378c1a8303059c0b58181030e02d41ab814504fe0fbc1fd83f704b62cbc326456b8bfe25320c0c16704c2061c13f8356824b21ac3c240ff89e615aa050c18101fe049444689610f260284571817f04360b7a3c9c0a11565060648586ff12b606044b08107111a03fc3c98167026e291e1538ae283031bfc07f8279024a22344b0834f0b7103fe37f818101fe230c18f88e114a60334446896112b61b0c52384f312ce282c11886c506020ff40a9813b04b6098459786b303ba1884324896910aa212c4b687a510be2bb2523c0ff11860c7c470896112b61c340ee8a4715eb1884570c85d0d91060637f8a53030203fc461831f11c204944468961069a021c505809b12ce1acc279884d0e1a213c0ee88611815294e07f888d12c2256c0838469063e238457086ff0e031b0c50c870100da09541fe813f060128665238a5314312b8607f8125111a258408384690dfe0d341a780870f87019c58e870182d6059c017813b01cd1be600181ed0df2215c3a940ff8dfe03fc485888d12c2256c58481b7035a13cc04386c50d8608c41fe806d17621aca07fc90b0e0222344b0895b020e1ab457089670f861b0c07f8a5302ce04dc09f83fd0d82104c3798af48f871c044b68125111a25844ad8107069a0d3c04380670f862ebc3598b1d0c4202ec06a88551096077459787a510be25a4576c7771022177c2ce8ae98d4e0b3a570c70112da0494446896112b6041c2798ae101fe294c0b3813f0a321dbc4b44ae1869a0d3c0438067175e2c7405d81dd0ad51c06092888d12c2256c083890b0e020d341a7808700ce1f0c0b386490c822ba2092c90b0d5a04941774a5380da2bb250cca1902d6059c12d813f0276187407383fd004a104c0524a4784ba2d0411c8b7c86a309cc0e784ed09fa14b43fe87fb108e21643ad87c107d2197c1034125924604941a886fe8e8721ac523435192b6258444687430f260d4405081ad15c51e4e036825114a50d464b0888d0e86256c5c8829d12da041c356816b02ce02ec09f86c10d860bfc4b986f307fa2b844b384f30f260d4420c826295c32584570895d0bca2afc0ee826308262bd62bd8577095e150a14ec2af053a021a380c70101fd1d0e3a186fe95df03ac0fe82da8e8722344b08743161206dc0d684f30d66021c4268231109e0c0443081531812098207fc0ff0f862bbc036825514a52bbe5fe81668f87019c5d7826101aa036c3e14743911a25844ad81070d6621543d287770e862ed450c806d01fe2864576c25714a70c0409f8be89433059c576825a8e87019c5d780bb01aa036c55e801503ba2ee2380c6490c820ff409f8af5060103fe132806701fd0d460ee8ac9017605940b5813f00da2fa207fc26504ba01ac1188235010e005409b80d501fd049609281070dfe09e4446896112b60d442dcc2a7010d1466325864307f90d460c0818702ce01b45bf41318262000c3808742824b1bfc4918125111a25843568351037606dc57786f486a3248c092888d12c2256c08383510a321b8c577896d00ce2ebc58e80bb01aa07745978abf0bbe25a228cc32312461ab437989730572041c359884910d61de441f886905ae0b6436986d101d614621a8c88d12c2041c35686f515de1acc50c83508a3314742dc8518904f0fa433387c110b2209a2dcc4c3089e15ca28cca530ca607f4446896112b625941dc845b0d5616e44b585f30b91127e532884886a3019c5d78b1d0176063e0ee8abc824b041c0928545031d04961a88323111a25844b386b306122124426893b10d6213c4348861101204940c981b70302155c5778087086625cc14286d10d921884341869f12d9049619182b912ce1acc424886b0ef20b5c0fe88550f4a1ddc426884f10c221a41a88309127622344b0895b020e11a45da8b1d00da019c035812512da2bbc4b986d30da2148c364865912ca1884316896b12d217b459b8518824b0c8c15c89670d662124435877905ae07f44468961020e127c112812500be059422b81370d420a140434b1d82ce15a617c825a86a3041c279818f8d660c2449d8b0912ce0c8c446896112b6212442a886b0f4a21a43bb8bb50ad2))) (q (q (ReplayFast.packedGroup 6 0x207a3a7c8390f75185e435861689af21ac26b41d590d60752058c86b01611aae42186aa8e9b2114355474790821aaa30bc8210c2d135e3f784d688cf1f44233472b8faa119a394c7d308cd10363e5840c87d31f1c1f442778ec609da0eac74d03a91c963a881d48e431d3c0ea417b8e8e05ea058c72b0161025e394809680eb1c9403a471d8e3a01d2383c72100e9000e38380028e071c0c00143458bd60d12336cbcd0cd91de601d8b888eef10a4413473f86f62e3a393c5e517291c8e01c8a428b5717b42d5471f89622b32380c5d5163119fe1bf8b128cfb0b0458246698bfa2a9a102c03d0409081e01e820688cf0de423344438846110a1c9c3750725199e21486668ad710a4334452f884e14ba296c4270a590e561ba839487230dd41c8405180720142027c039009d0ed601f83b4876700fc1d943b1807e0ec207ec03b01f903ee01d80fa84f710c413d43a786fa0e9a030c04100c11166215845888af10ac22b410f8086043a086c0430219150e13e8a36842b011410a4541885e15021d4c37d0751146e218867c87af10bc2a143bd86fe0ef21dcc37f07710f46218867e87770dfc1dd4351885e2c2a09ac04314b9028609a80a1181d09fe32c857d0b7d08de37385370ae9028609a80a102730c7c47540a181420b8409a878501420c7c46e835105721acc424886b063e04d447e8b0901421e1445d813911ee033442a87a50eee2af40ee884b10be1f64434877911d2238c43d82430d5a08dc570847308f21dbc31086330c4a116c22e838111e6146c1f485b106e21f042f686f110b223d42a287fb0cb214b4367423785721acc424886b1612033442a87a50eee2af4425885f10221f6439f884d109e20d4434883f0fc61de418f88e911c621ec27986c711e20f5c19982370ba217642f285df11ea239c479827f11de12ac2b5427f81ea2aa408d811d00422fd211bc333057223a4471887b07a22e4447986530cae1964366827f11ea1f042f688590e3e01d411b88e70dfa2e2c47746fd88b603d42484351863e237445d813911ee033435988550f4a1ddc55e81dd1096217c3ec884d109e202447286ad08d22ffc37388f109e62e34609847908b6133447383810ede294c477843b11e618842a785b10a3a2e7a09cc0cd0d6621543d28777157a0774425885f0fb2212443588690ef20ae418f835111fa2c2409c8ae108f218841c0859917b623ca09cc2b911d2238c43d84f311e21bbc09c83708ad72cdc57783448a331c8c03a43f980062c5c39643518dca2ffa13fc4ed156506063ca8336826b04d417080a082730c8c5bd82d70da60d443684135826a24ac15c878511961acc424886b0142041c066897908420c244a288550f4a1ddc55e8139135e10bc21585770dce270c58486ef136e15cc0ee884b10be1f64426884f106a21a441f8779085a25f4356846907ae0c8c199818100d609fc12b8235002a04ec0b280b3094226b4264845b15522d243558591136109fe4be88cb125610b421783010276297400a84a103b626b40fe80f505b506064db889708420fd41f5824302ce05ac132813b0c4219340738025006206045c88659136a17b42d64181885a10ac2e885e507be267209cc1dd0d66212c42f87d9085a25f42178b8d08b6294c4d6862104ba099411a806b002a04ec0b280b3094104d61fc816107f2242c3c280a1020e060418482b90d66212443580a106e21b9c3bc8b350e4e2c243778b2f1096217c3ec88550f4a1ddc426884f106a21a42a28785020e11a449e89431182033455e81dd04fe01b4033806b07ae0ccc09a86570cb2253c09c85190c5a1b1c4a684790bda2f9228cc6b310aa1e943bb80cd157a07744a1893d057221244358b090ef22cd4425885f10221f6439f884d109e20d441f8ae109da13f41f487c110b21c7c03a8237128217e42d4851882731514359884910d61de4434884b10be1f6415c8b09127a250c46088550f4a1ddc0668abd07ae0ccc035806703ba2cd4408873f109a213c41a883f08d2188457084ed09fa0fa43e088590e3e01d411b8941027214664a685df07a104e62fc893f027214621ecc20f050d0f4658d86a50b222d1a11bc5e5087e01343478091172504d64a1893d0d66212c42f87d910aa1e9439f884d109e20d4424886b10d2151412184690d9e147409a8b910c661894363847316c6117429683e914e21fea09ac93f0ba217942ec85df1282253c4a6813907fa146412e8135046608dc0b28087002a02cc0c84139918204e40b280e701662c7404385ad041e08941e885ca827324fc09e8139002a021c104820b00922cdc08e80f512910f5e06682b9166a0b5c16c86d10da62dec0e780ed04e6196410383510eb211e442c802106cf1bf4001427f9286090c0b3816b04ca096c05a86210c3a039c00480250482099c041827d028a08941f785d10c9a2e442f68c10830311a40c08adb06960d24033816702d602d40a280e707f600240fa8a1883030c8c1b3856b030201b403382b90d66212442a886b0f4a1de4434877705ae1c9c0fe86d30a3a15d42bb845907ae0f6454b822503ba09fc55e456b85721ab423486b3109221ac3bc886905ae1c9c36886d30a3a15d42bb844f0992121c18484290ca60ae4359884910d62c243bc8b351096217c3ec88550f4a1ddc2a2893d118225040668abd06a2) (ReplayFast.packedGroup 6 0x319621d85db15f9318e2fb85cc98c3176c1d783ca94db1b24536854e98bf174c32c8b6a84ff174c13f4b6d8cb22db2626c60718993176053836694f329e442040b3893a125c0c680b30219316e53289868d0b1a14368477d8efa21bc5724c5988761552194c45b091d0a36194828d06c12bbe3118aee98af148c4bd8869070a0f1a62ac6a50b79314e1ce8b24918f11044634c51945216f2074c3ad092903962de881d10de30c2003c0e5000e03a253bc2db14ee0472627c7110f01313626086ba989728143bc4c49833e046a621ca290b8109f613e8c42988f07ac1674ad78032006c56b4c4596f6309437e4c4383b208fa150c2b5054131061888970987f0ae419382d895af2b5c1674c3d87621ecc5b04c3b8ea21dfa61cc47d08fe00c41d44c378902105c23f4c3588c2118c50e42c385860b141b34c3387221ea438c4bf7855e11345fb47e78fce1bf2534c6cf14d21a1a618c5230d9d30be23c8a5d070629d2616c4ad0d7530ae23a8c2996be0472613c59b0d4a11c2612c7950f01308e22d84f30d9221843ed8c21819a11ca540c4f315021b2260ec44103462b6260dc6150e85196e3478689088210dc32d4a5786620b045728a5716f50cbe197832d0e0d2a0654088609833117c23a4c17875a0f2a60ac51d0da5304e24f86d2858f0b1c2c08746982316443a14c0d8afe166a5e4c2c101e22f22605c6a50b81300e5b0858114452ff643d88e314e92c163de8bb5160a29d217bc2c105ed209619886d085ef0cc417b463d8c7a0fa44124bf98cc61b423e2c6570da1140e3e2850297eb13f45f7c6330d912fae049868e97d3108c213854e97cf0de41ba847097cb2cd44414bdb8bd616a25ecc04d02412f5e035880097930cbc16c4bc58c5e188c2cc8b9b0e12117c05f8474977b26fc009800b0022200241cc9ab10712ee64db80130016004400a4bb5866a0ccc5b74bb1833205d459e498d8d1e26342208b6e8fef2c5c2398b7d0fed2e7e2738552972b108c214868c9723100c2008478971f102423c4b89886e13c42a74b7d88e6101c23a47f78e0a1fdc28247f1962e1c7428c87f10ffe14b422d8aa908e6101c2824b5986ce1d6258ecb170a592c6e22e874296330de41ba8474832f065c0bb811a962f117426884729627148c07e44d788ba139c29084d687f3116c22f83f901f91d260b781710da506ae3a481aa961710a421386ce96130de41bd8742931b1a3c344843713192c1632e86d095ef194c2e34aef8c5e2d82559c6590d9d2a9e05a80e694e3188c2bf859c94bb1174273847294ab195c31186889073002c41c493f92c224fa449c00b112500e601d80390239290e29380fc94830ca41958706946f24ac009800b00221fba512cb330e69286606384f508e5266e2f485a8933317142e582830a3526563678a55091d264627384f11735263632b87bc93130eb41e349878cb21b424c2c7070f660eca4c0c0f508b61db43ba8b330e7a1c4437e8b5b08e525f62fd869a913f002c44f487d801621f24bdc5210a4e29d24bbc45f01da02c2452c00b1149256e22f8472927f004c008800b0fd5249e39d81209217295c36849078c622d62472c4b10d751cee3a7873a918f10dc53a48a58022004c3e5489f802600445414893802600443ea4839802620e2447c7ff0a5921f600980110fe521ae3c08795092521a62128a410769217e2d685a908320e9a3e0c0eb0e3d0dce1b987c114492166361801290af136c289884f8d860042426c2bd057e288a423c843083e098420d84829087107420c848280ab0154052429b85360aac42148458a42148c5cd87050e521c242c0874290872ad404381370601210615c82d8907f0ae416b414182820fda41cc011102120de1be8482905708c411a87c3010d209e016806e90432eb4511875316c218e40f6481f92c208e40058961046a08e400887ea802b22bc00a480d914a2032400c8b710011fe643c87f88fe722cc3f947ef910a1fba3f5c88d0fd5204644f89808fc7228c3f147d991561f623eac87d0fa91f4e45387d28fa322e43e847cb91021f2a3e3c8950f8d19fe216867e87fb226c1fe47c191321f023cdc0370f350dfe023837e86e722441b94543808a150a1dec42d07790ee621683b8877710b41dd47c391361f0a1dac42507690ece21283b2876310941d843b586ee0ed21d9c37707650ec61bb83b087fb224c1fe401380260ff2005c00b07f9004600883fc802b264400a480d930e0052400c99900291fe646380148fe7265400a47ef924e00523f5c95b00291f8e4c280148fb3263400a47d591ca00523e9c98900291f464cd80148f97241c00a47c792ee00523e1c97d00291f064bd80148f37223c00a43f787ee00521bfc37f00290dce1b9801487db0fb400a437d86fa00523ccc79b0f311e463cd87908ed71e6c3b5475f8f361d7a399c79b0e651c6e3cd871a87d320041f44075900201d2001c80100051ebe40087ae8f6b20043da470390561c0a3d6c82b0f59119e42384668eb7211c3ad4755908e1d52397c8470e5d1ece42387b28f7b216457b436790b20d9a3ddc8590fe51ea642c87a88f1321643c4471d90ae1c723abc8570ead1e9642b87f882f71e940bd47b9909e1ee23a3c85f0e8d103642f840c8e43217c3904795901a1faa3c2c80d0f791c9641c87248ec720e441b47519072)) (q (ReplayFast.packedGroup 6 0x5540af86eb126e041c496893119f9057e49c88851256111c0aa81bd02be24c60b08ab5047a0c020afc939110a24ac22381af163e07044988155032613941ac8cfd125a041c49b815f0c4232d4403855708661824350828505020c040b0415f92720d6467e892d020e24dc0e088851256111c0d78b1f02aa057c0de8cb715e21a7c34d860708ad2bc6142828104c20c045784cb7910a24ac22381af163e24e4208869f0502107c65b4cff943e2e0a67ec5130a1628da67dc2210d3533e60838cf785d624da67ac23104b533ce0b0893899e3148c424885314ca202c61885530aaa195c274842299df0c4c49c4ced80ce0982675c6450c7e2ef25dbc1ef176d2bde0fe8af6999b19243208bbc993704fc0b44c698c121aea213cb09084d1fde58c87f68e77013439d4c3d86ee30f21fcc37907f125de05f8976985f1b0435e86bf113d2e5602280470b91211621684310b91109e2138844960b2c2c5824185830a30ba3f8c4270fe1196e5ca865a8fef109c3fb4ad786ea3332463c42918d1108e21188c68f93034c56b479b884e1f221b9c79b06e525ee213897a987b109c61e4c358bce326a54bc375152d2ff61bc8c3487f300ec1fc48e991d22ff2609c5ed18252db62e98b6c87ab19241ea4977858a25da571c64315c52d762eb8b5c989b1ba46264869807e21a234ac5f10d29229648688a4913f251444f487d937621f2643c6c31941209e20d88268cff011c33f43bd808e0ef21ddc0470775254e643895295c707cc5714cdd82d60594035813b0fa12d7e4e1800b19b928665af8a1899d32dec3a6c7830e991cee21e81a307961cec08f4ce78736120265eccbd13f5339607a8c4899c70aa434e4ce18876176c1e34cdf871607ac2cf4cdd9386004c00887d099b715f42eb859c99b3148c6224cd78bb60ebc62acb33145231542494cd5863e27da669c21114d9315e0668a0c987b148c2908c3c94db17b42e547b98bc210ec31686c914da218443188650a4e1ee43b1880b0d0e155c32b865d0346315a517c6a5145e16b264ec1e319390ee602383b8995b079c3188cac81cb176c32c80e499a3082c2e34ccf827605a2387c70f09292de62eb857d16f133361c2838b14391aae24987950d55332e240847f082e0ea2664c1f71205331e18483051239331618f88f6821f0c7c47a40b7816e043a661cad51185330618e8902997f0c7448b4cbd863a247a655ccab12e61b744b64cbb8dd21bb44b64cb993d61bac4b54cb7863a23fa65aca2d0d9132ce3168cac99632ed45b78caf8a4e1b4a656c57d0ba61672655c6e10dd627d2654c61907a111de2be85d30b7d06161bc837508ed043e0c2810e87a7171c1e985ce994f03240258120875700a41d54ca581a203144664c41863e3102651cad311c1304e0fc81f106fe172a449c8eb1125265640e886f0d9d03961d7852301ca1a944ca4b318d660c9c609417d82fa2cc22e6c5f9076e1732650c6c51779327e23a86a50b3532762cc8bc508ba11d251cc6a714721ad264cc31f12a9322e2758c738a42154a601c7290e852f6e21d854e978315fc6014ae9870e28fa565c47d08fe0e0405d8ae90b3d2a5e5d687a7072128e650d859c941b0e1c23a488983c6288a223c1bd088d1a563358b8a8cd319ac2e341d983b225521eac2a91681086610c83de83b332644258a1f03b225441898c8712a6177c4a685d9129e327c49d831d120207dc5958947054a17445ed85ad0c860e041ea820f0416090412d893b190e254c4a28889181e02840338447835e021a1eac1f71656251c1528a97166e017c4a48bc1118107666398c9f19321744643895303b225342ea894f193a0acc4248a65128a0f54650894b0d2a111c50689570cd22e2c4a446699092148c3344695856632844a586a10dca255c5c58949147219a617482e11182322c49043d585660d6464389531112194c339867112ae1b3c368851d06460f5434a86ef14720edc1b680a10cd128ce25284968d2b14746438953128a222435183710c4228cc570894b147213cc1db8669892e12944a343d58a3a19c4339894511121a54227845306e228e4043817f15f5076664f8c9910a6202c2e8866905660c74480864703ee2b2c0ae825d0c3e0a041e882410dca076435183d5152d2b2e159864703ee1a740ae825d07aa089417085428cd30d646438953128a222464e82ad0cd2191c4a58aff128e303c05084f3032606bc0de8557010e10cc5654ca18dde113c3504c9f8ba2321c4a989410bc617944a689511936327618e89009937191c5a64c99990e1acc4a94c97811a023c3474c9580360e52649c08f01161552648c60b0d41323e54d8700990f321c4aa4c8b81ea322a646c4a708fd322e5138b3314ca124424a8c310d520eb432982db03fa16ec2e4894e991301ec0304c8785d631ca642c3af0929320e0c6810c99030ab432385a70b521a8c0fd840f074d313e07a82b918ce313c16d4c7f875a12723f4c0f5075e1fa424986a90d4a0b6c61d85c08fd31fb43f487830ea20b6c35385c098fb13cc2a94c7b8d52124a63cc0f5075e2f2a616c6e9185931de05f80cb06cd31d62e585c503fa194c485c90b107d31ce189893a94d71b245358afc98e302ec637c4e508fd08ae115861698db11842948659075e2652635c39b0b6131a632e865714e9319e22d80cd1719) (ReplayFast.packedGroup 6 0x1a62042c059136e18244db84310856005c4df80850d3901664df84310856005c4db80590d3a0fcc18b82b312c10fce4db8059002e10ac2188ce280b326fc1898058859710b421784a3092d0216154831680b317444dd8017136e10ac21889610bfe17cc30582b3136226d44ce869f0dca1bbc4e189af0bde26fc42488551096214c5288a1f155e202c2be896107e60fd41f5848d1356016418e8cdf0612243444f8085063e224c165807d0d2f07d457842cb87d60fcc1fa831f11260c2444f8b330afa25e444b80a7027602e407582cb059e078c1b387030d2e13a4601852319091a5e532889708422b8431c8629084e1b4c49885530a9e05bc0498b6e85970ae4056c2e1125502161f983f507d600ac03e80d9063e224a015c1f50056099203ec89b010a01f43e1882b03de097202cc0590d8e0b3466d405994ca28a42be8979112e108457086390c520c2466f82cb059a1d0c55d80ad084e1b4c49885530a9e05bc04983c100b22ed42e0820106cd12362798387169e0b3455d4253885a10c42e7421d85823412054c48d0b81016644b84210301005e4db83f3195a333400b89bb0552182469c4017936e094c65683f3199a016432389b11a5226d42ea857d055218841fa842b07d610c43588c8f10960774557825b0b360e0400b86a10c1626745ae89ab063e224c03580a915c2139424140a981b2076c3e1401783ba26dc65682a900b21a5c11280490c8e26c469489b50baa18842be83f3199a212c557859b00422154389885d125625e4210831303c60b3400b896104061bbc17489af1196047409081a30ef101664db821d0d6607f44db8cad07e63334189896105c224ac00bc84b145a18844db83f3195a333432389b11a62270c364831312c21bbc4d784f309d20fac1fa831f11260c2444f8aaf1092289c34b8253057220fc16d832306660c0409d80170afe1d0c05780591a5a1cac07a8bcc80b310b42158c8f0b3a16844da85e307022edc4ce83df00b21f0a00bc3eb07e60fd44db8cad199a191c4d8884b145a188418f88930612227c129830102760ae436484f709e613a4189896110aa29444248a6512f2225c2108b9b1a5a323c16789b50eee02a45db86cf0f86005c2134d2d92f2225c0f181eb0e1203b45e6c2e911950c5e18b890c843b08745e64c8f8baa323a5e6c21b179934ae15c832705ad32b6486831d137d1c061cd83da84a726fc129831d121917be5a2899c84a717bc4db8cad137e18841f983f507d608d412982570c8e26c43808bcd1a561bbc37589af1376175468189ab154a2184364831f09ca34da695c961062626fa380c9bf136e32b42f78d2f0c42094c323869710ba24ac2e889b10afa095c4bc88970c1618244ce89bb05721ac4424884b0e862abc516870116ba337c36481e3059a34ac26981931a5a232c59e80ed01ea34ee3818c029a670b1407682da90bb0c4c17089608bdf26fc4db89b51a660fd41f5865104a621742f78d39979a1bac697485d936e26d469989b1137621742f98211108934ce1fa86470bce09f4422485d925626fc4da89b7195a18841fa83eb0b0e194411a825304ae21742f9843108561a8469889c3108a07f41f983f507d61b242728d33064e258437789af14a613ec4d58d3791260db469ac16702d604ec07087c29a671c5441f4d318dca34be18989609a5713941f983f5085610bc1f583710aee0be44d781671a5534b61f983f507d607140dc89af1a5713ec4494cad995a2512694c5f3108932b618489be9537176454d8cac9a430bac4b04d0b898212b41dc4b4382ea046a523c4f31969216642c800f046a342c5a18bbb0f2607bc5238263026e34825a1c2351a162d0c18048598d8a2162693ca1f155e327a692c10712c5348e06684f30d92219c4308a510fb62e0a689cd0b1776003c11a8d0b1a26291c09b83010f26321c690c41d02cd347e22d8a069a3b28a45328c5f15660eb45884d1b8d861b0428d4bc397861b4a68ccbe701860d9a68bc0cd11ad344e11a8d0b03de098a686c31312452ede1058bb6830f08d4362818710b20c040368b43826e291e0078a47177516e6130825b0c4207742ce427993ce27c431689f683e707cc3258b42830f003c6858d0d0f2609e468981870b71345618989de9a1f343c1b04d138d8a059c36185130025344615c8b7a9a1f069456a4d0b8d8a342a686c6c51776342e03688589a1318b42d14d07872e144c23e46df92e61b7c4b34d0586620b5a67cca39059d32760668c47193a0b3a679c0bf12b51a0e341865d0aae153c0d1897a941f148436786830a9d0cf619e830082bf057c1b28cf3110a24ac0af8447035e2c7c5078cf8946f1a84209869a941f08c4180813f02a628dc130415f82be0d6467c82ad127233cc5078a350dd624dc44280a1125a341c0368d091a0a0592684c06b01b2055c3f782350601341e0b580e101b22eec3f74a0f99e633e4156815f110a24ac55a806702ce283c09f8a378c92190451b4d05827e1b0c51b4d0389e62f8a680c5e319fb0e1c64f4cf991fe0c7449c4ced89e611e265bc2b306e12bc6035826492631b4c13a86ce82bf057c49c835919f224b20afc15f126224e467e888512560c2418e892111fe0ab451a8641047233b455a493192720d643758937020e24b467e83090d8624820afc93906b222144958447037a)))) (q (q (q (ReplayFast.packedGroup 6 0x40a6cbc03b007a0b726cacc2f0905364e01683a89a6f036c69b417d802e223408187eb03f601ac131826502d605a4118817c8207040c6a8407d80fa0eca6c8cbf5118d363e1c68bf11b1b102c2d14d7b812235ea6c5c65303fa172226ec84914ca2b920e1c06b02d6058c01a84dd038536261c38aba9b0f332c01984809b0b07d43e84d8394ca2aca6c0c313100135fe06d87ea9aef35dc3574d7d80be0e6c30283e0977f2efc1d385a694bf297c35748738e2221ca6b4c1371ad135ee04a8554973f14845cf4d7986ce1d641024d779016214a6a1c1ad1a8535d61e48d7397a61aca621c1fd188535c6323829d04c935be49885530a9e1d2404981a89adb0ddc1bc89830a46123a6b5cc310b6e1d0a6b4c1ad02c5359e29284949acb23d41d788e69ac700ec01f84948f6b1ed43ae49858a460ca2212c4251309358601d803f179622826afc06b1021356e06e8d5a94e70e1c5578a1f14e62d3a0cdc19b0aa52dce3ed8b729abb035406d88009ab7035406d88109ab3084c6abc34d05bd3556013803307bd354e0f183669aa304ec05c4d4f862625926a2c00b00263512029c0db00a606dc0954d4d83261c9a592c3a51649352e46b83591511070e20b85148367070c0d98086942b17cc50a46e992361924320887c896717b425983b700be2cdc56683e10416040c3744d498c96190c43e4d47873216b269ec62d1a79351600887f89a8706dc0434d418016004400987d29a7f1afc6174d3d8bc2205269cc5f70c1a0eea69bc0d50fd508de25181c10a1e08da33fc5cf0cfe171a69ac1e30e1134a66948b749a63276418489489a5f2744696c309128d34a63608b1f0dfd348668986ff8dfe25c2689c31306062552686c00d000a003c45b83130fd5341e4b18d0586262742678c3031505338e170896e99c30c244a743cf88fe0f3c2414cc9999227942f189a499b7101c1e34cc98bca177c4d041cb985e16b20bfc52518b1026e0b2816902fe026c0e54cc1894a341a656c30711f5328e005801100261f8a641c0110016004c4064c698886153a617c3a507420ff4616c01100260df25e6c0110026002c3ec4bb39016153a5c2c8eb13ed26b628989ac96ef004c3e34b1f86262c1e18189e195ce2552370c043008e127236fc6df0dda1b844f04af18c4218d4664899a95b7320c24b48598aae13442974017802e2162158c01705612ad600b8d12830f005c0c3417d802e05f2223c017088d0a8600b82a08017005c0054011802e004242bc01710ad213e00b884e9563005c5bb429b802e0a6a009c01700250d0e00b83428f27005c3c94a6b802e2b6a505c01715610a7600b829c9413005c58f49c3802e2ad2043c017010d26fe00b8a0a9377191c57f49b78d82254c181830912e126d644d89ee936301b412d841f005e05aa4d7cad1198225c24d6c0e1074612124d5cc411945267618988e092f303345ab402983ea0894014802509092586189896e928b11f4495c03108fd243618989d891d70c244a948cb8606254a44dc31312d5225e686893890bb0c7c422c8e10a16144c415c6c3127d1e4625289fe8e03293416745fb8bf630b2374c39f06f917be4fb89df095a2762218c6e918d110be1fd83ea885b247432389f288570e6c24243f58aa6100c2aa43eb93a20b2e47d85130a162ef210cc5db075e03d462a41d5875e338209cc791064102b621d868c80fb1c243db4017937e0c2400b81d51385005e00b82191355005e03e80170d0217bc36581390de20fac1fa899d086226d405682cb13590fd6216842b0c0a1c021f5c07d002e1a042f786cb02721bc425184b5135a26740568431136901f600b86810bde1b2c09c86f113760c4c4b0889b07ea10ac21783eb1362193431685df17c60c7418f830909ca24344758945054a07042b980a11356128c25a89ad133a02b44da8bb71a6a01ac03e80d91765108615280a084a718b42ef8d02827304e410cc5ef1376005c189896112f2226c44b82e905c2232c49580cd0d660c7c42488551096214c18e88eb14ca1c4c50f8a2d101624345fa82a50142064c0e0811b135e03c45298c1d14ba189458241398bde26ec00b831312c225e444b8421135604e44d6821913620ba417088cb1256094c25184a50d6626bc4ce884910aa214c428843b0bca299438987850ec610c44da865915fa2acc4c3868d0c6a18cc31285270a420ccc5088b61009a068c3d583cd194e0e52129c42d085e125a10cc21910ba24aa10cc0170bde26ec2ef862d027226b4189889708421ac44248851063a289c5148a650ec608644da86590afa261c3438689140a0cd45c24219857210b421784a101d60b6c0fe82528273005c189896112f2225c09c89b504322124513831d063e243447582a505d22174465892b01ea2104191833506660dc4504819319e226ba218c42d08621f0e2f685c48433005c2f789bb085a10ac3578aa30ba217944d88845133a0e6c10c8b2a8273005c2f789bb150e02b44ce80170cb210ac217884914ca30c44d784b50ae2143c09c40ad802e19642f789bb0bb20c4c4b083af150e21245148a6519ae170c4c382d5015917be1898d20891b10ec2ed84f314d50fce04583cc862f0ebc24741d587d630ba0a5c14f0296154a042c3870c5a11c458386c880b316040ea4017936e0164218842b002e02144b086eb0c12) (ReplayFast.packedGroup 6 0x307450786850f7a0b9c5da88968f9f1c2c4bd87cf18d1284e293816f18f925e613885be92170ccc39647a18d6625ba3cec4790aae04840478b91078a110c028871b0f9d1dc641f872c8eab1e2c1904739993e16442358746830b03344258a1f14ba214c40588550e262124532888b12b2257c5ef89650da61b444c3851d0a4e197432b896b0872155c0d181850eaa257408e80eb15f510b652e888b12b2257c36986d10a4e197432b842d084625742ab81a303091cb617389228d0b1b4434286d2885b2f7c4b286d3130e12c428e8bf312d5066e0cd8d068657324c08f428d909a119c3a1419b9a2a0cac189819b034f0c9c396419b86560a343b881a5135e0c3c18989f3137a22d406680330c120aa40cd81dd05920b9c44b89790e72343c0d38a1304da09a448541a7819a069418989f30c120aa40ee873914f203b44de88b5132e2c3c0908735144e0b5c0e7842d03d60d9c3848759034d10b64f4842d0b511ce63ce87a1144e1ce416b8121148707f4520c0490449066e18989bd116a265c39680cd157a1db4532819a92f303c453c479f88be1d0a3b8c03319850a36690832b051a0c9c3b2c3130e5b0b9c49c428d9a2a00cc1958cc3019a0c4c0d28997137a0c3c4d782e7112e0ae453c828d10ea1e8c52887130f061cb455e428d86260ae466c89d9019a069453c80f101da26f445a899703362af40ee877113d2311c0f183670e121d644c389ef051a1e743cf8a27143e0b5c3e0820713521d944c88b4e851b1d640d2828d034e2dba3b8c98713de266c3258c86852b2dcc23c419b819a069453c80f105721dd43b8871110161e8452e819b09e20a523bec0f50ef91fd651187f50a0920263f08a5115791d5600c80cd08e611e422e86d10cba231c1c18722834f01cc0d28b0f02421cd439c8b13101226440d3472f871a11e221bc4f1086e155a396c28d06c2048416b808d12f11a1629388c687f3285c67f432b9a0e00cc6618313135626bc69080cd13be265c45a89bd13ee0694359884910aa289c3d1871316ae048439682c900320cac19382d71a1e2c3c521432b834a033435988550e2604841898997116a26f43968019059207745ab8849061e1a141fc89e9065601345248c870c0a351a195c32b14821cbc3aa81ed0002074407e845b0e851a1618981dd0d6621543d188b5132e343c14483f913d2321c3258b40833706940cd86848e5b0334359884b143e069442a871302422d5c429880b14a221245998abd0e1a0b3c278872c9627289c53282d70da2197c1034765864e198c36888750f461e0c5d58360852b0c9c3b687750ee2289c532873d0f420b5c090836104d22c3c38e87650da2231c14a46858d0a1b42396cb130e59290e0e782690ef125e600c81cf0ef11cb635482bd057e2d1c00d8367175a1cb43d38393078a0f0c2aa898514850fe635988531016069406688550e2625e45c9884b143e29444248b131b4e0b3c0f18b6706560fe45a54b678d66215452880cd059e078c6d3871312f2212c50f884914ca2d2c65783f8969730445a34b138d520af415f8c57168e0e3c1b387190e5a01440388b1319252c363d483928f872d2c2d847778a421b4a300c37906ea25fc5a388c489bb101c6c643f38c0216a20e1c6c50d863652019c03316e9040e5e587b1076500ce0198d1512cd014e0f7820b044900ce17281031246014c54489711116257c0888da1038600cc29186b3063e21244298a65101631bc6b74033838625941f98331127625c4359831f10962384516803287e70ae44b28d9f16cd070e6d089711116257c08884a9097a1acc18f896512ba0ee4424884b10a6148c5998a2914ca2abc3c2880b1ade2b94367893109ca13dc27483350386120c4b58653111625644af83810f8625a42f1842f087229d41f98554885f178c58641c38bba0ebc24a848f05aa302a0bec4dd0d6504a6384872a82070bb4172817d00a60b940e1889708d20c4c18889ab135e348456780dd002e040c400805700d61acc4248a27187e03ac095849b06a204a42178168838712a40bec777112d04a60c1854080a7341c17682e500a625bc4b8831f02f9014e09488970eee2b3c44b8ad10d6621543d18849144e0c9c4d583131a4230fc45b8daf01d6015c06d806b03ea014c6d581c2825331040944ad3863e25c2094c12912de05f64b884f311c2222c4af81111a421acc529884910a626bc18e862114ca202c00b8d6f0a4625946cc87eb02fa01ac0fa896904ca18b454e4129912e2b4c56887771a4236bc02b80db025236b23bbc90d06261ddc4fb4dad95a62b446908dad1b5f366400b8d809b5b07d40e14dab832606b41b08087051233d25b5c5d516d536a60e782068337149c0cd468586c2155c1368684949b034c1c78da7149a11e20d3c1a706c202542ab4da781a6311a60cc0c31831369602b81f50449368e14c8cf49b4303744d54b318a462f6a0c3ca2714ca2f0c420403392e2037423f848109ca144c28589af0d92207c0c386210065061e6cc81870fd500ce035803304c51dde2918b308873108c3338777105e10e43854d9f944e29945e182d89b3b1dec42080eb09351df63be88409aff231c36847c18f8230fa4adc0c312b505f64b88a530c42348408389af02fa005c6bf476984da1b42342c09500ea1a143b482949b37023c2ab4d9981aa)) (q (ReplayFast.packedGroup 6 0x266c0d383131196344c4ef82e712720c9c188877d13b2129c47d88b708d20d644d786c3002e0fac52448cb8626069c46584b706b20c4447d88b714f226ba524ca4908fd2c9e070816a962719243514b1181b203844064b0f94ca289c5e1867c95ef06842424ab598f62dea53cc0170a1e29bc524c47d128a03641be4a2588c212423efc4d108c2123a0d3c359034e341a16ec0f5144e1f7c6c582dc93431814560499b944a2b3a4cac6c30d8a3512485c0d901c21fe204dc857013521762ee85d5134100fe01f803d0b81207631c859a8fef084416f47f182761f623efca650da105ce53281730da51f3e0698d188f472fa43e7443983ee1f7a214c42908711d96189885c8d070dec5e04617802e33722fdc0050c2d109601f842486c312f4629435b8bda2f5210dc5e71375068620d8d92832f010c0858086820b069c3308545062622d44fb89f3006a1acc4248855109629943d18713143e033408281a106221b4c0cb8764820b069c4fb86b306062554428876306460c9c49c831111f604140758ad106b6321c16f82110436085c4f78b410cb217643108688820b033435988550e260d7408d405785860b6201ac1a7062627dc4f9866106b223641b08ad1135634840dd8ab51aba0b9449c86f713de04144ec88091002015c0fa806b006a05ac1c085fa820b35740dd84af020a36644248801144e015c61f80eb0255041625788b70d622a8c2e885e513d226a402f8b37076e0f8c10781050d050d8646c832705ca24e2148c5ed0b5106860d0829106c11d9636886d30cba1fc22fdc4e517e10fce00b890a834f0fcc0d3860306b20c4c4f78ad11a4207dc5ea899b0832190c65043f38cc2069c1f985fb05da2b543b287f7062631344d447f785720c9c18989d916f6309463c43f38fee069c1ac8a4906262b4469081f70d8a0fcc325864317791fde51282e710e216cc1df83bb034e180c330846919de0c9c3fb84ad164e2b440fb84308fef033408881a70c0611a432c85db121a116c1d78c6d18b61cd43eb883100720c3c5a3860116fa0e04189891d03ee16c451786210b7a1a2440e8995052221bc2958d7e886316a442f864b0c86002a0d3c7c10cc2069c176854506262364218845b019a0b9c49c832705722dec6228ce906221dec2bf87f6834f069c438c31313e5069e0d387c1862627a20d3ca250626069c43889ef05ce24e415c85f70cc229e44d48af710ea1e0c5bd87c113b12bde15c80cd0cc2151436886d30ca6195c5c589d908b62dec188877b0fef287c3fb4a79857203344de8997116a0efc1c385e114f21b4436986530a3a2bdc5878b110ef636745bd89d89623285c50f8c9c961f342c2e24af78b8a342c1dc8d271b3921c60d3866105ce24e415c85d3137a265c45a898710ea21c453c87830ea226a416c8b7b18be13040758c7f13b129e61c380cd10ea21b45288a1f155e315c64f86a9193928961768ad49427202440045ef8022002c5bb44318d5a15142f78430937f333c036884e921705940b5813b00d60052439c37506f6166a40fc9bf02cd202609d877102c91e86401852c8ee31424288884e8def261c24fc49f150d1a161bb837b0b791a0e22880868173289c532821d15ee1b4204dc13b013602e2330c6cb06b211a405643a7804211e2016c02d074d185e0fd8d70885b191c351426f9796289408e419b9526048400d879c830b0a041e840ad8066066c461895f12b2222c4b38963019a25c44d589af1a420c7434281dd05920614056896d085a1f7c4b481e303d62a741ea826f0c420974362881e84df13cc54086c9196a16441c6885b10c21cdc40387430fb61e74509845d08be068c1b3870916de2e6c13a826f0c2d10b64b681dd12ce230c4b184f3063a03344ac895f12de1e845298849109618845328a1f18ce297423c89650702166420489690c7a16c430985e70bfa1b3c26683bb162102b60cd80331186259c4b18685030a25c40ee89af019a1a0437b80ad085a25a43168c23150225941c3895d0c1a2392216c96312ce180c21686210b5110b63018a8107022f52056c1dd09e6222c4ac895f12de1e8452988491096214c42886210c4a18cc3168a65143e202c3b1868312d2283c23c8c1d14262d841c0802114ea1eac2d8826b07261744056418592e20b240ee89ab1a4226bc00b831d019a222c4ac895f030a25b42168a9d07aa1f7c4b481e303d61984310862904ba099440f806b099e1fac05388208cc313cc445895912be308c54086c9196a25942c8838d070e216c4308737100e21b44ae87430fb61e7436886d30962117422f81a30332147424b870906ce0edc5cd8b6f0cc225aa216c4f312b2257c4b787a114a621244258a65143e1b4452e84790c261664204863c830b077427980cd030a1e8421686210c5a25a43018af10b6225ac1c0898710e611e2216c4f30d9232d4430880710da1f6c21646858066259c461897109e626bc18e8309019a222c4ac895f01fe348c1fc896f0c421dec403886d0d0a25b454e8771142629e44b486290c72293c4858808949f033427983f9100e068c6cd8a4e901329d40c0880914b91dc630486211116256436886d30ca6184c34e84330aae068c53c89690c7225ec139877094f318245a646858066230c066896712e213cc1fc886d100e03fc4b78d23111625644af86250c66) (ReplayFast.packedGroup 6 0x2844f68cb912f92b0e223833d0462054c13047a5895211fa37dc3591369100627486c8804f009c05241c980f6020c0e4417181e2215438988491666289c08d8b4302e2280a0cac0f1032a046a1e2c4f5018e1acc42488551096214c5328713143e202c090811b152629742a98ac3078a023c078801b08020e4c3d387a50e3a1bec297833317f12b0e27a8ac2901327bc18e831f061226d448b88f5129e07042878017164e1f6406c8808964f01ac5934c83867a059a627c8ab063a0c7c18489b5122e23d44a7801718fe01b464181dd03ea313c3ec89cb01b204ec2898168990701b41528b411b46096c20e844705fe059a63fc6c50d862f32627c31f11ea0c7448b8309129e1b143618bcd00da26d418988ab189e06e40e088d313b613cc3864c4f820e02840b382ff0535313631f8645001530b631685e10b352c3e69089af002e34dc5874bfd8d8a24fa5b4c6b110aa2944066870d0d8e33e2587c01702d60594035813b0fd5049e2f185e1013625ba091c127024612724c0c4e116d1207607a80cd05721f5c3f08a27166629443898d1105b62f2c167811d02362d0c138801901161c8c03a83af0eba36a23f3c46308c22ff456b881c81f70b6c16b817501f51b761ce8397185918266078cac898b07f441f44b187fa004c005801106fa11f221cc331161d02b63258643127d026e4b686ad1512182417388c30136248c056895d0962313425d896512ce258c0668981135e2af4154897103ba1b745218c4e815b02b421c43d58a3a3212056c0ad12ca1ab4544896d0c12026c1738923118634841ea8545096e1f9c4b143d592e20efc26283d5135526de02681a3023d0f5618e83d512d90ce641f80f1067102b6356896d0c12026c25684a7136e02b23f3cc410fcd181e0628ce4896325b430384b1013530ae63389649433116c50c8c7e98530e042414c0b811606aa3f3c2b9070e0334445895f08b62d4c07a8c2b0fae1f840268a270e26344416d811b168609c40d543d592062a741ea409b81361aea36ec0cd01ea30a4633443992d225b421c89ae815b02b44b9409b995632ec4b686dd015a26bc65d896d0dba00cc69089ab002e026c64187eb00d6302c3f3800b07470e8c5a547e7997625b436e8033135e34844d5801701361fac320869687ab005c04d8c8307aa1faa34bc243153a1a5a161c4f30a46116c3be80f50fce1bf419a833303461fb43f28b6f0f06287c5c680cb0585266e361899a902b20543644cef8c521b2266ec4530d41336600b88bc9427148c24a4655802e01b40358a13106d160e32a8582993708e414d8260867b111c118833c9927177c6844c83802e026c07087ea98ff031c6724c7b98f626ba62ac4950d9a315263dc02f03de1fac06c89aa98f309c46034c69894611f21e4c3ef07f6194203ec45b00fa14a45b08a1d0f6603dc1d9849280fb116c1e4848f01ee01f251fc0f50e59026e06c809a885b17fc216459f870e178c35a8a3f1096030c0698aaf0b3e29ca56ec4830d7a34fa185cadd12e2240c185893a86bb0d740d44c5382ee2102628c3af0bba170252fca5f16f1101e203859a984b19143514c2398b226a25f4cbe911dd304607a89d887ab07d4035869707aa302c320800a9817142c64d4bfb8c8616a25f9c62d139126ee30589ba94f330bc53c4b81970231625f4cd6509292f5e289850b190522260f588888337215442588530e26287c405819a97ab24844a482bb16f52f0e00c80508b3f13c4273846f0b3d0b1e163839297831ad45158b7a975b137c1eb4a45818e29125d5c45316451cbe278872e85770ae415d8920963f178c35a8a1b19f90e7e1cf8b1e8b7f17642df4ba586260c0c2264b7781ea35d25a6c45d08e52c4e47d851113bd11363608954855f11341578b12968705bc5a142c398ee08b6161822d0e8d2c0e6a4891a8c3f0a845fd43299ae60ca20a1c4e1028508ee007823b010d09f630f827c845b074c16d4059845a01622cfc6830b3d207e13986d08ee301245d246618d8e11e220dc16900da321a1cfc3111a260e7c0d386b3109621543898a51109229943308359020a2b440668313135600e44f4841b0d8a333220dc545002e22dc1548697100204ec3b8841b0da60c8c3628301103e213a20dc01705521a5c40080a7019a287c58b841b03ba09741ea82391941106e0888469143e180406683f9059e1aa415e8b4716fa0e3c3fa439f88d20d640828d1315a2106c0fb83131356005c2fe815d073e0e644008a138d8a213a20dcad10bfe191c0fb82a904ca0574016c41b00591f0600b87d8864b0e645a640359a0a1f045bb832515aa069c5d5803506220c4c47d86b3037621244258a27155e2eb448e82a9160626a450989ef0be6344c695801703fa35744048da510012c0e48e88fb00be344c420801701d635745814a1383762d746c4862103ba09940358d13002e35745094bad84862b425bbccef05ca2b524cac00d000a1fe2192c32719de0b945d58b77064a230446c8319117614444ca4bab8d960d64019866111992dde1ac8d1315a2330c18989ab0376005c6ae816b10122f5a5b9cc5110912d9e16b82d9040608043bc4b5785822dea5a6c6450b612d2e2898482834f069c5674ab58d8a21f240fc23100da207a53cc6450b4d266e3628c2e8b07160c2de48cb81ea289c5998ab4834f))) (q (q (ReplayFast.packedGroup 6 0x9c40d280b111461acc42a871314a200cc1df84a51022226401b871d0e2e14643a58755174e04745e18abc81631d5400789950d662154389884914ca2ccc5138033000a003440686ad113200dc24380f509960bd405880bb02e2046c0d181a50572344445b82db061231e2263c3b30f6a081a058c00f000a003440689950d66212459986ad0066121c26584c7144e299405844d98bbe1a321e9c309116d0cae0d1832a86e7323c010859a85eb1d5407a85231426124435482db186216ec32988ab0bf22e52058c75501ea011417a80b1117230c42918a130ca612441e986a9000e16ec16d40b1801e001400686c10d7e22dc54183fd061a0e5c5a587d48067003c002800d101a00cc4ca86b310922ccc05883730fa210a636083dd916e0c245414373808e010c24e88a305ea1d54040807f00ee148c52b86fd10322a143628c3707f90bd63aa800f000a003435e86c31172295c54140b181761d540078033132a1acc42a871314a221245138005001a203444c803705722af41ee86cb0dc2228c07a81711a220b6c08e811b04e2073c0458019034a301c1b982f508c602c21eec3dd001e00cc4ca8005001a203445c84290dc2228a24cc3510a8213640b2444d8192311a214c7550d6621245138d1101ea0ae416d827110a6202c4258aaf14ca2ccc44880370a46284c19a8a5b0a9e12440d184611862194c2dd88ab085210945ca8657078210bc45785e7114d0f760078033132a1acc002800d101a1b8445183dd017613940078005001a11fc454881087bb21543898a5110922ccc5138755001e001400680f502e2047408d808b0a92124450186a908c60b6c1388abd0032073c1b9412b8dfa03d45ad412381e2066459e4033801e0014006880d00662044454800500660034020804307ba04ac05d800f10221acc4258a1f008e2f7c09188a287bb003c00680050066204435988531016203402380410086064c459844d0aa6155c068851d08661f5424c81b911461fac5f8838107ba22541c38727114e22bc2ff87bf101122ce007800d000a00cc408880d115313cc45b444d808e010c4258853143e202c5ef8af90aa500ce019800f000a003445487d5060e0c7c22648a98082010c06e812b03723432442c0070bb222ba3aac7551109226e44488a6910b003c00680050fd622141788cf0910b2214040807f00ee2064021804505be0cec6864809861e22023aac2e1110908de0238043144e29945bd88a3094608dc24c8c1511711bee009824083f72f54460410f85d622ca003c98b000e272c087880913b5061638a8b7a800f27bc469839f12d606144f6810f13b622ac18f88f503821d5448b800706d60282003c8d3073e25ac08789db030a27b44f7831f11ea0704184894f020e11a445581fb000d19860668389070e212c50f8661163d001e0b5800719051bae5b284908393022c1e5410f821e06144f681c9136a0d644f7831f06120c7408388f5129e245c37589ca839306144f686b3109628b408784e5181227ba087c10f13da061617589b4821f27bc4da889b059a061408789fd13d6278c357884b155e28b444d862d063a245c2008b89139631fc47a86fb136622a41848d0917c616744a7801f09ee1a0c0e480bd0372234a44dcb89139606144f5810f13fa31fc47a89e30df627bc316889b0d5e215452889e311560c741848cf9122e253c0ee81c9088e0cf40a98da280670ba40194b89821e278c0c289fd13d627bc357884b145a25f24c6c1f51b4525f6279862d0d911956383897d14e9043e4f78655021d1f661cd84828cab27bc4c689cb0df60c7448b8ce111561954667801714ce1f624d1c4bd1af9263663f88f511561acc425898b11a60e7c4b58cad129e27bc2798cb5063a188448b82a5158610824c5c2e913691bee37d8bab13dd25f64448a708f832afc6a98bb48ad322245b040738d5e212c50f8a5d10a21d8c429880b10aa29444248a650f8201cc2b4898b0cba231c4c684f112f9262e42887631096287c42a8a510d0e1a242a3897d848e2e0a2b4cb890fe101ce03985688fe3231c36747c18d5e2124532852717621b4a2b4c28f1319001e0038151016a04dc0ab80e7156200bc2b4837082a3054419e46fb8df627bc184831d063e253c48b88f501aa036c3e046fb8df6272c469839f05d625aa37dccb90df632a23aac31d13dd1bee64280e101b21f02375c0171156215c289850b0fb22f340358c9a8393005c0b28b270fe1061645586fb12d61bac1598cad129e06144d181c906e21b044be89c2830b32e437d896b05d627b40c285e30d6a212c5578a1f1366262c45482f105d2234c63f88f517f2272c06683870b3e2d3c67e8c19049a2224279875497f32fe4654ccbf13dd072637d896b05d2151465481c9195632e64a78cad861227ba655c8ab0df625ac17589ed056627bc359831d1096245c5fc8ac3139618845234ca991561bec4b58447190b23d463fc31f13dd2fe64b582b311562fe4561833d0c92190409f8bcc97f3005c5fc87d902760364627c85702c92fe63408697164e1924320850b17991bae37d896b13de1bac5d5cc4f13d925f6229807b0c161a846548baa830b278c4f786fb063e0c7418488f5122e253c360818503f701b463f4185915625ac32382ad1586005c3408c9b04ca09840fd81850fb204ec0b180d91396) (ReplayFast.packedGroup 6 0x12cc00345eb94c2001a2f4caf1000d179e50a800686b70d6c00345cf8cfe001a10dc21b000d173657d80068b972edc00345c98b9a001a2e3ca6d000d171660980068b8330d400345ab98ea001a2a1cb8b000d145e4cc800689331a54003447b8cd2001a22ccc63000d10a628b800687b30f64003440d8b56001a1a2c345000d0ff6595800687bb1c7c00343d7966e001a1e9cacd000d084e1098006841f083c003420b8416001a1dbc3b7000d0f463398006877b19ec00343bb8cee001a1b5c66b000d0d4633c800684230844003432d8bd2001a17ac5f3000d08fe2f68006846f17dc00342158bf2001a0f6c5eb000d06962f8800682af16cc2a1410f8b660852058c5cf000d02062e4800680ff171c00340778b96001a031c5c5000d01163388006808716cc1de40418b660f4201bc5b30c1d00ce2d983ba801f179c003400d89e60212002c033000a22e40d38037111900160078005001a10a201bc10f006700cc1ac8d0c8067003c002800d00661f5418f88b680671d5415c80330162223403b808100fe010c54288b70d6621240078063132a08dc0e0800d000a0c743e5832301ce1b9c45c8333066a051c42a87130a8a0dac02084a3114603d401b80bb0d86011201bc899006e046c605811c808300cc058888d00ee020403f8043150a22dc3aa81c1001a003c002831d0f96018c15c86b31092265411b832301ce1b9c287885514a2010455e81dd14de055c11c81a502ce099409f83fd082610642b98c6907ad0696036823e82af096c0ab830081cf0a941b84063897203740314043808611a4006800515e6039a096c4ed1699010e3aa86b310aa294402180cd157a0774019888d038202c44258849001e001400688b7020e0c740b2816b0f9604b409f806d12ee0ff411c81a5054a09720d2c6111122226401b86210c8632d445384fd09da15a2021c1a51119010600780bb000a00340208a6f0fa9010605d808100fe01dc020804301a20314542887909722aaa0d2c2e910f102c60078005001a0f72039c98102c9018e020804315d5011e20a8458806734341748032808b01140b5816500da04fc1fe40458a16144c1fe40338eaa0ae4058800f000a003440680450066204435988531016011c28e8c7d116d011e451804700861282019c063008a0014006800f101a22dc18f87d50162228c01984a5112a1acc429880b010201fc03b8d0d06120c7440c87cb00e606940f688af0c9208fe36283fc83db011c0218b80834b2254451800f000a00344068047008619045c088ae80e701fc03b8081103206941528072834b01fc03b80810d8a2062039cb4104ba08e41fe4063801e26543aa86b310aa2944002800d010201fc03b81dd157a03143ea8d0d06b222dc184881900c6142c28986c307f9018e006800f000a07743aa86b310aa294418e87cb157a02ec05888a300661294241806303ee0682031c755001e2654359885514a2077455e80bb000a003406287d502d20c743e580b1114600cc252848303ee0e0403f807701021d54359885514a207741848819001a003c002831d0f962af405d884b155e229c1d48c93153a0bfc4234045801e26540318113000a003440681a5111a06640d181930162228c3aa86b310aa29444248a27109600cc35680450082224444c8037157a07740f68811099a08fc1968351115e0f4c1128363054a0bd444088b9049a01ca1e9c755112222642fc8605000e229c6d38b6686a30114020860b05660892196c045008217441a88225056622ba11fc755001e2654359885514a22af407680b11146226401b8005001a0c8c16a823f065a1c1c19987d106a222bc3728cb686a301142ef85d9114e2cdc455432d8ba207740228041112200dc44488a7044a2cdc1598884847f0c8c3aa800f0d6621545288abd0162228c4258a1f109228a4002800d101a01144488899006e0bd445c823f066622ac3838b3711350bd60078005001a0bd41b882a50d82331c54142f5945a0114020800f000a003437288af116e25f418e88a715321f2a11fc3bf03ba1d544488899006e22e4199870b0e0e1edc44483b1114e17043028a2e83db02c445180470086128405888a30066129444a8755001e2654359885514a2018c0898abd03ba045c0768005001a20340d2888d0332068c428876310a61e144248a27008a01040f6823f044a0a2415982a5115e220421d85e5049a1a3a11fc755107e073c4488899006e174411f88a7188e2d9c38488ab0f6e17cc1da8b39115d08fe2e88755008e0114448889914da001c5b38021079a17fc21d88ae83db1d540078005001a020403f807703da0ccc19687d10d8220620f6c07f07a6137c2a04063800a0034007880d132a067c3ea81a50332068c0c980b111461d54359884b10aa29444248a65144e00cc356808100fe01dc0238891113200dc02182d905b60c8c13885190e3a01d43c687530eba0bd444a84cd0dc204640258abd039e36a41e988b90cfa2064250851d09320d442a0847b06020fec2678167047e018c121832103da1b3c32f8a75086a13dc1c2863908190f4e44c803707a51b860078005001a20344ca87550d66212451388550e260b6416d80b104e2228c0cf87d5034a06640d1819300fe011c44c80370086047405d84a109320f4e36583d3180d0bd60078005001a20344ca81a30332)) (q (ReplayFast.packedGroup 6 0xebc5b94aa58a3a10cc2b84a9996862772547c1bf010d169e2d3840f0d312a160d7833f06e129e630582b30cd929d604489ee94df0aa45914a6d87de0fec3264a6b895615c214ec29d0d3d299e0da81c7010d2986305869a94bf113c1f14a5b88aa15e252bc1c106e1292632486411071244e3058912946701741124a319ab6005c0b2816b0276357a414c8290ccd28be36186c5107128762708540929f113c0d284ab076e23d44a7857b07c629641d548f58dde071c0da88f483972f3c0e54499876e28cc0d28498942b071c15b837094230e44505c7ab1371282661980508f2b0ebc21d87850f2a318424984950096118c2928a230e0d280e32980628e97022c0d545698e9615a243cc74b10f1034e3a580d28f831d2c3e043c58e960f1232ac74b0ca90b0e3a582c28fcf1d2c3f3407d8e9601f240ec74b103927f63a58aee86bb1d2c1ae49f58e9628724f7c74b16cd1a0e3a5868283031d2c0c041a98e9606a24f6c74b193927ae3a58a1093c71d2c56b49918e9626423dcc74b0f71277e3a58cb093bb1d2c60349db8e96312a4e5c74b17890cbe3a5832e83571d2c0d549c78e962ed24e1c74b14e918f63a5863c8a071d2c28143e98e960fa2382c74b0e091ef63a587bc93831d2c5cd470b8e961c2a28cc74b0a3126f63a58b6e80eb1d2c03a471d8e961c724dcc74b16c11c1e3a5870690431d2c410473f8e961cfa3bcc74b0ef11c8e3a58722936b033451849b39a2e273a4ccc4490af5265605c8848931b08442f5498b8876196463282490d19138e42486b0828b138c0a2497d917a0e7c481496b8a5e259e3a587fd0ff61ecc3de83b10b05257e1db84ab092d253e1db84ab07b5126622784b50a620edc24c86dd07b5252e51488490711250e0f68afe926b1b3c552886e922f0edc51940a38aea028c2b84913889e1a8a0c1c5710af6060c0e388f5810e1a54478c3d10d410f160cf83c486bb05bc1ae459f8e96167a210c35908411b863708a0a91a700f46bc480d87de29e22f4c5e901351efe2eb8a5e8c3f01e430f42918dca0a42304c2f10c111bc62ff87be8a8b151437846f58a8a1bd2266c545099914562a285148997151426544578a8a115a2a0c5450a8115e62bc880c8ae715cc40645778aee20322bac575101915c62b8880c8af715ec40641c7838e20320d8c1b1101906d60da880c8a6314c440645098a122032283c507101907160e2880c8947128c406456f8ade2032257c4af101912ae255880c8987130c406456d8ada20322b3c5671019112e225880c88ab115440645638ac62032228c4511019113e227880c8ab7156c40645398a7220322b2c565101915862b0880c8a7714ec40645358a6a2032299c533101914de29b880c8abb1574406444988922032286c50d10191446288880c888b111440646e38dc62032287c50f101906ee0dd880c837f06fc40645598ab22032377c6ef101912e625c880c8ddb1bb440646e78dce2032256c4ad101912de25b880c8383070440644b5896a203245bc3b700ed22ce0fb80068e971d2c4dc88b711662702260c4c110191d2e35682eb12be069c5d289c0897b12f43a548b9862e2f4c5a248b7961621bc53186b2916726f43608309128522be00b878c915710d427b855681730cc405c48a9968632ba1d1c0e10746321a245c48b0e8515a62b4863c91471b4436783330f350a6e14d825a888f06bc223875319e9093e127829a85330a9c14c8086912b0edc059480d901a23c418f89de901b34544b388a31296203445482eb13b9203644a8017088e0cf409d8153131a2032454c9df112a005c4b382a50142271c58888a9101a07d40358b2704b608e45eb48a98276313a453c1f70c8e17fc12e82810d35228e18489de913708e432182629133181459d489592260c744ef474b8736017c4d081f103f21d2c06b848084a30a6c3a98251026e1ed2448ca8f0d69223617a8080910b12941e94881866619745d4883e90f3048408e819d0ef120de10e867d040e03b45ac481f9036317a40cc5d10baa10a240ac24d048e1a2224fc659093e2092404c0f50cf91fde107808681a7306406986828fc71ab4175896d034e2e944fa43f3809a2e5a00ac0170faa005406c83f28cf3254433c89f30fc627cc30d80150fee1b145dc47f79086036466247e3863e0c7447b8017123119e630d867913e603846624151903e20fa002c00502a11f560028ac28f6b0014641433d800a0cf236ec0050db91e4e0028d4288430014210478d800a292230fc0050c3d1d5600288368967001425941b3800a06ca223c005088d0a8600282a0828300140a04753800a2ac21bec00506f90fde00283f68e97001455c429b800a0a6a1f6c00507d9028600280a0868700141a1471f800a1e4a370c00514d50a76002829c84f7001413d4695800a2822011c005004519fe00289c2810f0014043467b863e27ca33cc8431772193426d8a6685630014158467797e627320aac005026e055455882ff1361057e49188dd02be24d2339c5270e92154a338c0c5189119ae07a87e28cd30bd410880768c1f2b6c24e42918cea0d2436d400d89e617841c3862d001a1a9440a40078522001a2d9c5b317d117e65b88006817302e400342dd85ba001a2fbc7f7000d17d666880068be717d400345f199a6001a029c053000d17b66ac80068967) (q (ReplayFast.packedGroup 6 0x24c16988f705861a3c34686530d9a1964309849101d2118410a823f11ce23cc1e683850c5a18c409c89c085a71bbc65b42c38bbe179447988e7073612d424042ab836622ec07a86b31092289c43d8841066a215419980810e2630fc166824e854703d422d8b47019a2f2c55e811d023600841e1808b0e45095647a8576837314a424841b385d226aa0bec6150e8d052e227869881030aac18f817d0662012c169832b0372237c29182b90d6621245848111010229943678327066a0ccc429880b05a2289c5f2814b09d20c7446d81b30462064c2aa82c311ee0a8c3298323090e0f6402182550886239c4d188f2865705f4193833506661acc4248a6505722c24429880b05a2289c5f2804b02220aac291831f029613a416981930aaa0b0c367865306620c8c36586ad0dea24ec470896d135e1e4c15488a7046225a422183d885a7148c15c86b31092012c08882ab063e05f419383350666214c40582d1144e2f940a584e505a62c3c470432991ee2464128895085a70ba402542c38a4611042db42ab809605f419380a882970a6c0d485528103012c0be8327010202a617489708103012c08882d105721acc4248a2717ca214c405884b161229940be8331064e148c367831f0556052c054896311da251c14d81b909ca0202155c31f0d66212453285230d9e012c16882b9144e2f94429880b16122ccc0be8331064e10d427284f312c623b44a381b90103020418e890e8103005c518404b85a20ae43598849144e2f94429880b10962abc42a871316122994599817d06660cd429182ab0d9e0c7c329804b0586233407a832b05a62e64248849500ea10d40fe86a508c20eb42dd875d105a13dc0408207118e073c24742c385560b4415c86b31092289c5f28b091666148c3da83290295012e155831f0d66212453285230d9e121c356804b05860efc265861685870aac18f842502fa012c359884914ca148c36782d10572289c5f2885310162c2442588c901520a6c27282c308861f6446842c38a461acc424804b084a2324429880b02fa212c15c8b0905a2289c5f28a6505561b3c18f80a90536139419388c30662230445d8089079e0f040758d51042a194c04082c30aaa064c0b281370fed0b0e219831d117a005c3fc8d55164e01ac22340a996660ccc19a83270a4602a40d4851f07ea0b0a1e0c4250d662124532852305561b3c329885310160ae45848b33144e212c0be8b99092212540fe8461075a16ec04083c101520ecc464829b0f66069427b89b90cae23521e0c6b31092299429182ab0d9e289c599804b063e0b4415c8be510a6202c58484870d5a0f02212c04b0d662124532852305561b3c18f82d10572289c5f28853101621543898b091666212c0be84870d5a0b4c1e0c3bf086a132c637404b85560c7c359884914ca148c36782d10572289c5f28853101621543898a511612212c0be833101762af418e833d01ea012c0e78b98867b230445d8cd91215012e59985230922118c19582d3023a271c025836685570b4415c86b31092289c5f28853101621543898a5114ca2ccc425817d06660cd429184870d5a236407a86fd0c0e0cac5cc849513a201d43ae882d18620b4c2dd83bf09960aac23f80bb1b522af2155c4e507d60aac308866685a72ccc29180f506561254054c52316660b4c5148a2706660cd4212833d0b6a16ec05443298d660ca45f8885307822eca3dac6fd09e6236230bc5230d6621245998d63090e35b4429880b18de10d60be8333066a0c9c2918ae10aa60a6c2a78613035210d407a8a251385110e291817d0d66212459982d31452289c425833d0baa02a416a85bb09290b0e291871d0e16231c4e187cd0f6e197c22183b30aaa284c07a81a8829705f41998335064e148c22d82c309e6052c5998a6505a626146b58616829713cc3eb8805171a0a6c2a9814b0351185e359832910a6185c212474b89ca2bd230bc80b053507e60fc889885370a6c2a940e983fa0b5407480808b6f30c432b88c708460fd42a784f9035116ce3098666891f174433386130b3a08fc17a89e485a71aa41698490815302a416d433d94ca2ccc29186a5067a123a054c0a90e8d0cf62db8c3085f72a1c6c18848855717946bb8b308537024c2a742558d6621245328a291666148c24383bf117216cc3528ae505aa3142127c11b0e9604720bbc6d30da20b6432b81770e0a223a0aac7050ffd00be3778a7e800b0c2418f8cbd12ae001447e40258472190c44d825d0b5e0aac4134005802e00141f883fb0472213c3e8806b03ea0a6a002c15504a2093c00289d3002e01b40b3813b026e1f4401789b1004a09941188413014a021a127c155002e185c19e815302763614223415582aa10744e9415582aa0a9456b4155849e055433f806705f609820aac155060209543da4155827e2d7c00b813b02aa1f423dac3590f6a0bac4fc4ad79682097411c89d38d8a2d7a4b9c0cd15791ed64b987b515ae2d7c28989d295af142c4e9c9fb020e274a124c68d04921a1a1f2caaf143e177c3168c9e83c3182c22783e4818318ec31581e0803b178c1c3859b19fa168c60686a50b02007406084710e1213bc27f89c0959b0bd4108847a819f287c557847108f2117422f80cf08da07860f089f49587287c5578c26957317945f64ab1895a125a555c5dd168a) (ReplayFast.packedGroup 6 0x61624780f70d6621443b1885514a2120c05d81850b5e16b431086c5114a191448c8c65047d06163fc818f11fd03de07b8c2e81f304d424d40f78d7e247c07b899b120103de3fc88ff091e013c45e86b31092299451383bf05820cc433e8a7b01ee03ac28e8911094200cc11f80b881ef1fe447f8185091d013e24787f911fe17cc488891d0672013c07b84b901022b7448f40f7868a2472027c91d0672245402784b908fd013e43f87f911fe123c2f989110cc224642f2891d06721abc4248b331452212c55780f70c5a21443b18a2d02222414040843b178e1004343826d009e18b42f28ab90ebe303427b80f8809f18b424785e50ff223fc35788510ec610ec3438905109628b45e3826d080202041c2804f0afe15ac07cc3e91059013e1c5862d091e17943fc88ff0d5e21443b1843b0d0e2f1c136885310161e144248b33144e21fc027848918b2153c6bd849106be053407c81a889131fe447f84890a3f0ae43a1449188761fe447f887f18b212442a78d7b029a1aa41ae82d8809f10ec343826d0796325c02787170e3a03e46b340f78afa2de41d78c2d0402160c1c0838b090a1f9c25c84930a3e03dc4f145a58c42169450186868ebf166c606857d0ad501ce039891c8cc324742f9891100e71fe447f848f063e19bc66389af11b601cc48f45f3923a12a41a2c47f067303742af42a384e2081a148c3d1050d04ae09580cd067107ee2f186af14e6212a095c48f0256294c66389010b760a4445e812b091e07ec48c87f911fe1acc4258cb509fa287c09688510ec628b442a871314a221245328b33144e0c7c2f98359120a21fc0bb8b430666093c15180eb12220d142808d91192e10a45c945018d121d7c3434345891e17942ec85df12122454255834482ef0ae4104817683f71854337891f0256140437782b3091e1acc570884909ca29941b883230da6331c28e890103f615da280c48f0382236c2808ae08c7b1a54411442981222faa162c2c50f3d04ae0958339917a0a461898a948257123c148812b15be04b2148c48f0c4218443128613100a24641c08339123e0a443598a8d19d90a46088897d12321b94247839f0522287c42586b50ba2211a148c11112fa2aa423c891109ca0a4219cc11112fa1fe447f848f0d6621244258a65143e2094367847919da240428e84e50a021bbc46d81c10d8a15dc22488a48257223c088897d091e0e7c31089050256246431e8a9d06721e4c3304339911e2414095863d091e1fe447f86b31096287c42a8a5119da166455e412b891e1fe447f812b0d66214c405884914ca241444787050ffe1ef443f862d08521bdc5598333066a271c19c8c1d0a590ce6359884b143e2154389839f0222012c52280f502e2093a095c48f123e04ac48c87f911fe18b421485d90d66212c50f885514a221245148a27120a223c1f48797073e21fc55e83090d8e33cc23984790d4a0084502882104020ce45cc4429891e1fe447f86b31096287c42a8a51122a188411f8abd0d8e07743e1412b911e24144dc811112fa188434082b30c7a04ac17a84288257123c088897d05662064372812b0c1619863308908825715f424786b510aa1c4c4248a29166604444be82b30f661a6c35186530b7a19843fc88ff091e24241d8844f02562d8a447c48f15be1f62423c8471212113c54e86a2908f174448c848f168a2a7421448278d9e1b4419a852c900b123c5638804852314dc14884490d7e2292402c629122a189448c86210ff223fc5ee8abc8ff30b8430a47d989fa2e3a3e8c1c10abd1f365468b4e8f6b0bd435047938dde244a3c3c6f70cb22acc0bc87738d121a1c135875f812a27aa148c6e50522299c2bb46fd863e2472337c6c10c3f331c4804617894611f230ac91d0be70c4c48145bb8d82247a2dbc521173e24c414d8673035116d61c08be08997207463344c3903a315a247c91b05d6240c0d38ba5123d119e26085f288a702bc07a8466888f114c30f44438c0a31aa21ac31d13ed10963ba87730e22288464f4405959e338a1fac60b07e90816102875f13810fd602f84c314bd0f3e486896487870c744d443c18dde27c2195c6af1436241a193c30912990b0e2048405078d0aae228808684130ae40c241fb88aa19fa0e9c4b5036b113c2bd41418e2a0872039c08103820b4c36584870102050437781c100e60c8c0da40738a1e12e406e8a4b00e615d20dac48705a21c540fd41418a1e1bbc0e082b305a62a1433f8455175a15da09cc08110f606cc45d80f50d66212442a884b144e2ccc5288713143e19f446f8c3f10822e644708323066a0ccc0fe82a311da093c05d8139023e01240e986ef05660b4c50a81b5010e23ec18e88db04620c04143866f02821a44110825c828308c4112820903ea0504423889283a706cc45d80f50d6621543898139023e02044248a27187e210419a887b0666093c05e80c90556294405d8b331096287c15188ed173207f433e88510ec62abc471848711ee0b0c19387230e0e074c1df8a2311e60ee410085c6864f0234047804d0d1a239c32986cd0cb2085407441d38e0e1c74511878703a616743168631064104e604081b3117603d43598849144e30fc4708841066a21ec42a87130666093c52880bb1666212c50f82a311da2e64191867d10a21d8c429878511c6064c08c81ab0122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323c2ce858100f9208629885748c8b113c0d288f48b4f003c32285a68fab2fdc02746478c8e013a136c68f04da1a1a128c10714a6094431087d5014120661e58c95078d040e07a8c7702051f9e28487e6900b116c07a886b16f51ffe009800b00220dfa137c0f5019a09ba3fcc8cf073e27123f8c31d03ef07dc02743f7863a013a1f6c3ed07ee14523f3cb131779149631a8688839314940b785548127024c0e4479989ca1b2219bc9c10f320cda3e8c8531016212c516884914ca13a450784008f9f1974368826b0d191e5e27b8bee8dc310ec3de89c30f620ed404c83cb011a006c045879715b21b823e5c12d02aa2c72239c4a31a3910264258a1f19e619644248a650c6e21443b18853101628a42c185bd18b6170c352858504e219cc23984710846032c343840913e91f0e498829b13791aee25686ba82bb057402747c189e61b223cfc0cb017e1a0a042c3870c5a021436486a51a791e561d7878507e61fa407a820104061e523cbc62d178d0ab6156804e8ebf218441a886f0d921a1c36784e515490abe157804e8e3b0a6c49887a28e2f196428046fd860e3262370c37514160e52337c8530f0a2154389804d0796024c08f4661875e0c5c24a846101e6270a313c4a3092d153e60d87bc89ab189c2ab44d389aa134c2a746378a421b3a313c4d10aa9187e27384708c2b11744fa45f384ea25e2067c63b0c56287c2f1838717ce033a2ddc4a3087116d627986b301fe212c0ee8a1f196a16d467645b383622a3a2afc28f1629151e2ef812a892307c44d0404b8096233a247c84914ca30c2244c32306761df449b444b8cb20ec43db844b15fa1a2404a870b066a261a225c6270c6e10ae61e86ce86bf18dc343435d85c224b2155c5e50d6221443b188531016212c557885514a221245328a270876079c3188cf914e204ac2ce88810d1e0e141c58581051e277c4bd83670da6316405e835c831f101449b412b83ce168a07bc9ed00e70e244258a1f019a2c7a027c04f123a04ac4878cc71202151c03985130a161222039c91d198e240403989090256243c36180f6809f01cc484804f123a331c568890305d222f40c78914809f151c0398909123a04ac487850f198e2404361804e81f3067c15c8a0107d213ac1104083859a02f45f1859d09ee1a0a039c48f092224443fc88ff00e60204337891e80e7112c487891d096a01cc1af8915063e236c28789fe80e7123c3fc88ff123a157c041891f0d5e212c55788550e2621245998a270896243c25a849112222b44481890510fe0c7c039891905d222f468880f5066a0ccc07c824f122a02ec21540838896243c25a891d0612240456889030dce0d041558083063e236c1588a568abf112c487891d0a1e157a2b5c19f09ea033415c86b310922154425885310a20f143868a2702f629443898a1f10161d8c22681e315262974679879d0aae272c5118597088222043834561993e1644235874289231244225890e89c7061c27144918a8e331c24845478dfa236a248c9010d8a3304244c6c31149112e095891c882b231c3f885470d0d05ee0cc833502f50fa60cf87268557299c2ba857b0a760aaa1e4c681153a29821d3c6a50fcd0d7e2c38ad11206123c2e885df0baa178c48c89090dde0acc22784b5122623d41e48a7903a50d16251847e8673256c1b387cf074e2af202cca2705722e6441f8175137a1c1c3b08367111201620bdc0f102e6149c0bd423b8722007c00d8120806b0e7c01a41db896a27fa0c4c1891439063e48085bb10fe241424787f911fe04ac487833905721acc42a8a51089a178c429880b109628b44248a65144e02040ed8cef0d9219cc3168639084e0a6c2a7855312621b4c367870b137a08ec4178367031e16cc1008b9883b71acc4258aaf109213a436381da8673178c15c86b3109628b442a8713109229945138001017a34cc076812306120c4c08d8841136e09c4385807513ba1d74103857d0e86119414484f70a92270c32f86ce851333bc3648639138108ee15c838910aa294422685e3009a04643e041db95c213dc34187430b3a34d4395418f8ff223fc15c848f07122154528844d10a6202c4258aaf0e26212453285e308d2241443f80ed031e044c0ed87030ef219bc48f89310a4208863418c0283b71fe447f82b910fe078c2c0859d0cde18a4363891f084e154a0c7c7f911fe0ae42268905157a048433781e30a96247c4988778830b01343bc41719b5201a63ad8706809f24743fc88ff091e013c45e80f7122a0e24425817112320c244808aaf10aa1c4c4248b33144e178c234890510fe2b44034891101ea08245cc82710b7603e607a831f0c5a2b8419a824f059a29c42ce84dd0a061a940dc4069923a0c7c46d89af03821fe4247804f01ee24541c48171123218b4184890110a21d8c4248a650bc6128c36288a5135a0614373891f01f215cc28e85390da62acc36783230ca6063c0b2816706020364034823b0f95063e09d87cb0bea082c11082ff03b503e620a856101f2059a0c2c1c10aea15ec28e843308961a3c370828914ad05c648e830902e224044d7818500e624420c2c6c50946229422487d10af505c6377861481ef187c2dd80f7009e22f437e891d030a185c48881c30ff223fc07a848f0d662154389887f017605c408d811d009a0c4c10483330355) (ReplayFast.packedGroup 6 0x3c449850d0c2e076c1dc823f0a2d0a5e3608c0e804b26ac18e87f1181e009414b864b121d0a5e18e8c0f0fe20a5c4738587114a0f1c36088f70876074447c85dd0d6621443b188530f0a212c51688550e26212453289ab025a238c43d88fd15fa1f4417d86590f9e0ba43cb86250d1a25ec45d89b9034602343d58ca7072a2e1a1e3c5ff0b510a5e18e81f7025a23b418e84430c96190c44983090d8a237a007c12d11da003c361880d11250716385880282ef1f7c281840319b504b647d81d111f20f1c340840911fa04144708463025a22ec0e287a8825b118c47d81d111f20f1c20488fd0d02041447086b3109628b45fa88510ec6287c42a871314a221245328a27052e238c43d80cd061204b446f82e111ba05dc55e831d0f520c8c199833503ba0a940c98a670242083c1188049050e097411286530c421744280446383a223e447d840911fa0f1c12988f30d0204144708297047e0ba460085b4881323ec18486c111bd0f663128d02878f0f1c470839f036622ea1e3c27503a223e447d88f705660d641e3831d01ff03fc0c980a0878f074447c88fb11ee0acc14b831d181e1ea41b28a6705370f4411883d8852f23ec4ce88fb063a074447c86b310a6202c47d88e310f610840c982e911760a5c14d8a6709e603fc2a98aa114a6176421b84090c4a30f214dc29703a223e447d842105d222ec06686b310aa1c4c0c9811b054a182446f88510ec629441ac887b04ce08c417088dd157a03c40ee825d0c42244447b85d90e2d0a5e304822111bd09de17088dc84eb0ba445d42298d4a17ca110c6c111f9074635682eb11c22e940d388fc81fb0b24166831f05d222ec359885310162154389884914ca298c43d8309063a0d6407f811b0242006411088e7115601340e880fd09d231ca0e8c0810a46243457240fd90f6238c1ac80fd0e860744076836083a3074434186f881fb02bc39587290e661dac384870b0e0a03f414b8229039e0ccc331827684430b3418f88f705d222ec35988550e26048400c80ff11da046c164884b145a212418e887b11c60d6443f88f300ea078c17086c90802057c27b813901da1c0c1104075863e1acc429880b0f0a212c51688550e2629444248a65145218e431486c70c5a21ec4718309063a19cc02c82bf017a0b3c2c785950b321d0c2318465015e0a243de811b023a1c6c3d887c30346152c02888e9078e0ed433285f30da1016653286730ad21ddc290863704ea1f0c14d807506ce060441680590402199a2b4c9b9109a1acc429880b1092299433987bd0f8615a438684269223303c18e831f0c821924487c6c511250d86170815e81bf037c59283610902361c0d08264921b24c40c0402f86d600ba485c44918492426118825c920f128c2838c3892031a04175809b12021ab40d38b74920b0d6415c815e800b00144fd490391b20e7c4e849018d020bac5d2809a91ff23241cf899e8987116c26148f583ba099246dc31f02bd002e009800a917b248c496839f117d22e60d189c6801700440058d80914f1b1445342518832107423e404f84a2013a14ec29d009d22ce524804e804b009402748af94de013a453c9bf009d226e44d804e85330a6402748a59166013a1adc35b009d1036206804e80a7014c02745cb8b96013a10dc21b009d179e2f3804e81cf039c027442d964e013a056c0ad009d0c2e216804e8487090c18548999b46013a447cbfb009d1bc6378804e90ff26ec027441b8836013a13ec24304f910c6218804e8bf717ec0274871848626ba2e0c5c1009d005e00b804e805700ac02740298052013a437cccd009d211e571804e8b7316e402741f383e6013a3f1cc81009d1f3651a804e8ea71d4c027441f883e013a050c0a1009d1a5e5dd804e8cf72ebc027406780ce013a032c065009d08ce119804e84af095c027422f845e013a12cc259009d08e611c804e8c9f090c32746438c86013a328c2430ca101ae035804e846b08d402742a5854a013a0ebc1d7009d098e131804e84bf097c027426184c2013a036c06d009d192e325804e84bb0974027426584ca013a320c641009d1926324804e83eb07d402741ef83de013a153c2a7009d0aa6154804e817f02fc5d046798f9a0e2200ac0150cf623da2b5c32314ea19fa26bc0810ad50fde1c789f481ff1acc429880b1096287c42a8713019a03fc2798b9300321e7200ac9f3165e1d0400a89cd0fc627c41ac89f3063a1ea402782510381005626b874106b20bc433c89f307ee1b143618bb90a260c740278a9d00290fde1ac869707ed135e26b89508f530c74210c421009d1d06438896c89af0c244f944bd895212f2118c231009d12f623e8a4b128a0df21f3c27304ea20fa163c17918a5096e30284bc8293096c027412f85ca248a055c45d0a420f9c49a86af0cba2124425885314ca135c50f880b0ce61f0c52e861f17b60a6c2a987070f521d0400f81490156288c163812e800b00145ba463d908e013a2abc6ef0a3a14e431e86d28a9f03d43d9855709aa1ff43fd84f709e6114c2a7486b91f6100427b88e890b310ec26a48478a1e22ba3d9c8590aa9112e2be8659109221445148a650ec6317c50286370762112c3db87b30ed627f4343868908820a4a195c5df065520be160874280fb0ae42ef86b110aa29446d3884b155e21245998a711b1e)) (q (ReplayFast.packedGroup 6 0x10445de43f186b20e8e3618d2083670c44007830f06b2348400b8313120606cc28783a3100106ce07080d9100100f61f8880c807700ec01e8b991105040618786e10626344c682839f11b20c440078359002e2b9c6ae8035036620046cc83cf0e6604046a846e19a0a0c4c0828b0685f30be42d245bf8b0a16fa03cc079053201940fa82648d831b0400245378dc60012273c5370009013e1ac831f009d02ae27380aa8aaf1bbc22a81c7142a155c19185770da213943298ae10c421b82027c04f001d1f0e170893285bb1acc16e884882d705ac007478d8dde253a2bcc4ab0a6215e209cc6ef02711e1e67589f28ed72764399c0811271142e2da800e891f123c359442d8a16003a0e0c31f06120c74007894103821b1400b842d109e1f1a395c50d1659084e109807e8e2f08c453380e6868b02ec06281b506891be6481897083b7177c2f289e903b626a2370c455056e1a7a35fc50708fd1a6635f80048ccf24044fb86c511d5198e2988a6a8c7b17442ea88f083d30bd434c401d943e2abc00e40c183d2030230bc57f0c561672304c8ff12b917ee3fc89648be734944b845b5828e1f9a2d2c29903ea05222c4c2f500fd15a60fa88988a970c744b84517834e25ba287c857114d13ee33f8300819f1294673401d819e007223ac6a50b1211d2231c9311051112e163874918b106ee0dd800e888717cc204c1790a01100e690863d13550ffe480801485570e0427284fb090a037606e800e852f1e340074277832a062443c8c970e4503e6359885514a20ae41678713033e048400c867101da181c0918853101621240f1827711120d9c38187fd01f21c643d9844100a109de09186b310aa294415c82cf10a21d8c4258a1f0e2621245138275889a03dc4f681e3031207fc3bc82218e4604720ffc1a3192e2e4a0e8c1a3192e04820dac50f001d06ce0358d690bf5050e0688a5c827312d432281b4825b070400740fd91b227645ab895480eb1d4c1b8400f935609d44d5800f03a223e447986b310aa294403a844d057209da03ac07511ee26ac007860911be074447c88f30bbe04b4476814306460d0419d80fd11fa237409c88ef0946138a0a1c443028606ca07ec1d111f201d447b84431356003c30488df11e6177c35988510ec621245328a2710aa0d6409688ed11c621ec1918341067619fc47e88dd011204e40bd87c50eee0ae42b5883f108223bc07580ed110a239c21d80fd0c5e270c0ff89f4836707444d5807511ee003c30488df05c223741808239054a23e447985df0d6621443b1885310161e144258a2d155e21545288849144e0d6409688ed11c621ec36088fd0d8a04e447d889311de18b45f183ff0312139459f88e703660884200817b0a0209a632b86e08443128c30b8acb04a2068447a41b383a223e409c88ef00ea23dc00788f30d66212409688ed036611ca0a1c9ab05c2050a0d9c1d111f201d447b800f11e6177c35988510ec626ac1ac88e310f604e4632844a82fb0cd42804143822204d446e817d088601d447b89ab001e182446f88f303a223e4359884b155e2124514812d11da0a9436088fd027223bc251849b093a13840a183ad109e02d462f850d07a6121447d83810342106447a8c9282fb182446f817d044106261f3868904d209ac41f417d822204d446e807511ee26ac00781d111f223cc2ef86b310a21d8c42987851092289c42a8359025a23b4471887b0d9604e40bd818911de128424d83ad094a239c21d82ab07e603f431688fa81fb22044f5868e81c71bbc53387cc80eb26ac13b89ab08860ab420488fd11f6074447c8681001e23cc359884b145a2abc42a8a51109229941ac812d11da238c43d8139057223bc0be81b3117611340bd8297094a239c2f1891100ea1b24200808309ca2af40ee81e301fa09940d1854903421b4c24189c700563174071429783a223e4359884902fa215420488fd11f606cc45d817b001e23cc52882b9089a04b44768139109628b453289ab06b2238c43d829700ea068c364840109ca15244a2847f1262038c383886b014e15fc146429783a223e4359884902fa215420488fd11f605ec00788f314a20ae4226812d11da1a044258a2d13560d6403a80fd0d9231c455e417d825a23b40e888f9081223f409c88ef02fa26ac22182ad11f6100c46f800f0d66215452886ef09460b4c53389110462244c12e81dd15da361a0bec1d111f2102447e840311be26ac09688ed067619fc14b88dd0a3a04e4477817d0dde128c0e38a5a82fb100c46f89ab0cfe02240e888f90d662124513833b11ba102447e88fb052e0b1c43d8a6506461b441f387070e1621043408905001e23cc4258a2d025a238c3bb828903661b1c45d886b08a605f2221c31d11f5100e47d82f1181d0f1e3058cdc872b0e04428876310a61e144c485a4804b10ec124400f91f60c7400788f70c8e07dc1e3400f801e182446f400f863a003c01289ab03a223e41ca8621080607dc152825d0462299c5ff80e711fa0c8c37b440383a223e4007831d004a1acc4248a6513561b9c47e8ab30a3a09dc09688ed03a223e409c88ef03ee26840198626872b074447c800f0bb20c7435988510ec6212453289ab06b221ec360878711f90a5e0e888f90d66212453289ab06460d0436988fc801f0a5c012812d11da301436186c51336) (ReplayFast.packedGroup 6 0x8dc0d083a90832026c0068d07188234844388127046a098c63d8c368527036407087ea8357080c0d54237801a341c4cd8d20845703740e4c1b50909006e31686c90f2e100418485d3063a15f434384410a9a072439a880f1966166c166801b024107262e986890afa289c514818908ee0a4c10087670ec208ac3de417f8cb2216c4318a2914ca1d8c5028ab30812261a093c09b001a341c3f580d9199503a609b83008137003468384a7097e25944618a3f05fe026c0068d07096e12ec4ae843b12e212fc46184a712ca0ee44458431024e0cb44b4862d05ce248c18e830901d21dfc3c087630e7a202c34789b713d606640bf40e9846e10ec5cc8d1103fa11643298687106220f441d80e90e26202c4db81c913b90cb60068d07094e12ec1dc82ff065a01dc0fe80630ca6049c04d84b712ba10ec1ee82e70d0e248c41883e1944e2e62093c00d1a0e12ec4ae812712d2152c1f0443185ce248c2188b9904e22102218c2ff07ba08dc04d800d1a0e12dc25d895d0876129c1dc877f0ec609b4093896907c2018c329828b0d150f8617f8971114a02b418486c512750f764b8809b0c5a17a44b442058c66081217fc2e7001a341c25b84a712ca026c25d895d01ca0ebc2ed843b12e212fc46189591116248c07a87e90f2a1cec101878110820bfc18489dc85ff2104163870f039103a6532852301d2194c36742a184a230e2074cb33144e03d4291877d01d22e6214ec4bb112a32320c6c18d0a8107be09d87ea813308d43f540318ef221045a1824e801b026c0188969001a18b44b8400d83de2574445872d006225a43568a891186130c4b2809b070e049c066800d095a0ae44ac8425157a369c0f1829d101e205c3c2871118321c241b387b701321aec2fc8d391a3a0a8204cc4ad0dbe061c68e89c7076a026214ec03112d21cb43568a89118603340f7895d024e0e1c2128abd03c60ae46d3888b0986259404d800d095a256464f8b5d0fae1f843ee85f9144e1c4c3a787630dbe2b4c14e818901321de44208335049d00360f7895d006225a404d800d12e10a761d68b5d046e0ed43d8807706ce07f469941ef8e5a0bb415c809b006225a44b8862d03de13cc14e89591116230c06684cb061232d452689650ef6206c39b8807183a0bfc1f0884101d60f721f0c0cd09e618b465a8807183a20cc39b877b1a460c245a189dd0312165c54042ff8ba615f44f78a0515310a764b881ef013600c44b48959111613cc31686c905da216c433886110c621944618a6514a21f6c3b1880b019a2e0c3398a5d183a2a0439788710b2e231c3b986d080bb01742288067014907be690854b15a60a7409d82ff03de07d43f542ff826e0a6409f86c305fe24fc0368148853b1304173892305720bb446180cd0c1a00c44b4888b0862259422d881d168e0e0414e857d00860f8214ec43112ca116c17688c3111613041738923103a2d1c1c082b9019a183423386df053a0f6c222855d8d8a20aa14ec0f5075a0a7440287ed06660cd4389824e88631304173892305720bb4306803112d2026c47286df12e210c414ac3b7112a0a5424b44318c5a174c2be86591a3a203c418885b0b361a1c3648381086611ac1ed8747075a207a018c6030d9634844388031111e16b41cc8bfc87c31d0c1f087350ee100c617686cb0c0621c401888c2852b15742b28164806311a42d6885f08620e04016803105291bd6043829914651b2e43881f6852b25744b8831f01360334690813f02d2003c272850903260a52150c4e715610a761d683b71a3e259206ac0db01aa1faa0c8c34f026e0642051c575014606c404341bf837e14242bb4277854232420b1c6410539051e062827680df051c037400f82c6003a0b3c167001d05a60b4800e82cb059400741b18362003a0dfc1bf001d1446288800e8a13142400741ad835a003a0d7c1af001d019e033800e80d701ac00740db81b6003a070c0e1001d056e0ad800e837b06f400741b7836e003a06ac0d5001d036606c800e80db01b400745138a26003a09fc13f001d05660ac800e826f04dc007415382a6003a09ec13d001d04ee09d800e8a8b1b2c2a246f38d961bd21abc6cb06ad1b6e36586f28a831b2c2a040418d96010228dc6cb0a35001636d80048a7714ec00246e78dce00121ddc3bb00090d4e1a9800486970d2c0024349869200121aac355000914f629e80048a7f14fc00243bd877a00121a0c34100090d1e1a380048db31b6400246758cea0012022c04500091b5e36b80048dcb1b9400246bd8d7a0012330cd630cc11ba658c87ca849f00e412744898912145a1b9c57d06e51b8e199876880af365c02b42558dde0952201c87108051b8658789aa893312643c6467b8bca2e1a30fc3751421151e22e861e878f18c42a3401b80362822194c2ad065105ce19a8172856b0ad41e345b585661e4a185c2a906150c9648086e8813b17f41924035806a3412023c09d008d16ce4a58b6c8a73269c48089a48a6708e4180450f8b66003a20dc8b1120222b21f8c30512a90c3e2998004854f042c29c849a8367235c48088d480b7264c480898e802f0c440078313061e0d646908017036635741f8805b054e143c20d82cb020216d2287c017027604dc400808700d608c42d242a785da27da02dc0171aba019c02d867b036e0a9c0b180a5027e))) (q (q (ReplayFast.packedGroup 6 0x1b9c377844513920f4c4a68a910f860cc414a43d387a611144e481b512d204b41e282350d860c0436281371a821d4c0368696878b0f1422cc0d901c21f4a1e9c445139206d44f48969025a0bf4193429591a22794168849f0412275425184e319920f4c09a829485fb19fc17e8262888b25a40968459083901d600b8074878b05940b5813b078907a60da84b901ba07a203ac0750889116621089e880eb01d44b44445929a0c244f4441d93ce005c208c2eb12d101d609686c50d863504036851102ce0bf409b8074880f18642a14257827e098c0b3867f04ae0c0203bc3b7042a01dc031820f0c32146a1f4c0cd01ea027c5ad8b768483002412085a487c313a4290827c87bf144c036816a87b7093c3a48b3c878b01ac3e943b18bb219645438ba30a490eae07a86b514560b6a1cfc045072728dc2564353837a021a144c52b0a521e6c3858639080e0a2213ec84914ca214c40586730e39076e664801513ce17844d3406587622daa013c065083a1044013826481b701ac06d816a828305046208939135200644cb88b506b2076c137c2e911b1076e60f88510ec62154389884914520fa40cf80c50ce2048c27c84eb194e048418d80ed0e7e013450289db13d6270c10085bf0c26196a0a0c2e11881022e4f4808b062226a430288b713b2006446c814113a21be4170893901ea1ad44248b3307262f2a0a0c94307fa0e6c1ad81dd002e1ad44b8885505c2294449c8abd060a02ec4aa8843190d022e4d4801903fa084449c814113b20c4446c80f501150506108893913d2181400c8681132e22d425988d903b6129425589d10df20d4c0a041db842224e40fe83d301d6022e35a83e1109100662e885df0bb217944d4827d0622236413781fd042224e4045801913b212ac1e980eb0e2a2e62045c31111b209f406280cd13a206d40ed401981ea2e643c0873d0ef6287c50b82b9135227a453b8abd0236077400c808b158201444e8871908b62d1c5be8b0c86230ba41b5426f8bb2177c4f485d10bca26a445b89d904fa22d446c801712e20b841a2893904de27441cd81db06220d6a137c45b019a20745be8aa904de0e4e1d6807684df033422d80f5100a2f2c13787ed0f9229443c18393157a0b6c3d382710eae36a213ec5e51352177c4f485d90ba209f445b89d9073e236400b86b312e2212442a82e116661c4c49c8607010203d42e385eb075a0eec5e583eb13a20ff41cd848301b2171213ec5e51352177c4f4827d073f096c08080a884fb09f41b5c01712e109f646c85d90bca26a42ef89e90ba21a041b5814191b2084449c86b31092289c105820f03fa2e6441f80eb01ea0c8c4ec8543028207e44004141927207f42e6827d1a3625540a0853f0dae021c0de80e684fb0c1413e895502760c021b5c5d9042224e42ef89e9132e22d41a989d107fa0c6c0fb435394320f1219dc3230676082449c43458572090a18ac0c501760ae42be83bf10a6202c4248487062a271c19681a3087a1354601432d836a128c0968af702d50c5624382b90afa0d144248a650eee300a115c6a719bd07a60f4822a8543128c15040df81be332a15bc4b5190e143459041e9834205aa093c801021b04ec0b240c194b20cb200ec90113ee161c4cb88b50016139418889d1018201141b5803512e2142c00e85b5135100762f1801d1479030618889d1120227dc2c38997116a002c272810d006a25c43778127135212fc2f183870d6a212c50f8aaf08e211e422e845f018211b2086c31113a224044fb800b09ca14dc09389a90bc60e1c25b89d90d321af4086841103d1002e340800b09b60adc3c3886f06a625c401a831503690d4e1a9841d09b60adc2228bbc86a7136c15b86810f0e11dc437862109ca12fc188c31b03690ade3a5847684870b8449c418b95aa0e7c682400b89b6002a04fc45b103a3082005c09f0d26186434883ab089e14dc23b841d177a19b425a88390016041a04fc09f0a0e142423b818b062217ca0c5c4090755027e1d5844f0a6e027c0c586a104860adc34a84170a760012121c6410756113c29b82770a7600141a982428317182c1d5409f813e0eac29b841d0ca2182c22786a1055a0f7204fc3ab089e14dc20e863f0bfa31343ff801300221a841be83db07be156404f8005082e0f72086c0110ffe139c24b84a1095e00140c583dd068e04321d5c3ab0c8e1a042338787063614221d5c41d075611dc20e84590ba22174256c0450751116622c841d0d321af42f7445989ca188423b84ad097e11dc35a884b09820e1c18e845889832abc31084e51586168c0f3845988b222ca25fc9a913d227442f18387158628f225bc45b173a1ad2256c1b50a0e12b418f886e895b107430d8650894f139c3134477920227dc333831d0649119e18e864688b30c7c28444458c321022218c8d913ee27a44d486b5018e212c50f8b1e8833128c307441786960d2404344098c16113c3778a7c87bb002c49f43ab8d321af46a043a98d321af43ff8062865b0f6c1d583e285ff2ab4359418d910a063448b40d381a6166a173c4a309ce126a131c06702cd08de28e80eb0b99052e033816a824f06940a5409b81ba1e92006cd211882049c04d800d1a0e211423e4127801a341c1d181270dba1b146904127874600346838127082e24fc620842c824f026c0068d071256) (ReplayFast.packedGroup 6 0x56c0d1822f8ef204745218b9882870efc019843b0afa1acc4248a29140a215452882b9089a214c405884b155e289c5458abd14e202f40a18b990402278c51182c109a9050e0758113170101c62be86b3109228a4502885514a20ae422688510ec6214c4058713144e212c0a181e3046602f44448339058208ba028c07100a10b060d181990582015a19cc113045d08ce0ad81a30ef208820a1c2b9089a323c54581430c5e0c841c887af0f1d03e66948487011e0a942598459014a01d417080f9046627cc05a8aa310a6202c19c8193035e06f41b28087077a083c00285cf0a3a1724611433991b224e415c8aa310aa294422688510ec62124513899701ce0c8c1a0841701fa2104044806701d622144d4843b04ea2af40ee81e304ca1de415ac621031109d605d8113069205aa119c2a5008a10441cf82f508260ea207cc2e112720ae446c8997116a11a42ea86b5109221544258853144e2944557880b089a12fc0738193035e06f404382670d82255407c89f3045e2a2c55e8a7102860bcc05e885913c508be15c86b510aa294422688510ec6214c405871303c60b340adc11b01da1de451181d1088213544fe4143857211346478a8b157a0bcc31780bd152d03e6152857d0baa236435a884b155e0b8449c82b91092289c4cb885514a2113425f80e7037a06bc04380f90326214c4058b330cea00140a189a900660f544ec853d046621bc67d414386b20f2415a862109ca30a42cd40f981c203640ad8801045e16e203fc3bb00fd023e694827513a20ba446c84b3014a34a403a8243132e22d407c8015011e17542f1832e811f13d415c8a4d013e067c06886b5153e26d442a884b10a60e1c0f18a510e26287c4058339024206540a1808e84eb121c69480a500ea12cc45a899713a2130437289f308b2236413a824289830ba446c89d1132e22d415282e1127209d400a84c1065e0e7c3108072898324e415c89d111b217544da81dd0d3208ca25fc32314ea105a119c86f04ca0974033806d082e2ef40738233035e021a0d2c045055a069225bc03b04e912ce0a28d28895f27dc48089f2895b03ac07a888513b10d4e0d78352865f011419789a8894b0c7446c4487863a075a1c9c0450dca06bc34a8392865f0acc0d242b585661b9430582b50d42105c2198b5500090b06160832f13dd015e4ee8057137911de0c789b3157911661748d28811f1c643fd80510a5e023c2a8445184021c92110c12304410f9621182fe81a7287c1c38547155e2b0c27880d286c703ac2fb40f98bbe031407c434989ca0bfa13acaa310a21d8c4258a1f10aa1c4c5288849144e03342ef82b9157e048c13a41b7871e07ac55d41ad836e06b404342f38afa0ae40f182010e420bcc16b430d871a2b0a0d4c06b0fe505be359884b155e2154528808319f105b615c8189035205bc0b682d884771adc4258a2d08022abc42a871317c6168c2ce84f70afe282c11d42e7827e21f2158c263154e05aa111c8b113ae24dc04f89ce816b0f9403a40a59a520b8469480b51272029411182358d821bf2111c6e7037e075e36083f0837f0a9422c40a5816a34a41a083f10dfa34a41b18365082e0c8c05a82b905d2236403a81450dce019c0eb823508aa2f0405289d90446139c35e82af037e2ef20ebcd2906c60d9420b8323016a0ae417488d900ea05144cb88b50dce00542ef8bc113b2139c24384510d6a26a442488551096289c5288a1f05b203dc173414585d627da05ac0b51a520514360830c828b1b9c22c831d054902d605a8d2906820c3205ac31d0db234a420b81c706960ac41a483410dce019c05a84550d7a15dc00581d6816b34a4373846d06820d2c20b83490db2019c0e382b100ea00543168aa3109628b423b84870ace098c0b580b50289121e0338577014a144410f82650292187432644778f32028a186c30d193111c6104892c88db1b04475446785d6352a173c0eb05ce274211ac5d10baa08d222cc12d06e1111634c86bd1779107e2868998883b1b9c1a080e6882301143da43ed83ce25ca1f2c5df002907a60dd81e887ab0ae45bd83ab01ea0c8c0fe800507aa22321e9c4b508050f1655785df0c5a0f943cf859a873f01142f3436f83761b821b4c59108d60b261648746829f1ad44258a1f070e2d4c0a784b6864f058c3ea83dc85fb19241ee4295947226d2128c00d12dd034e1c385e301a6340203ac9e9063e01d20d2c6e5034a0e4a03ac9e9063a01d211ac6e7073d01d600b807481d304fc09b8515010e08c420f407593d20c9c074896900ea0da41b781bd035e0bf4043407581d20a541e9896900ea09442a282ad07da036407087d3046a1b141e2864900da0982128c0e907a6094422c83ec84a30f4c4b482350d8a1b0c6a0806d0a26059c09b875304c21ae412843ed87a60f7c1f681650d8604fc6a043ed87a60f7c21683c58d863502074c9e9064e25a407481bd035e021c3a9867f05fb08c4180813b02a615a434b87d281d327a419383d312d227a407482fd0cfe0d8c272842d0a26350420880670472279c57a826081d325a41b883c50ea608d407443c587a625a41b883c5085a144c3a98d41026e14ca1e9c96900ea27241e989e9009e0c9a1e9c41113cd009e033816b001e04fc09d8515083e009c11a83ec852b27a4360832680eb005c03a841d12d2)) (q (ReplayFast.packedGroup 6 0x216c3a182c50c2907362798a4f07f21cdc403886d11521e8a0e4c1c9150233b42ca87008393165c2c98d228373001401a81b682ab033443a886d14a2287c55789ed193d04660438231060103ee00280c3806a2a22001c31d000502964aa8a27066216ec07e407d937a1c1c1b3875b040e34ca038ca27101216ec4b2401d91960eb416e40038006005c00e8070803f11f42078c38803b007c03a801d000a07340f3832b077e005c34080b50c622afc15c80bb0d6221244258a2716662abc59a831b078e167453886a50b0225c44e882e9065a23644ec80bd01ea06e44f1401f802e007c038c24312e1007e00e8681039a02d403a81e70c6200141c4884b155e167435383c7070a10ec428876304da157c538887310a6202c3c2884914ca289c6478081157e2cd418d844b12f621a462c83cb023205b2001c071014a01d40f3801d039a1a0405a8abf01761ac44258aaf06360f1c1c080031352274425a81c8800701d400e8681039a02d40f38631000a1ac44258aaf0b3a160455f83c7003e212451388510ec6062443982b9166a2a6c06680c300fa000c381875d0e62081c07d407180e20296121836a80e326a403889d1000a0734040801d00ea18c40f38c8f060a27640aa895480e301d400e8631039a1a0405a80050d5e212c5578873014a21545288849144e0b440f382b9157a00ec6d380c3015601c2110c29f041e08f41a8828683eb116c002807516f631144028ce90ef614a41d9857f143e1ec45be87bc839b0c740e641d38a86101c45b82830a35073600281a7036f0514128419b834e0666175825082e3194c36684c50b91056e377812d036a074a099c0ed025104ae063819f09ea066c359411f94ca289c53d82370cf9045638289f50e8a04cc4bb40af815e2cf200ec31b0039025e0d1804d087a025a034cd3301da081c4db8068814b13c431d830c80cb0b141b389f50f62197c032401d863a0072047c18d011e245a00ec017014a0054188811f022a23644b8824300ea007400b8971068a04b40f3812b13a204e44d48389109221541698a2714a20c8c55e8b7b01760cb44ec412b802e25c403a81e7019a0fb44da876d0eea178c38889a908ea12643a1845b13b1045608f8311002e029408a836106d50456002801500ea079c15c808106d622d44cb88d913b20acc17a86b310922154425885314ca2944557880b07da0c1455e844d13a2255405e81551352178c30b812b0c4218ec0ad8637022a194c3a1869d0866134a0adc0750c7626e4341828c825701d42f181e70b3a04ac1c2811482ab1b140c6411f8622005400b80a500ea047c46c897106c21bbc09689970baa079c15c89b513a206d40e989a9060a0e24545895510920e2c1698a270ad5047e0528311002e0dac1b0800500ea17542be801703ce0b4415c8081191e2afc54586b10c76007c1ba884910a2289c01d8245023e23644ec89d1017a114454b83670e060c5208fc2b900ea17540f389b500ea079c00285d50d5e212c5578abb06ea06dc2be8849145200fc429880b14ca2144647862b0c760ae455f80c308de09142db845113e90456532800500ea15fc2c08683084e288c231863682270ccc39140a5863a12ba047c42d09c20592008c1210236013407a80ed0a321ca2002c011063e001202bc1530601001669482e100ea0294008808f022a34a424380050d662124513814300ad0326359884b145a18b420085df10aa294467c80c902dd015e2438075014a34a41ac80110d821acc4258a2d0c5a100455785df10e60c24428876310a6202c42a871314a22124513892105760624226816f03c6015c166812280af289c28080570346110464b854f023d015e3bc8056800b1acc429880b10aa29444248b33144e005437282ad02860c240aa8193035e06f41b280870cea001428e8555086618f417081bd035e021c33a82ad0dca1a7c324816306ca00141ac815f0d82227c08982770a7a010c4a083d51291055615686e506e20c8c1a08347082e24f449082bb0112019c420844d088e27bc4a084110bc610cc13a815a82870b8401d411781c21fca08ac46d0021044e17a839281f30c2419e408f802234a417483090d822302038ca390b3a2f943414011846a34a41218075011e12cc052845911b203e4359885310161e1442a871314a221245138d290dca02d44f98487132e22d415c844d00e2004421d815b017a044c0f183670eb204545cc82a3108104560788116822722d44cb843b02b602f4359885514a20ae4226885310161e144258aaf0e2621245138a7102262e6442089b704e204543938c5909aa137416389c2822b02ec35e8142822710ec07880f5022a044c33d84d50f660e140aa415b8d66215452882b9089a214c40587850e2621245138abd0246045c5cc8841136e09c40b8411783c603d4076888906ce1ff43d887b3076a045c1e54011935208542568b99108207f4138807f00222cf40d1822080230b2c15280bb017a050c08f8049044a014c1b681f510020f7c0b2813d0021050e1658997116a064c0d1819907be05ac0b289bd177a01ac09e8367039a2002038c08f00ea12cc22c88d9014a03e4359885514a20ae422688510ec6214c4058713109228a45138d290dca02d44f98487054a1ab44cb88b508d20d642be8a0500e20efc3ca803713b2050c0ee81e3059a) (q (ReplayFast.packedGroup 6 0x684023806b090a15cc05d80d90a3a0f6c67c8a83126a03c40f1820b0ca601f4058804d087e305a021c16b02ce02ec06c813507b6260407a849b1a6100be00280750b6611cc698401f802a0ffc001800500ea0aa40218517003e12e4017860b00be0fd40f083ad07020e5c1ce80e300a60df406b83a30d7e1ffa071c57d0baa2a2c35881dd1092310c112402f803e00bc038c31f03d1007e02183d300860ffc00f82ee8053248c038893a803f001402183ff0a2e00bc00180150552007c079814b0422000c17a82a90946005c0718d21063e172c0da80290fd6036408640f385a20014661807508d215f42ea86af1092212c4298b33145229945578a2d0f0a00fc0958d2105e20f3c00b895912ba0c7c5558cdf075e199432f817715c218e40798529051226e4337884d091503ce1d786d3062e125423080f3066d04ae09580750baa001466186af109221543898a650066000c251849d092e03ac28e85311262348400b831f07b61b0c05d83df07b904ae03a85d5000a15f43578849145200fc4258a2d155e2994019856f0aca125c690813106460d3c1a683cf0da21b4c043850f0cca197c044831912b20a2200fc00500860ffc28b802f002a007c566812b0272052e1dc86688273128c20f83dd0a0e2082095c015005e010c1ff80050a2e007c10880030552038e0018d21063e143c1e8834d0255007e0028cc300060aa403a84690afa175401986af1092212c4298b3314522abc5168785007e038c00f83cf002e25644ae831f075e2de455582730ca6197c0bb8ae10c4218e434f8433079601341448660803f001400184a3083e0a9c24b851d0a6224d41ee865302c6156c00f40e3800a01d42ea86af1092299401980030552038c690813106460d3c1a686d1010e194c22a86c5064d04c603a8d210afa000c1e7801712ba0c7c3df8aab0a1e07f4329812b84620a1a071c003000a128c15384970a3a158c29889350ca61a7c0b182fc80870ba400a802f07fe010c0c7840501c60c7c0ad40e388361bbc001853901c60bd418f81b5037e04b418489530d8619fc13182af05cd038e46b86ef006604ac4eb831f01c504ae03a85d70afa0ae4002800301ea0ebc3f486ab04020c7c0df83231a22232c3bf876d101e1d4422685bd0cbe0e9a071c4a30261010e01780150dde010c001831f061206d40df812d11820cf40a5867e80870d64359884900860b8446d404394ca00143778003063e06d40df812d06120c8c36982090a3a15d42bb84a308aa19fc4a4402f802a0ffc00b897105d2000c37782ad000a27dc03a88d905c224e415c80431352178c1c48849144e04ac01789d917820eac404832303fa25540718717052100be17a8003094606b4483813910de00ba0d6c6ef0a1a11240c14139920e2ef2095c07513ee236449c800513520e2442a8a5110922ccc51385e30572265c2be812b13b203d41d78aab17821b3424a412b894600cc095813181660cb2095c2b900ea11343778003055a031437e8abd0ad6077438b825d00160a82021c0030dde0ab4002844f02b612d430585b50812002c43786490c8204e42bd85710082071c29882830502010c01483e300de087c0a44125800a1acc42a8a5100ea0ae4226884b155e2124532857d0baa049427484f70d8e323c041859b03c6187c54b865f01da1b3c2a48b3c824b0ae400280750d6621242be8743109628b45148a2715c233bc31c83e104fa26e461e845316d61b3416c40a98152019407d8005006a049400a8003055a03fc0018309009e2302092c2e90153019407d8005002a00d40018a9d015203fc66140a989e6000c03a80a1015225742f181fb1a060c7c69081dd0c42034e48481ac8153064c35680050de613cc0018ae105fe188421988ae80cb27440328005006a03ec054897111b204ac1b040a985d204ba032c003000a00d454e80fb00ea0b4415c86b3109221544258a27024a294450f803b1b4e01941c38b510b3e151c60c81dd03c6034c31080a90c02097451182270f1623640bd832102620bda069c0750bc6034a032c2b900ea0014359885514a2369c1688849144e00ec4258a1f0102000c01a81e70c02019446c89d91352033426b817b157a1cbc52e811f03c60c8408a878b0afe0b144444065857201d400286b310aa29446d382d11092289c01d884b143e28a4040857d0baa236406689b50e5e29740f1806483cf0ba400281cd806a25c207dc005006a094417580fa839301340d1892707e5054621d80750bc20ae43168005000615f432c8c6502fe29a4418883d10661b24200852714521d0c3898aaf0a92281465982cd002103ee00281b901f601d44e7818f09e6054431687c110b62194532880b0ce6273c46b862d0f8221944058c1d09e621843ed8cf310c61d8c409885b144e22c44c989b305721cbc52e81c9031219520a8c0fb11ae063c4e788b1132606e403a89b3039a0e1c0a841cd8372273c279807501f6235c0c782b9149a0014458899306120c7c4d98a8119da18a431c87d70fc229440bd847703c6163c58d811482a313cc03a82b9149a00140e681e30b3216443e08cb510b6219c430877b0e6e201c43682c502f61f6c3ce888906ce068c38389c702a1073600284f300ea348c1fc86290b1a1dec43681cd066605420e6c4f300ea0ae45268005071a07340f185990f82) (ReplayFast.packedGroup 6 0xc242388849128e271453285570cfd011e00280d7003e00d40238021000601cc54e80a1032606ec2878cc30d66033442a83090e2624ec08d80eb018e08346ab40c78d5a0bba039c00501ae007c01a8047111601d42ef862d0d622f8c42584ed09fa01cc49182e519862da41b483c480e7001400f8035008e035c0838073018e1b8466140d7800a007c01a804712e1035606a80b0818f001403a85df0d622154528801f006a011c15c8da710962abc50f888b12b203344f68c9f01c20e345a680c680e7001403a85df0d622154528801f006a011c15c8da710a21d8c4258a1f0e262124513888b12b200840c981bb0a1e330c13380cd136a27b45c981e3192e00c2023c047004204b40018420808f00840968003000a007c01a807501ae005415686ef05d20b8446c815f019a03f427280f101ee01cc02389a900ce111a07ec0cd116a027c33c89d9135212ac227860b0af615e433640f78006008437782ad05d22364066812d05c20dc4002807509ca03c403989a9089e10242da8577050a21bc29a835681e3265c45a8621081616d44d485e3070e2ba444881e303d6117422f87f481af0b8417488d901e224e403a85df0d62212c50f8be710aa29444248a2701ae2b0c1c6838f17ce22d4063845d184103c646c80750bbe1ac44258a1f10aa29444248a27003e24e430080d701c32abc50f8075019a0a5415c873881af00ec15c89ec8043008400f8ab680430c7c01040398ede01d2010c0f111b2038400180f70072008400a86ef089e22d4457800b10de198c4ec809f0485031e03a8aa31096287c67988510ec6212453285df012a1c3201cc0f70042005407086ef0006113c45786210c16139407888d900ea0b8449c82b900721754322849904aa039c4ec851d0646311201cc2b9018e01d435a82951092212c50f8aaf0ac1008607888d900ea2a8c42a8713018e00e44258a1f163221443b18aaf14a2212451385df01ee0efc07080d7052a0b8464f802103c6051c49c40f781e22364063807501ee19e44d440f781e2236406380e1000a01d4356800309de13fc07b801513520ab437785e3070e0e2445a899708622ba4183814f1122212442a884b05c218840ee81eb03c6097464c845f14ca1c4c50f8aaf127227d45118717032a10bc3fe8323163a1b5207bc0f111b2031c03a8aa310aa212c5288713143e2c644d48a0d0d5200e407b40f185d2038204ac07503c60014444836713ea27f432b87c514aa1a1c04a89c681c3001400f803515a5035e317862313da1aa415e82bf18422d1c27783f680e319fc3e6404785e219fc1948370805f1bb41e0401f805e007c17483d2806f069c128401f803e0f4c017401f805e12d400182eb003e27dc18f81b5025a23ac152805f016e038200fc2e1008e007c03a80370c5a177c1ac802f096a11a41848be3063e2304443892109ca010c03882150ca603c406b847e81e308542fa404780060b84178801f00ea00dc31685df06b200bc25a846915462f8c424831f09ca289c096803b008608542e580e1067a035c329804700e301d40028aa310a21d8c4248a270c5a177c001818902fa01c2070c16b090a0594035813b06f9035e06c80e106fe018a038c2b900ea18b42ef80051546212c557887310922994513831f17c60b6436987c5041203b407884d10a5a140c3fe888909b900de00f802f006e0b8400284b500ea2a8c4248a2712722554198818701f900de15b802f805e00dc038836a806f0ba4017c017005e06dc017897100060a9446c80d7006e04b407980e30d2e04360368c8681e70f7c64340e381b20384400403780ea007c2ef86af1092289c00182e10076215452882a510a21d8c38980c501c6141c2868997135224e401b8bbd05722afc11c844d03ba078c12e82b501e5038e062800500ea007c2ef86af1092289c00182e10076215452882a510a21d8c3898a65132e26a449c82b9157e11340f1803701c603cc32e86e30666136468886d30866276428e84a30ae503ce0ca8879009a01f2071c19314ce048459e8267030900de4cb800500ea177c357884b155e2154389884914521ab4340803704fe07f42be80c5135224e466f820304022afc43c81dd1481035e00f800500ea177c357884905c2029449c402f805e094400182a5063e0c240da812d12a60bac02f80b702ca05ac09d81a8816f036408b405f8d2e1b14361806d10f900be00f80750bbe1ab4316800317c6139418f802f1116348402185cb052602c428782ef1a42000c20184a300bd02c60b5816500d607ba02fc2310bda0d3405b8300805f007c03a831f15462124513862d0bbe2f8c2728003025a00bc170803b0086172c02f816b02ca01ac09d875480bf01d41848005063e2a8c428876310aa1c4c4248a65144e177c316800301760cf406c80e1008e0dfc0c484190cd60f6a023c0d901c21fba021c075000a2a8c42887631092299451485df0c5a000c2be86590dee110c559402f800a007c03a831f06122a8c428876310962abc42a8713109229945998a270c5a177c00188c1110e00bc2518d3105c20aec4908bc1031203d419a83db0a020b3436686ea805f007c00280751546212431685df17c613941848941005e2304443831f025a212c557887310a21d8c429878510aa1c4c5288a65144e1a0400182e10576248422681890086))))) (q (q (q (ReplayFast.packedGroup 6 0x440b7403580ea001400f86b310aa294415c844d0612214c405884b145a2124513800315c233bc31c805907c202f407687bd167a22e4420401380ea001400f86b310aa294415c844d109205ec040884b145a2abc3898a270bbe18b43e8879700e20324166801183c60382007c02113a222741ac801b004e24b4009804300ea17542be8003054a044400f86b3109628b45578005109221540bd871314a202044e286ad05720c2422681250e86251c1df8033099a0044059800e8023007c03a80210006064c0d781bd00ae021c31082670802020c008400f801e0152009c021004e006c4968085139a000c15289d106b20c244a3807d006a004a03ec003004201d400f892d0d6622740028309128e172c15c885514a21134429880b109628b4557884902f61c4c5328a270102271405d82cf03c6023c27484f70d8e03942f1858b133e03a4199807d0346046c0768d3a81d3001436881710da5039605d8021125a001400f8081138a289c44e86ad022203841df84cd0166061c1d68333039201f2070c01f000a030c0768b3d1082035e08e81a30225030e01080750d062a5c2cd408f800a008444e801f00ea000c5708cef0c4218e402c802b014e2042042c02113a2007c35988510ec6214c405884b155e21543898a511092289c0028081113a01d42ef862d0fa20ae40388189089a032404181e30465006e0a28cf70006009c0478359010a006c1ff801511d60ab402f80b7018606bc0de8057010e19fc1928231027e0c02061c2ad018e0304320823904c2019c0ac84fa803701d42be85d3003600ec61d803e8037001432c80750ba618b42be801f0042000c0a8817f0d92006c418883d106628a45328713155e09fc4c38ab319660b542a482cd02350216001808f010a0ffc00a88eb055a1b0c2e580b7006a030606383df085a21f2042c08f05d60212054c5cb015102164758003054a007c34080050a8a172c05b8085035e06f402b8365010e29b4110823110fa0c040368513027602a62b48754810b009c001801f000a031c1b880850912275a042c8b1003e001403a84e5085a1ee40c689a680af06bc0de87530cfe021c118805704c101560108003005e05aa013c2e100aa01d42be800306b2021417488d9117e02a42ea82a50d620c2442588c1067a2abc3618027035e06f4043867f04620c040a985b88153007c002807510ee15f400188d7036618b42e9817f0d920c24272833d191a233c07288c9097611fa047c0fb003d01561708054810b008417488cc80ab0154174887680ab119c001802105d2233446c88bf01f2001400f8081119e000c1528021119a01d402a88c90bc60e2418488c100e223543618027006b06bc0de80870cfe0a6a013c02707be00d40b2407190a21d8c429880b0f0a212c516884914ca289c002801f00ea18b421d87d103121e5c22582690d0d015600f8005011e08540d781bd0fee22da01ac13f1a89009e289842d1a89004e0018021055a1b0c007816b02ca035c036813f0025003e001801f004e0084074800f005f01b45174021803e11a40108065000a11a401081cd05c2015401a8111005e01d42ef86af1096287c234860080ab007c01780750bbe00d43578849144e008425b8938808f04bc661403580420014234803504de25c2017c46903720086234801f00ea03ec12980a8803f00bc00f8021139e001401a8198805f00840178005003e030a017c005003e00d4010825105d600840c78047003e000c0108005006a094402a807101c21bbc13c802f05a222c446b8075010a03dc11186c9018215f42e9817e818312ac0018021000a007c01a8251025a08541db80f1018e15b406040f78006008402a8005003e00d4128812d01c21394063808500e20ae446b80cd0dde09e401782d1132601d407b87350eda1f5c407883108ee369c07e85971552275c25585d3112903f60f182b9019a327c018846b0b221d3207bc00300420154002801f006a094409680e109ca031c02384fd09da02141df8071057200bc4c980751452299407b857d0cb21d0c2e9845b12ce209a07bcb33144e02141df8021000a0ae446b80cd05a2264c03a80f113ae116c07a81f509261d0c5cc83330b02131a078c4ab112902160108005003e00d4128805500e2038415c88d7019a0bc402386ef04f200bc458899300ea269c0ed838702aa021421284ed09fa11dc6d380f10fae203c64f40f180ea078c00280f10afe30341628813106a0252078c9f5022a05cc4bb40e1804223ac02340c782d60594036813f00e71b0c43e4071800a007c01a802104a201540968003054a06fc03889530cfe0cfc03980c70a22002c361864c818f019c13182f9056101ce033826100f208e415885110a1221f2038c309008d015618f8047800a007c01a802104a20bac4fb8021803e011c68382e9003e011c6838021000601d406380710bc602d44cf8055001616d2038c047003e233406380031a0e0b844968073000a2744010812d12fe227401a80750d622f8c424885510a213945138a510e261d8c02a89cd0086172c06b80bb00e1035e0b5816500d604ec40840718572113455e81e300610156152812d0dde01c422a806700aa0ac2018c1890062325c2148120818f007c0238d2e80e70014023801f13a20084683812d00ea188433b85b505a60b844cf83230712) (ReplayFast.packedGroup 6 0x7e400040e584b60002070c23f0001037e2f5800081bb17c40004007800e000206bc3fd000103261eb8000818b070c00040ad815a0002061c99b000102f618580008173223c00040b58de20002059c87f000102c65df8000815f217c00040a9985e0002053cceb000102664238000812b07cc000408f95820002042c7e30001020e0ae800080fb2ca400040799692000203ac63f000101c6321800080d716b4000406983e20002032c64b0001016e1d0800080b30e9400040558b520002023c5af0001010e2d88000807f191c00040398bfe000201ac3990001009e1cd800080431814000401f81722552009c001128607b410d81d280231704000400f800206342168790800b161c000c00f000a00040cd400f8002003c4fb4001802e00044ac82e1002e009c000c001001e25c2001c31f1351000617480010042000c68388cd194a0d7400f8001033e001435988531016322c42a87130ce221443b18a511092299418f8021113a01d415c8abd01da311c00880648007000400182e115a5003e18f8000800700045698001158a007c00280750002000c0cf86b3063e0314424885510a6214445a893914ca2944389880b0ec60ae4167811b1916113415280ed001e00462ef8a010129003e00080c5003e067c00286b310aa1c4c08d80ed00ea294415c844d063e22d416781e306ce0084429880b1916181c09481dd0242212451389f3001e15f43a1400f809222d417a84ad044a26a40fe804d138e20fa000c005001e00dc000801712b10006007836b062600e4007836b00020b44009812f198600445704013801e0004168812f0002003c00f8211111600e4002836b00ea0084683800319861acc570884910aa212c69084e509d213dc5328a510e262abc2e582930162064c01a803f002605bc04181dd1152046c09080eb009201342fb83230e3e1b4411288c705ea25b201fc075003e1acc4258aaf10aa1c4c57084f709d2222c0108d07047625740f181eb059a030c08d80eb01de22144b24035801e348400182110ba202d423d80350c921b141ee4039802e01d40008621001e0dac3168741006a17542be8003003e0aa431c8629000a1ab437982d10d62212442a884b10a60c246908a2914ca2944557880b007e1b1c66f80470006003c4458621003e001403a8059014e0afc05e82cf03ba099412e806b013100d6001800f003e1ab400286f30bce194c1e8800f003e0014001848f12ca1acc4248d2114ca172c36883230bee065c08480790fd5000601a8075007217542be800f06d6007c00280211a0e000418986b117c6330c491884b01022abc4b2859b09520aaa01ac00f06d601d431686210072175400286ad003e1bcc0108d070006005401a8cc301ba1ac44248a2914ca005c44b8a9d01022594254803f077e037a01fc0750c7218a43108005003e000c4ae83c90ca610ac5b54039800a003c01a8cc30042341c1b5801f00060c4c49186ff0102172c4b28765097900d6007836b00031acc4248a27002e00ec0008922801f003c01a899300b60bb41718925057201d4462802112fe0dec1ba837906ee265c584862d101e216c3a386c90b3630b43f284e50ba625d4503829d130500d6170800f004f24941bd83790d66147c424401b80ce0992008c075000a007c359857d109228a42ea803f0612212c55788550e26299427484f70d8e323c1b9808303c60b244548011126a1b4c498865f066d004e115844c8023007c00280210a4615240578128801f0b8401380750036003c0088939000a007c359885514a20ae4226884b155e212404088b5002615f42ea8039006a255201cc0750afa29945138021003e0014198867d105e0bcc3bb8132806b000c1528075021a1a5c2dc80e304620d4c0794013804e01d400d800f002224e4002801f0d66215452882b9089a02044ec88530f0a212c557884914ca289c45a8021002625541988825043a19f453d811f0eee0f9c07580ed0a3a26a441b84a10bc616040e783ad0b3a0a3416180348027000c00986c3059500d630989b8802704342e580e301e605a40d781bd027602a40434011800a009c00f807506b21acc4248855109621445138a650e2628b43b1803b0002057c2ef862d00721f443cb80c9059a22a40e884148003001400f86b310962abc42a871314a221245138075004202040bd82b9089a00042be85d5008604943a1801109d213dc3638c8f0106078c09480ed1a662cf44db82030a92270c32f893480230ae40028075003e1acc424857d0e860084092885514a211340bd884b145a1c4c5138ae119de00d431c80ed1a6611944db82031385000600f80130002004427484f70d8e01d42f18005003e1acc42a8a5105721134424817b01021c4c513802100aa078c166858b0e8604a4076884101ae046a02ac075000a007c359885514a20ae4226808110962abc4248021157a02f434185a118061eb41c8401180ea1acc42a8a510572113457080350b2a02f455e4001802601d4002801f0d66215452882b9089a21240bd80810e26289c0108011000200d427484f70d8e05bc34181e31a7500d603a8005003e1acc18488531016212c516884900062b84677863900b1000600f8005000203b403483331081004615c800500ea007c359885514a21134424817b10962abc3898a27006a13a427b86c70106)) (q (ReplayFast.packedGroup 6 0x265460f4083825a0c7400784211a5d012e1748007003a012c007831d13a2265c46c89391352018e066812d06b21acc424885510a2289c5328a510e261d8c55e824d03ca077c03182d3002a17940184063864619fc42086d101120f9c3bc404b825a0d6400782a500fe0194038803d0096014a00ec01d00c634a2035c4e712bd018e003801d0052143c1df80ab063a017637382a5037e017420b401d800e018c690800f002e25c42f9801d03760c742e580d4803b003c68383bf01c2062c66188bd0df22564445831d003a2594074809b01f9018e0078007025a0ba4031806b125a1ea449c406b857203840358083002a1bbc22785b5017a002c12a81830a3a12ac18e89d911b225541988c448107038403583bf0f520012035c00f128e23341988209138a0edc2d54063800e04b41df806300d60ba404183bf010d020e07082d30dde002c227818309560c744ec833b11b1007635988550e2621245998a271096116c07a8b77003a2f2c29583330766093c3d880cb045a040a035c007077e018c2da808680c704b41ac800f01fa0a9401f806500e20054002803d0097028441c403d8a1202a2003c00713ee00f44b04045870201aa01ec00713ee0c7400389f7001e273c27980fd0c421b2443082e90fb626cc0418cec806b01142c44007800e007a012cb7f00a9006601a8042800f003c0038029003224b449c831d00ed0066003803d0096038435988510ec6027418e80ab077e0ee40318653008a005400c802481570cbc0028014813b1acc4248b331ac22154389802900ee276417483e911b100a61de802881070e0407c404b81060d64359884910a2289c3b1803b0096005418e8005003210ec04e82b90312157c343865301be07f416b82db02ea0c144ee409d803209bc04ac2b9049a26d2043c015063a0012041c6b3109221544258851144e1c4c3b1803b010601fc0088621002a0d6452382e9000a236400c843b019a07fc0c4868f024627aa041c0e1077e06942a18015077a001403bc31f06a6108201ec00f13a2001c18e800f01fa019403886991071001e003801f801e341c0808971063a04ac52940078106022c041801f06b2001c310800f010e044418e89d1116a265c49c80a7024a0c6c3598077003221244298851135202ac5138a6510161d8c21d844b0abe00f2043c621001e1acc18e885510a2274446c8939014e04945288763019a01dc1e1801908762af4123868e800f0ba400786b310aa2944041831d13a2236449c80cd000e2af2041c01f001e03f4310806500e2014c529883880ff003c08d82a500fe042201ec68702da10dc463401f85d2136c359884907f60fbc043803d0c9e0bd418e89390d8a007a01ec0870c42003c3598849007e00f403b84cd0d8a025201ec6210d662154389803d010602a404e876a815304fc12b80a5837a06bc33f8118812b025404eca531a5d026e01f800f01c2046c0e980ae810f03f4043808a812b24e421c895481170c743b5408781fa1acc4248a2707de137c00780e1016203242e681fd01d60c745cc893881070c7c3388c1112710206041807f805a0992014c20f01bd003e014800f10e1014e0328071177900a600781311a41003e174800e800f0774003400f801e004e175800c801f005c00780810a95003e0408013001e0844070811b00fe1a640454013801e0b440c7800f002e00a400b800f00260b844b84013802e004c007809d0d66298c170895d01e6004406e80fd002a194c36d83b90c421794251875e8027014c00b86b3010225c44ae831d0022046c009801481030b840074053804e003c00b80f900530b842a540138876179406c400f8026003c0eb811b0051012e372804505ea03ec1d4403d809622fa01cc0390029003600b800c801f014c007831d0053038434c803c801f003c1b58013001e00a403ec4b9080500a600788970026003c438811b063e00dc040807d085a026c6a74013801e005c491897100260c74661801712e200dc00b86b3109200a418f80a5052602542ae4013806e005c4b880810d660c741e78011002a03f407c801312ba10ec2f2812080fb038401e400f85d2003a029c31d023500f603580b90151003e0298087127200f418d89f713e60064358885100fa077455f80bb060a255400780a5836a0312007c76313ee27cc00c808113b2003c4d4843b0492194c10b80de80fb21244f980d7026a06d409680a501c201f4003806b00b6193c30c85f501c6049a09ac9a9003210ec06cc0e1000e0484035403d810e014c06c82f5007a0c144aa821708f63282099cc8712a90366043805305ea01ac18280c312a9021e18e80538022036408d8053010e0c1c4aa8131818603e2029c0d700a5021e06b80e100fa021c400412b8c4203f2029c00901c20a9405c805281b3046c008809d01c201f415280f90172014c1be831f010d014e07085f500a6322428d408781b203e407080b901520a9403e842d027a05940d781bd00c2021c1078224813b009c07c408b81520f740328046800b00140454001813a000201ec03d000104a63958000824b1e1c0004121872a000208fcbd1000104764858000819f033c000411b83ee000208bcb030001044e00288188213103400040fd914a000207dc5a7000103e61ad800081ef124400040f3931a0002078c1cb000103b644d800081d3) (ReplayFast.packedGroup 6 0x1b42224027854a046c18486c1005a01940388026805b099403686bd004f1a6444f4025804a001c2434025802a008601f8039004d0076010801c803727ac002826b0ded001e002802513ee00044d38007005a1234310831d0d02151418f830912a6015c07382a50236006c33f402d804a27dc18e802c804b0ba41708024805b010c0034025800a001c00083590d66212442a885310a2289c532871310161d8c01286590bb200c401d802d08761a34022804b1272013c0b0404b88961b8c4f540458122023456c8b9311b1009600386b31096287c42a87131092289c531846900021804021831d06360f0c49c88d913e6241401c82b3019a0092021c469003b000400a82b3003900b600089a9009e28ea011c0430009001e170800713a20c7400289d1139e000418f8d2d054a00b400e86810dee1514411401d8236005401c801c800f0ba4011800719aa00140008043863e0502003c6810a8a001c4fb831d11d6046c152802d00be0dc405b867f0182019c0764007800a1a042a28001150e21443b18031054a046c02189a91272319424f8621000e2552021c0050cb22a1c4248a650c6e17645148685144e00ec428876306b21bdc36783230a4e039c0c9835304ce14043128423006b1b1c17f4031800a2a1c42887630bb20c744c589a8805b046c1a980a502a62262011c0150072008c18d803f004f046c02a4023807200540108435002a00e401084a506b2057c00086b31092289c42a8713120a2c24531801500720084159831d13520c144aa802500461b0c1f54025800a177455f81dd03ca077c1258247012e27bc199822e804702ec0624021800a0acc000803f016a046c132805904ba019c0ab8061044900665c8835e801f001442887630bb22054386400b800a176440a8abe80030004005830706360082006c1890a01002e18f800185d60ba400089f7063a009447540018002006446c812d001a002c4f9800f13a2090c00285d90d6a21443b188550e26212451380cd132e0d6415c89b503be079404a8030801f06d400780f701c5002e002844f0dde16d4204800b014e01d42bb830f00820a14169400d800a04b4170800d00ba24e44f9849f0043008c4aa401980020b8418e8005025a003400a8a87109221445138a650ec6108400c401f804e12d40da847c8033001401d812d001a00542ec835900ba196437b86cf02f2006431087728033046c0108043004e0064696400d807e16d2000c2e905c200040418001170a000400680210236004400f802d01722ef2016c00512aa24e4016811b007e01e2016c015093e1a6200fc005054a0efc1ac84f30d6621244258853144e28a450f880b17ce0c24210807700762484460819304ce132c06680ff0aa6076465a8a5d0fb20f6460e82c712f625aa000c01f086a0b8400f800d0002077418e88d9127203345644001800a1b1401083bf063a22d44cb88d9127203343598855109621440168a51143e1d8c5de8abd14ba0004123824d002a1764091865a805b184406682f1109221544258a510e26287c55e8a5d03be0794016804508f100b6278899113ea045438d8051017d007e00f80258042046c00880b91569007e00f80238022321a00fc00d02360084012400d801a34bc4e8831d003328bc008c11b0042019400c400d85c20032007c0270905003600680f7001e27dc07180cf0116075a007c31d001b008408d808e800b001400682eb000b0014202800505ca003c00f86f9063e007c00880230136003c00f80230c12341c37c8011000a040427985f304220c746908035005a353400a4023801e007c37c8011000a012c00782150046341c10880dd00d60eb42fd86b310922ccc5e5831d01d6046c16f83550de9012e00f800f1a0e1be400281010d66230c4258211143e03246154023877a084a008c011003e3102008c011001e062c002801f1a0e25c42f9831d061224ec025821101e60384016811b0362143c13d80231131012e002800f1a0e1acc4248a651666084407980dd0192194c1d683cf0da22f2c1918362803f0b840024011800a0b8400f4007821a0992002c00513ee00142368007000a27dc002831d022e03f2003c00513ee145c003804b063e142400888ea8097001421a4011863e02a407e4005800a08d4008403d860e278200ec03f010100160088007007a24e418d800f13a2005c4b880051352265c45a801d002a179460f884910aa212c4288a2714ca1c4c50f876300fe18840298189099e09bc2f280d1032a140432b804b08f20e0c582804d033a2e4a025c4ff029a270c0268b92803b038400786ef0109001607083bf000a005418d801c807b0c7c008402980ca01c401e8838803b1bbc22782ad007e1a8a008c007003a0044025809d10e200a428780e10236021c4b8830312aa02ac361850a810f3484014850f002e021a055c00f01b602ba043c00f010e341a04ec04b00220074003809b90e234840078d070df200a42878017010d012e17480110d8200740258083863a0fc2025c0070d821b9c014850f001e0a9408d80e700fe0d2c20b806500e2019c0a482410df614241584011803a001c0258083037621c4690800f1a0e00440828971010f17cc016408380960bba016c00f01420a6409b8167005a0964084404b809600740708007010624e44aa89a9010e00541828010810f))) (q (q (ReplayFast.packedGroup 5 0x6175800113ee001c001831f0259000e000831f0612254c18e8001000e000c288850900e5000e08d82a50002017c06386c5022e00ac13287f300da213a000c2e905c2000400180090079000600180090d8225541828005000e0024000800311b222d44cb89a912721b0415d8b451092289c42a871312aa2f2400586e7037d002e00283590646105c25f82d7011206ac653400385c20c7c18e8005000e04b400185d9000200243738033083a039c21082bb06462c041848921128e2f04253894880070c74001400985d2002c004800500020b8418e88d9135224e407a85dd075e2d1415c884917822ccc62a400b800a000400480030bb21abc4248659001623644d48cd701ea090a005c0090006001c18f800500020bec29585290cb21764357884914ca1b44514868510a21d8c429878510aa1c4c5138359004a0b840a1800b117e24a41d78cd71556170c0778585061209c446981810126329a005c005025a19641528143036a108408d85d900020d6400686210c4a18cc13288a3137201b43d581c1075e10fc089400985d2001400485d9000e002c450800f004e2762007c0050bb21abc42887631092289c32c89d90dee24d40bc831f000a0d64152811b1142176432c82e1125e127c00689490c42099412e806d04721b14651400b8012001c00e831b001600142ec86590d5e212c4288a1f0ec60c7446c89d1019a006400789350dee13440bc852d0a0a1eec3fd400b800a196400084a3036a11fc05d831d13522d1442887630016090a00ec005003a001c00485d9000200a465286af10aa1c4c18f88b5135223644e882e11272065401680050bb21abc4258a1f0cb224d437b8b1d06660712016c19d17b100a600e8007094604a418f8307026500760038009000a176432c800106b20a9400e8025135223644e88b45019a212c50f89350dee2c5c0bc852d05c21fec49c8789093e0c82012c2a5023604b41ac80a11a5a00a40178264803b001401984a3036a04a414b8099096214c4313400985d2000c004831d13b10026001831b0006001c00a812d0dde00e40128001078600142ee83590d5e212c50f8601063a23644e8830512aa0b84031815e8007001400e8007002a000c2ee86af10a61e1400282ad007e1bbc01c80b5017a046c34d811d070210cc22a83cd0092089417081570506043c12f800900dd000e0008002803b0054003801c804f001431a83b10dee0bec5f1828b051e05e4268870b0f41009625181b50aea0a5c298806901e1007637780bd08aa00e417481bf06860072003c025170a001c3604025804a001c0008023090e0a9408d8027005a1a64029402d84ca) (ReplayFast.packedGroup 4 0xc072895c8013001c000800b0029000e0018007800234a2001c009063e000c18e80088007000400186f9000a000408d80031a0e330c0668037001e005454388510ec6212c5168a1f10aa1c4c4248a65144e176432c818b0d5a1b4408383090db624d45fa8b4312761474003800d117a1b0c36280ad07ba0044036889904ca143c05182990992042c0c8400d80020334445800d0d8e189404f86e8800f00040028037150e215438980cd1092299432c86d116860c24429880b1096287c51485d91116307400c8b8d04520602001c0050002330c004800f0e82006c00f80330006005c00080050cb200dc2ec8a87109228a434288530f0a2ccc49a851d0dee11a400382d10c4e0f3c63683af1556160c2e181770b0a2f8c1388204800f00040028923000e08641e7401b8002330c0078741002e00040028037150e21443b188550e26196424783cf0bb224d4293851d111600740198003094210ec075868d136e006a00ec00101ee0a4c0674019800a00044458037150e212c51687970cb217644248a290d0a21443b18a27126a149c3e886f70666003431284231386068c01a400f80120c74340802080171bcc18e80050d0200e401f80bd016a046c15480b300b6047c34d845700f60102004c00106d5001e00084a30805000e000801712b9)) (q (ReplayFast.packedGroup 2 0x17cc00a831d18823484370803f02360aa4069400d8002000c620836e801700240008d0680130004001807d002e0004009897100022584004800300023682004c31d0012005c00180e500460014005811b150e214c3c2800500023484006896503aa0e04241842d015a011a006c0030952030c240400b8002) (q (ReplayFast.packedGroup 1 0x2c00280030002003c4b88a8710a6202c4248a650bb20f6427985f31116256432c87d1025e1b4437086730666064c1f2400f802e0024000800312e2) (ReplayFast.packedGroup 0 0x170002005c001400180020942001c009000217cc00680070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h122 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,(R u37 Z1906 37),Z2687⟩,⟨⟨(R u71 Z328 71),Z3902,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,(R (R Z1494 u89 89) u94 94),Z2348,Z3322⟩,⟨⟨(R u71 Z739 71),Z4086,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R u57 Z2497 57),Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u84 Z1011 84) 92),Z1958,Z2753⟩,⟨⟨(R u71 Z368 71),Z3923,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1215 84),(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4034,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 Z1524 30),Z2385,Z3385⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1755,(R Z2566 u58 58),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z2031,Z2783⟩,⟨⟨Z447,Z3944,Z447,Z447⟩,(R u57 Z1248 57),Z2266,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z644,Z4053,Z644,Z644⟩,Z1583,Z2432,Z3443⟩,⟨⟨Z800,Z4130,Z800,Z800⟩,Z1819,(R Z2618 u59 59),Z3663⟩⟩,⟨⟨⟨Z189,Z3876,Z189,Z189⟩,(R Z1126 u94 94),(R u57 Z2076 57),Z2819⟩,⟨⟨Z484,Z3965,Z484,Z484⟩,(R u92 (R u84 Z1425 84) 92),(R u101 Z2317 101),Z3297⟩,⟨⟨Z696,Z4069,Z696,Z696⟩,(R (R Z1631 u28 28) u64 64),Z2469,Z3519⟩,⟨⟨Z871,Z4152,Z871,Z871⟩,Z1868,Z2659,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z944 84),(R u37 Z1911 37),(R u84 Z2691 84)⟩,⟨⟨Z334,Z3908,Z334,Z334⟩,Z1182,Z2181,(R Z2881 u64 64)⟩,⟨⟨Z535,Z4005,Z535,Z535⟩,(R u30 (R u26 Z1507 26) 30),Z2359,Z3327⟩,⟨⟨(R u71 Z746 71),Z4092,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1727,Z2544,Z3599⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u37 (R u7 Z1974 7) 37),Z2758⟩,⟨⟨(R u1 Z389 1),Z3929,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1221 84),Z2253,(R u57 Z2928 57)⟩,⟨⟨(R u92 Z591 92),Z4038,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1562,Z2394,Z3394⟩,⟨⟨Z779,(R Z4112 u126 126),Z779,Z779⟩,Z1761,(R (R Z2589 u113 113) u122 122),Z3633⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u30 Z1091 30),Z2051,Z2795⟩,⟨⟨(R u26 Z454 26),Z3948,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2273,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z653,Z4057,Z653,Z653⟩,Z1588,Z2439,Z3469⟩,⟨⟨Z806,Z4134,Z806,Z806⟩,(R Z1842 u44 44),(R Z2643 u113 113),Z3670⟩⟩,⟨⟨⟨Z288,Z3880,Z288,Z288⟩,(R u7 Z1135 7),Z2117,Z2832⟩,⟨⟨(R Z492 u90 90),Z3969,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u92 (R u84 Z1437 84) 92),Z2332,Z3307⟩,⟨⟨(R Z703 u94 94),Z4073,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1642,Z2473,Z3550⟩,⟨⟨Z883,(R Z4156 u126 126),Z883,Z883⟩,(R u37 (R Z1888 u5 5) 37),Z2675,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z952 84),(R u101 Z1933 101),Z2700⟩,⟨⟨(R u7 Z342 7),Z3913,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨Z546,Z4009,Z546,Z546⟩,(R u30 (R u26 Z1512 26) 30),Z2370,Z3337⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,Z1734,Z2551,Z3604⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z2766⟩,⟨⟨Z410,Z3933,Z410,Z410⟩,(R u84 Z1225 84),Z2257,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4043,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1566,Z2409,Z3427⟩,⟨⟨Z788,Z4121,Z788,Z788⟩,Z1787,(R Z2593 u122 122),Z3644⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3862,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1105,Z2055,(R Z2804 u126 126)⟩,⟨⟨(R u26 Z459 26),Z3954,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1341,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z679,Z4061,Z679,Z679⟩,Z1594,(R Z2457 u44 44),Z3483⟩,⟨⟨(R u1 Z821 1),(R Z4138 u126 126),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1848,Z2647,Z3701⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3884,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R (R Z2138 u44 44) u58 58),Z2837⟩,⟨⟨Z499,Z3973,Z499,Z499⟩,Z1447,Z2340,(R Z3311 u126 126)⟩,⟨⟨(R u7 Z714 7),(R Z4077 u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1656 u94 94),Z2482,Z3566⟩,⟨⟨(R u84 Z894 84),Z4162,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u101 Z1892 101),Z2679,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z999 84),(R u101 Z1937 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z3919,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1209 84),(R Z2218 u105 105),Z2906⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,(R u30 Z1516 30),(R Z2380 u126 126),Z3352⟩,⟨⟨Z765,(R Z4100 u126 126),Z765,Z765⟩,Z1750,Z2560,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,Z2026,Z2770⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3938,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 (R u26 Z1239 26) 57),Z2262,(R u92 Z3097 92)⟩,⟨⟨Z629,(R Z4048 u126 126),Z629,Z629⟩,Z1577,Z2415,Z3434⟩,⟨⟨Z796,Z4126,Z796,Z796⟩,Z1813,Z2607,Z3654⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1118,Z2060,Z2811⟩,⟨⟨Z473,(R Z3958 u126 126),Z473,Z473⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),(R u125 Z3253 125)⟩,⟨⟨Z687,Z4065,Z687,Z687⟩,Z1606,Z2462,Z3500⟩,⟨⟨(R u65 Z849 65),(R Z4145 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1862,Z2652,Z3708⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3896,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1163 71),(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1487,Z2344,Z3317⟩,⟨⟨(R u7 Z725 7),Z4082,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2486,Z3572⟩,⟨⟨(R u84 Z906 84),Z4166,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1899 101),(R u84 Z2683 84),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u37 Z1907 37),(R u84 Z2688 84)⟩,⟨⟨(R u71 Z330 71),Z3905,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R (R Z2168 u105 105) u122 122),Z2862⟩,⟨⟨Z523,Z4002,Z523,Z523⟩,(R u30 (R u26 Z1501 26) 30),Z2351,Z3323⟩,⟨⟨(R u71 Z740 71),Z4087,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1723,(R u57 Z2499 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 (R u84 Z1016 84) 92),(R u37 (R u7 Z1962 7) 37),Z2754⟩,⟨⟨(R u71 Z369 71),Z3924,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2250,Z2911⟩,⟨⟨(R u92 Z575 92),Z4035,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1553,Z2388,Z3386⟩,⟨⟨Z776,Z4109,Z776,Z776⟩,Z1756,(R Z2567 u58 58),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2034,Z2786⟩,⟨⟨(R u26 Z450 26),Z3945,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1250 57),Z2267,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z647 u69 69),Z4054,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1584,Z2434,Z3445⟩,⟨⟨Z801,Z4131,Z801,Z801⟩,Z1822,(R Z2619 u59 59),Z3665⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,(R Z1127 u94 94),(R u57 Z2080 57),Z2821⟩,⟨⟨(R Z487 u90 90),Z3966,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u92 Z1427 92),(R u125 (R u101 Z2322 101) 125),Z3298⟩,⟨⟨(R Z699 u94 94),Z4070,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u92 Z1637 92),Z2470,Z3539⟩,⟨⟨(R u26 Z873 26),Z4153,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1869,Z2661,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z947 84),(R u37 Z1913 37),(R u84 Z2692 84)⟩,⟨⟨(R u7 Z339 7),Z3909,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1186,Z2183,(R Z2883 u64 64)⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,(R u30 Z1509 30),Z2362,Z3328⟩,⟨⟨(R u71 Z748 71),Z4093,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1728,Z2545,Z3601⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1988 71) 101),Z2760⟩,⟨⟨(R u1 Z392 1),Z3930,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1222,Z2254,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z594,Z4040,Z594,Z594⟩,Z1563,Z2401,Z3401⟩,⟨⟨Z782,Z4115,Z782,Z782⟩,Z1763,(R Z2590 u113 113),Z3635⟩⟩,⟨⟨⟨Z156,Z3859,Z156,Z156⟩,(R u30 Z1093 30),Z2052,Z2798⟩,⟨⟨Z455,Z3950,Z455,Z455⟩,(R u30 (R u26 Z1294 26) 30),Z2274,Z3211⟩,⟨⟨(R u30 Z664 30),Z4058,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1589,Z2444,Z3472⟩,⟨⟨Z809,Z4135,Z809,Z809⟩,(R Z1843 u44 44),(R (R Z2644 u113 113) u123 123),Z3672⟩⟩,⟨⟨⟨Z290,Z3881,Z290,Z290⟩,(R u7 Z1137 7),Z2122,Z2833⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,(R u92 (R u84 Z1438 84) 92),Z2333,Z3308⟩,⟨⟨(R Z704 u94 94),Z4074,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u92 Z1650 92),Z2474,Z3551⟩,⟨⟨(R u26 Z884 26),Z4158,(R u26 Z884 26),(R u26 Z884 26)⟩,(R u101 Z1889 101),Z2676,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z3914,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1203 u20 20),(R (R Z2194 u44 44) u59 59),Z2889⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,(R u30 (R u26 Z1513 26) 30),Z2373,Z3339⟩,⟨⟨Z758,Z4097,Z758,Z758⟩,Z1735,Z2553,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1053,Z2011,Z2767⟩,⟨⟨(R u65 Z415 65),Z3934,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1226 84),Z2258,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z623 u5 5),Z4044,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1571,Z2411,Z3430⟩,⟨⟨Z790,Z4122,Z790,Z790⟩,Z1788,Z2594,Z3645⟩⟩,⟨⟨⟨Z178,Z3863,Z178,Z178⟩,Z1106,Z2056,Z2806⟩,⟨⟨(R u26 Z460 26),Z3955,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1353,(R u37 Z2281 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z680,Z4062,Z680,Z680⟩,Z1595,(R (R Z2458 u44 44) u64 64),Z3488⟩,⟨⟨(R u1 Z827 1),Z4139,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1852,Z2648,Z3703⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3885,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R (R Z2140 u44 44) u58 58),Z2839⟩,⟨⟨Z500,Z3974,Z500,Z500⟩,(R u30 Z1449 30),Z2341,(R Z3312 u126 126)⟩,⟨⟨(R u7 Z720 7),Z4078,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1659,Z2483,Z3568⟩,⟨⟨Z897,(R Z4163 u126 126),Z897,Z897⟩,(R u101 Z1895 101),(R u84 Z2680 84),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1938 101),(R u125 (R u101 Z2734 101) 125)⟩,⟨⟨(R u71 Z362 71),Z3920,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1210,(R (R Z2219 u105 105) u123 123),Z2907⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4014,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 (R u26 Z1517 26) 30),(R Z2381 u126 126),Z3359⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,Z1752,(R Z2562 u58 58),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,Z2028,Z2772⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,(R u57 (R u26 Z1242 26) 57),Z2263,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z631,Z4050,Z631,Z631⟩,Z1580,Z2418,Z3436⟩,⟨⟨Z797,Z4127,Z797,Z797⟩,Z1814,Z2613,Z3656⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3873,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1123 u94 94),(R u57 Z2067 57),Z2813⟩,⟨⟨Z477,Z3961,Z477,Z477⟩,(R (R Z1365 u28 28) u59 59),(R u125 (R u101 Z2310 101) 125),(R Z3262 u123 123)⟩,⟨⟨Z689,Z4066,Z689,Z689⟩,(R u30 Z1608 30),Z2463,Z3501⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4148,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1865,Z2653,Z3710⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3897,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),Z2156,Z2850⟩,⟨⟨Z515,(R Z3978 u126 126),Z515,Z515⟩,(R u125 Z1488 125),Z2345,Z3318⟩,⟨⟨Z728,Z4083,Z728,Z728⟩,(R u37 (R u1 Z1678 1) 37),Z2487,Z3574⟩,⟨⟨Z909,(R Z4167 u126 126),Z909,Z909⟩,(R u101 Z1901 101),Z2684,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z938 u20 20),(R u37 Z1908 37),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z331 71),Z3906,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),(R Z2169 u122 122),Z2869⟩,⟨⟨Z526,Z4003,Z526,Z526⟩,(R u30 (R u26 Z1505 26) 30),Z2353,Z3324⟩,⟨⟨(R u71 Z742 71),Z4088,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1724,(R u57 Z2503 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1971 7) 37),Z2755⟩,⟨⟨Z386,Z3926,Z386,Z386⟩,(R u84 Z1219 84),Z2251,(R u57 Z2926 57)⟩,⟨⟨(R u92 Z586 92),Z4036,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1557,Z2389,Z3388⟩,⟨⟨Z777,Z4110,Z777,Z777⟩,Z1758,Z2579,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1085 30),Z2048,Z2791⟩,⟨⟨(R u26 Z452 26),Z3946,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u57 Z1251 57),Z2271,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z651 u69 69),Z4055,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1585,Z2435,Z3446⟩,⟨⟨Z803,Z4132,Z803,Z803⟩,Z1831,(R (R Z2641 u113 113) u123 123),Z3666⟩⟩,⟨⟨⟨Z285,Z3878,Z285,Z285⟩,(R Z1128 u94 94),(R u57 Z2083 57),Z2824⟩,⟨⟨(R Z489 u90 90),Z3967,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u92 (R u84 Z1428 84) 92),Z2329,Z3299⟩,⟨⟨(R Z701 u94 94),Z4071,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u92 Z1638 92),Z2471,Z3545⟩,⟨⟨(R u26 Z881 26),Z4154,(R u26 Z881 26),(R u26 Z881 26)⟩,Z1870,Z2664,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z948 84),Z1931,(R u84 Z2693 84)⟩,⟨⟨(R u7 Z340 7),Z3910,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,Z2185,(R Z2884 u64 64)⟩,⟨⟨Z540,Z4007,Z540,Z540⟩,(R u30 Z1510 30),Z2366,Z3331⟩,⟨⟨(R u71 Z749 71),Z4094,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1729,Z2547,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1997 71) 101),Z2764⟩,⟨⟨(R u1 Z396 1),Z3931,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1223,Z2255,Z3052⟩,⟨⟨Z599,Z4041,Z599,Z599⟩,Z1564,Z2404,Z3424⟩,⟨⟨Z785,Z4117,Z785,Z785⟩,Z1765,(R (R Z2591 u113 113) u122 122),Z3637⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,(R u30 Z1094 30),Z2053,(R Z2800 u126 126)⟩,⟨⟨(R u26 Z456 26),Z3951,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2275,Z3231⟩,⟨⟨(R u30 Z668 30),Z4059,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1590,Z2450,Z3477⟩,⟨⟨Z811,Z4136,Z811,Z811⟩,(R Z1844 u44 44),(R Z2645 u123 123),Z3689⟩⟩,⟨⟨⟨Z293,Z3882,Z293,Z293⟩,(R u7 Z1139 7),Z2126,Z2834⟩,⟨⟨Z496,Z3971,Z496,Z496⟩,(R u92 (R u84 Z1440 84) 92),Z2335,Z3309⟩,⟨⟨(R u7 Z710 7),Z4075,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1651 92),Z2475,Z3563⟩,⟨⟨(R Z887 u20 20),Z4159,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u101 Z1890 101),(R u84 Z2677 84),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z344 7),Z3916,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1205 u20 20),(R (R Z2195 u44 44) u59 59),Z2893⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,(R u30 Z1514 30),(R Z2376 u126 126),Z3341⟩,⟨⟨Z759,Z4098,Z759,Z759⟩,Z1737,Z2554,Z3610⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,Z1054,Z2022,Z2768⟩,⟨⟨(R u65 Z418 65),(R Z3935 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1227 84),Z2260,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z626,Z4046,Z626,Z626⟩,Z1572,Z2412,Z3432⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1791,Z2600,Z3649⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3864,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1108,Z2057,Z2807⟩,⟨⟨Z467,Z3956,Z467,Z467⟩,Z1358,(R u37 Z2287 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z682,(R Z4063 u126 126),Z682,Z682⟩,Z1598,(R (R Z2460 u44 44) u64 64),Z3491⟩,⟨⟨Z833,Z4141,Z833,Z833⟩,Z1857,Z2649,Z3706⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3886,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,(R u30 Z1450 30),Z2342,(R Z3313 u126 126)⟩,⟨⟨(R u7 Z722 7),Z4079,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2484,Z3569⟩,⟨⟨(R u84 Z902 84),Z4164,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1896 101),Z2681,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z364 71),Z3921,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1212,(R (R Z2220 u105 105) u123 123),Z2908⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4015 u126 126),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 (R u26 Z1518 26) 30),Z2382,Z3382⟩,⟨⟨Z769,Z4104,Z769,Z769⟩,Z1753,(R Z2563 u58 58),Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1064,Z2029,Z2776⟩,⟨⟨(R u26 Z443 26),Z3941,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2264,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z632,Z4051,Z632,Z632⟩,Z1581,Z2420,Z3437⟩,⟨⟨Z798,(R Z4128 u126 126),Z798,Z798⟩,Z1817,(R Z2615 u59 59),Z3658⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3874,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1124 u94 94),(R u57 Z2070 57),Z2815⟩,⟨⟨Z479,Z3963,Z479,Z479⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3295⟩,⟨⟨Z691,Z4067,Z691,Z691⟩,(R u30 Z1609 30),Z2464,Z3505⟩,⟨⟨Z864,Z4150,Z864,Z864⟩,Z1866,Z2655,Z3712⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3898,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1167 71),(R (R Z2164 u105 105) u122 122),Z2856⟩,⟨⟨Z519,Z3979,Z519,Z519⟩,(R u125 Z1489 125),Z2346,Z3319⟩,⟨⟨(R u71 Z733 71),Z4084,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3575⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),Z2685,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z940 u20 20),(R u37 Z1910 37),Z2690⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3907,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1177,Z2170,(R Z2880 u64 64)⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,(R u30 (R u26 Z1506 26) 30),Z2356,Z3325⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1726,Z2541,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2757⟩,⟨⟨Z387,Z3928,Z387,Z387⟩,(R u84 Z1220 84),Z2252,(R u57 Z2927 57)⟩,⟨⟨(R u92 Z588 92),Z4037,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1560,Z2392,Z3390⟩,⟨⟨Z778,Z4111,Z778,Z778⟩,Z1760,(R (R Z2588 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1087 30),Z2049,Z2792⟩,⟨⟨Z453,Z3947,Z453,Z453⟩,(R u57 Z1253 57),Z2272,(R u30 Z3178 30)⟩,⟨⟨Z652,Z4056,Z652,Z652⟩,Z1586,Z2437,Z3467⟩,⟨⟨Z804,Z4133,Z804,Z804⟩,(R Z1839 u44 44),(R (R Z2642 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,Z1129,Z2086,Z2829⟩,⟨⟨(R Z490 u90 90),Z3968,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 (R u84 Z1429 84) 92),Z2330,Z3300⟩,⟨⟨(R Z702 u94 94),Z4072,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u92 Z1639 92),Z2472,Z3546⟩,⟨⟨(R u26 Z882 26),Z4155,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u37 Z1875 37),Z2674,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z950 84),(R u101 Z1932 101),Z2694⟩,⟨⟨(R u7 Z341 7),Z3912,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1198,(R (R Z2191 u44 44) u59 59),(R Z2885 u64 64)⟩,⟨⟨Z541,Z4008,Z541,Z541⟩,(R u30 (R u26 Z1511 26) 30),Z2368,Z3333⟩,⟨⟨(R u71 Z751 71),Z4095,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1732,Z2548,Z3603⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),Z2765⟩,⟨⟨(R u1 Z402 1),Z3932,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1224,Z2256,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z620 u5 5),Z4042,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1565,Z2408,Z3425⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,Z1773,(R (R Z2592 u113 113) u122 122),Z3639⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1103,Z2054,(R Z2803 u126 126)⟩,⟨⟨Z458,Z3952,Z458,Z458⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u30 Z671 30),Z4060,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1591,(R (R Z2456 u44 44) u64 64),Z3479⟩,⟨⟨(R u1 Z814 1),Z4137,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1846,(R (R Z2646 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3883,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1143 7),Z2135,Z2836⟩,⟨⟨Z497,Z3972,Z497,Z497⟩,(R u92 (R Z1443 u90 90) 92),Z2336,Z3310⟩,⟨⟨(R u7 Z713 7),Z4076,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1652,Z2480,Z3564⟩,⟨⟨(R u84 Z891 84),(R Z4160 u126 126),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u101 Z1891 101),Z2678,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1936 101),(R Z2722 u61 61)⟩,⟨⟨Z360,Z3918,Z360,Z360⟩,(R Z1208 u20 20),(R (R Z2217 u105 105) u123 123),Z2896⟩,⟨⟨Z551,Z4012,Z551,Z551⟩,(R u30 Z1515 30),(R Z2378 u126 126),Z3351⟩,⟨⟨Z764,(R Z4099 u126 126),Z764,Z764⟩,Z1749,Z2557,Z3611⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,Z1056,Z2025,Z2769⟩,⟨⟨(R u65 Z424 65),(R Z3936 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,Z2261,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z628,Z4047,Z628,Z628⟩,Z1574,Z2414,Z3433⟩,⟨⟨Z795,Z4125,Z795,Z795⟩,Z1799,Z2606,Z3651⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1112,Z2059,Z2808⟩,⟨⟨Z470,Z3957,Z470,Z470⟩,(R (R Z1363 u28 28) u59 59),(R Z2299 u61 61),Z3245⟩,⟨⟨Z683,Z4064,Z683,Z683⟩,Z1605,(R (R Z2461 u44 44) u64 64),Z3498⟩,⟨⟨(R u65 Z843 65),Z4144,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1861,Z2650,Z3707⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3895,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1151,(R Z2142 u58 58),Z2843⟩,⟨⟨Z509,Z3976,Z509,Z509⟩,(R Z1473 u61 61),Z2343,(R Z3314 u126 126)⟩,⟨⟨(R u7 Z723 7),Z4080,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2485,Z3570⟩,⟨⟨(R u84 Z903 84),(R Z4165 u126 126),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1898 101),(R u84 Z2682 84),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u84 Z1010 84) 92),(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z366 71),Z3922,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1213 84),(R Z2221 u123 123),Z2909⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4016,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 (R u26 Z1519 26) 30),Z2383,Z3384⟩,⟨⟨Z771,Z4105,Z771,Z771⟩,Z1754,(R Z2565 u58 58),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2030,Z2780⟩,⟨⟨Z444,Z3943,Z444,Z444⟩,(R u57 (R u26 Z1245 26) 57),Z2265,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1582,Z2427,Z3439⟩,⟨⟨Z799,(R Z4129 u126 126),Z799,Z799⟩,Z1818,(R Z2616 u59 59),Z3661⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1125,(R u57 Z2074 57),Z2817⟩,⟨⟨Z481,Z3964,Z481,Z481⟩,(R (R Z1393 u89 89) u123 123),(R u125 (R u101 Z2316 101) 125),Z3296⟩,⟨⟨Z693,Z4068,Z693,Z693⟩,(R u30 Z1620 30),Z2465,Z3506⟩,⟨⟨(R u26 Z869 26),(R Z4151 u126 126),(R u26 Z869 26),(R u26 Z869 26)⟩,Z1867,Z2658,Z3713⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3901,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R (R Z2166 u105 105) u122 122),Z2858⟩,⟨⟨Z520,Z4000,Z520,Z520⟩,(R u125 Z1493 125),Z2347,Z3321⟩,⟨⟨(R u71 Z736 71),Z4085,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3577⟩,⟨Z928,Z1905,(R u84 Z2686 84),Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
