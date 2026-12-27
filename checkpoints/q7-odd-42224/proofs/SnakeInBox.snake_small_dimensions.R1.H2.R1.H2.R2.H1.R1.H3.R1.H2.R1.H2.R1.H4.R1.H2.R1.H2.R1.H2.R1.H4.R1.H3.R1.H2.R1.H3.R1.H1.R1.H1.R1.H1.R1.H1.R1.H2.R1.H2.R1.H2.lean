import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2462697 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1153027620231151776) (lf 25233924152) (lf 17047388244)) (node (lf 1745045) (lf 53331750363153) (lf 3522857) (lf 1745045)) (node (lf 123705863905425) (lf 6510321749) (lf 3285391) (lf 123705863905425)) (node (lf 7583703081) (lf 136904835916005) (lf 12483625000) (lf 7583703081))) (node (node (lf 40133852274697) (lf 15369674949) (lf 140754602934462) (lf 136354877866086)) (node (lf 119307280507029) (lf 186923151433796) (lf 3408201) (lf 119307280507029)) (node (lf 10846892702916925472774) (lf 140202833862871) (lf 3187075) (lf 10846892702916925472774)) (node (lf 1540244) (lf 136904835670185) (lf 14228602964) (lf 1540244))) (node (node (lf 385041) (lf 8560262142083443769540) (lf 1157561459784024256) (lf 385041)) (node (lf 8117288054694580748428) (lf 1540282755446259734) (lf 3473749) (lf 8117288054694580748428)) (node (lf 128104984289447) (lf 141302345490653) (lf 15033171975) (lf 128104984289447)) (node (lf 104466155389082) (lf 131957302051044) (lf 17047224384) (lf 104466155389082))) (node (node (lf 10805715081) (lf 7315628109) (lf 3260687) (lf 10805715081)) (node (lf 35736342700049) (lf 123709622493385) (lf 3473761) (lf 35736342700049)) (node (lf 4228259887) (lf 1062977070778040516) (lf 136349643374616) (lf 4228259887)) (node (lf 17114325151) (lf 62129722499121) (lf 14228774996) (lf 17114325151)))) (node (node (node (lf 1220749) (lf 581699) (lf 141303956185305) (lf 131955757547606)) (node (lf 10256524826167014998022) (lf 132505178579145) (lf 3211583) (lf 10256524826167014998022)) (node (lf 1306066984232058915) (lf 123709890978005) (lf 3441009) (lf 1306066984232058915)) (node (lf 62126769446953) (lf 132506789404873) (lf 116559507521576) (lf 62126769446953))) (node (node (lf 13490069641) (lf 127008023060679) (lf 141304358969569) (lf 17047683192)) (node (lf 720660063086346376) (lf 121510599237843) (lf 3539273) (lf 720660063086346376)) (node (lf 15503581351) (lf 8265145767599913156766) (lf 3416479) (lf 15503581351)) (node (lf 12752044182) (lf 16040943843) (lf 15436562534) (lf 12752044182))) (node (node (lf 647215) (lf 181424653697090) (lf 3285391) (lf 647215)) (node (lf 6375596055) (lf 999917878962176198) (lf 3408215) (lf 6375596055)) (node (lf 1044931881915957384) (lf 9445746397716005126304) (lf 92369177608216) (lf 1044931881915957384)) (node (lf 105565801365660) (lf 1648379043718479918) (lf 15301640259) (lf 105565801365660))) (node (node (lf 7674638256168252833928) (lf 8707854109071898083468) (lf 3424537) (lf 7674638256168252833928)) (node (lf 10625756950164884619280) (lf 136903762026649) (lf 3375461) (lf 10625756950164884619280)) (node (lf 7449600047) (lf 1892455) (lf 12886179904) (lf 7449600047)) (node (lf 35737953509409) (lf 1657386792661942320) (lf 15435874383) (lf 35737953509409)))) (node (node (node (lf 1613989) (lf 55531042054213) (lf 140754200363224) (lf 126458870415456)) (node (lf 117658348617879) (lf 123709085524113) (lf 3408193) (lf 117658348617879)) (node (lf 6778331173) (lf 123709890928797) (lf 3252619) (lf 6778331173)) (node (lf 132504104607919) (lf 136905372803301) (lf 131952670539816) (lf 132504104607919))) (node (node (lf 92919001391241) (lf 1646665) (lf 141304358772929) (lf 92919001391241)) (node (lf 972865490711117960) (lf 990910679573217476) (lf 3260747) (lf 972865490711117960)) (node (lf 89462576903014139050622984) (lf 53332555735073) (lf 3539325) (lf 89462576903014139050622984)) (node (lf 12752044182) (lf 7584194661) (lf 109964048269376) (lf 12752044182))) (node (node (lf 1433759) (lf 1925327) (lf 3449251) (lf 1433759)) (node (lf 10671579287) (lf 119311441764553) (lf 3539287) (lf 10671579287)) (node (lf 15704899755) (lf 15772459235) (lf 109961363914776) (lf 15704899755)) (node (lf 140200686117051) (lf 140203907735783) (lf 13422420040) (lf 140200686117051))) (node (node (lf 10537345173) (lf 909391) (lf 3277089) (lf 10537345173)) (node (lf 123708011454623) (lf 136903761928345) (lf 3506533) (lf 123708011454623)) (node (lf 16040452267) (lf 196819494158374) (lf 14228357204) (lf 16040452267)) (node (lf 1441187619047604256) (lf 141303419314353) (lf 2080847) (lf 1441187619047604256)))) (node (node (node (lf 319495) (lf 125907840344261) (lf 141304358756543) (lf 126459138850916)) (node (lf 10330428900450345598996) (lf 14698602707) (lf 3522881) (lf 10330428900450345598996)) (node (lf 1876133) (lf 1826911) (lf 3449251) (lf 1876133)) (node (lf 132504104607889) (lf 136904835899561) (lf 1523779) (lf 132504104607889))) (node (node (lf 1155085) (lf 1477224663142154248) (lf 141303419248833) (lf 1155085)) (node (lf 103914654638229) (lf 1761367) (lf 3244369) (lf 103914654638229)) (node (lf 10920724719606218129416) (lf 1585320401457250336) (lf 1523719) (lf 10920724719606218129416)) (node (lf 66524816023577) (lf 893029) (lf 123158187999296) (lf 66524816023577))) (node (node (lf 2214731785) (lf 6241787981) (lf 3326221) (lf 2214731785)) (node (lf 14966841503) (lf 123709622509721) (lf 3318163) (lf 14966841503)) (node (lf 1351139265060618252) (lf 195720318328868) (lf 123155503644696) (lf 1351139265060618252)) (node (lf 140200686117039) (lf 8855513644349823500462) (lf 131954818023496) (lf 140200686117039))) (node (node (lf 14295441557) (lf 1712209) (lf 3309863) (lf 14295441557)) (node (lf 106113677893777) (lf 14967087323) (lf 3457383) (lf 106113677893777)) (node (lf 1450033) (lf 1071984270166999238) (lf 15436316774) (lf 1450033)) (node (lf 141300197744817) (lf 1859795) (lf 125358553464916) (lf 141300197744817))))) (node (node (node (node (lf 1220745) (lf 1153027620231053472) (lf 25233924152) (lf 123159664394326)) (node (lf 1237015) (lf 62127843385361) (lf 3391789) (lf 1237015)) (node (lf 123708011454617) (lf 6510321741) (lf 3309935) (lf 123708011454617)) (node (lf 4362477585) (lf 128108608659657) (lf 105564391079976) (lf 4362477585))) (node (node (lf 40134926016521) (lf 1026937276964864197) (lf 1153061708313116862) (lf 17047535718)) (node (lf 88520954929289) (lf 186923151433748) (lf 3424585) (lf 88520954929289)) (node (lf 10847144907794660253702) (lf 140202833862815) (lf 3219847) (lf 10847144907794660253702)) (node (lf 1343636) (lf 9150666052579048063176) (lf 14362820694) (lf 1343636))) (node (node (lf 647185) (lf 8560262142083443769480) (lf 3187075) (lf 647185)) (node (lf 8117414157133615890572) (lf 119311441748119) (lf 3490133) (lf 8117414157133615890572)) (node (lf 792726454291169416) (lf 9445746397716005191888) (lf 15301640199) (lf 792726454291169416)) (node (lf 12953559227) (lf 131957302001868) (lf 14227767363) (lf 12953559227))) (node (node (lf 11879456905) (lf 6241755149) (lf 3326223) (lf 11879456905)) (node (lf 53328528744465) (lf 136904298930389) (lf 3490145) (lf 53328528744465)) (node (lf 4228243499) (lf 1062977070778040484) (lf 17046896664) (lf 4228243499)) (node (lf 1581121) (lf 1657386792662171728) (lf 14362001487) (lf 1581121)))) (node (node (node (lf 1351821) (lf 1613893) (lf 17181909224) (lf 136353804124246)) (node (lf 10671562903) (lf 114912724066449) (lf 3277119) (lf 10671562903)) (node (lf 1351717) (lf 123709890977949) (lf 3457393) (lf 1351717)) (node (lf 62126769446929) (lf 132506789404841) (lf 117659019165736) (lf 62126769446929))) (node (node (lf 11342651529) (lf 117661570236615) (lf 141304358969537) (lf 11342651529)) (node (lf 972865490711134356) (lf 119311307530437) (lf 3162443) (lf 972865490711134356)) (node (lf 126455515512999) (lf 9371954918371161129118) (lf 3441021) (lf 126455515512999)) (node (lf 1556646) (lf 16040943787) (lf 16107651184) (lf 1556646))) (node (node (lf 9961593105864873607174) (lf 1695949) (lf 3326211) (lf 9961593105864873607174)) (node (lf 6375858207) (lf 972895731106496662) (lf 3424599) (lf 6375858207)) (node (lf 1044931881915941000) (lf 9445746397715736690848) (lf 12483493912) (lf 1044931881915941000)) (node (lf 1564735) (lf 1648378493358686254) (lf 16107044931) (lf 1564735))) (node (node (lf 1543675923) (lf 663631) (lf 3490073) (lf 1543675923)) (node (lf 106113677910173) (lf 136904298930377) (lf 3391845) (lf 106113677910173)) (node (lf 11879702695) (lf 61029808136231) (lf 1278019) (lf 11879702695)) (node (lf 11806208975238511067168) (lf 1657386792527724592) (lf 16107044943) (lf 11806208975238511067168)))) (node (node (node (lf 882795696851353736) (lf 55531042086981) (lf 893021) (lf 131956428636256)) (node (lf 1253401) (lf 132506252353681) (lf 3440961) (lf 1253401)) (node (lf 1384613) (lf 123709890863261) (lf 3375481) (lf 1384613)) (node (lf 106114751733905) (lf 132506789388489) (lf 136350717116456) (lf 106114751733905))) (node (node (lf 110511187435657) (lf 40136939708425) (lf 141303956250849) (lf 110511187435657)) (node (lf 102815008792731) (lf 972894631594852500) (lf 3293515) (lf 102815008792731)) (node (lf 10920724719606218145828) (lf 1585320401457348688) (lf 3383707) (lf 10920724719606218145828)) (node (lf 12752044182) (lf 7584194661) (lf 12885549120) (lf 12752044182))) (node (node (lf 113261375897744) (lf 1925339) (lf 3514795) (lf 113261375897744)) (node (lf 14966579355) (lf 136903762043093) (lf 3244381) (lf 14966579355)) (node (lf 7315267627) (lf 15772475619) (lf 10201194520) (lf 7315267627)) (node (lf 12953575599) (lf 140203907735727) (lf 116561655005256) (lf 12953575599))) (node (node (lf 117108525703317) (lf 1695943) (lf 3359011) (lf 117108525703317)) (node (lf 88521223381137) (lf 9150593986187843240136) (lf 3539301) (lf 88521223381137)) (node (lf 12819226791) (lf 1612349146650951718) (lf 14362574934) (lf 12819226791)) (node (lf 1441187618644951072) (lf 9445818464107210014928) (lf 2080975) (lf 1441187618644951072)))) (node (node (node (lf 581639) (lf 13758963909) (lf 140203773386943) (lf 131956697071716)) (node (lf 10330428896601853558792) (lf 119861130461395) (lf 3547567) (lf 10330428896601853558792)) (node (lf 1368103) (lf 53332690001951) (lf 3473785) (lf 1368103)) (node (lf 1080969475564880016) (lf 136905372803273) (lf 13423296584) (lf 1080969475564880016))) (node (node (lf 147339658526733) (lf 1477224663142137864) (lf 1157564758855909600) (lf 147339658526733)) (node (lf 103914654638221) (lf 188022797295686) (lf 3375445) (lf 103914654638221)) (node (lf 92919941079177) (lf 1585320401323032608) (lf 548871) (lf 92919941079177)) (node (lf 66524279021593) (lf 893005) (lf 125357211287616) (lf 66524279021593))) (node (node (lf 3288604689) (lf 5436448781) (lf 3162383) (lf 3288604689)) (node (lf 1318945) (lf 136903762043081) (lf 3375457) (lf 1318945)) (node (lf 1351139264657915916) (lf 195719848296484) (lf 125354526933016) (lf 1351139264657915916)) (node (lf 17114325179) (lf 9372026984762365821102) (lf 136352864600136) (lf 17114325179))) (node (node (lf 1286293) (lf 62127843418185) (lf 3408169) (lf 1286293)) (node (lf 123705863938193) (lf 14967070875) (lf 3506535) (lf 123705863938193)) (node (lf 4362477615) (lf 1044962122311188646) (lf 16107405424) (lf 4362477615)) (node (lf 141300197728433) (lf 1851602) (lf 126458065109076) (lf 141300197728433))))) (node (node (node (node (lf 1351817) (lf 1153027620096835744) (lf 25233924152) (lf 125358687682646)) (node (lf 47830433718291) (lf 62128917192721) (lf 3440941) (lf 47830433718291)) (node (lf 123708011454609) (lf 6241820749) (lf 3375473) (lf 123708011454609)) (node (lf 7583834161) (lf 128108608659625) (lf 109962437656616) (lf 7583834161))) (node (node (lf 40134926082057) (lf 1630279) (lf 140203706269886) (lf 136355548954736)) (node (lf 119307817394327) (lf 186922681532436) (lf 3457353) (lf 119307817394327)) (node (lf 11745435815) (lf 140202699612375) (lf 3375485) (lf 11745435815)) (node (lf 12617810068) (lf 8855486620552901755048) (lf 15033909344) (lf 12617810068))) (node (node (lf 253959) (lf 8560262142083443753096) (lf 3227907) (lf 253959)) (node (lf 4228128799) (lf 122610110881943) (lf 3539285) (lf 4228128799)) (node (lf 1044931881915957412) (lf 8302034753247350751392) (lf 2080775) (lf 1044931881915957412)) (node (lf 12685107357) (lf 1957999) (lf 14362001475) (lf 12685107357))) (node (node (lf 11879587985) (lf 15906480325) (lf 3227927) (lf 11879587985)) (node (lf 53330676293657) (lf 123709622493337) (lf 3514795) (lf 53330676293657)) (node (lf 4228243495) (lf 1044961022799544484) (lf 11275567144) (lf 4228243495)) (node (lf 35738356228129) (lf 1657386792662171696) (lf 15033172047) (lf 35738356228129)))) (node (node (node (lf 1351829) (lf 46734412161093) (lf 17181909208) (lf 17047404630)) (node (lf 14429659287) (lf 132506252353741) (lf 3350935) (lf 14429659287)) (node (lf 2751766563) (lf 121510733455517) (lf 3482023) (lf 2751766563)) (node (lf 106114751783081) (lf 136904835915977) (lf 125355600674856) (lf 106114751783081))) (node (node (lf 13490135177) (lf 126457663258823) (lf 141304358904033) (lf 13490135177)) (node (lf 972861642219094152) (lf 121510599237829) (lf 3195211) (lf 972861642219094152)) (node (lf 1384489) (lf 1843297) (lf 3473789) (lf 1384489)) (node (lf 1556630) (lf 1071986469458690218) (lf 16644522104) (lf 1556630))) (node (node (lf 1302673) (lf 1925325) (lf 3350935) (lf 1302673)) (node (lf 10805829783) (lf 999917878962077846) (lf 3473751) (lf 10805829783)) (node (lf 1400875) (lf 9445746396616225063072) (lf 105563317338136) (lf 1400875)) (node (lf 174826577051678) (lf 132507192090855) (lf 16643981379) (lf 174826577051678))) (node (node (lf 1220629) (lf 647239) (lf 3522841) (lf 1220629)) (node (lf 123705863954589) (lf 123709622395033) (lf 3424613) (lf 123705863954589)) (node (lf 12819243183) (lf 196819964190790) (lf 13423050824) (lf 12819243183)) (node (lf 1441187619047669808) (lf 132507192074417) (lf 16643981391) (lf 1441187619047669808)))) (node (node (node (lf 73735) (lf 11953868503918762827842) (lf 25502253148) (lf 136354475212896)) (node (lf 31337759301653) (lf 14430150867) (lf 3473729) (lf 31337759301653)) (node (lf 15369314469) (lf 121510330736797) (lf 3408249) (lf 15369314469)) (node (lf 132504104607913) (lf 132506789388457) (lf 17047027752) (lf 132504104607913))) (node (node (lf 110512261177481) (lf 1477224663142154308) (lf 141303956250817) (lf 110512261177481)) (node (lf 119857371906203) (lf 990909030104334484) (lf 3342667) (lf 119857371906203)) (node (lf 10920688686960707141640) (lf 1585320401457348640) (lf 10200743943) (lf 10920688686960707141640)) (node (lf 35737953443865) (lf 7584194637) (lf 116561118134336) (lf 35737953443865))) (node (node (lf 1187857) (lf 128657491869900) (lf 3547567) (lf 1187857)) (node (lf 12819095703) (lf 123709622509769) (lf 3277149) (lf 12819095703)) (node (lf 7315267621) (lf 1876069) (lf 116558433779736) (lf 7315267621)) (node (lf 12953575583) (lf 140203773485287) (lf 125357748158536) (lf 12953575583))) (node (node (lf 1253525) (lf 1827023) (lf 3211559) (lf 1253525)) (node (lf 106113677893785) (lf 8265118743802991411352) (lf 3359079) (lf 106113677893785)) (node (lf 16040452263) (lf 131407277777063) (lf 15033663584) (lf 16040452263)) (node (lf 106115691421873) (lf 9445818464107209818288) (lf 117661971955796) (lf 106115691421873)))) (node (node (node (lf 1122313) (lf 125908377215173) (lf 140754603065566) (lf 17047519332)) (node (lf 10330428900450345598984) (lf 1744981) (lf 3227973) (lf 10330428900450345598984)) (node (lf 56627600613411) (lf 1576312652513787934) (lf 3506553) (lf 56627600613411)) (node (lf 12617810068) (lf 136905372803241) (lf 1523791) (lf 12617810068))) (node (node (lf 10537279629) (lf 128106595147913) (lf 1157564758855909568) (lf 10537279629)) (node (lf 121508719763613) (lf 188022797295638) (lf 3391829) (lf 121508719763613)) (node (lf 128104447402149) (lf 123710025212121) (lf 14227767303) (lf 128104447402149)) (node (lf 104466222637226) (lf 132507057873125) (lf 126456722931776) (lf 104466222637226))) (node (node (lf 5436088337) (lf 6241755205) (lf 3211535) (lf 5436088337)) (node (lf 35736342749209) (lf 119311441666201) (lf 3408225) (lf 35736342749209)) (node (lf 1351139265060569100) (lf 1603340847750348836) (lf 126454038577176) (lf 1351139265060569100)) (node (lf 140200551866543) (lf 1974385) (lf 17047289928) (lf 140200551866543))) (node (node (lf 14295474325) (lf 62128917192781) (lf 3424553) (lf 14295474325)) (node (lf 123708011454621) (lf 14698569883) (lf 3539303) (lf 123708011454621)) (node (lf 62126769446959) (lf 1071984270166769830) (lf 16644276344) (lf 62126769446959)) (node (lf 869299194305052832) (lf 2039929) (lf 131955623329876) (lf 869299194305052832))))) (node (node (node (node (lf 1613961) (lf 565315) (lf 25233924152) (lf 126458199326806)) (node (lf 47830836387863) (lf 101553310987325458780586000) (lf 3522861) (lf 47830836387863)) (node (lf 8265006124671624741008) (lf 1567305453124878412) (lf 3408241) (lf 8265006124671624741008)) (node (lf 35737416572945) (lf 136905372803303) (lf 11274936360) (lf 35737416572945))) (node (node (lf 11342585993) (lf 56630687899719) (lf 141304358969585) (lf 17047617648)) (node (lf 119307280507017) (lf 1531274456545656852) (lf 3490121) (lf 119307280507017)) (node (lf 15503532199) (lf 140202699579551) (lf 3391869) (lf 15503532199)) (node (lf 12819161239) (lf 16040960235) (lf 15302344804) (lf 12819161239))) (node (node (lf 647199) (lf 647245) (lf 3252619) (lf 647199)) (node (lf 4228112407) (lf 119311441649815) (lf 3359063) (lf 4228112407)) (node (lf 1044928033423917192) (lf 9445746397716005191840) (lf 10470227992) (lf 1044928033423917192)) (node (lf 12953559197) (lf 62129856897071) (lf 15033172035) (lf 12953559197))) (node (node (lf 14027071633) (lf 15906611405) (lf 3375385) (lf 14027071633)) (node (lf 53330676293649) (lf 136903762026697) (lf 3539297) (lf 53330676293649)) (node (lf 7449468967) (lf 1062975421309026468) (lf 1523868) (lf 7449468967)) (node (lf 35738356162593) (lf 13577312605488510795824) (lf 15301640271) (lf 35738356162593)))) (node (node (node (lf 1613973) (lf 55530505183301) (lf 16712007896) (lf 125359358771296)) (node (lf 14429708439) (lf 132506252353737) (lf 3375425) (lf 14429708439)) (node (lf 6778298403) (lf 123709890928845) (lf 3539313) (lf 6778298403)) (node (lf 132503030849705) (lf 136904835915945) (lf 126455112319016) (lf 132503030849705))) (node (node (lf 13490266249) (lf 126458200178887) (lf 141304358904001) (lf 13490266249)) (node (lf 972865490711134344) (lf 121510330671253) (lf 3244363) (lf 972865490711134344)) (node (lf 22542605918217) (lf 53332690051153) (lf 3506557) (lf 22542605918217)) (node (lf 1360022) (lf 1941613) (lf 2080954) (lf 1360022))) (node (node (lf 1433745) (lf 1794255) (lf 3416479) (lf 1433745)) (node (lf 12819112095) (lf 123709622509781) (lf 3490135) (lf 12819112095)) (node (lf 12483674283) (lf 15504023779) (lf 10201096216) (lf 12483674283)) (node (lf 12953575611) (lf 140203907735787) (lf 2080835) (lf 12953575611))) (node (node (lf 46730922074131) (lf 778319) (lf 3178785) (lf 46730922074131)) (node (lf 106113677910169) (lf 136904298930329) (lf 3457381) (lf 106113677910169)) (node (lf 11745452199) (lf 196819964190758) (lf 1278031) (lf 11745452199)) (node (lf 1441187619047669792) (lf 141303419314385) (lf 16644694136) (lf 1441187619047669792)))) (node (node (node (lf 188423) (lf 11953940561512800755778) (lf 141304358887615) (lf 17047486560)) (node (lf 18143619751945) (lf 14698586323) (lf 3506497) (lf 18143619751945)) (node (lf 15369314469) (lf 1008927827197329612) (lf 3424633) (lf 15369314469)) (node (lf 132503030800529) (lf 136904835899593) (lf 12886425664) (lf 132503030800529))) (node (node (lf 110512261243017) (lf 1477220814650114056) (lf 141303956119745) (lf 110512261243017)) (node (lf 119859250970779) (lf 990910679573102740) (lf 3178833) (lf 119859250970779)) (node (lf 10920724719606218145800) (lf 12986944728738600452128) (lf 1277959) (lf 10920724719606218145800)) (node (lf 66524816023593) (lf 925805) (lf 117660629778496) (lf 66524816023593))) (node (node (lf 5435957261) (lf 5436448837) (lf 3178765) (lf 5435957261)) (node (lf 14966579351) (lf 136904298930391) (lf 3211615) (lf 14966579351)) (node (lf 1351139265060618276) (lf 195720318328900) (lf 117657945423896) (lf 1351139265060618276)) (node (lf 17114341567) (lf 140203773452463) (lf 126457259802696) (lf 17114341567))) (node (node (lf 14295441557) (lf 1958095) (lf 3227943) (lf 14295441557)) (node (lf 123705863938201) (lf 9150593986187843141784) (lf 3408231) (lf 123705863938201)) (node (lf 16040583343) (lf 128108608413863) (lf 15302099044) (lf 16040583343)) (node (lf 141300197744829) (lf 9445818464106941382832) (lf 123159530176596) (lf 141300197744829)))) (node (node (node (lf 22541666230281) (lf 14295834821) (lf 140754603065534) (lf 131956831289446)) (node (lf 10330428900450345582600) (lf 51132995510293) (lf 3375433) (lf 10330428900450345582600)) (node (lf 56628003282983) (lf 140202833862875) (lf 3539321) (lf 56628003282983)) (node (lf 1540260) (lf 132506789159081) (lf 1695930) (lf 1540260))) (node (node (lf 112710479126669) (lf 128107668906181) (lf 1157564758318907584) (lf 112710479126669)) (node (lf 121508719730837) (lf 188022327394326) (lf 3424597) (lf 121508719730837)) (node (lf 97318121824393) (lf 123710025212113) (lf 14362001415) (lf 97318121824393)) (node (lf 104466222637210) (lf 132507057823949) (lf 131954281152576) (lf 104466222637210))) (node (node (lf 5436219409) (lf 7315497029) (lf 3244303) (lf 5436219409)) (node (lf 53330676293663) (lf 136903762043033) (lf 3440993) (lf 53330676293663)) (node (lf 1433647) (lf 130307766132963) (lf 131951596797976) (lf 1433647)) (node (lf 17114325167) (lf 62129856946257) (lf 14227767375) (lf 17114325167))) (node (node (lf 14295474325) (lf 62128917192777) (lf 3506473) (lf 14295474325)) (node (lf 106113677861009) (lf 1810525) (lf 3211631) (lf 106113677861009)) (node (lf 4362477609) (lf 132506789404901) (lf 2080924) (lf 4362477609)) (node (lf 1153027620231151792) (lf 3080313) (lf 136353669906516) (lf 1153027620231151792))))))
set_option maxRecDepth 524288 in
private def p2462697 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa823adc07b0ad11d662f385c90a8611723abc1d708451cf6102873d04011d560e384c28ea7075c1004751807605623a7c1d703551d360eb81ac8e9703940f745e18bc209521a4c28d06911d26072868a8e8f005c00a809c8e8b042c0d246578cae101a3a1c26b04de0ce23a0c3b307c9043608681388e7f05fc394473d83aa064211dc189036a039411d81f28e770444099450d85d6143239cc1c70cb51cde0e581ac843308641c183608e6b01ec2be473386320af2398c2370e5f0d6c396c64f09411cae012856c8e53120422a809b827204dc085811b034606bc036808301351aee1d383d88a6703942ba4523835a148c0d74363869e0e041b1452382e604aa11dc49709c6124c2518469036a08ea1edc37906f605d41ed4521878a0f9228cc369025514461a7844b08be0fac1f483af078a0d841bc820b044a08d2286c38d081d142e1d986ba853f0e1c205423b81ca009413f86b304760a7c19d44f982fe07b2272c18107d5136608886b8899f06141f544b3822204e21eac3d506f112b60be845c875b0f541a983ac894f0d441fd448d83b60702139c1db037904860628120845f09cc117422b84e608aa116c27304590006246800088b3123422c424989b2092223bc51108ed119628884648937148c256404b8a42012a240c49b0901121e24d84868947146425144a589ca133a239c4e5094d117e286850a88b7143427c444b8a1a1292084c533021109262598248821311cc084404b88b6012a221c45f009500062258000824309ac221401980320482044c0170111048e00c8122879309c41e44217840e085a1e5c27107950c76137831c842b081c10a428784d60a1a393c1db08491bbe21986ee87b309dc1ec43db84ee0f6a194c27506511c160b887048e4b075c2178202868f0c841a3472384520de2390c211046d05b6032816c811f023c0d6471f8642109238ec08d05991c6e1e7841e8e33012c22d852108dd1c5e1ea841e8e2b08a4166452784ee09cc1be444f889e149a34ac1ad0356022c34a4713824a06aa388c0830579074e0ea81d300a519fe0c9867e8c77077c31d470f898e144a386c635082914a60188068897b14a425e82a08e170ee41db861a862f0014054425384a60c5a384c27f07d51c1e1a786fe8e0b0eac0a8449d8a22127228bc5170a321422381c083057d1c060ed841e8cf319e415046ff87a20de2265c227046a114615d84c7093d0cae22884ca85970b2c1668299065512d625a82488dfb03340d64447813a111c0f944eb8a5213aa37dc31105c20ada140c28104711a0e0d781ad02e61a0a37cc515080d04ee0d4813b03451bde08883588deb0844152868506ad1bce0e2819e8de30c0415146ef87360bac20846ed823606ba375c1ed03e604dc06280e1023e1182374c21106ad1b9e10583af06cd1b9621b86e385ae1032344c39d07321a2431346638cc60faa344c3b10c3913be113837088db1a2427744698a3211a222ac45508d91b860c286df83721a2a36ec2e308191b6e03c86d98226068a36bc07f03411b5603d81a08da70bac20646d1823606aa367c63d03e11b3609381aa88fb146423e46cb822a067a364c02502711b1e13f833a8d8b01b40d146c38226118a360c10b034512be25782488d7f0e8435ec2f1081d1aee108835c8d730ecc1ac46b784220a92153c211054d1ad616f840c8d67009404f46b185de103226ac08d0359028e051814289631354224c249089212c2357c0d1016d11ae272846a888f111c23446ad84fe08e2355c08d035d1aa61a7822907060dea275c4eb06b11a9e1c88501886a102a263c533098d12de07f81930405110e02e813302720594025845b088611bc25b80e9004a0a1a230c04b039a1184280848a8d4b08841b246a38116014a0c7c18f00a51a861de835106c106460cc819100a512ae22184ab04911a7e0468229059512fe28c84be895b12b4124469d822a068a34dc32108411a660ed81ac8a0b0c0419d44f58a0a13d234bc1cf03591a5609280528d2707840d64691824e051a227c44f0d1f14541ff468d89061452345c49903e51a26286852c8d0f075c20f468589de14342604681824a1a020b6c16d0d07033c029468183a606a233fc18d00a519f6283864f8a5213aa242c3b902ba12141ae445188a2137a24cc4990c9e1002241c529090519ee1cb840e8cf318e428a4485890a13b628c84ec8cef02440d640d381a602d233ac079034119ce169840c8a0b14cc2824671878e1176025824908ba148c256466f835606bc336c0d501210aae1fc82ab06c919ae1c0840a8c9b19340f94669892e138e27284e28ccf0ba420746658102068a331c64b0a0d198603c865f8232068a32ec119033d196e0cf800d801a068232cc1cb010606b232bc5190a2d19561b786450a25194e09381ab06f60df41a9817707b5194628c84ca85930a54164446380ea068a226c04b089a118a327c4550a3d130e03681a088a7114c261464d8922192e29485268c930ba4206464785260d22322c53309e9190e1ce840a8c8310140f78517088f146424944458002111c222463f8a1a13ba31ec455093118ee0f080528c7314a425e4637800209242228511095d18d620085270a521452319c0fb01da014a0a4c38b024e0522318c59b0b4e168410882a08c5f044c0cf462d843a0ac2315c18503d9) (ReplayFast.packedGroup 6 0xb9c20742b38566039a16dc77303410b3603980f5057219ba164c38f06f90ace039854b036a160408981a300f6159a158c0810db103d607a823d8f5216aa11dc1130d89083608d837281eb168c07a80e6826f0b6c3c540f581ea083409b85a4841b03d4039854b081e039416d82d30b36168413f83010a0a137432583b7082904de16b840e81eb01cc2a584090b5e10a42d280e5066e03d42c081b5031207cc24881370c9e1e042d340f587420e642cd822d0b4e0ec407a85a105920a5418c82cb09ba193c3258357082a082c17f82b081eb0ec413f86e90a0a138c27840738f1201cc073c597011310ac2d740738b4a01cc17485a106020b7c2d182f10456166c20480930a7216642ce85af084e16ac13f80890a56137c284841506660cec1d883b50636039c2d384b5089a12b407a85a9069e0de41e2836a81eb089c1e384f48113166c13f83010b32167425f86510f221bc4150820b041a12bc23280f50b52089c15d82bf063601ac04440f5869e0dec1b08127075e160420a81890a2214b206cc227047101ce2d2859f081e01cc046833701ea16ac213839b045a036207ac5a5081e01cc07a8597066e02341ee843f05660b341168397047a0e841ee873704750b3604682cd083206b207ac08d0b3e10ac06c837701e901ce20785a500e616a419bc387071a0e041c785ab0b36169c2c0827f076216bc21585970312037c1f540738b461ea42d5840f0b4a16bc215859700e6166c1cb83a10b4e16041d8876701bf1e8c28340738b5e10ac2cb840f0a7216642ce823104fe089c03985a106720c0411a8239042208342d383990b02062401184f5078e117406f831b066e0cae19582ba80e7089c13f85af0b3e14e42cc859d076e1e7417f8303096a159c03982b70416132c3ca831906360f141e38425089a015431d479d882a1494295852f098e128c27182bf04720cec041801d0f391ea621385ae86ef0ddc0d742b3852a023415947a781ca06240da81f28f4b068c085835908db11b420a46318c92102c1c886308f2f1a9c21a85a70c921e5a233c11b08ce165c0d581d70b5d1e8e327878088cf009411381b501ca027423387a1898e0afa3cfc31b08c11e7606d80ae826f125422f8493094611f41cc8581031206d409b436386c6169a332c10b0cc91d9e0c4878109d213b426383eb0a7216642ce84930a5610541978331057a1d9c06381f08e6710ac206464d8e661082250c74d0b5d0ce62d083010b36089c29c85990b3a127c25084c70c8a18e415f86310de20a841cc806b041a19342c040f585be167c20686e508560364116823d015e03d42b342c188fe0b02165c27f0671036616682cb01b2023a3cdc11302891e6609381ae8f1f1e3c1b1404b8096115c01d4797842216823cac23506da191424f46ad852a0ac2159c0770566001c05641eb8b4a0394206864308160b9c2c083910b3600940bf85a7022207aa287c38f081513d622d83e886d709fc1f44137872e0e042cd85a904fe00941f4813706d61ab2266c1b501ca062413f802507d6143c22a84810f05116e27a836c825f1324266864f0896116c1ad8237025e0dc23c9c68505411e4614e86308f1f00441b046598722102a23fc4a509f507ae09c847f08fa11ac249809d0cb207aa3c6c1b503121b223c2c78508391b3e3228370847716842c085a50b56169c0c4830104760ec42a58415015e14c406d86ce8f170e842074787830a0edc0f883eb0ecb117c24a471b82e605d420f46f584220a9c342835c8ddb05bc0a8418f832e063a375c211044e1bd415284bb09821914225836d07be08d2369c0d701211a8e37683708c9b1d941b844d183a606ac0d681290d4512a621681db0e350d1e3268414810b16843c385a5031206d42ce85990a721b4c2d383970702166c2d480250b5e0d1c2d180850c7a12043754085844e009425484d109fa08dc15f8371041a02143b2c11d0c6d1b4e3c481b50b3a166429c83b10da6166c108835709e618fc327863d0a5a141c3b24789885216ba3c3c5a1047703941808189036a08ec0f9859b09220e5c32585a7076210523c2c3c506d91e0e04e809f010604c603681af0346046c08581308f030ee437b47558eaa15fa3bfc1c703410d1e21482d7068d1df61cb877b85d6103a3bcc07b0af11dde03d856c8eeb112c26040e3850a038c282476787d60f94142827d0ce11d4e215840a812f1d9c04b87530ee7071c2b340978b2e152c0dd85a1080e145431c851f090216742cc85390ee6104c33c82a304be01bc25a800102fe025c34547738a9606ec2d084070a3e18f42cb81870a2a192c243859d0b3214e420a83050956115c0bf868b03da037401d845d02b3058c0ac47538ea616ba3b8c3cf083917a6138826d069e0db42f4476f80f604640d247698a6e15ac22e47678a9616843b387690b5610bc2d74769876e06ec20385150c9610542d78301086216923b3c7670b2e152c0dd84070a3e18f43b485af085a16943b6c17f0ed703940f94769876e16aa3b3c54b0b4206ec20385150c961d9c2d584150b5e0c0421685a48ecf165c2a581bb080e146c22f85150c96147c31e859d0b3214e43b2c18907ca061c20a81f303da0c1406e816908b904360868025042d061e0c3876381c207ca258c4b1060d1d8603d8574812f025c086475f84d609bc199475d840e)) (q (ReplayFast.packedGroup 6 0x184c0d180810bfa0c0407a852b07bf1c2c20a42a7805e0a9a1d4c0e50a0a0a1426e42a782260a9a1bdc0d109190a9e0d181770102103c21482f50346109c161807b054d0de609281df03550a9e153819e8587076c04482c2854f10ac0e440f5842212fc27680f5054d0dd61b884fb094a0afa161c1db0e4e06ac0d6812505860f641d483fa866b0fe415a42cb822e052a0aec19b0da900be017815d0c5e15a40cdc1c5003d05761d0875302260dec0cf405780f6015a025c705084900be025815d03c60f7408983a1026e067c0d1807b06ea06b40d58125012200bc026819b0295084e00781a282f307140d0415d8096078c1ee83a106f1015e089819c80970e8420583c707be04dc025855f0c4e10a416586130bfa0cd400f831903b61c9c0d680d10e0a1232025c3df02f21bbc05f85630c2e0b2c300804b033e007c0e2857e80970c0407285450be2042c08a861d07721054298852b0a5e18f424384bf09c607c40ae8157054208ec19d816300ae084c18d804a866b039419a43e180fe151a19ac30106690f7e09b8609017e18320bcc11302f10cd619a84db09ba131c31c82bd012a0a8a1edc1850b690f1e1e385c1084e16fa0ecc1d907af0f4c20f43cd86321c420bcc179074200bc0a543c7885610d43134379881e0de4205437b838e15fa1bcc2eb087d0dde01b814a859300d40a540d181a20242163c31f084105de1c7840f0a1e049c29381af035603541bb82c70592105c0bb865300a6063c013814886ef049c0d7838f081e19bc05381130d210dd60ed81c886c70d3c1c083db06f20e9c3c74361871e103a19bc193031a074c02981b1811606c2199c3d703b2107a07cc01f080e16b2075c0f901d50cbe1e683530e450cae0ca814481d703ac029430386fe1c1a16dc08b0d25000e00181a2859b10a437142b38772169a142c6390de109f626b831c847b039411dc3010669087e213840a83230d5c3968234817f109c32140858732103a039c381081d00861958332803f007c205840d00e6190c1cd8659070e16042cd85a70b5202fc2cb80210a960b7c3cb85a3044e04bc15f80830941008605f8597003e102c03983870b5219642d3839b0b36190c2c0840d004a02142d286e505c6168c2d082270422008411b87750549021605f8597003e01cc32c85a708160e1c2d4839b0b36190c2c0840d0322168c16985a100420c0404282a68323166c113819106e207ae3d184f6817f007c03986430b02103405f85a10c920b8c2a581b503d5064608d8467010606ba05fc01f00e619642d3840b070e16a41cd859b0c8616042068211017e152c16f82ef0b46169411383010c6204bc2d784bb057619140bec3190f0902fe00f80730cb2169c205839b0b36084405f84c509e60a9407ac35b00da1b0205fc01f00e6190c2c081b508160e6c2cd80250e7d01ce00f840b081a16ac07a8581076e01cc2cd82eb05ce0e5c2d285a10b4e0c043d2806d05460216260863f0f0101ce2d580f5003e102c11880850b4e0e9403985970b5e075c3438375035501ce1db817d0a9603d42c0801f081a13340da85a500e60b8c27986e90b41021608c85ab0346067c04280b98ee6165a042c17d0a9603d42c0801f0816078c0e4807f017e02e4042417d876e007c20682ef0b4a0bc42cd86490b4209fc18080f50b02060404f40f5803e102c1d0859b01b2169c1d880f50b421ba42788453042208ec15240f5803e102c1d0859b081a1924171854b0b4a09fc2d78081034604f40d581cb01ce075c2cb40e781ca1e1a071c1d703220fb421180d70d2503661cc840a813f198c20a4089858a06b2043c6450d45007e00f87890b4901ce0c480250e51007e00f85970112008603682da803f08f404383010b42027c039854b01ca0b3415980f50a7216642ce80e309261254234847d0946117c0be80e706360cbc10f845d0042160400f87828043049c16585a90b36008406c421f84fa1604093821f0b5109f618085a102361994099421f878e0fa2073c0e3092e138c04383010b4201cc2a580e501cd05f6071849709c6021c18085a100e6152c072809f01ea14e42cc859d031612b418d80e681c701cc2a580e5056606140f9408780e6152c072809f056603d429c85990b3a1ea42d580e309b6139c263863d03e6062c256821f010e0af2071c0e3082a1ea42d580730a960394166811b056603d429c859d06760cd414283df07c2087c2478493092a191423e845f06de16a409383630b01038e3d485ab00e6152c07282b30a6214bc31e84e303e6062c1bb409f80e6152c18187a90b560ed413e84150a5e138c19d85af01ca10ac2cb4089847a0b3404f8581024e16a407a80e30b420b2c2cd822702360acc039854b0a721674044859701ca05f427e837085970e8419b421f83de0d840f9417d8c7a11540f781f30132062c0be808708c1039e19a82cb0b360b9c10f40e380e6152c18086f10f52131425f85ab0c7a137c07180e706ef1ea42d582b301ea01cc2a585390b3a03940f781f3066a0d860be879e813f0b3408d82b300e6152c2d78427085616ac2cb818901ca07cc2478493092a1914234847d08be027c012859b06c20dbc2d4836387ca04cc1d783b102160d8a1b0c18903e6125c27184910c721bc42d082e7043e0d1c1ef833a843f0bfc2b3807d043e0ada19cc39b066f) (q (ReplayFast.packedGroup 6 0x264235851d0805056e182830100da14ec1da841308061a340ad43b58b8e173c2e283b50b95056e25584570076056a29dc1c50cee15fc2bd83b50ae9056e0de814d0e8a056a244c1cd08c214ec24446a3850a137411d463788521a6a084c1090c6d1a7e3258639082a12f43ae825f08911a561d88356876b10b434d4069860a0ed201ac03500d114ee29d849a877b0efc1de82548cef168c0e285728a1b1434028c66f025619bc02881730ced1a460c285908cf70b9c33d468f838a15c2343c3bb09691a1607d82448137009404d44bb838a1b5a229c07f0db1067603d819c81ab05ec22940cf81aa033a197c0ff065d0b7600a82dc80070e6408a800286b7084425d808700da13a41ad81a289771adc25d8087844e131c381808685330e843bd4237831213e404d8492825f15e42b68577053204bc0128211046e020c043849e825f15e42b68299025d026e234847d01351a0e03a80b087870f0c2bb42c9873e063c164812502890b261cf818f0592014a0cec593033919fe39a81a28ce300c40584669830a1d021f6c2110d6e1a141f64361824e0d8416b866e8ccb10cc14f412f825e0afa331c3b10dd1164e08985928ca70edc2bd46518cb607142ba4641836a06dc2b043e5876e0f9231dc07b0db100360e2800d0de518ce0a681568c6305fc25946138cd207ba304c16506dd098612e8260899f11cc11c433b876609fc26741378ada04dc2b9405f80be0cea2f9c4bb054117be1c686bc84c309841ae435b82160d6a2ecc1850d151566225851a85fb15641ff42c1835a06ac041811b09de089c160406180ea018214dc2fd053516b600881a28b3f0f0c2b440ad843a0e4c1204061811a02b4055806104890836322820c89ff13fc1e4406b80d60afa2acc4e30a3914d615e85318e1e100a297c57f078616ba293c1c50ad10f0603a865e870708443c9835a864f16040e28564825f084409743178afa0ba42b842dd80b20f0214cc57903c3089c2b6416f836606f40b7812a828f02840d14129836e05fc0f940cf819e068a00dc51307fd005e00b801b057e14fa067c0cf062d03ce05280f3048900a616e808d045207841c186a90e2a051c14c8129064e014c0148254866f049c19b409f876e027a077c0ff01de014a288c325083905260c78148811f014c262808e8a0b131414544fd8116014a019c03300a50dae0c4836a86fb0e2c1e8837c89ef076c34d44f587a20e241f944f187a6014a273c71b025513462ee83a10b290a061408437886e10ac30b42d1852a0b42125c24b0cfd0cde1258336812b092c04a40e38496038a075c24b01d5133612584d0831f092c0c744cb84961cf212ac24b04a9074e12581d282db092c0b644c5849618ea145c24b0d290916125868280a7092c029421b849618ca014c02904360a2c12242d185a218b2256c39b08211296119836c89430ec40f4447f844e0aea1dac3b50829119e0c481ec88cb06ec203445b80ea068213bc011056909d603f877e84a301c43bf424f885e1d5a125c24f04a209d412582770be61c9c0a0445383061172226c0e50c810cae1ca81150655105e327868e87e30c041a343ed87620d72140c5c1085216e2129c6290c2a10b4312402380460a02126c24d04a501be03782a287d307440de43e18c720a8a1eac03d01850f0e038817887831c6407443a986321c9a197c03101510b0e1e0824d07850a9e0c584ac81c70fc407142a584de1e7a10cc56f0ed1078616e869e830f06d40c341d9885e07620cdc34f043106461c4832e828f0d4c1ea41418b3e095209ec5ef04a903d600f85ac81cf17cc12a405d873a104202dc05d00b60f9a06bc1cf035502560e9808f00a502260c980270295015e32584148007000c0a3402f80ae03d406c802f01ae022405f86130bb20ee40f485fd0ce602540cd857a81af03d406c8057011200bc05f840b081a143c37185d905c6187c30485fd044e084407381a300da035c15281e10976024404340e7821604f41ad81af09d2020c3d04089817e186a02bc19101ea0364017840b081a143c04480570b76039c3718141034604f4337414181b201ec2bb40e78baa183c13f814105ea02040d1813d0356072c073414187ba050202bc0f5081a143c1ee805702830b0c00f405781ea015c2058081034604f415381aa80af03d40178057012a066c2b64057832203d428780570bea17ec11383a8812b102c0cf813d01ae06bc0f0809080af02542b9819b00ad02561d8850f012a15e40cd80570af1025637486eb044e13a404a87a081af06b43698420811303d40eb8379084209d420580890326050402980d7035102260eb8421081a080c37e80890ced09ee22d83e2832303d4321855f01b2156c1d8850f0aba10340178551032215640f485550ce6155c113801f03b6108420f8319078a0aec23f836c83d30c0423686e883230ec42a785350aa60b8c37185550aae0844374822709d20644263864504f60a0c15f82bb06da032433840f58856109c21480f50a9a157c2ac81e90ab61b2c0cd854683d300bc2a883b103d215541f086d883d309fc180809f082a07a429784e30a090ea6337811b06ea020c0d682a783b6007a07ac2a7005e03d408981a300da10a421583e907da02043b0827f0ad20ea42b843ed80f6068a1f4c777034503d621385d902260e64213861b0852) (ReplayFast.packedGroup 6 0x173c2f88545012600bc1b082990c46177411380030cc61872001c0170c52000c08d81630d9e123a0b1c01700de189c000862a82c3005c31482d700de189c2e785f10a8a0004207802f02c216540c484670926026c2ee877d09b218720b0c12d010a1a2426886e90c3901be00b8629002e01bc30b80e5000207bc248828500da15fc0bc85ae80df005c03740b5891a06f40e280b4806b0ee40f4402f800213cc276863d0a56063a00bc017037206d40498035005e02cc2b24035802e06e40da8034825f076c09741378ee20952097c421079a058207cc387043d03561cd821e802f005c06a815d025e15d429980f9060215ec0c480d2825f057400082cd08521034175856d004a04bc11b857a825f10a42b986650cb204ba07cc3fd053a024c213821f081a0e6c17a80f503b6058a064c0c90639035600b80d50aca02fc2bd8137037e15d4299830101f106fe0bb857908520a6406c856d06b615da0b7c1db035504de05f857b000215cc09b82cd0aea14cc18086130d8d03560ae80168167079c36a40178166000410d81bf038a086c000816f0572100c289851f0a2a131c31e864b002e07bc0f680dd0b32167406a416f838a086c0b78001038105be10d81c503ca169433b842d064205bc210421b8afa079e0e280f4838307342d540b3838202ca0f2c0010899070600086d5037f15ac29b856f033b101c28f85150c7a192c0f781ed01ba03520b7c1df098a086c323830b038102ce2be829d0126079405982b901ea0674096827303b606fc068829b036605bc1fd83530dd90796000861501ca07bc24b80f509c609cc11e83190e0a1c9a059c60b0afa0674000832d03ca094c0c481ed092a117c07a81db076e02ca0f2c60b064203d40ed8420831f07bc0f680dd031d07360c2849903d9070620e83cf04aa0c4c1a4418f80d20a9a06ac12301a9062e2ca81718c7615fa0b0c4e7036505061d5817107b10386070818b0d1503e6049802f030a034e1db8346819709bc01f40c7870e1bfa04bc5e3038101be3778665086619642ee86230dc6063c30e405f84360c4c32340558c7615ea01ac5930cfd000600080350b5d00fe13682bb0bc500d60f280010a72167401a85a501ca06e402a8161007e032c069823a80ab039436f403f860203940dc8461039a122c34f849109ba017c3b540358396079400080c700aa05a40b080350b5606e407c851b08be0f9201ac1b9053a024c216824d0d36108420f82c7009a0a4c2d1831907a20f3c03785a902821a2c2b38227007e036c2cd8097006a1602063c1e5037200040e580c5018e032c29a85a30d3610b437085aa80ab00042ce8539039607942308055049a16ac2cc859d0a72079c1ff424d885a108420f832309e1079e0dc851f0a2a18f4325806908ba0a9c3b141e5800203d20c7c35b0c19058e0d6842102bf0b142064109836a1db201ac18f006902ce15c8521021100060e58001016615bc2f6815f0bca0714072874309ba192c180826f0d46105403683b9034a04642f3415f8be210a42b781c5076902ce00081cb037202cc2f280e50e86034e32b84de816717c4136826f037201bc2f1827104d61a6c21685eb030a0edc1f386570a1101be29882ba80970bec069400180de00040f281e701ca038406e81cb00960ae420185130a2a131c3258017024611840af8163016607142bf856b0936135c18e853501061a62059c4030a2a192c091851f090e038405985cf079215fa059c1bd0806145432581230a3e121c07280e1016614cc2b584b508b205443a884a90ca502ce0df81bd01b60a74059824d037e02cc0de80db0681012e037800103ca079c07280e101ba072c02581c50a7615ac29b8407076e118428f851502c6121c32581230775012e037800103ca079c07081cb037a053402585cf0afe101c28f8515090e192c09183c9896a11643a883b90ede1872025c1cb037a0534037800103ca079c07280e101ba036c02585330ad615cc203869b0a3e145421684870c9615ec09183b7077712d422c87508097072c0de81bf0166012c29f860308c2057c1a0c70500a61c9c20f807b007a0d04061404b839606fc05981bd053a012c2a0846102be093602981510ec209341ea404b837a0c8402541c18b8a14fc22e4123860a048a037c00101ca072c049806f0572196c0e2857f0a6615f40d684290356034420f815503810ed620f81538e0a06f2000c093000206d40dc815282b71c1420f415587561bb20a9c65b008b0714193857f005e15f2000c1cb012601140a981f3091e131c00083b707e201bc15c8155038a15fc2ba857d035a10a4041864c82ab072c086c1bf01a206b2037c1cb00de196a084c6150e3e182a037c1c50cee15fc2ba86370af900060a9815b03e61244249847d08d218e4084874702aa0c041f8806f0eba12f41dc8687000212bc24e810c82ab04240a981f3092611f42348045001a05520adc30507760d1a0aac57b0aea15f4377872b0f050426022810882a701140c2817f0213042432d412387761052084c327038a15fc2bd80bf0af9026630580bf0b15011602281610d1501163458185030605fc31a8099082a0eec1dc815502a6100c24485130a3e145433c8045018e191422a8639040e02740378249095e042423c8503093a085c09183c9094902660e583050912031c065853502b6)))) (q (q (ReplayFast.packedGroup 6 0x10cc13142c385ca098a160c2ef04c50ae6218826285670b5c13142af85c6098a07ec0fd04c50ab6214826285570b8413142a986021d7a153c0250472156420242a585d6098a14fc0010b6610ac2f8402184de09b413582df05de008214dc2930bcd0a66137826d04d60ba416f82ef0bbe00862f182630602008214ac27104da09ac1ce83990bd6179c13dc3b104f50a4e138826d04d608443ca428784de09b4135802508a208e2142c3ff0e1e0aea13bc26d04e20db2051c0ef024a028c3404273898218fc34a4269873e0dda131c6510b49095e21783b48167095c10a80b3050d09860dd80d084b303fc338413b8d020cbc07781d3027602a20a4c44f0829026e04d8149006e08aa128c22706e909360bc841e82b707440ad83e8848b1e8c23d423d82320aaa100c1110a1505ae0e98202819b07e40d8824a80cb08040b580cd00ca014a11dc3010e1903861b480e082830da40a04017853e005a11bc5ef002d01461b48050845f0da435d409b8136005a07cc0f9002d08b63cc801684530d8c00b421b866e005a014c029002d082636680168293052400b42058e2e005a0f7c4f5002d07a6199801682ef05dc00b41e78e46005a0c8c191002d0796287801680e701cc00b41d58606005a0e6c4cd002d066e0cd8016839308a400b4127824e005a0e0c369074906fe1c0801683670e2c00b419d870a005a0cbc38f002d063e1c6801683130e2400b418386d20f620bcc3d1002d05961a7801682c70da4117416186d20e8a0acc369045905561bf801682a30e1c00b414f8cd6005a025c04b091904be15682af0161029607780a50d0104ae01582ca820f0edc27240e1881a102c17883a481bb081410081d50495005e3bc81a3002e188406e855d0226163c0dd80e081bb0374128857881e70ee41ab40dd8b7a03742fd80010aba005c310857900e2068c089858f036e038606881190c3103463d186f8802f196c068861101c217ec00b862281c3034430880e10d6215740008579038e16f2070c4290c45034606e85fb01a2071c2bc40dd8af2001431140d18b7a188c000855d0602034430c86c301ba187c21380d50d6a175c3038211097a132409785a881bb00042ae80d10c320c041d884150a5613b4231810b06b1034600083c10ab900be200851b08be145432583b7082a0fac198802e818f120431e81ed026604e4062816505b903061ff87a30a2902f60e3857a816f0f1c05b40bb844e1cc205bc5bf0c86031c20685bf01760e442dd80b70ce60b5c2dc875b0346042c05e40b7818216c42de85b70a4602dc16081ab02560c640ba84230b8102de05b866c818f16fc1cd80ba81830a7c2df40bd8b6a0c041c185b081770f1c20540818102197a05bc59f0b2d02ce24e84b8813b145c1ff4091866a0d9a037c3970d79017e30080010ac5013e0c0873a802b0ee41ac400580fe068c03780bb056a046415b86d9052e0a540d081c504ea00140058091009e1bec07a80670b2e160420185130a3e145404e84c70c7a12043278014809f01fc03781a1038a02ec15b82b5052e068c002800b01220a54115804f00bd024607980b30151017e14a82f7016e017c0488685018102de076869301a20302027c07f034601bc05d82b5023206840058297052a0adc0e2801705d2013c06080d10d2602da05dc07f0b5902ce35780c0808b05fc3484015816600542ad81090c1d00560bf8129022204e40f6805904c204cc00a81cb018a046c0b281b301060afc022826d08b902ce30181090aad01be03780b305521b5c05e81c505fe09d403f81a30db2046400280b100ce027420340b38dae071407a8315061a02cc2538254816b0acc20a40b385fe1b5c0e283ff013b169c02bc5150772015a047c0cd0121019e033858303761532033c1b9036e1522027c08f052e0fe4229807f04ea12ec0d081a30cde02f405d8011009e041c0668244809f013c033812b029e031c1618269075a0952047c07f0342068c05e827680bf0a5c05b404d822a0e540a5404584120afa013c0b307fa00040f1853d00be02d42fb844101ca009c2fa84030d16144c28f818302f6131c31e874b039606b404182a50579009e05980e5000216841bc808f032e01340ed86990d9a06ac04185fb0226046c16480270806174c0a585130a3e14541ca864508aa193c2fc8045013a0dc41198356816b000405985c30a7a177c0f1832d085a17f41ed83b70806176407081cd0a3e145406e84870c961054258846104c6056202fc0b3000202d4201851f0c7a024c0aa85f700be17f40a881cc82ab0004049874b02a3072c0d680d10b42056c24640b580020de4047804d0b42076c210841f03560c940aa80b480bf0de400081e30126017c2d0869901a212a40a8848c80bf0de4190808f0ee213dc02f81c90c5d017e07d805f0c8e0c2c2f040b381661594069c2b1016600042b8409b824e0df2037c4bb01e901161dc85f8805f0964258401788521b72001c1db0769000600b80010372024c0da85950b5e011431740018006005c2e785f10a8a00040ce4003802e01bc313802f0b2a0624001861701ca0c04069402f802e000c30b80e500de00040f784910c9618a400b861703c60c0421f84150d12102a001c01700de189c00185950312058431480010126119c249809b0a1a1772001c0170c520584306806f0c4e) (q (ReplayFast.packedGroup 6 0x2a40048528819303240ca826881930ff404881930a0a0c2a048c07707fa02940fe81d7061501de0fd807705d609a404881470e9902461fe830a80ef07dc26a81fb07fa01dc14e82f30572040c2ee84d503b20ffc2898515098e192c30686270b9e11fc113806900420afc26b80c880ef07dc26a81fb03b20ff4052809100ee022c05381430296046c092816100a61c941f7852907fe00f428986450ae613bc2ee407783ee13540fd83fd00ee0bcc08181e480ef01dc09d409183f604ac1ca81e503de0e540fb84d503f60ff405281d90106022c05380a10286046c09281eb058602440978367040a0d4418581830849081617c830883df0e540fb84d503f607641fe835f03ca020c04580a70286046c092822f03d60b0c18583fb084a0a5c18441eb8ba609442fa41e587fa1d3418582c30c010766093821b022600ae0158142822f050c051803102d5024608b82210121072614782f6835f15540cfc54b0976151a0cec19503f9065e2c085650976162205cc0b90386149a0c6c18d01dd040e1638103040506462a386db0ac905b621a8016828b0b2c2bf4137804213fa042c2c1010904b6200851f0c7a00ba08cc391043d04560dc809c804f04b4013409b8386095a046c2db045a023404d410582fe1b2207ec3a1054a1042001c5a10d1e000c30040f18d861552075c0f1020a014a06cc601086a102c0ec857101d6038c39240cb85c21082063c2a5056608aa04ec3c10aa9025e0128630812b071c07e84ca80c30a5c176862c809b087416886a105ba0bb40734049842a003e24e800e805f00bc0f94007888a001a002c005018d00be002802e808f00141244043800a12aa014c00508910086002849a8037001425a400f800a12ba003c443000b025c01085ed04da09bc00282850bc5001618f80210bda001c00785d102b200a42d980050b0e0a9c00d4005808601241238047000a177c00382930eb209c4136826b022a03642f5832b032a046c0268373003a133c27d4029800e00142ef800f02b2000400dc55305b21c72007c2d5005200142ef800f0b0e01842a980010b66006c01fc09503a61c4a00dc291020a098a007c0050bbe091c02480470086006c0078759013a16cc000803e813b067c0218049008e091c0e38218801f003c003401b800e04642f3800f83d609da003c0210bda003c2f383130be209ac00785e70036174400285df042209b411a849f098e032c0038145051a05e401482e10a2204da00dc007005200142ef8289051e0aa426d84c70196064418a85f0800f001c04e801b0ba1027600785e7004217b4002830d0bbd001e00785e7041605140038189036617442c381110139051600285df06020aa425e84dc800f082c00785e7005200142ef826f04da065c1118007033a0ebc0a283f702da0bac16a85530bc6000415d85b309920654327831c82db00a400285df04de09b412181c90bc60aec264863905420bfc2f882fb05ee0b8c0b6820504a9067601481ef0be1065e014826507e605160bc85f08037025c1478189004217b4137801b03920b54120409d800a177c136826b04221cbc11a400f82ca02740078587028a17ac0aa811904260d920a2c0210bda09ac203851b08be041a007c165033a04541b2800f0d39027601085ed000a177c04e85b3000206dc2a986c30b0d027601085ed013a161c0dd803e813b067408a86cb0412049c0fa8144807f0f042a94029812e0c8c0108097032e17ac0f285d10b6610f400285df0002154c01085ed04de00a400dc01b007d00a60218049048e011c01085ed013a1d64138826d011a00a41ff8513041a06ba0f2c097004217b400285df048e0124023804304d60c343ac81970bd60ffc06c851b022a117c0838586832f0b342f840d980420c642f64097804217b400285df05fa0aa2010c0050bbe09c41fe81e50ba209ec01083210602065c3af858709c2117c2f8842b084e16cc1b585ea804307942e880050bbe09b413580d90b0e0084180875f09b6137c26384a3019608e435a80250aa500860f285d101b2161c0f285d1048e01240238043081a0084159809684f7102c00285df053e154c14c840e83cb00142ef827b03ca0a7c35e855284f7102c0f2c39b072e063c2f5827b0bcd036600285df03ca036414d4021800a177c143855300421032192c18f081d0c8e15c85f0800b091c0248047008617c40028218864317b415685f0863f0b842f8431d8dee161a18cc27104da09ac1ff85130a3a146c322847308be17a411a86e707c50a9e136826b03760a9a18ac1790a220952189c5eb013b0ec4138826b013a0f8a13dc27104da09ac13d431185661032187c2c10819006e263801a855f0abc206430d84da09ac10882350ab20ffa14ac2e10e39065e14a819684af074412b415b8856056a185c32d08750bce19682f285eb0cb417a4309865a0ca2131c34b04c50c0e1a2826285f70d0c13142f7869a098a080c10104c50416082826281db03b413140f181e2098a177c30b04c50bb618482628207040c13142cf859e098a16cc2d904c50b5616a826285d70bb413142918522098a147c28f04c50ba619f826285cb0c8c13142e3863e098a170c32104c50a36146826285bb0c3c13142d78626098a166c42d04c50b2e188826281ef03dc13140fb81f6098a164c33d04c50b1e21c8262858b) (ReplayFast.packedGroup 6 0x14241aa8181046202ac0e0840b006b0ab42bf402180121594003857b076e060401080350a8e08dc2b6857f0f460ab42838708806b008401a856d012215c40008569085615fa01ac0090aca0444003857b030200d412286c8806b00840048565000e15ec0da8569019210da010c0090aca0444003857b0816063c2b680350a8e00843c68569008a007a010c0090aca001c2bd818108f611f43278509040202ac0104035881a001c2bd83fd061e128418b4025876204440664009801215a41fe80d30d86151a004c0250aee001c2bd8009086e03f42b685670afe074401e80cb055e15cc2b883b301d5002601a856d004a001c2bd85670aee12842b8800902ee15fc003842b019e02bc0a0808a806b0e8401a4025804a0e6401ac7530afd00961cc80070af60ff42b480d30a8e021435f8667004715b42b8827f0602061404f4017806a005c072802a802f15fc0038629002e05c42ca804d023e187200bc57f002e1ce42e04017800e18a40128601002e177401181b90afe05c42ca84650a3e1204110807d056a0fe414b83bd06ce042c082404d8b820b1c04a4023804600040a28600806b001c31481710b2a119428f863d025200ae2e087390afd009600080238b820b1c04a857e802f0aac1478393043a02b4030804d0d42039c0b183bf0335001e01583dd004602dc21a8017000e158c353861d006a0abc06e821100a20e740a88595004a0c4408880bb0c1901461ee80230a0202da01ac3dd004602dc21a840b07ba008c05b8435006a19cc06e8301000e1a9c30e802b073a16541dc81110eaa1bd201ac00707ba008c05b803501b209d42bf4035800e183401580170ac60f7401180b70d4e18741188435053a0c0410882f50542017420884c10b2a05442258025044e1c82015c3dd004602dc01580070bb900ae1cd85008047001c0c58023000e005c2b18109000e0b1402a4023800e008c30e801700be0ce42ee8563092611f40158595036a025a015c00702e1008e00380170ac61964162805f0672177407281710b2a06d4012810902fe111c249808308d211f409886b2802f14bc003c4270056035400b8051017e046407c80350baa163420682df0c0a089c2e4854306020164292852b098e191425184bf0576008c151831b00d60db41b88167023a001a02cc301078602d201ac02b00a20a7406a8059006a02a4043c781077211b202cc427002e03e420682df017e014406a802b07fa02642c283010179014600b84270c92109c0014017884e005c001842707ba023c05b80170056035406b8659006a016200bc4270c86005c3398050805700ac04340d78aa200042e9408787ba023c05b8427061e035c32c8017081a0abc02c82b300060ee400086e90aae021c27440d7884e0c3c1ee808f016e154400082af000500ae152802a811f087c07180ef03ae02fc21381ad011e1d3c0b6842701ae0f4c28c40ef83ae109c1eb80ee81af057c127408f8e9a023c39280e30815033e169873280b301642fc40cd8f4e13ac24840bd842203342f94059819e16ea02ac2af081a0b0402f4045839e035c34b81c300c9010e2fe8117024a157c02a85910b960ffc28f85150c7a120432580bd0b7e06dc02284f9024604a4062804308de15ec074807100b21b0409c40bd817a196a092c55f07820ffc28a864b06020f7a08fc1b701a1045e2fe857b000216fc02a8591038e1974130861a8227076c104403d857207a401e40ef81de080a081c16f0e0205d428c410187661392079c12703661e6a075c6e9019a13a206fc18903cd003e3258415097a097c00740dd81b217f2067c0010ab502a618085d2807b0ae401e80a90841033611384c70c8a05f423f40c984fe037c08340af83a2107a055c3b10e1102a6172824a814f084413982a08037116400d402b884e12b2010c2af0ae100661ff851f090200640bd8021022206dc08f813280430ffc28f863d0156084400c817b0a26191405381f101ca02a200cc0ab07fe144c32285150c9e147c240802b06da0dbc11980af004211d41dc8359021e0062010c0ab040e083c01040af82fe06dc259402b805602ac103820f026d028623b80a081570ffc28a864f01e502a60d786c3032d029e0b4860880c30aac03040a580f20ada007c00f042d019603281fe81470b3c35640a186da0dc40b3801880670bac019409185ce0c92045c37b0d3100f615c80eb040500ce0d3817300a600cc01e4089811606b403a80ce80ef0ecc1ac867d0cd100fe010827c807b0404057403785820ab4206402b87fe145c19d401385b20a52004c1130012004c0158076806319541ff4009806e004c0048031027e05aa015c037024a002401540378012004c06e8117049607d40d8402b8116069c25b805280270634051400980260494004807501de096427e80aa802703340154009807e00dc00480cd02850026004803f05e200dc052812500ee022c0508053011208fc009803d0af901de03a80a8807f00fc0e981f90062050c0d38075065d00fe00481d909aa00fc08d81ad0106022c053824b029610242ed824b02961024128860a807f03340d480a70285002605281d907fa01dc00482c705d600fc0fe81d30062052c3658160807f064c0fc828a801301dc1fe80c90012064c01f867505e500260488077014a06540ce81d30062050c0a581a707de))) (q (ReplayFast.packedGroup 6 0xee40888211082e0d72004c02d0b61001e02f800502fe06d40218111000e1904013854f009e0abc2068555054a1e8c2a88507014e0404182800a800f017c0bf8043003e008c0128089001200ac003801b00320044001401b85d6072200cc0430222176c1088485007200c400ac04101e9001e015801f00b2016c09e804500aa015c01b82c905d2014c0588063000d0026012802300be00240018017005d002631287a30a0e040413c847b0b9a007c0bf811100120bfc182800b0bb60bac05882f70606007402386d10269002e1088283090a006c01d40098c4a007c053802d0bb50016014804301a2017c00280030032005c02183b902fe044407a80410016036c004805d03e6014c248804d090618cc0de400580860004088817f000a13cc00a40058c7a00140f94007800e0bda006c0490019010e021865a805f01e4008c1a3002200ba021c0410b4d002e00581a4805b0bac0164013808200fc0a980128017002c0184007800e098c02183f4800f0194003403780960152003c267000e00ac03082f9006e0e9c133805904a900de01b805680cb0ebc17f814880c304f41d38055007e03d2009c03f002500b6016868280bf02e432d400981da002202ec0fb0011016e16b800880b30bbc0044013884a004a02bc41d0025015620f801280a30ae4009404f855a004a026c1dd0025012e0ef80128093075c00940478832004a022c3cf0025010e20d8012804306dc0104003800616d2017c2c30149009e2b080070abd00360d580650359000e01385ff005e16240db8003001a05fc3a4809c805f003401e869c8007009c2ff800d0026000c1668115004e17fc02185c3005d01060e28008804f0574004400d804e03d40068570804f17e4013811f0b11009e01381b901e1009e009802701e100fe0ed8012807b01ec0044037859a004a019c2e1002500c606180088057001c1ee825280530c9c32d4025806e004a011c071001100860f1806700ea0ffc28a864f0cbe16340d1810b0029007e07b8008802f0b2c00440138a5e002400981710b2a0ffc2e78563002e189c39c85c10002007a00cc07f0011004e009852f0ac5004e04980130c3a00ac040805e8027006431481710b2a001c313811100421704140840d055e0a9430085dd07da01b400940218c52001c31381710b2a044400c81810a8a00040da87a3092211ec283818708ce07cc3c68107024202cc12d84848033024c31480070c4e05c42ca800f0b82017c00c80250c3900660b88595000e189c0c0867b0bba0edc08487650e11004e3bf8008801f1ce4004c0130aca15fc010857b006215dc004857d0032101c28f8481001e1d3c08d804e804315fc010800e803300242be80130aca06ec2a380c10079003e00780310aee015c014400f8066006417f80310aee008c00785710ad600a428985150c8a193c37b835906ae043c105825d007e028c18382310ae6134c0f080a0803300242be80310aee008c2b4800f0ad6006401485150c9e0d5c01fc25d009100a6004857d0ad200a4203403380620ee42bb4031801e02042b8402f830a04b2014c00f0ae200242be81b9036e0642011c0130aca15a40bf80090afa06dc203851f0c7a003c2b584f9039606ac08d801f0af600242be84070a3e120428a800f0ae21e8c0998577021605940aa86a4803f06dc28f863d02fe00ba009c00f056215c2007c0090afa004c0078567003e15a40db857f02261592007c567001e00042b480b9004615fc0e882b90769008e004857d080e1454007800101720c04011400f801215f4203851b08be1454325851f0c7a003c009856b0a8e00a4018856880530edc0c2806903da07cc11d8029008e0314238850301d201041e5805a8063159c0e1845a801f00c42b480010a8e004c2bd800f0aca02342bf4031801e15942bd8195002603ca007c57b001215f400781b7037615a42a38013039a066407f87250afd003e2bd8013001e00c42bf842f049900c60eb857e801f15ec2b4800f0aee0024068857c801f00042a380090afa101c28a864b0a3e18f4009835502ca13e40948123039603142bf81d5044a003c11884d50455003e009857f02f200242be84070a2a144c263856b0ada037c2b982bb001e0c0401f4013801215f40098301008a0522009c0130ae615fc004857d07fe144c263856702de1a6408d808300620af41e283a88027007c2b480010a8e00cc0ac80130afd00ce00f85690002151c04484d500661aaa022c01f0ad200042a383b9007b0f042bb401f803e00d60f180b8803f00242be857f003e0c041ff85150047130c1f040218136159a00fc2b9008a159a004c0210aee007c0b281bf00e600242b8823d07f500260108577003e053c2bf842b0ad201cc01180070af60edc0048565030200041808547082a08dc296856d08be1c22011c007055a031c114401f804600242bf8103003d008e01a80070af600242b280210aee0edc0c080230a8e15fc21585690212000424a857108be1c2433d856c804715fc0108577000e15ec215866100de008c2b44021800e15ec1db80090aca060408886b909e6121c2bf8021085615a403b83c50ace055c393814d00950086003857b00121594010857f007a15b408886b909e618f41aa840d01c20a942a381090ad2159c05c815a807b001c2bd80090aca044401086b909da) (q (ReplayFast.packedGroup 2 0x47c0018079002a0682001c0290006010c0008301010d00060008051006a0032000c00500be000c004800b00660004009854a8017017c00480030002152c01f804102190016158800480131b0c0024007864e19d2002c029000a001c03380230012000c00b801080130014003802100ce007c00480070086) (ReplayFast.packedGroup 1 0x7a197c0078001007a1b62000c0290006017c000804302121e8c2484003800600140038548800b000c0cf805f0086)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462697 : (runProg 5 (evenMask 217) (s2462697,get4 s2462697 0) p2462697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h30 h44 h52 h58 h61 h62 h64 h66 h90 h91 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462697 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z1655 u92 92),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4139 u63 63)⟩,⟨(R u90 (R u66 Z486 66) 90),Z2029,Z3515,(R u90 (R u66 Z486 66) 90)⟩,⟨Z802,(R u62 Z2341 62),Z3823,Z802⟩,⟨(R u22 Z1195 22),Z2675,(R Z3983 u29 29),(R u22 Z1195 22)⟩⟩,⟨⟨Z159,(R u66 Z1758 66),(R (R Z3260 u123 123) u125 125),Z4159⟩,⟨Z576,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3653,Z576⟩,⟨(R Z938 u27 27),Z2414,Z3866,(R Z938 u27 27)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2693,(R Z4056 u29 29),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z1865,(R Z3316 u126 126),(R u7 Z305 7)⟩,⟨Z700,(R (R Z2195 u44 44) u59 59),Z3712,Z700⟩,⟨Z1003,Z2464,Z3925,Z1003⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z2801 u86 86) u126 126),(R Z4078 u63 63),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1913 37),Z3386,(R u71 Z365 71)⟩,⟨Z775,Z2260,Z3761,Z775⟩,⟨(R u7 Z1137 7),(R Z2588 u122 122),Z3957,(R u7 Z1137 7)⟩,⟨(R u91 Z1598 91),Z2875,Z4115,(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u37 (R u1 Z1672 1) 37),Z3095,Z4143⟩,⟨(R Z514 u27 27),Z2049,Z3608,(R Z514 u27 27)⟩,⟨(R (R Z833 u25 25) u49 49),Z2356,Z3828,(R (R Z833 u25 25) u49 49)⟩,⟨Z1200,Z2679,Z3990,Z1200⟩⟩,⟨⟨(R u66 Z180 66),Z1799,Z3296,(R Z4166 u63 63)⟩,⟨(R Z593 u92 92),Z2144,Z3660,(R Z593 u92 92)⟩,⟨(R u91 Z961 91),Z2430,Z3875,(R u91 Z961 91)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2738 101),(R Z4060 u29 29),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3324,(R u7 Z316 7)⟩,⟨(R u7 Z723 7),(R Z2217 u123 123),Z3718,(R u7 Z723 7)⟩,⟨(R Z1021 u92 92),Z2485,Z3940,(R Z1021 u92 92)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z2830 u53 53) u63 63),Z4091,(R (R Z1550 u86 86) u126 126)⟩⟩,⟨⟨Z386,Z1957,Z3434,Z386⟩,⟨(R Z780 u14 14),Z2265,Z3775,(R Z780 u14 14)⟩,⟨(R u7 Z1149 7),Z2594,(R Z3965 u14 14),(R u7 Z1149 7)⟩,⟨Z1623,(R (R Z2884 u52 52) u64 64),Z4122,Z1623⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1726,(R (R Z3104 u92 92) u122 122),Z4148⟩,⟨(R (R Z541 u67 67) u73 73),Z2055,Z3615,(R (R Z541 u67 67) u73 73)⟩,⟨(R u22 Z877 22),Z2368,Z3854,(R u22 Z877 22)⟩,⟨Z1217,Z2684,Z3995,Z1217⟩⟩,⟨⟨Z184,Z1818,Z3300,Z184⟩,⟨(R Z598 u92 92),(R Z2164 u122 122),Z3666,(R Z598 u92 92)⟩,⟨Z991,Z2450,Z3879,Z991⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R u62 Z2764 62),Z4067,(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1896 101),Z3333,(R u71 Z330 71)⟩,⟨(R u71 Z742 71),Z2251,Z3724,(R u71 Z742 71)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u121 Z2519 121),Z3948,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1583,Z2837,Z4103,Z1583⟩⟩,⟨⟨(R u90 Z478 90),(R u37 (R u7 Z1974 7) 37),Z3472,(R u90 Z478 90)⟩,⟨Z794,Z2269,Z3782,Z794⟩,⟨(R u71 Z1171 71),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3971 u14 14),(R u71 Z1171 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z2903,(R Z4130 u63 63),(R (R Z1630 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1750,Z3247,Z4153⟩,⟨(R Z569 u44 44),(R u121 Z2102 121),Z3619,(R Z569 u44 44)⟩,⟨(R u90 (R u66 Z910 66) 90),Z2382,Z3861,(R u90 (R u66 Z910 66) 90)⟩,⟨Z1228,Z2688,(R Z4051 u29 29),Z1228⟩⟩,⟨⟨Z247,(R (R Z1843 u44 44) u52 52),Z3310,Z247⟩,⟨Z690,Z2170,Z3691,Z690⟩,⟨(R Z996 u52 52),(R (R Z2460 u44 44) u64 64),(R Z3907 u29 29),(R Z996 u52 52)⟩,⟨Z1413,(R u62 (R u22 Z2771 22) 62),Z4072,Z1413⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1907 37),Z3380,(R u7 Z339 7)⟩,⟨(R u71 Z751 71),Z2256,Z3756,(R u71 Z751 71)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3953,(R (R u22 Z1100 22) u30 30)⟩,⟨Z1588,Z2855,Z4110,Z1588⟩⟩,⟨⟨(R u90 Z482 90),Z2011,Z3505,(R u90 Z482 90)⟩,⟨Z798,(R u101 Z2304 101),Z3789,Z798⟩,⟨Z1182,(R Z2641 u123 123),(R Z3975 u14 14),Z1182⟩,⟨Z1641,(R u121 Z2942 121),Z4134,Z1641⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z1657 u92 92),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4140⟩,⟨Z493,Z2030,Z3528,Z493⟩,⟨Z803,(R u62 Z2343 62),Z3824,Z803⟩,⟨(R u22 Z1196 22),Z2676,Z3984,(R u22 Z1196 22)⟩⟩,⟨⟨Z160,(R Z1759 u97 97),(R Z3262 u123 123),(R Z4161 u63 63)⟩,⟨Z577,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3654,Z577⟩,⟨(R Z942 u27 27),Z2418,Z3868,(R Z942 u27 27)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2694,(R Z4057 u29 29),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z1869,Z3318,(R u7 Z306 7)⟩,⟨Z704,Z2200,Z3713,Z704⟩,⟨(R Z1017 u92 92),Z2482,Z3927,(R Z1017 u92 92)⟩,⟨(R u90 Z1527 90),(R (R Z2805 u86 86) u126 126),Z4085,(R u90 Z1527 90)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1914 37),Z3390,(R u71 Z366 71)⟩,⟨Z776,Z2261,Z3762,Z776⟩,⟨(R u7 Z1143 7),(R Z2589 u122 122),(R Z3959 u63 63),(R u7 Z1143 7)⟩,⟨Z1606,(R (R Z2880 u52 52) u64 64),Z4116,Z1606⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1712,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4144⟩,⟨(R u91 Z525 91),Z2050,Z3610,(R u91 Z525 91)⟩,⟨Z864,Z2359,Z3829,Z864⟩,⟨Z1202,Z2680,Z3991,Z1202⟩⟩,⟨⟨(R u66 Z181 66),(R (R Z1813 u67 67) u97 97),Z3297,(R u66 Z181 66)⟩,⟨(R Z595 u92 92),Z2145,Z3661,(R Z595 u92 92)⟩,⟨(R (R Z966 u67 67) u81 81),Z2432,Z3876,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2742 101),(R Z4061 u29 29),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1889 101),Z3327,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z725 7),(R Z2220 u123 123),Z3719,(R u7 Z725 7)⟩,⟨(R Z1022 u92 92),Z2486,(R Z3944 u29 29),(R Z1022 u92 92)⟩,⟨Z1553,(R (R Z2832 u53 53) u63 63),Z4095,Z1553⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R u7 Z1962 7) 37),Z3437,(R u1 Z389 1)⟩,⟨Z787,Z2266,Z3776,Z787⟩,⟨(R u71 Z1161 71),Z2613,(R Z3966 u14 14),(R u71 Z1161 71)⟩,⟨(R Z1627 u30 30),(R (R Z2885 u52 52) u64 64),Z4124,(R Z1627 u30 30)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1729,(R u62 (R u61 Z3166 61) 62),Z4149⟩,⟨Z546,Z2057,Z3616,Z546⟩,⟨(R u90 (R u66 Z904 66) 90),Z2370,Z3858,(R u90 (R u66 Z904 66) 90)⟩,⟨Z1225,Z2685,Z3996,Z1225⟩⟩,⟨⟨Z185,Z1822,Z3307,Z185⟩,⟨Z628,(R Z2167 u122 122),Z3668,Z628⟩,⟨(R Z992 u52 52),(R (R Z2456 u44 44) u64 64),Z3881,(R Z992 u52 52)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u22 Z2766 22),Z4068,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u101 Z1901 101),Z3337,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z746 71),Z2252,Z3745,(R u71 Z746 71)⟩,⟨(R u22 Z1080 22),(R u121 Z2525 121),Z3949,(R u22 Z1080 22)⟩,⟨(R u91 Z1584 91),Z2841,Z4105,(R u91 Z1584 91)⟩⟩,⟨⟨Z479,(R u101 (R u71 Z1997 71) 101),Z3477,Z479⟩,⟨Z795,Z2270,Z3783,Z795⟩,⟨(R u71 Z1172 71),(R (R Z2619 u52 52) u59 59),(R Z3972 u14 14),(R u71 Z1172 71)⟩,⟨(R (R Z1632 u30 30) u64 64),Z2906,(R Z4131 u63 63),(R (R Z1632 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u66 Z1751 66),Z3257,Z4154⟩,⟨(R Z570 u44 44),(R (R Z2112 u73 73) u97 97),Z3620,(R Z570 u44 44)⟩,⟨Z917,Z2389,Z3862,Z917⟩,⟨(R Z1232 u86 86),Z2690,(R Z4053 u29 29),(R Z1232 u86 86)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R (R Z1844 u44 44) u52 52),(R Z3311 u126 126),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,⟨Z692,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3707,Z692⟩,⟨Z999,(R (R Z2461 u44 44) u64 64),Z3911,Z999⟩,⟨Z1414,(R u62 (R u22 Z2773 22) 62),Z4073,Z1414⟩⟩,⟨⟨(R u7 Z342 7),(R u37 Z1909 37),Z3382,(R u7 Z342 7)⟩,⟨Z758,Z2257,Z3758,Z758⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3954,(R (R u22 Z1101 22) u30 30)⟩,⟨(R u91 Z1592 91),Z2856,Z4111,(R u91 Z1592 91)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z2023,Z3509,(R u90 (R u66 Z483 66) 90)⟩,⟨Z799,(R u101 Z2317 101),Z3791,Z799⟩,⟨(R u22 Z1184 22),(R Z2644 u123 123),(R Z3976 u14 14),(R u22 Z1184 22)⟩,⟨Z1647,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4135,Z1647⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z1658 u92 92),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4141⟩,⟨Z497,Z2031,Z3530,Z497⟩,⟨Z804,(R u62 Z2346 62),Z3826,Z804⟩,⟨(R u22 Z1197 22),Z2677,Z3987,(R u22 Z1197 22)⟩⟩,⟨⟨Z161,Z1765,(R (R Z3263 u123 123) u125 125),Z4162⟩,⟨Z579,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3656,Z579⟩,⟨(R u91 Z948 91),Z2420,Z3873,(R u91 Z948 91)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2696,(R Z4058 u29 29),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 Z311 7),Z1870,Z3321,(R u7 Z311 7)⟩,⟨(R u7 Z713 7),Z2203,Z3715,(R u7 Z713 7)⟩,⟨(R Z1018 u92 92),Z2483,(R Z3937 u63 63),(R Z1018 u92 92)⟩,⟨(R u90 Z1532 90),Z2806,Z4087,(R u90 Z1532 90)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1937 101),Z3425,(R u71 Z368 71)⟩,⟨Z777,Z2262,Z3763,Z777⟩,⟨(R u7 Z1146 7),(R Z2591 u122 122),(R Z3960 u14 14),(R u7 Z1146 7)⟩,⟨Z1612,(R (R Z2881 u52 52) u64 64),Z4118,Z1612⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1723,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4146 u63 63)⟩,⟨(R u91 Z529 91),Z2051,Z3613,(R u91 Z529 91)⟩,⟨(R u22 Z865 22),Z2362,Z3830,(R u22 Z865 22)⟩,⟨Z1213,Z2681,Z3993,Z1213⟩⟩,⟨⟨(R u66 Z182 66),(R (R Z1814 u67 67) u97 97),Z3298,(R u66 Z182 66)⟩,⟨(R Z596 u92 92),Z2154,Z3663,(R Z596 u92 92)⟩,⟨Z970,Z2435,Z3877,Z970⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R Z2748 u125 125),(R Z4062 u29 29),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1892 101),Z3328,(R u71 Z320 71)⟩,⟨(R u71 Z736 71),(R Z2221 u123 123),Z3721,(R u71 Z736 71)⟩,⟨Z1023,Z2487,Z3945,Z1023⟩,⟨(R (R (R Z1579 u27 27) u29 29) u63 63),Z2833,Z4097,(R (R (R Z1579 u27 27) u29 29) u63 63)⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1971 7) 37),Z3439,Z440⟩,⟨Z788,Z2267,Z3778,Z788⟩,⟨(R u71 Z1163 71),(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3968 u14 14),(R u71 Z1163 71)⟩,⟨(R (R Z1628 u30 30) u64 64),Z2892,Z4126,(R (R Z1628 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1734 u2 2),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4150⟩,⟨Z549,(R u121 Z2093 121),Z3617,Z549⟩,⟨(R u90 Z905 90),Z2373,Z3859,(R u90 Z905 90)⟩,⟨Z1226,Z2686,(R Z3998 u63 63),Z1226⟩⟩,⟨⟨Z186,(R (R Z1839 u44 44) u52 52),Z3308,Z186⟩,⟨(R (R Z647 u69 69) u73 73),(R Z2168 u122 122),Z3670,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z993 u52 52),(R (R Z2458 u44 44) u64 64),Z3895,(R Z993 u52 52)⟩,⟨Z1411,(R u62 Z2767 62),Z4070,Z1411⟩⟩,⟨⟨Z334,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3339,Z334⟩,⟨(R u71 Z748 71),Z2254,Z3746,(R u71 Z748 71)⟩,⟨(R u22 Z1089 22),Z2541,Z3951,(R u22 Z1089 22)⟩,⟨(R u91 Z1585 91),Z2843,Z4108,(R u91 Z1585 91)⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),(R u101 (R u71 Z1999 71) 101),Z3500,(R u90 (R u66 Z480 66) 90)⟩,⟨Z796,Z2271,Z3784,Z796⟩,⟨(R u71 Z1174 71),Z2627,(R Z3973 u14 14),(R u71 Z1174 71)⟩,⟨Z1634,Z2909,Z4132,Z1634⟩⟩⟩,⟨⟨⟨Z141,Z1752,(R (R Z3258 u123 123) u125 125),(R Z4157 u63 63)⟩,⟨(R Z571 u44 44),Z2117,Z3635,(R Z571 u44 44)⟩,⟨Z921,(R (R Z2406 u45 45) u63 63),Z3863,Z921⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2691,(R Z4054 u29 29),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u66 Z284 66),Z1854,(R Z3312 u126 126),(R u66 Z284 66)⟩,⟨Z694,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3708,Z694⟩,⟨Z1000,Z2462,Z3921,Z1000⟩,⟨(R (R Z1495 u89 89) u125 125),Z2780,Z4074,(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 Z1910 37),Z3384,(R u7 Z343 7)⟩,⟨Z764,Z2258,Z3759,Z764⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z2567 u52 52) u58 58),Z3955,(R (R u22 Z1102 22) u30 30)⟩,⟨Z1594,Z2859,(R Z4113 u63 63),Z1594⟩⟩,⟨⟨(R u66 Z484 66),Z2025,Z3510,(R u66 Z484 66)⟩,⟨Z800,(R u101 Z2320 101),Z3792,Z800⟩,⟨Z1191,(R Z2645 u123 123),(R Z3977 u14 14),Z1191⟩,⟨(R Z1653 u92 92),Z3052,Z4136,(R Z1653 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4142⟩,⟨Z500,Z2033,Z3534,Z500⟩,⟨Z809,(R (R Z2351 u14 14) u45 45),Z3827,Z809⟩,⟨Z1199,Z2678,Z3988,Z1199⟩⟩,⟨⟨(R u66 Z179 66),Z1773,Z3295,(R Z4164 u63 63)⟩,⟨Z581,(R (R Z2143 u44 44) u58 58),Z3658,Z581⟩,⟨(R u91 Z952 91),Z2427,Z3874,(R u91 Z952 91)⟩,⟨(R u91 Z1384 91),(R u101 Z2729 101),(R Z4059 u29 29),(R u91 Z1384 91)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1873 37),Z3322,(R u7 Z315 7)⟩,⟨(R u7 Z722 7),Z2205,Z3716,(R u7 Z722 7)⟩,⟨(R Z1020 u92 92),Z2484,(R Z3939 u14 14),(R Z1020 u92 92)⟩,⟨(R u90 Z1538 90),Z2813,Z4089,(R u90 Z1538 90)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1939 101),Z3432,(R u71 Z369 71)⟩,⟨Z778,Z2263,Z3764,Z778⟩,⟨(R u7 Z1148 7),(R Z2592 u122 122),(R (R Z3964 u14 14) u29 29),(R u7 Z1148 7)⟩,⟨Z1614,(R Z2883 u64 64),Z4120,Z1614⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1724,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4147⟩,⟨(R u91 Z538 91),Z2054,Z3614,(R u91 Z538 91)⟩,⟨(R u22 Z871 22),Z2366,Z3832,(R u22 Z871 22)⟩,⟨Z1215,Z2682,Z3994,Z1215⟩⟩,⟨⟨(R u66 Z183 66),(R (R Z1817 u67 67) u97 97),Z3299,(R u66 Z183 66)⟩,⟨(R Z597 u92 92),Z2161,Z3665,(R Z597 u92 92)⟩,⟨Z973,Z2437,Z3878,Z973⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2753,(R (R Z4064 u29 29) u63 63),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1895 101),Z3331,(R u71 Z321 71)⟩,⟨(R u71 Z739 71),Z2250,Z3722,(R u71 Z739 71)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u121 Z2516 121),Z3946,(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R u91 Z1580 91),Z2834,(R Z4101 u63 63),(R u91 Z1580 91)⟩⟩,⟨⟨Z444,(R u37 (R u7 Z1973 7) 37),Z3469,Z444⟩,⟨Z790,Z2268,Z3780,Z790⟩,⟨(R u71 Z1167 71),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3969 u14 14),(R u71 Z1167 71)⟩,⟨(R (R Z1629 u30 30) u64 64),Z2902,Z4127,(R (R Z1629 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1735 u2 2),Z3246,(R Z4152 u63 63)⟩,⟨Z557,(R u121 Z2096 121),Z3618,Z557⟩,⟨(R u66 Z906 66),(R Z2376 u126 126),Z3860,(R u66 Z906 66)⟩,⟨Z1227,Z2687,(R Z4050 u29 29),Z1227⟩⟩,⟨⟨Z187,(R (R Z1842 u44 44) u52 52),Z3309,Z187⟩,⟨(R (R Z651 u69 69) u73 73),(R Z2169 u122 122),Z3689,(R (R Z651 u69 69) u73 73)⟩,⟨(R Z995 u52 52),(R Z2459 u64 64),(R Z3897 u14 14),(R Z995 u52 52)⟩,⟨Z1412,(R u62 (R u22 Z2768 22) 62),Z4071,Z1412⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z1906 37),Z3372,(R u7 Z338 7)⟩,⟨(R u71 Z749 71),Z2255,Z3752,(R u71 Z749 71)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3952,(R (R u22 Z1098 22) u30 30)⟩,⟨(R u91 Z1586 91),Z2850,Z4109,(R u91 Z1586 91)⟩⟩,⟨⟨(R u66 Z481 66),(R u101 (R u71 Z2000 71) 101),Z3501,(R u66 Z481 66)⟩,⟨Z797,Z2274,Z3786,Z797⟩,⟨(R u71 Z1175 71),Z2630,(R Z3974 u14 14),(R u71 Z1175 71)⟩,⟨Z1636,Z2910,Z4133,Z1636⟩⟩⟩,⟨⟨⟨Z158,(R u66 Z1753 66),(R (R Z3259 u123 123) u125 125),Z4158⟩,⟨(R Z572 u44 44),Z2135,Z3652,(R Z572 u44 44)⟩,⟨Z924,Z2411,Z3864,Z924⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2692,(R Z4055 u29 29),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨Z288,Z1858,(R Z3314 u126 126),Z288⟩,⟨Z697,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3710,Z697⟩,⟨Z1002,Z2463,Z3923,Z1002⟩,⟨(R (R Z1496 u89 89) u125 125),Z2791,Z4075,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1911 37),Z3385,(R u7 Z344 7)⟩,⟨Z768,Z2259,Z3760,Z768⟩,⟨Z1129,Z2568,Z3956,Z1129⟩,⟨(R u91 Z1597 91),Z2862,Z4114,(R u91 Z1597 91)⟩⟩,⟨⟨(R u90 Z485 90),Z2028,Z3514,(R u90 Z485 90)⟩,⟨Z801,Z2329,Z3820,Z801⟩,⟨(R u22 Z1193 22),Z2674,(R (R Z3979 u14 14) u63 63),(R u22 Z1193 22)⟩,⟨(R Z1654 u92 92),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4137,(R Z1654 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2462697 ok2462697)
