import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2271736 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13422755912) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 680005) (lf 17114718431)) (node (lf 647215) (lf 132504104607913) (lf 140202699612319) (lf 3350935)) (node (lf 120409073885339) (lf 1144019870952046750) (lf 7047028777) (lf 15436144742)) (node (lf 2751766563) (lf 876635) (lf 62129856946257) (lf 123156845821996))) (node (node (node (lf 11074117765) (lf 131955757547606) (lf 11074117765) (lf 11074117765)) (lf 8707655931444491223180) (lf 122060220711062) (lf 3227907)) (node (lf 5435957257) (lf 64874877435942) (lf 123709622460577) (lf 3277149)) (node (lf 2214846487) (lf 565315) (lf 7449960547) (lf 1245263)) (node (lf 30239321546787) (lf 6241755205) (lf 9445818464107210014896) (lf 12214796342))) (node (node (lf 1188989885118226438) (lf 16040452263) (lf 14967070875) (lf 3293455)) (node (lf 10403111059) (lf 105565532782744) (lf 59380608024612) (lf 3187075)) (node (lf 1297071879269629968) (lf 98530627489893313900199942) (lf 132507057873069) (lf 1278031)) (node (lf 127005875298467) (lf 778319) (lf 8523817079) (lf 109964048269376))) (node (node (lf 95117487743109) (lf 62126769446929) (lf 69825498701915) (lf 3227943)) (node (lf 101715094462601) (lf 12953542831) (lf 1908841) (lf 12885426183)) (node (lf 123708011454617) (lf 119311039013063) (lf 110620845065368920025317422) (lf 13892911144)) (node (lf 101716168319113) (lf 101553901283135817486237712) (lf 2105581) (lf 15033172035)))) (node (node (node (node (lf 1204357) (lf 15033172047) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 52232641372183) (lf 17249067201)) (node (lf 1433745) (lf 450611) (lf 9371950412022486253726) (lf 3342663)) (node (lf 981886983952621714) (lf 35738221944865) (lf 66527500509225) (lf 1106040)) (node (lf 3020234789) (lf 1794253) (lf 62129722499121) (lf 139649520484396))) (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 123709622395033) (lf 3293443)) (node (lf 2951695242168969035784) (lf 531454995955236886) (lf 9445746397716005126304) (lf 3318163)) (node (lf 10805829783) (lf 1614019) (lf 16040943787) (lf 15436284006)) (node (lf 56628540153895) (lf 14832771277) (lf 9445818463007429755056) (lf 13087752250))) (node (node (lf 92919001325701) (lf 35737416622125) (lf 6510321741) (lf 3227927)) (node (lf 1252030385236402182) (lf 549472143847866410) (lf 61029808136231) (lf 1245191)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 132507057627309) (lf 15436316774)) (node (lf 1384489) (lf 1827023) (lf 8523800679) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 106114751783085) (lf 69825498701855) (lf 3195179)) (node (lf 828750302635278472) (lf 12953510047) (lf 7047274537) (lf 1105987)) (node (lf 2617548835) (lf 128107668906181) (lf 140203907735787) (lf 131952670539816)) (node (lf 6789194545579406164104) (lf 132505178579089) (lf 17181802716) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 16107044943) (lf 1335431) (lf 1335431)) (lf 26941055131685) (lf 531476438915268630) (lf 17248952513)) (node (lf 1695903) (lf 3691405347) (lf 53332555735073) (lf 3260747)) (node (lf 87971467575436) (lf 4362469408) (lf 132506789159081) (lf 11275534376)) (node (lf 95119098552483) (lf 1794243) (lf 508966138500743216) (lf 13087719478))) (node (node (node (lf 581639) (lf 15436021862) (lf 581639) (lf 581639)) (lf 7449468971) (lf 123159866572952) (lf 3211529)) (node (lf 14026940557) (lf 101167352037526) (lf 876643) (lf 3244397)) (node (lf 1302683) (lf 5167980613) (lf 62129722712109) (lf 11275567144)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 974899) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 35737416605737) (lf 14832853149) (lf 3244315)) (node (lf 100615985504407) (lf 12550758555) (lf 4353927054535982366758) (lf 11274616839)) (node (lf 88521223381137) (lf 44535120453701) (lf 62129856929895) (lf 94569274638376)) (node (lf 468396903785332744) (lf 62127843418185) (lf 7986798647) (lf 139650862661696))) (node (node (lf 918828891648401540) (lf 132504104607919) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 7969822190145161576584) (lf 12550856879) (lf 66527500755017) (lf 1695751)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 140203773485287) (lf 102266124582956)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 69827176611950) (lf 17046683715)))) (node (node (node (node (lf 873787397950718084) (lf 17046683727) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304007577765) (lf 999917878962077846) (lf 3162371)) (node (lf 2214731789) (lf 499749) (lf 53332488618016) (lf 3211601)) (node (lf 120956816408716) (lf 17248559281) (lf 131957033337000) (lf 12886147136)) (node (lf 94569074278532) (lf 1679437) (lf 132507057856721) (lf 117659958689846))) (node (node (node (lf 1630343) (lf 17046683768) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 6376087579) (lf 3162383)) (node (lf 11879587985) (lf 106115288604825) (lf 7315677253) (lf 3285391)) (node (lf 1826975) (lf 112163609419970) (lf 62129722466349) (lf 12886179904)) (node (lf 127004935774371) (lf 15906480269) (lf 811091) (lf 12483231802))) (node (node (lf 7379454313395251101828) (lf 62126769446957) (lf 14832738461) (lf 3244321)) (node (lf 118209782145171) (lf 4094124077) (lf 1071984270166769830) (lf 12214255623)) (node (lf 123705863938193) (lf 468414498119122952) (lf 62129856897071) (lf 11274838056)) (node (lf 128104447402149) (lf 53331750363153) (lf 8523833403) (lf 1597519))) (node (node (lf 647185) (lf 106114751766673) (lf 140202833862871) (lf 3244349)) (node (lf 87421711769747) (lf 17114292383) (lf 7584161865) (lf 14362402902)) (node (lf 93469629776035) (lf 647245) (lf 9372026984762365821102) (lf 109962706092076)) (node (lf 10994736874783114616866) (lf 8855446076609906966672) (lf 572024230805094494) (lf 117661166649416))))) (node (node (node (node (node (lf 548899) (lf 139651399532616) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 761925) (lf 140754603065566)) (node (lf 9961593105864873607174) (lf 132503030800529) (lf 8265145767599913156766) (lf 3211591)) (node (lf 120409073868947) (lf 1144019870683611294) (lf 66528037642313) (lf 16107044871)) (node (lf 3020202019) (lf 12175328519692063703106) (lf 62129856946225) (lf 126455380754476))) (node (node (node (lf 13221601413) (lf 14362280022) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907596) (lf 123709622509769) (lf 3252619)) (node (lf 3288604689) (lf 64874877435926) (lf 9445746397716005191888) (lf 3162463)) (node (lf 6375612447) (lf 581699) (lf 7449960491) (lf 1695896)) (node (lf 56627600613411) (lf 7315497029) (lf 8892402629997261095088) (lf 139650191573046))) (node (node (lf 1188989886728839174) (lf 1958063) (lf 122060556427418) (lf 3326223)) (node (lf 10335994003) (lf 1531963) (lf 57181181870116) (lf 3195259)) (node (lf 1297089471455674384) (lf 98531217785703672605851654) (lf 15906726061) (lf 1695900)) (node (lf 6715398561535624495238) (lf 909391) (lf 8121147495) (lf 12885549120))) (node (node (lf 95118293082253) (lf 91880723694654925561987088) (lf 53332690034719) (lf 3260711)) (node (lf 119307280507017) (lf 12953542815) (lf 7584161895) (lf 12886007872)) (node (lf 123708011454609) (lf 114912455614601) (lf 110621361578709332567638062) (lf 117659019165736)) (node (lf 128105521160357) (lf 132505178579145) (lf 2105565) (lf 15033983072)))) (node (node (node (node (lf 1335429) (lf 15034081376) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 531476438915366982) (lf 141304358904033)) (node (lf 1695889) (lf 483379) (lf 1843297) (lf 3162443)) (node (lf 121506840682651) (lf 4362567728) (lf 132506789404873) (lf 17046683655)) (node (lf 3020234789) (lf 1925325) (lf 508967238281003088) (lf 102266795671606))) (node (node (node (lf 73735) (lf 15033368672) (lf 73735) (lf 73735)) (lf 3288719403) (lf 123159866687688) (lf 3326211)) (node (lf 9731940489) (lf 12416639143) (lf 9445746397715736690848) (lf 3342687)) (node (lf 1319071) (lf 1630403) (lf 130857723322538) (lf 16107372656)) (node (lf 30239724199971) (lf 15906513101) (lf 1007735) (lf 109963645616186))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 1567305453124927564) (lf 3277079)) (node (lf 1252047977422446598) (lf 549472143847866394) (lf 4353927054535982596166) (lf 1245319)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 15906480301) (lf 16107405424)) (node (lf 26940786663461) (lf 1958095) (lf 8523800663) (lf 126456722931776))) (node (node (lf 112710479093893) (lf 132503030849709) (lf 69825364451415) (lf 3244331)) (node (lf 972865490711134344) (lf 17114341559) (lf 66528037642343) (lf 1597575)) (node (lf 2885984291) (lf 128107668971721) (lf 140203907735783) (lf 11275272232)) (node (lf 8560118009301034123428) (lf 132506252353737) (lf 2089087) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 16107823216) (lf 1335443) (lf 1335443)) (lf 59927477723179) (lf 122610110881991) (lf 17248821441)) (node (lf 1695919) (lf 3959840803) (lf 53332622934096) (lf 3293515)) (node (lf 990879889489084556) (lf 35738154827808) (lf 131957033582792) (lf 11543969836)) (node (lf 95119098552453) (lf 1925315) (lf 132507192107241) (lf 109963377180726))) (node (node (node (lf 1122439) (lf 139653412798566) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 1794139) (lf 3227913)) (node (lf 10805715081) (lf 106115288719529) (lf 811043) (lf 3342701)) (node (lf 14966579355) (lf 598085) (lf 7315742765) (lf 11544002604)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 1007715) (lf 123157785346106))) (node (node (lf 110512261177481) (lf 26941055115281) (lf 15101305037) (lf 3277083)) (node (lf 118208171548823) (lf 12550750362) (lf 131407143297191) (lf 11275395112)) (node (lf 106113677893785) (lf 468418346611163204) (lf 69826572574827) (lf 100066832859176)) (node (lf 468400752277372936) (lf 62128917192781) (lf 7986667575) (lf 13422362691))) (node (node (lf 918828892453707908) (lf 106114751766697) (lf 123710025195735) (lf 3244337)) (node (lf 972878685320454280) (lf 12550856863) (lf 66527500754985) (lf 1105999)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 131407411994799) (lf 105564659515436)) (node (lf 8560118009301034107016) (lf 8855446076609906966728) (lf 69827176611934) (lf 17047249022)))) (node (node (node (node (lf 9463472261) (lf 17047347326) (lf 9463472261) (lf 9463472261)) (lf 130303739076749) (lf 122060287959190) (lf 3187075)) (node (lf 5435957261) (lf 4026941476) (lf 123710025212121) (lf 3244369)) (node (lf 120957017759884) (lf 17248559265) (lf 1925227) (lf 1245251)) (node (lf 94569275629700) (lf 5436448837) (lf 132507057660081) (lf 123157516910646))) (node (node (lf 1122313) (lf 1433771) (lf 4501428942933745877018) (lf 3211535)) (node (lf 14027071633) (lf 105565532897448) (lf 6644342821) (lf 3309935)) (node (lf 1318945) (lf 112163408068740) (lf 7315497005) (lf 1278019)) (node (lf 100617059377319) (lf 1695823) (lf 811059) (lf 139650460008506))) (node (node (lf 1155085) (lf 35737416572945) (lf 1008927827197264028) (lf 3277089)) (node (lf 6715326495144419672198) (lf 4362575917) (lf 127558852591782) (lf 12214919222)) (node (lf 123708011454621) (lf 468418346611163144) (lf 69826572574767) (lf 13087604776)) (node (lf 128104984289447) (lf 62127843385361) (lf 8255266875) (lf 1695939))) (node (node (lf 253959) (lf 132504104607917) (lf 140202833862815) (lf 3277117)) (node (lf 102815008792731) (lf 17114259631) (lf 7584161833) (lf 15033171975)) (node (lf 1351717) (lf 745551) (lf 9372026984762097385646) (lf 11543371820)) (node (lf 10994736881380318609451) (lf 712787) (lf 141304358887647) (lf 123158724870216))))) (node (node (node (node (node (lf 141841429446662) (lf 14362001487) (lf 141841429446662) (lf 141841429446662)) (lf 129205167038635) (lf 6174687300) (lf 17249067249)) (node (lf 1187975) (lf 132504104607889) (lf 9371954918371161129118) (lf 3227975)) (node (lf 981871590655615122) (lf 1144016572148727966) (lf 66528037642281) (lf 16107233392)) (node (lf 3020202019) (lf 1695949) (lf 62129856913457) (lf 131952938975276))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 1062944631225090188) (lf 123709622509721) (lf 3260675)) (node (lf 5436088337) (lf 531454995955236886) (lf 8302034753247350751392) (lf 3211615)) (node (lf 2080595991) (lf 680003) (lf 16040960235) (lf 14362542166)) (node (lf 30239724216359) (lf 7315628109) (lf 9445818464107209818288) (lf 105565599039546))) (node (node (lf 84122371432581) (lf 1450033) (lf 1810525) (lf 3162391)) (node (lf 1237015) (lf 67624059232299) (lf 59380607778852) (lf 3219847)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 16175177933) (lf 14362574934)) (node (lf 8486285992611741450374) (lf 1712335) (lf 8121147479) (lf 13893107776))) (node (node (lf 112710479126669) (lf 91882494582086001678942224) (lf 69825498701911) (lf 3309863)) (node (lf 119309428072601) (lf 17114341563) (lf 8121032807) (lf 548871)) (node (lf 8265006124671624773776) (lf 128107668906183) (lf 110621361574202983892762670) (lf 123156577386536)) (node (lf 128105521225897) (lf 114912724066449) (lf 17248919773) (lf 15435874371)))) (node (node (node (node (lf 1597573) (lf 15435874383) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 531476438915366934) (lf 141304358904001)) (node (lf 1302663) (lf 417827) (lf 53332690051105) (lf 3195211)) (node (lf 121506572230797) (lf 4362567712) (lf 132506789404841) (lf 17046757502)) (node (lf 335909) (lf 1794255) (lf 508967238281003056) (lf 105565330604086))) (node (node (node (lf 188423) (lf 139653010145376) (lf 188423) (lf 188423)) (lf 3288719399) (lf 123159866687640) (lf 3350935)) (node (lf 10805715085) (lf 12416639127) (lf 9445746396616225063072) (lf 3178861)) (node (lf 14966595743) (lf 1613893) (lf 1941613) (lf 1245304)) (node (lf 56628540137507) (lf 14027432077) (lf 974947) (lf 12482895930))) (node (node (lf 110512261111941) (lf 62125695688745) (lf 15101305051) (lf 3326231)) (node (lf 100615582834835) (lf 4501275802401721630746) (lf 4353927054535982596134) (lf 1277959)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 1080994218401956012) (lf 1278072)) (node (lf 216195324652584968) (lf 1712209) (lf 8523800631) (lf 131954281152576))) (node (node (lf 112711552966797) (lf 106114751783081) (lf 69825364418591) (lf 3260715)) (node (lf 972878685320454294) (lf 17114341551) (lf 62129454243913) (lf 13422362631)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 132507192058031) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 123709085524113) (lf 69827243663455) (lf 983107)))) (node (node (node (node (lf 1597587) (lf 983119) (lf 1597587) (lf 1597587)) (lf 59927477755949) (lf 122609976533143) (lf 141303419248833)) (node (lf 927837191354318982) (lf 499763) (lf 53332622934048) (lf 3342667)) (node (lf 120957017759898) (lf 12953526433) (lf 131957033582760) (lf 12215058486)) (node (lf 94569275629730) (lf 1925339) (lf 132507192107217) (lf 12214460470))) (node (node (node (lf 1237127) (lf 16107110512) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 6376104027) (lf 3326217)) (node (lf 11879456905) (lf 106115288719513) (lf 7181492323) (lf 3211631)) (node (lf 1302679) (lf 630853) (lf 7584194637) (lf 12215091254)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 1007699) (lf 126456320278586))) (node (node (lf 110512261243017) (lf 62125695672361) (lf 123709890863261) (lf 3178785)) (node (lf 118209782161559) (lf 4362575931) (lf 130857454854342) (lf 11543085063)) (node (lf 123705863938201) (lf 360328107062231048) (lf 62129856929839) (lf 102265856147496)) (node (lf 468400752277356552) (lf 53331750395921) (lf 8523833451) (lf 13423370312))) (node (node (lf 253969) (lf 97318390276241) (lf 140202833862875) (lf 3260721)) (node (lf 1269787) (lf 17114292407) (lf 57731273269289) (lf 1695879)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 140203773452463) (lf 11543273516)) (node (lf 1400875) (lf 8265082710607389065360) (lf 69827176546398) (lf 13422420040)))) (node (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 792728653582860428) (lf 118761685827734) (lf 3195139)) (node (lf 2214731785) (lf 1499191) (lf 123710025212113) (lf 3342673)) (node (lf 1302559) (lf 1153027619828400288) (lf 7449976939) (lf 1597592)) (node (lf 1368103) (lf 6241787981) (lf 141303419314353) (lf 126456051843126))) (node (node (lf 40134926016521) (lf 16040452267) (lf 14967087323) (lf 3244303)) (node (lf 14027202705) (lf 105565532897432) (lf 7315431461) (lf 3342703)) (node (lf 53330676293663) (lf 1630279) (lf 13429734148749316948012) (lf 1597596)) (node (lf 127005338443943) (lf 663631) (lf 679987) (lf 12885450816))) (node (node (lf 147339658756109) (lf 62126769446953) (lf 1826911) (lf 3326241)) (node (lf 7896026205551422750854) (lf 1423172670715281452) (lf 1071984270166769830) (lf 12482723847)) (node (lf 106113677861009) (lf 468418346611146760) (lf 69826438324327) (lf 109962437656616)) (node (lf 101716168335497) (lf 62128917192721) (lf 8255135803) (lf 14362001475))) (node (node (lf 385055) (lf 132503030833297) (lf 140202699612375) (lf 3309885)) (node (lf 120407194837147) (lf 17114259615) (lf 8121032777) (lf 15033491552)) (node (lf 24741763391523) (lf 876623) (lf 9372022478413690945710) (lf 13892943916)) (node (lf 102816082665643) (lf 745555) (lf 17249067247) (lf 126457259802696))))) (node (node (node (node (node (lf 1106053) (lf 14362992726) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 1761367) (lf 17249067233)) (node (lf 1302673) (lf 8855301943827497287824) (lf 9371954918370892693662) (lf 3260743)) (node (lf 981886983952629915) (lf 1581121) (lf 62129453998121) (lf 983047)) (node (lf 303139) (lf 1679555) (lf 62129856716849) (lf 11543707692))) (node (node (node (lf 882795696314450053) (lf 126458870415456) (lf 882795696314450053) (lf 882795696314450053)) (lf 1062946280693858444) (lf 119311441666201) (lf 3285391)) (node (lf 5436219409) (lf 64874877337622) (lf 9445746397716005191840) (lf 3244383)) (node (lf 6375596055) (lf 811075) (lf 15906726059) (lf 15033630816)) (node (lf 56628003282983) (lf 14027432133) (lf 9445818464106941382832) (lf 12482797626))) (node (node (lf 92918464454789) (lf 26941189365801) (lf 6510321755) (lf 3211543)) (node (lf 47832447049751) (lf 270248416591036442) (lf 1892455) (lf 3277179)) (node (lf 106113677910173) (lf 127008023060679) (lf 16175177901) (lf 15033663584)) (node (lf 8486322024707295297670) (lf 1695943) (lf 8121147447) (lf 117660629778496))) (node (node (lf 112711552868493) (lf 97318524526761) (lf 53332690001951) (lf 3326247)) (node (lf 119309428007049) (lf 12953510063) (lf 7047274569) (lf 1597447)) (node (lf 1335331) (lf 128106595147913) (lf 132507192090855) (lf 126455112319016)) (node (lf 128105521160329) (lf 132506252353741) (lf 1941725) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 15436734566) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 531472590289027094) (lf 17248952545)) (node (lf 1433735) (lf 3959873587) (lf 53332689952801) (lf 3244363)) (node (lf 121506840682637) (lf 35738154827808) (lf 128108608430249) (lf 1278104)) (node (lf 368677) (lf 1925327) (lf 508967238012370992) (lf 12214362166))) (node (node (node (lf 319495) (lf 131956831289446) (lf 319495) (lf 319495)) (lf 7449485359) (lf 119311374549144) (lf 3178761)) (node (lf 11879456909) (lf 12282290327) (lf 843875) (lf 3195245)) (node (lf 10671579287) (lf 5167980613) (lf 7584194667) (lf 17046896766)) (node (lf 56628540203047) (lf 14832738501) (lf 974931) (lf 13893058618))) (node (node (lf 92919001391241) (lf 62126769446959) (lf 123709890977949) (lf 3195163)) (node (lf 118207768879251) (lf 549471593488007194) (lf 4353900032388126785574) (lf 1278087)) (node (lf 123708011454623) (lf 1646665) (lf 1957999) (lf 17046929534)) (node (lf 468400752277372964) (lf 53331750395977) (lf 7986798679) (lf 12885884992))) (node (node (lf 918820095555379332) (lf 132503030849705) (lf 105784551419033653416149022) (lf 3309867)) (node (lf 972878684850667656) (lf 17114341535) (lf 62129454243881) (lf 13422878792)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 140203907735727) (lf 100067101294636)) (node (lf 8560118005452542083208) (lf 132505178546321) (lf 572024230805094494) (lf 1597560)))) (node (node (node (node (lf 1597603) (lf 1695864) (lf 1597603) (lf 1597603)) (lf 3984766962290204639244) (lf 122060287959238) (lf 1157564758318907584)) (node (lf 1187857) (lf 417829) (lf 53332622835744) (lf 3178833)) (node (lf 990879889489084556) (lf 17248559289) (lf 128108541313192) (lf 12483493946)) (node (lf 92370051022980) (lf 1053962173398220994) (lf 132507192107185) (lf 13893025846))) (node (node (node (lf 1368199) (lf 139654083887216) (lf 1368199) (lf 1368199)) (lf 1450159) (lf 8255168603) (lf 3326221)) (node (lf 14026940553) (lf 101717107875993) (lf 6913024035) (lf 3244399)) (node (lf 14966579351) (lf 112713432342661) (lf 7584194605) (lf 12483526714)) (node (lf 100616656707747) (lf 14832738445) (lf 1007667) (lf 131953878499386))) (node (node (lf 6198790635083801870468) (lf 35737416605713) (lf 15101304989) (lf 3211553)) (node (lf 100615985488019) (lf 35738222026797) (lf 130857454854310) (lf 11543830572)) (node (lf 106113677893777) (lf 3837283095438648967176) (lf 69826572574823) (lf 105564391079976)) (node (lf 92919941079177) (lf 62128917192777) (lf 8523833435) (lf 1695811))) (node (node (lf 385041) (lf 132503030833321) (lf 123710025195679) (lf 3326257)) (node (lf 155037179559963) (lf 17114292399) (lf 8121098345) (lf 14362001415)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 13087637548)) (node (lf 32438613270563) (lf 8855378520966094717072) (lf 69826908110942) (lf 13893173320)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 1062946280693907620) (lf 999917878962077846) (lf 3219847)) (node (lf 3288473609) (lf 30239925518358) (lf 123709890961617) (lf 3195229)) (node (lf 2214846491) (lf 1597507) (lf 8255283307) (lf 13423018056)) (node (lf 25841275035683) (lf 7315529805) (lf 9445818464107210014928) (lf 131953610063926))) (node (node (lf 1188972292932182022) (lf 1433767) (lf 14832853147) (lf 3260687)) (node (lf 7674638256168252833928) (lf 101717040758936) (lf 59380608024644) (lf 3252619)) (node (lf 53330676293649) (lf 56630687899719) (lf 16175177963) (lf 13423050824)) (node (lf 127005875314855) (lf 647239) (lf 549504032302579762) (lf 13087801408))) (node (node (lf 86321394720901) (lf 62125695639569) (lf 53332690034775) (lf 3211559)) (node (lf 119307817394327) (lf 12953542839) (lf 130857387475110) (lf 12483354682)) (node (lf 123705863905425) (lf 128106595147973) (lf 69826438291503) (lf 11274936360)) (node (lf 101716705222821) (lf 101553310987325458780586000) (lf 13946306040904549089338) (lf 14362894422))) (node (node (lf 647199) (lf 106114751733905) (lf 122610245099679) (lf 3326269)) (node (lf 102814874558611) (lf 864793395251757214) (lf 8121032745) (lf 15435874311)) (node (lf 2751766563) (lf 876611) (lf 1974385) (lf 117659287601196)) (node (lf 129204361732267) (lf 6107619411) (lf 17249067231) (lf 131954818023496))))))
set_option maxRecDepth 524288 in
private def p2271736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d600288f50c8d27a61b887f68c3b187400249e7808e07a24f2c203043d278e1998352913b02e444e49e18b761302135c27d04d60252436c05110d9277e196840490b703dc002885b0ca11a361c185610d1a1b1435a46758cea1ae432d49dd884a106a4edc035006603a24ecc0d5083125fe3d7897e93af015407949d5831a1c424e9c9bf03a92746236846b10f1273e19989cd932e1012316c3830c5a19724e2c9c50105272e2498351081527262a784de938f020c0a089c58c721b0432a49c38112021c18241e783ce0dba20fc347083d270606289bf807603aa31fc6b90c7d26f620484ce93770ea41fc49b987ba097c2c749b782f614b4113493d8b8224f24dac19d136705ec0f649b1851224524d7c5c50b8e1e624d6c7b30f7611943d8486d87de21b24d5c06302210cee194833a935300d401986cf118a1b2a4d3c50b0ad6169a4d2c5690a8216924d1c2b9063926861448866933f0fec202499d826a030a4cdc0691333064c11249978b721004261499581aa03b2499c5c1126509b618e813504d9264e17482e701292646144886e931f263c28484f10ecd263e3ae84f30ff9263613f826c93170bec17e8094931303540784987809e02fa4c2c3cb078a169a4c1c3fb081d26061eb859092ff1b7c04a497d818a25ee22e841a92f314a410549778322080410e4975832206e44b9c20102f125c607f811492df06f42b684d692db0a0c02981f092d715ac28584d687ff0ffc22f840a92cf018c4b3496991b2238c4b3c1510235186636086190009259611682a092c708b42c64961837e257e02a81f08c671afc319495d867a102a4adc56b09a901be1db806e8d2b1a541c14959831a13ec0ea495787b20d6a44dc2b1047e226a4aac05506e5254e199893a92a30f5c1ae494f88ba10824a6c33f099d09a613c82690129252e131885190a2020a31dc63b0105252619f8947895e132a4a2c2510625250e03682249283152c493493f81b20ac249ec5c70f451a3e3478382927712bc25f493981aa107249bc33309f2131249ac19d039d248606089209267170c419493180da046a497c1530bd20ee408d492d850216a2495c5110b5124a62e185c7106623fc3d1469185ae0c2a313c3830c4e1a42493c06d044d24960d282a0924708e40bb820c924304bc084491f8b1e0d4c48ec54f067a137a48cc2d91231246e102822492330a2c4374875829a21d248bc0d5056124562e881a90541244e016802f0549244627481a9039d066e16d830a832b0654005819a921f15a4486c53f0b3d242e2b384d4921311cc20b490782760c32137c26f012924160df84da92070d1c26a4271850a09c404a490187de0252345c0d50835186e30d868b070523fe06a88ae91fb155c23285f491f70a2c16a829a91f312bc26048f7854206bc0d6886091eb1b1430e48f384c20f742c848f1869a143c1a448ef813e027418848ed8a3a148425f48eb8266110424248e987f610322fbc35901420d4a2fac5f70b5617d2473c5d9059123962d885b70be5238e03188d891c3054c0aa87c891bf09cc46448dd8b9a0a8a456c1611159236e13381e8918b10a446248d985e20bcc04a48d7847e07c246ac5570b15234e1a3842091a31a341c148cf8a1e1f2a466c78b05b21dba465c2f705f20252464c19103d1231e10082d2918b0554075462d8c5a1a5244fc2e1113d230e23285f291670b4c09588b29183099c04a48bf88ae055445ec3eb085212b245dc2db05aa1dc245cc511116922de17682ef012922d60f8817303e522ce11d8094911f09dc44748b18c961a1e35c8686915f0d1c20e48ad8c260c72455c12b063922a60db82b0914f12bc27284c2914b0064451c32906560dca450c2890541227e1718094913b08dc44dc12b012909b61368094913314dc2c8489783e607c40b98198912b0dd41b983a70675224e0b080ea912311142f4488f8a8e16a2446c34709b5222e323864f8d8a193a444c88904e609dc3e648898ee60a043c2488783f2197c334c6c50cd1221615c827303d1220e1f5837491030ae43e747a98f521b7c00c487f8c0e1f22336c6b90cd921f6213882290f70a042d346638d72198a322c6c10c8921e604183830c761b143464877825e030406d487582be0252439c5d1099a16ec15248718d12190e041862d0c8521be0c4829a90db018c05f486b831e0a6a434c283009e07c2433c18d05352166113822302ea083230fc6030ade1bbc3fb861f0f260bac17a82fd0f821eac04a828b05aa0a6c0bd8859031a063c3ae87790e7e0a0c423c063044d187e40086030ad61ff42e186ef0fee1f541a585690ade0a2430f87f90c47215c210461f851213942e184af0fee1f541fd82a3054216fc06381af035a187c29685e9108e1cfa310c6ad0a79187e37787f70fea1f4c37684bf066a001430e86210c3e188c31d868f0106025c04a82f90f56176c2ee838290cb12bc431c18b0981218600280830c3a1b1431d485f85160a243d582f50f252176002885b8c46188242cc547031e1de242bc0c505452156043808905fd214e00283830c421afc34748518c721b04338484f85a2088a426c15902920252425c50d037e07c2424c33308090e4e1c98018908f114422c8396908b06bc2ac84cc9087031c2338841881a16f4151483f89ee1394417483d89ee1e7a41dc2590615) (ReplayFast.packedGroup 6 0x1544265417d82fa06840e74aa580d2009a52dca4f14b62a8e29a86a295431ad42b24a998a9e14aa546c18d11f528163968a8d09fe1c5c54c85e90bb2170429687230e421b2438d89d5123213042628713132e12c419a854b0a8629fc2198017001a281254cc72f031a1c8c365891911f61c4c38c870f1532046a54fca1b0a8a1f3254ec5470a96204c00b800d002a006254dc5c511d12a6603188b6952f02bc18e4a8d951a1c5a549c18109812a363968a93151a1c6430987270b821844395850514c629742ec87210d921c6c387811501ea10ec4ea8a5f149e187442e863b0d1e097c29a8a2e952b0f742c74a2f8b2228bc1ee863a95272a342ec870f022a03d414582d505952a4612e82d506152a3639086c90e361cbc30486070c0a1c64393872b04ba2a3416a88fb14de0c4c547c17f0c3a04fc31d4a8d827a2a02532ca65051e1e3a545c44709292a263048613105921fe43f87d0950f2a1441b860f10592a16303860510512a0e1de83c30b1d2a0612e831094ff1a543158a7d85261f8a53dc3bd0782125a53cc8190c121f0a53bc3d30892124a350c6270d42112a53ac61d0cbd29ce3098611105129c61fe85be94df092c1854a6d94da1f4430287cc94db1824308883688770ff42238461087529ae2ec81270be529a609185f294cf0f0c1e085ee94cb0c9419385be94bf0a4c52f4a638bb2298623485f294bf060425989970b7d28be2c8858d07a628ba52ec5d90ab617c252dca4f098a0cd43514a558ec2295252cc54f09ad295e29a868e94ab003400b80150d811a7634e83e094a7155c2e485ee94a3125c2c385f4949f14bc25884c0949b163c24785f49497154c297858c8d3b193434e4a498c0e20aa523c31d05d209a250dc7c5143528060068a00948b0cb41e68370948712bc27484c094830f8430d8696947f1e5c00b800d002a1cf251ec5d9145928ee2ec8a2a94730ccc2614a378c5628d622384490d2928ce0bf88609463090c30143cf87b20f3c50f4a2f8aa61a8a516c5cb118528ae2e485570be128a631486850685289e2e881a909d2289625784ce940700345014a238a8e17a24fec00d13f9288629685e8943f11842348878943b1df43c28545141300345044a1b802e005400686e6943303d408a4a178a6e24da50ac0830d761582509c5430a5528461e98878941f117419e8418941b148c505c0050cde07e2504c015002e1afa445c0f71116032a348c2510d21281e4578800940b005438e4a03802e00543d44a01802e005436249ff8872216a4fec017002a1d6a4fdc3bf10e20d124fcc2590b2127de0c581d493eb173415049f38ae213524f8c4ff0ec904be3af875910c1030609780c101b924a6031821c91e315c429548d1840206440db8178914701441f780be8fe70a3442e47ef808e02fa3f5c279113d1f9e25885be8fc712cc2df47df831a1cc23edc28905451f6608183908fab07f410086af01291efe111821d0a82005c00681968f23109c45140198e0a00623bbc6fd0f211c76365871c8eb71c243bb473d8db61d6a373c6e30e791b3e37c86e68d8f1c0436346c58d9e1b12361c70d0d851b0636986c08d7f1b5c35f46b98dde1ae2375c3c711e10e5e37a83968d531bcc354468180521a02195c03906550c7e374831e869b0f1c1a64349878e0d221a5c3c706951abe37a86ae868b0efc1a24343877e0d0a1a0c3bf06810d16191834486870c8c1a1434186460d021cbc6eb072d005e00b8396801b00341cb4015802a0e5a00cc7eb00311e463f180188e3b1c7400c47778fde00623adc79100311cf63df80188dcf1f7c00c46c78fce0062362c73d00311b0e3f980188d831d6c00c46bf8eee006235cc7d500311abe3ed80188d531f6400c46818dce00621c8c39100310cae1958018863f0c7c00c4387870e0062194c329003118ae340862a8cff1a0433f46778d0219da333c6810ccd1976340865c8c9b1a0432646378d0218da31ac6810c690e0e354838281071aa404140058d520012312c6b90c49198635f86608c931afc32446858d7e1a1231ec6c50c791a8e36288d08c3b1b1430e469f8d8a1aba349c6c50d3d18e636086388c831b0435145df8d8e177a31ec6c30bbd0e0e34983828107190404146398c72020a314c63d0105001631480048c4b1894002462b8c56001247bc5cf11ed09b601a826c9087174c421468d87861a32451c5c112512256451889490cb13a4432492f88b224ba422c5d1108925b6288896c9237150c48d490f8c0a243a4f7c4e511f123c619588f091bb0a3c46e41b5805e06d20d8c02f0361032601680c8836700bc0d945638786158a1f0c3bd07c115861e185608acb0f0c2b24471878211c2237c3c108dd01060158040808700ac021403f805600fa1a2c03106890d0e0188342868300c41a043df877a0f7a065c02d019525be286896e93770f144dd40598066016202bc03300ad0fde1e283f687eb0f141fa43f9878a0fe21f9c3c507e5037601a80dc81b700d406d41c5806e07122bbc3cb0aed070e01b81c2838f00dc0e344858792121219cc329067115e61e585788af70f2c2bd448987921222241c3c90905121e1e48486869b0cac1a6434986560d222bec3cb0af90d2e195834a92f308f44bc48eb879223aa43bc03510ed27b62ab84af099925561a3895493d7192c31fc63f0105)) (q (ReplayFast.packedGroup 6 0xf0c5904a11877a2842598c3c1166121062e98840968300bc5a049d1878227425fcc5cb0bdd287e1e08a1e95d30f045744bd585662f5258fc00b163d24063028900957f1d0455f412f8da204ba44dcbb5113523fe21388fe964b0934592494989c62522493c549124d279e13a89e692a7139c4a9443b8bae10ea4fdc03113f5287654e8a1c9613142c5844a9d8a862a7243fca8910fd2fde3088a2294131df45044a038f5e280a4fec81713f91bae01c86ea869b00e41a6434b80720d2a5fac0f5021a0b3c0fa822297e7046c08a806901fe1b0a5f8c13f0c512e9640d800d17492b8e2148ae2954f0ff43158aa697df05dc0e24aa78d121a541a08aa697db13bc12e81ce97d708ec1814be9887a12225f3c10b11652f9625784e714712f8e2ee85be97c3081416944ed87ae13b41a94bdf87ae0d4a5d2c81b002e0054361420b8a8617a20bac2e105a605d410541038206004c1ca8ba505a52f7616982e10415279e0c989e697b710841b2841a97b306fc446c50f11192ba6232846115d12f5e28784d697ab2bd44c9434980720d225e9c4590bd12f4629b8ba2979f09fc02381f2944b139c5124bcd81b210825e5c3d9027e12625e4c0ff0231253627384af12992f1e2328a2d0b6a102a5e2c13505612f0e09c8420978303144c14bbf8a6e063c5d14bbd92b615ac1a484130c052eee30084209773017c0884bb78c0604e42414bb5806a00dc1584bb384ea011c0c981f2958b2b142074bb18b92157c2f84baf87620cea5d6c54f09b12eae3e382590efd2ea62ab85f4974f19dc34a4ba58476082a530c5cd14c218ea5d1c4af09c613024f6c5c913d915f6292857c974301540f94b9f80a607ca115c13f059205ac1158860973b135c1b284de9737159c26f4b9983820ac200fc01f06752e5e16a830c972b0024009819694031d0c5004b9384ba0c2a5c8c5c10be521ee308887a971f205c2a2853f13f91376287834709b92e3611d823f02f12e2e1e383c908412e260c48752970f0f2c1e4860293cb15044f24b8589ee0a244d082dd0cf219ec42e866d149e06842598171039e08ac0fd46b38a7a1ac435987f30cfe2e0e16e829a970306fc1584b7f833a07a25bec7a916f703341584ac189622b025bcc55709992dde13f8992915b0ae413988ac96eb14b44484901969e09c4176890096e714dc3b84b71856e03440784b6f856e212a094c0f3025203ba5b6c22f045a13325b5c50d12b52da63dc85c50b8e1ec43c58b67837e2d9615b891696c716ec4334b618c1e223a5afc29b0b76130a5adc18d16b52d760c3885c96b7063c1324b55831a13120a3c157028d2c262b3890292bb159c26b46df8f721b7c2e185c50b8e17043da87b10f161eec5ab87b70ad613843dc890309ae1eac0df85090ea91b7e27087b916aa13dc27e84e509fe1edc3d587b50eaa25bc45d87370a8e09dc36f85670b42240c26a860f0c0a1ec44d6833d16151b7e13b85470f5e1b7c42c8b5100da018c2f48a03012a181407e87bb08862d6c22e847f16121ec44ae84da96a31ebc2288b50924f09dc4934b5b8b6a0fec3d889030a9e17c25aacb5b16aa1d525adc4ff0f712d563d2873716b61ee43088b5496b71ee427b87b70502268c38b4147828e02525acc11502220edc0384901934e2d3c4804b5789ee1ee25aac4f70f6d2d4e04f80a10b21268e0a989a296a311645014b4f8ad604e43014b4d8142027424b4b4b81fa110a5a4c915035216ec2664b4785120a6a5a2c2770b412d0e0c3829a968306940d08860967f04dc06d4b3d854a133c062833d08392cee23c841696730cfc4c141cb85120c2c15081cb05352cde12d8b35827e0c4a599c13b01d12cc6233845f10f12cbe06282b095b3117456c4b2d93c20a6a595c15713252ca619987aa964f13ec0c681ce964b13bc591c5590b1d2c862ad855310f12c7e0c98069044e2c7610e852704192c6e276833f06b52c662718b178b922c562ab894693db138c4f649498b96155c4a44b138ad6137a588c3d7092d2c3e247858e961b0c442fa8a2d027a04fc2ad85530bae21e45178a11074a124a580c5d516012c2e1fd840a961306740df878b0b9a2c1e47282a0960b093c1884a578a5e295a581c557145617d42ea8a1e9603175c43c433186620d4a57fc0c508312bf62eb85ee94230f745084a43831a290a57dc3d70a0e163a57cc5370b192bde232849295eb055c13f831c95e7090c2bb4adb867e2b6a56ccad90c052bc609e830c95df192c0654aeb84722baa576c5cd0fb52bae0bb820a84df0a0c1374ae986822b9e342868e95cb06342614871899a132c0d3887106812b8e1f5837695c316dc2f84acf8a662b3a56fc20702f12b76148861c95b713d456d85bb12292b6e2e881a9099d2b662a784ca95af172c23285ee95ab12fc2dc84048a4314842df4ad3851e2452568c279108d2b3e2588862959b04840938494823f047c18646698cd21ad42b04acb846608bc0e7411f823e0b2a564c22f0d192b1e25884be924b0a3c4924ac58b72133a561c5690c052b0634784b310b92afe366873b10f12af6347868510f211b41a04abb851e0b3a55cc4b90b7d2ade1fe8404956b1a641f04ab3848a1632558c5530be12abe1de83c109252ab6192832108092aae09282ce9553244c36c46978d2e0f7a549c4b3152528165028710954f) (ReplayFast.packedGroup 6 0x24d4308852d078a0f2c2d3827b0efa062c62283c70796135249ac81703360e3454e87c509fe14b43be818b04a227bc407893517f930d60c681d083370e3454e8761102630dc40b819b0c221df42968605186a06fc0c78c4593de203a61ac09301220c0a0cdc77d10260f141e5819b0f8a0a042d3850d1869310e06a84208337204c40b877d0a5a066a4c2cc3f1035066e0c789ef101e14344c282450335310614489f4986f1df461b8812986b30d44074c3f8c0a2e1a61dc18f098130e626f880e986f30d4407850d17f930d640b852d1867063c4f74c3188b2114400b4c258c26056c22b84a892fb18245c34929848615ea463cbc505e202523dfc0c10022002c04a80fb16b10a9e3b484ff10690a7e15385b1053d08962c6861d149e2b2c55040c19252231c3df80c0843716ec2d682a0843325f42f940c18402004410d82230fd6030411282190f9d0896060883484330804008821b0446227408d82010436088c1128191048a05ec463845708b2005c10c852a949b2ab430e42198a9e1dac4158219149a20e254cc6190c5d293627d8287949a0c4210cc2f511e21e8448888308183231c3df80c10402004410d82230fd608940c8817b118e059c494889d046e1da440887030fd20a1c27f80b504320bd441b85c11866005c28d852b0a9e17c42d985d71183130426183a310a508663cf82bb0b8e2a6439540c18022086410088cb012e086c17c88c105a60bd417288c7041e0b0c3df8225044605ec122889d016a0aec06087530b8e1c4454cc0e912ef03143ed40c181821b843de8b850f19030606085c30b8e1e744788c3681830c4427b8a831866005c478852b0a9e17f42f4845712ee1e6c38a8afb01d203cc3c98427018125de0e789110fb61f9461d4219918e080410d821912ed1a5e22b811a84332a6461a8011118e080410d8245186208642bf81670d2e1fc438582d3113a08dc0988c25053a30cc00b852b0a9e15ec61c8311024230f647a80c898731414188858f0236115c416872f15f6123c4018a9b11fe209234bcc350a0a0914618817b1532075410c831111de04ec34b854f187130ee0908b409873086c10088c70a5630de61980168d2f2a0c52785c10b1a30042f88a4d0a6a16cc2eb84c306420ccc30d8696986b00444638201043609146188219032205ec0b3875f0eb21b443b684f70b8222745278c33002e14ac2a7858d0be214d42eb88529863231c100821b0f7e089254ccc310022231c100821b041e0b0c3e882d3026223043ab87bf0446091444e84f70b821ef43e1818d149e30cc00b8a990b1a17c429a85b70bae0a6c313867b05b930ce22c811a98630044463820104361fac4bbc7bf04452306008897704ea2302617c223043a14b40bd84c0985b06343b44c2b8262227411b8095016a03ac07982ad018124a610082d30262086c00888c704d624a42a44c298eca0974414421b84020044463806d00c6005c44f88cb05a604c446c8303171a090c10d852a92530804008819112520b4c5c6813101291efe2a58543002d152611185490f7d309611b8c24984f13a427d882e984b1fac1814c23800e004435c48c78202231a087c61d0cbe06d2032c79700ca055c36d889f021d2f7657484ca821f2f740878bf6982f169c1d585a080cb043c5fb80650f460b945eec78b0ede063c60b406597ba043c08d8065022a17ac3088c1b147e04044e14c21840e0b4a60fc101022d2f76087811b17ba0ee43088bd297bb043c08a80f502361b6c3cb8071116e227c3d1878b17ba30762ec828b0595306e29f85e8982701a411346b381061aea087c10f02a61c52087c61108ae11646098451147e043c0bd818d031e1d4c3b78281043e2b4429485a50b4214441fa410f8f42184408784570f36114422c8a3f0a36111436d87970f2a1b6438a86b30f16233413d89a30ea613fc4cb8405066a0ccc3c9886d116e1e8c49e8c198bb217cc2308a7e8d6711143d087150c22114422c8a3f18261b6c3cb889f050a268c3a985bd09fe273c3c945bd91460fbc08685a50a520b4a087c4570f36114422c8a3f0a36304c30884450f2a1b643c78c190f46043c3b7818f053616f414684050c560cd434a846111c9043e3d084511826116451f851b0db61e5c13d86b3028e043c0ff82228d6709ec10786110afe0c1c36c878f063a1c5415c8753031a2d8c27f829b0986130414583350d65306636d87970ad20bb4301852b028e07d409c82e5116e09c43c585a5051602c408880f5058d305e466828b0535304e1da8c12982b078c2d04c0f8a8e089a606c1fd04392f765ee8c0d0a8e2332606cbdd0c22002436d87970bd22f4c2288a3f119a09ec034822303fe051c0888be7826204225eec61100161b6c3cb8c0d17ba17a45e98be7181e30525f3c15717cd305636d8797113e017c38a80451346228c0ca8339004d2f762a2853f147e04045ee4c1388a2304629f8a3e981f0b8c1384c0d8c22151c13d8bf700d22f4c2288223040a28fa605c17f10b9302631a8688980f11e421284a6938b27140a14c0591ca24524b9c19112e52fae169813917d529660ce8a588a8308142a085670a55300e0808442980313dc2c74bff8572013c0744abd86462af2574c32315d12ff61e383cb09b12c362328b0c94ff0c8453f4abd87822af21e7c3c1079d2fee2e58bc69643))) (q (q (ReplayFast.packedGroup 6 0x6c5bb480b80362f52403c01b1655051e00d81468fef006c480426f803609ba3f5c01b148d003600d800c802b006c00a4269803609a23ebc01b0fd5005e00d80168f8b006c4c947af803622723cbc01b13151df600d88ca84db006c136426b803609aa3a1c01b11351c8e00d896884e3006c13846f58036238a378c01b10e91abe00d88b28c9f006c45b44ed8036236221fc01b113d025600d80948797006c42643c78222046c21f8108878b23ac20d43bb816e02f40f8439d8b5a17a429684fb09810e16059805683f70cf41ac419b8c2e17a2048c495073a125a02cc1fb02e1006e40b801b00b21c8a00dc01b102d022e19f84ec80370244403801b0116316c3cb408b8336022c3e2830b049e09844308b4680370244403801b078e0f1414c82950e460e1419683330fee109c02a836e870b006c1e383cb114e203c26f819d037e0a843cb409181221ebc04587c503361f5c37883bb07f61d0c3278405088a20ec3be84f7070a0a6452784c3098a16cc259852d074a18ac42e85e90d1e28d421a880b0be6181c40d4385888a006c185830d048a04ec1c2811b00d21abc37a89750a5a24ec407483b85b620ea327c08b0f8a066c327830b061a0984127832d0e46006c3eb86f1078e0eec1e283330fee01541b78429101604f431d86290c3a1fcc5a1464f865a1d0c39180910f5e006c0cd83c7078a0a54327879705ea206c19987f700aa0dc41b7850f0852203c47e880a8c9f022c3e282a3018e0314196801b03361f5c37883c707760f1419987f700aa0dc4462850f1016203c47b83c9827e098418842c7827e0984189409181161f1416a88fb05161d0c1e283c906160c3409d80911016115c25481150c0e03d440d80938bb20b2a048c19b049e09843eb86f1077604f431d822b0c9e18742ee80f702d60b1a045c08b0036066c1e3809301220f2c2f589710f5e0c1451d880f037e137a4b8c971100e0b7c3cb87db018a2e2a4b8c97107920f14612897c92e3066c1e383cb101628f447e87af101e0b7c3cb8c4511411d8633f82dc871f18ac34440598b8a171c40380590f2d006e00d8760871b0cfc205438582760e341c78385088a25c450048618fae1bc41dd830d0fb62284090862382d22182252c0690231006e40b862300361e5c0cd84a507961f5c37883c7031a2e1412a8bbf164e31144074c3f82fa16440ea861907ae0f74317804092fb0e3c1c683851401188e00d87970512205c2e384a50f8a0e341c783c507920e144be881b0bb2188c2f9880708ca202c6128a0092fb12944be87c4811725f440d4059878e0f24621401b987e1ebc25287c503920e341c783c507920e144be881b0bb21c8c15a8a01184a054c405801b145a201a00dc3c7071a024404583c9179a0354630810901d2109c088801b00b130fe25282df0f892e1e23288e8894b2e1c3cb8c5f0e460f2c17a881b187e066c0e4857f078e2a0425284250852201c3fb85191292135440744a582760e341c783c507920e142528457140131861e383c913b1317e3d78a91033530fe0cd825d061630fc16a87ae987f205c0cd825d0a0a202c3eb86f107760bd440d8b0d18b6201a5c3cc3f1016317c40d8607170d317e14e8307012602442f5830298bb01a408d4c3f833609743eb83bb164e256454088ef027a2d024f4c633008126162598170902705dc0e1459d888a04520cdc8170b3a066c40983c50796168c2cf8611048a0f1c4c28c3f04ee1d8426a880f09fe063445381d5065a0ccc01d89e898ab069c0e94c3f8f8a0b6c3be498590260f2c1e2819b0b3e18443e285a3126b0914185459d8b3a066c409860f071a0e3c1c28a010d3b115c2f4459d902e202c49a8c550b3a1e5c270881303361f5c1dd83c507961a742d285e9048a09dc2228761170e206c0c68aed188207541888acd013a2d0234ec935102e204c62a859d060e024c04886050605167662d859d1026202c61f881b053a201c34e8813187e206c0bd84e1145a16cc20184c28d3b202c40384651026261424a813f027a1a7462cc5b50be51a762498813130a103434e899e8b3b0e3c1c68385102626144058c3f10363164501829d0336316c403846518ba16742f48445092a124c4cf8a9b027e04f434ec333066a1a740644c5d871a0e3c1c28a010336087c100822708ca01a435780ff145a16d420680c50185316e5c580d50e4531663eb86f107760a2c53188fb05aa1764185822b0619315640b89351026261462a877c98af0104319862898ab202c27087d70de20eec1c6838f070a0b6c6288797031e0a6c47d85b713c2280c29d853305ea206c3f9868f18a711842f94b3584ae2cd2628c2db189f063c5a34c4d8fe62d0c42e4c4b81fe0ab40614c47827e190a61cc1a9053d24d60cd8813078a0f2c3e289350ec20a0462347d58326304a37ac6f50122022c35787d50322087a49ac9350f2e1f140cd8813078e0f141e586110b4a312c0ce81a9187127d614789f4989709ec3be824509c231260c581ce8c470f1c1e48622926b24d43e24c478c22169261bc22d03a124d6409861110260f140cd83cb0b4a09ec3be838d071e0e1448c82df1405066e49a819b1026311c3be818b186d311e1c68a9c986f30dc40b4c45833a137a61bc4e10a5a30dc296850b188926162e08984986f1fdc5fec333098924d640b819b1026) (ReplayFast.packedGroup 6 0x7240ed85c711b21b6c15d818d0e6a23ec635878b0f2631d43be48d9816a076c2e388ff031a31ac46c4bbd8b62219a54bc0b503b617144d7818d11f6292617a87b0940f116400649df888a277a4d3c045127b0544075445b8392275405a85c70e2a1c640ed88fb05ea1c5a0edc0b50b8a170449e872f104a035422d80b50b821cbc2e2882509fe063463c833303b5262e3a788b312e31e243c8c0c117e5172e43684ec88b72e043b641db8f22200a05ac1db016a20c42e485d110720bac3d0439d87de269a18dc063078d02d618d872d0e12076c2e582ed0bfe29243d085d310460e7417782e50c9e02d43a680cf152e0f1a1f2c81b06390e763968a490f42174c0ed830711021dac0c6839d10fa31ac400439d83b61c2439685cb06360bb42ff830711021dac0c68a490f42174c411898b0b5a0bbc172864f18d6281c40080cf01c225c41a3883509f6130c1968417073a0dbc23e83e501620f1c22d4a07940e1daa524c1db05d6172e18d872d0e12076c41c85cd0b961e8441182b501aa292405a87c494931c2445bc15d0f89212614285a8816b03a405a831c8637076c304831a8d2f06fc40781f08637076c309872d1072172c4118697084e200441581db0c2220d41eb872d0b9a1e842e5882301aa0ad419984f906360d7401d80e88d2f076c39688390b9a1e8415a85cb1046035418d80ec8bff05740a5809483b71a5c62f88150fda1c1c384872d0f4217442e988311046076c45b8427084a200441585ff106a29245de45ff866616b427c8c97168e17fc424498b88f21c2463285710aea1bc44c58c06968b14345a24c6d88fa180a45bc1db18be1e842e988230ba220c43848697116e20d42b58b4f0c0611f45c78a4909ae167c2d0823f017a0252524cc5f0f42174441884e10a1a142c3b58801031a31ea45bc8b703b6317c3d085d3104617444188697194a1e1c5248ca30e9a2ddc2f44c1396ee1d32524c5710a8623c4641860303fe04e417f48b783b6317c3d085d31046174441887cf0d2e0b6c16a874d0f0e1ee445b8547194620d245bcca10bd1076e62f87a10ba6208c39687070fda205434b85af0b5a076c2138425100220ac1998605106a13e464b8b47080a17fe25f8187116d076e34b81db149117ee19b89fc83b71f3c0ed878705b632920edc6970c0a20d42f085ff18be1e842e988230ba220c4396874d18da107420b8c7f019e17ec26f81b903b60764609875a98db317c3d085d310461744418833d068e200427c8c6c994f0ccc64b4ca58b6221aa651c5ad0a5a152c2a189fd08fa105c1a3880109f20ccc25f4ca199062dda2ffc5ff10022bec3b54c9f972620d22ffcc5f0f42174441885d310460d1c39684270d2e17fc20b4c9d802a1c7264dc24f061532660a8809498ff31fc26a4c978b5a0a642614c83840a23c257dc18d18d5141e12e8507039e296457d489f8e62227c3a84c7f8bf6105a62fc69719061cb462f82b701aa31fc3968c95809e1d34649c15101d1322e02a80ee98c3296c31d4c5f8e5a2cfc62f81bf056e0ac40df82b7019a323c02788c9031e1e1a62fc72d167e06fc15b870918be324c06880cd01c6323c464878718c2322c41a8c9184de212a630c72d056e06fc07180df0a1e318464881f099272e0459f4c5f967e06fc2d68c9310020d2462f8a3899271cb459f81bf191e0adc287805503e202e40794c91815e1d345bb811a9917200427c85371915323e15b8c7e991b15d437548c993ce09d4464875a991716b42604c898a9e1baa436c27d02a221b24eec47913b9321e2cf8c85817a1682641c7cf0d2e1dac0c685b105360b5417a87b899031c2416d82d50f0e1c8c3dc462d8c5a050a63fcbb50f2d31f61a5893898f70ccc63cc5ad098531de02280f298eb0144638422b827a08aa639c051012931c60a880f295f7097457d46978d2e20e42e687a0909316bc42446978d2e20e439685c90b960adc4188823037e245a5c0c2b7170131be02480ee8d2f1f3c3b58c6f0e5a16c434b8866940f281c635c5ad18d51a5e38482db05aa1d343c387b90dea055434b4c6f8f9e1dac39685b118de31a44334c6f9072172c3b5872d0b5a20d40c684fb18de21f451c8800975b067419e8bac98df20d427d882b0e5a20e42e5882301aa1724418841d067a0d1c4008c6d87ae278a635c501147131a638482db05aa1d343c387b90a8e13b413e8063044608145bb896698cf0bac4d74c658c0e180a375c4df0dd6135a631c50d0ad61362630c5711739317e27084f909b215ac41a4c5b8ae2137a622c54313f9310e39c8c3185aa1cda615c00f000e1b1a612c2f50f692f5616a87a89717114422c8a3e970b018c08d4a0f818a283a5bbc45108b227f259fcb3f0b86171440f4b3f9046173c4184b3b89ee13f43ff4b2b84b20c4a54fc00d002a005c3674a47802a003400b87769327005400b800d0d8d263621183471675262e229844d13f925f62b5850b0b3d25c62b5850b120525a612e83129277005c35c490185aa1d52471c7cd0a7e2a7a46cc79305ea063447d87aa919715141f1859e918f142c4ad48b78a5e28da459c82d08ae1d3a44fc4510a86295244ec56b09ad226e0d1817090eb063c0c6875090c32cfc20b401b803630c2426c01b118d1efe00d87be9037006c4c645498036152240bc01b1855030600d80c0901f)) (q (ReplayFast.packedGroup 6 0x5e60bc8427069e0704263829d0c8a2b5e3a787310e761d043a28465178e2a6c1a186830d12193465484950122111c35185d50fbe2b5c27f84b10a3a1302322c1790c8a32c43b6830d10321fc4385813d027e27743c48cb50f7623ec519ca6f146532d638684ed10da2e4c41b4cb183822bc4213834f098e0a74658876308ca2f1c54d8343116322c40644cb1884e0d3c2638a6f19620c3465b813d027e28a45e388050fba1ec43148c0b11f532c621384c7061a32be5378cb7069e04f409f8a29178e32bc5c98cbc995f1f746574a29877e28a2657c8050efe18a43f9886e8c8b07040bc8427069e0a7416a82db195e1c343b687bb104a1e24276809710da13fc41b818d04ba073c0ea819d173a153c2c78a81008204f4247862f153619140644caf8382109c1a784c7053a32bc3af875919621d8a586c25d0a0a2c32657c2d50382109c1a784c7053a32d43d887a70f5a26b46574cb5853a131c0e0834f084e32cc65a8cb9197d33062a5819a997f2a041888cbd08ca28b42fa80910baa175c5644cbd818220844368cbb89da003c00386ce996b32dc65c8cb5077e2fec4024cb986462fec3ee4cb7805a00c44c186f6996b04fc09e8cb5089212342f985f5160213fc0c68aca996b04fc09e830909fe06341a78cb5039e0104318862f149a067c31c4cb589fe0752573c465145a2fec4cf84930baa175c1a1839b15cd32ce16d877f0eea1dec658c465195f0fec54d840b195b0d0c34186890c9a32a4655c4950122111c35185d5145932a609e80c8845730c43a7873b0d9a1d04115873682f305e40e0873f0e621cec366874118f5329e16d89dc84570a2c1154211994e1d543a8828b0bb223ec16482110615329e5378ca70bb22e5c47d869114c6299c2f9813f02fe1b542468c9e994f27743b84179838205e4652c70b0fe220643b68ca398f6200a650c13f091a05fc64fca4d0c7505e60e08179193b325c2dd8c06992f240416a84ff0f4e1b743d68c790f5532260348c7f878e04c40884179885603542ce8c7f018206540bc4c7f81aa24cc5da80e909da0114055811111d603fc19584209267312c49986b90d820c7c34086a918f713fc63cc333031a319a499c00709da017c499811b02f60654222845108b2179c0068541040a2cec111852b048a153c14389cf0ffd31ae2a38222980f1d541458c068b7713fc43385bb05161eac0c68a3880d71164035811a98cf130c4e784b1096628da62fc13d0929301e3af87590da21d54115c5d90455070660381c0984b06fc28684da982f0adc0df89170855301e15b81bf122e20ac411883908ca2ef60df8c890be92da65da84ec9493037c22d41c18e9a20e441581c11046292457dca3d0f712926215882310561f3c41c876b0e0e1fb440a8a4918d220d412e84fb1619292638489dd0f0e13b44368c9e93bb094418549af8e120304276875b02a2018c07f81108a0f031447441c18f9e109c3a6876b031a03540e08195135e20043b5882b0e121c8c5bb8541106a146428341c193ba26bc38484ed02a205e45c0875a82f307040bc8adf05a216c24eec709126613b44d7c8fb0f7124ce0a8804500be223608d802708b20ce22d8c01b02291676072845b82a21d0a06cc0d9018623ac5e641db81b20f14061401d803a00941b840b5816a170c2e381db167e24cc394879d08b62774413445b816a076c2e185c70f3a24cc17580b50b86076c2e3879d0f9624cc17a87b5101a1f9437f8afa87cb1d9c0c688fb1849076e05a85c708b6076c4d7871507ca11e436d860718ca15d4378873508ae301a22dc45b037e29245b281db05d61c6422d81bf1492076c446871f0b5e16ac2d882f506661c5c16a82cb061a101438780f502761672524c1db05d602d42e2845b0f8e1c941f281db05ea2da452485ab0b621d140aa845714332864165445b87ca116c0ed80b50b8a1c443b189dd81aa27725c0c0ff018527ce1ac85f7007d0f9605a85c71702076c38a845b0ea61b6c4f9878d0c120bb415c85ff05de0f924f9cb81016a171c0ed89af08b61d4c60b879f0e2a27cc3c98bbd0f35305e36d856b0a1a18145a7826f182e31b460885a0977b02d427e85c50b860f5c1998c97058e1a2a4f9c427068e0154287895513e60dd41d38a3f08fa105a5c0c1db05d62ef462f80d51702076c17a845b0eae1d7c3ac86d10eca2bec3aa4c5f83b602d42e285ab0b621f1c37b88050fba207417a87b118130b541154bf382f623ea5dec1db177a0bac38c4bbd8e4e1b2438d872103b60bd438b8afb85aa16ac2d8822b86160c34115829a952f1c7c19989508d170d4c1ae8345181200fa22dc68b03b6116c30482ed016a07242e385ad05d613fc0c6873518d613043c9852d068e17a45c588f11026316a4e9c00d002e3272345c1db08b6319c05a445b88b6274c3458719084e2bec3e0445b977a274c345845b084e02d42e38a9715f61e4a54bc18d08b6274c345842705aa076c17a8c6b0f55292605a82d5152d274e0ed85b110ce02d42e287c7135e236616a8a488d1702d40ed85c70b8a116c4e988d90f8e1e3423c868a952f171452489ae93a706342d8829b11b202d427f89d3194e1f024e9c0b511b21f240c684ff08b617143e385c70f1a03540ed85ad068e107c22e88c70f9a325c2608403092a124c09d858913a5236654b845b016a) (ReplayFast.packedGroup 6 0x14b42f48c9d993a2dda66bc0a5138d333e475811499932d340ea4c4b86460c943ee846508152c3658085be838b07143ab81790f9613cc58687c717df1f243e88465053a2a6c5f787570f96063420188a697df12542498acd01920294324865902812c363e487570dc21ef43e1842718f21f02108c145022107160bc81c5006a035406680df042220b43a387650df620241a68bf1194e1ecc3c084ed0182018c4b387770222114422c800d0856150c48d886d109e145405e801c842308443a781c501aa08440628b670e8908460e280d5006a05e4108876d194e1e24522883309da333c2154a45951a1eea503c451140d08460e280d5018a08445b387628423071406a80c5042205e414e842b069e33245b38bee84230a74215834f161907160bc82110e8e20b43b2882709e61bf437d880917e21ecc17981c5069a329c3c082f109da10ac4a1886d105230a42ab85150b1e063452288a6855702744e241c5838a0aac3c04bf18bb20a2c16a8b9714de047c34d41c58b3a109c17880c1038a0ac462586a90eed0aae6538764842308443a7821105561db40bc883317e210aa66ac45917492fc63858819194e1e2438687f1199e13b43dd82d511f629bc1868c0b027a2fc2667c34f10321c2c04b886d106e0974540813d12b22c9c0d38c56855708443b68179106613cc40c87f10e16109c63c880284230aac39882ab0422333a669c74919a30cfc39f4411805a00c42084ccf88560d3c665c29d0e8a32dc5e38ad708ca2a6c14e8cc7877e0c8c23288fd145a17d42ea85d70abe331c1df83110122301c125833f0d190aae10882ab199633363aa8a3d0ec5332e215834f02f20a74664ccb91942119451e8a2d0bea1ed43d686dd0baa175c2ab855f1536301c663c13d027e330a650c6f7100a207c3d885d911f6298c5cb85f317623282155c21108560d3c0bc829d0556030458687670ebe1b443b1875108ca0fec639840c961b32dc65c86f5145a2fec23285d50bae0efc2fa8a9b161a301c09e813f198629bc2af8cb2998718fc65ec64b01910aae108842b02f20a7415587670ebe1b443b183fb08ca1034639875111fa1da443684ed196b003c00386c0993b08142954c7385b62bc4064864b15e217d4186855f027e18fa155c2f3042210ac1a7817905560bc44a18cb9193a31cc5f74c9d8dea31ce2328a2d17f603a42ea85d700620efc09d8b0d180f0c44048849704b629024a1c03318e51bd6653877e855705e417982110856039415582f1135632e45f78bfb08ca00c41df85f50a9e2c344a182d1040a0454088845108b20e5c37a494385e60b4c08082f1153a14ac4a180950e4621b422c800d0031250e0038397032e250a4d5c00f01fe26ac04a4bef903e13cc40f8cbd04ba155c14342ab81ca05e417982110856312c17882aa8b631afc0358a088557329c3bf87830d7e11945fd84f311fa001c2fa84c90f0a025402f88a3048a0c2c14c81ce842308441588179047e2fbc213834b05562f0c18042ab884e0d2c2d8421181ca05e421382110e62301c1558c9c980f0844213873102f20d2c06c80e50d821aa44808c068d53001c1a582f305e2025402f8cc3022108460bc842706961aa4108822b196a08042d8ccc305a5084635480e502f2109c1a582ab0422108422e88eb022a16c42f382030a5633162a785f485570d2c06082ab084206544758adf0b611aa60bc8427131e1aa465f4cc391d6108265fc73b0d9a1d0463c873e996b329c39946a982f2109c1a580d901ca1aa4179842111d61214547c45102291aa60728c7f042201a45ea87a9063e1aa43408cb1172e29bc5788a8e842322ec1084cb191f61ea25ccc2430dd52d9e2328a9a91631f1c23281c1837e28b42da8b2f081905e645887c90fa207040bc8b670f8e119415b81bf056225ce0628a9a916322c40bc8973142610ac15b81bf01aa24fc5cc877719530c340248b3292e71bf415b81bf05aa0b6c3d98b670f0210ac158897309da143c0668bb30eed305e15b81bf05b6310c39982b112e62ed442680cd13ce1b12458c1791162305c509c2b7037e0154287893503e122c60bc82b7037e0b5416d88b10e1a1eec3c482b112e613b406689e70d8522c60bc8b6703820adc0df84c7053a10ac1a780550a1e32cc0f8826704ea136c01c8bc50129190632380c882f305e43e487d10eae1ef43e184c7116219041a784270f8e11945e3834319561a0a320c1790eae19040e049e998f61f02458c1c10f921f44263829d0c820d3c21387c708ca2f1c54d8343024222c2320c7c90f8214243de86e10f8631e20bcc1c102f2190234dc30b01462712320c82d0c821d941868a6f0df61f8440484c70d36271412d830a8d3729bc0918a69172617d447285d50536158460586b68c8320b43b282d505b61d1c3d98781018232c432084ed069e025c4368829185214144ac8b27033a2e742a7858d0b1e14d41efc3df13d21a6a320c74705aa1ecc16d8781018232c43b287fb0856142420380d50b3a13b40318641062209146148547109e0442320c2d50f661d1c16d8781018232c427680970df6202432081230bea153c0608cb109da018c4b3811105a2114422c8a13148d190632081430bea196c654863e9963003c00387768c83050c32d86550c7e190423785d70be232a614c8aca8c8b125404884470d45)))) (q (q (q (ReplayFast.packedGroup 6 0x76e2d181db0ec60bcc2328bc715360cfc062875d01de1a46178894283b7168c14e84f302f21d140ed80ed01e600d4066803b0c421dfc12889f68c4313b406080450d9d168e06a857b81de03b405987428abf029c24b436784a2062406f81d5027626fa1b1cc7d083a00e4100435f98d21ee205cc0b90f9e0d7c06280d516ce1f1a1afc0b906be1e942ec87cf098e03645f787c712f617ca1afc0b90e721b8c26380d9040231f43e0857b0f8d080617982f1012a250c49e40b9817211941fd8201018a1032100c0b904021d342038bc7067e332c3984201817203641008a3d0f721c2417982f1012a054407580510af62002115c18d03a9080605c8bc7067e0efc51e8465153610442038c4b01b20a74100875d0eaa0bcc1788943145a23f42fa80eb0abe04ec55a8497014e0c42100c29d02f32f1c2328a9b0822331a05cc4c701721d8c41184f3055a1d8c650874505e605e40edc13b02a2037c5cb877f0f62030465d41798fba1bdc402876301b203ac0bc8c790ff105e64a182f11941059619a861b0c4104b62308a8a8173168c3a6822b05e604b40bc80d501b2107419e81db0e622c543a5820101d604ec0b280df017202b460787328403131c06a80d9083a0d2c19e87df06c505e626380d501b210741a5833d02f60d8c075813b02f21d340edc4f30e6104b606a84c701b2076c09680d91271076e34880d903b60354263841d06960d7c1b380eb0276059405c80ad004e0cac27087310456037c3998201095e30ba096c34b06ce03ac096841a8d23138406c80d5098e10741a5836701d604ec0bcc33d0e9a05ec18682db162a05e22d1c0d901aa22e44a285a30d211ac625784e5099d0736128818903991a4606c84c718fa1ac4025869103b6035420e8943171a0caa358c69101b2131c63e81db01aa03ac0a28151083a00e404a86b1171a2292358c41d0072025409d87af04760bc418688bb00d20872348c0d9098e31f406a817b0d620d8c2d1c13908350d8e06a80d9083a250c1b1823704860bc436f876b0f721a4454887870b4620d236fc8fb0eaa13cc6538b150ee21edc2d1c5470b451ac606a80eb027605140a88b97083a00e404a86b1007202540bd8b9705e20c3418887550dbe0b6c12e8178928b0cf449c48b981b2131c63e88b906ce24e245cc0d901aa03ac09d814502a2107419e8039012a1ebc11d82f111722e5c3dc48b989c20c3416a88bb05b62c543db8547043e05ec0bc46b185e21ee20e2c2db061905e625789ef0996133c4538a7b0aba00bc19083350a7a1ac435687f30c36175c53840df85b6251206cc0df0fa205e40e280d9106610ac45c874e99bb14445df8836954b06440f4826704ea0252468c837177e1e2245cc7d100aa2e9c06880cd056e2a9436188d10f120b6c41d830b106e091445c48d1836e0adc0c888d103d2099c1804aa581a2015438682b7154a32a441b8bbf0f122ecc0c98095037607ba654c0d100aa0adc13782af03e12a962888369106e2efc3c4819315492e9e38682b701d204ec64c82f1172e1eea06cc42706961d3c15b80d511520364451cba70d8632a434dc2b717aa22ec11fc0070092336c133819301c706ec0f440df91461f244158179104e071411f80c501aa033406f80e3103a10ac54d846d0e8e1f2437d880919ba1ecc2ec82d5172e2ec434d4cdd89ca1f2466e8cdf99be1f22670c30d0616028c12489c499bf1bec404830d0616028c4e284af16d9337637e82b705b61e0446884ed00c609d43bb80bf06d62eca11fc23f0dfa0adc215805501d204ec5cb87b305e21d1c64cca491931324e30e865f036108fe213834b047e1d1a451c1791146324c22e84650f8e03542138cc386961082649c8a31926031406a87c715361f3a62ccc590815324e4518c92956b17546618acd024211243228ab5092d336e0248a4901d232660a28094992707142f985d90f4a1ce45d3c2b7176a0bc41798a4901292e1e2f985b5174e1d12524c04f192526de0a28c98914726dc52480c511462e1c43e48a3838a26dc5248035019a03440bc8427018a2ea406f88a297532d9c40f48a3989632dc5d483c108ca228c639c7b118d31764604c28b1811228e2328055056e0bc404a88a3104213ac2ab8465056e28ac1438c9d048a2eac0ce81e911a2064c3674ba9856e2ea404a8a9b05e227743d84ba99536228c5d4882091470154288826f114622d40f980210d9d29264db81c502f2109c02a82b7039229243a2874901d20fec14e813b0e86025c5d3c4650e761b343a0840d11fa17cc2fa8311012231cc2ea85d70abe2e9c1324a49949203a24a7c5b5129d26de0bc81c518d226dc3a64cd98be22ec42ae8a1e993b16cc2f684cc936f071415b842b01aa0ac40db8179069603645da8c690d8a0124074813b0e861ebc05687490e7e0c3416d8333114e254c4db873298d310ac1a5823e94731ed44eec5d90be508fe06a82b7176a0ac4524823f01d2013c5e180948b3b12bc51c457b867e2f1a0e2c1c50f9e071441581c5107207143b581c50e9a16740e2842b10fa2bec0bc8c690af627743c3457b90621c2427682f110da15ec521852d193a066a2cec1c502f216743dc85d9084e0d2c06a894f929e17ca2cec59d0d53329c3c3459d81aa167421386a9135d31a60bc883105aa1ee416d8c690f0e185c178857b1486) (ReplayFast.packedGroup 6 0x175c15086a3034a29dc2b04661866613144e784c3074a111c2d984b10966086c34785f1046619840d946b196820a82348c40719722f1c51683bf068617542eb8ae70d061124351464180d22232310cb9111ca17d42ea8aa9078628522e5c4ff0622073c0ea813d027e069462b451586661de222dc4650ea61dac5c885b705422f1c1e2c4c90be90d8e2328411145a2fec47285b5122a331c20642018402109c43e87990ec60d7e27980d884031e4c3ae8801131e03620e0c333114d03660d489151872086c26788e5005a0c8c23480cb15ba191a05cc631008102ae05580b903821d3c06c835e838302ac41688390e9e02e415b870d10321c2c06c829d1066190441283fb038200ec02a880309e20cfc205898306b6119c06283d9019203b43258c99045218fa0e0c0ab01b202e43e8874f0c8220941fd8833056e1c345d380f30252031409d8151081e025419f81bb100607043c48cdd05b607c41228312838306ec38684ed04ce1eec5f981e8817302ac3e8882d10721db405c8363104a070465380ab10721f44416874f0e1a03643c484ff031a23ec3dd8201069e0fec263870d10321fc40628a9b081e117c1a1868314b6172c41b4363905a23fc65241c190321fc43858ca2817302ac41c87d10eda20b441984f301b202e42d18363038200ec401818d11f607443dd819d178a1a4205cc0ab10721f443b6882d10661d3c38680d901720704401836301c2063447d82010f750d8e41c876d10660704401834d0fa2329c3c4874f0e1a063447d88a70f760cb41b985cb0a290706385881909e61fc463c40b98eda1d3c06a8363148902ce26685b314a502ae05580d90166070405c845b0f920f143a3445b837e1bf415b804f056203445cc8094878b1bf415b812901e604ec0a88b97012a0bc43d941c181661d1c06c80ab0c8202cc40e882710561f2415b81c108da0f1422d84e519bd116e37e82d50f6631d427643c581b202ac059882b07f61fec278833f081e03141e2803b06660d620e0c2b708b623a43fd80c5191502ce05582b701b202cc3e781c1017222c20e0c0ab01b21f2c0e087c708ca116c3e0805512e60f1222dc33f18b10f1615b80ee8383036432040b381660f1406c80ab01721d1423280ab056e07021e2c0d9015602cc1afc2b7176a02e40df86eb178a090c35840b9837e0adc06a8939127e22a4637832a816702ac06c80b30e9a20c415b8bb50c82208c47e8835017201542888ca908b502e615b88fd106a2ed44008afb17ca0bc41af40b381560adc0e480d901660f1405c80550c410f1606a893905620cf40ce83c4816702ac06c86410dbe119415b80b300aa25cc22dc45b01e102ce51e8465056e1bd451c8ba9018a02ca37ac2b715363164062833f0f5602ce17980b28dbf0adc5da825305e20bcc358c095009e31c2320c2b70b4518863a2874d08ca1d2454d80c5053a03c43a1813b012e2e1a1e2c6b10e910d7e0bd818f05e609bc3c380950a8e211a05cc0b90e89094e40286f70fba31ca06fc5b3098102e66698bc6815702ac06c82528157037c05587a50bb202e446187c68173036406a841b08ba27743d240ab81be1ce406f87cf0dc602e43e580d906be1f1c23284ed02a22a6c06280eb00a202ac3e0811b088a16ea1afc7cf0eae1b843de87c311fe27a206fc0df0e9a037c38387ed102a0d7c06f876b017220c406c83c50c4226bc35446218c421c246538b930f0e20d4391854116ed18863848c8105b62ddc3c382050a8601a41698817109d0ab6653878281bf037c1568763199a11943ac875f0172036414e8bc711d2031417982f10c421d741a189430d0603ac09d8caa8c43119447486d10eb21d7c2dd8449088e0ccc27e8ac10986061c14c861d15e219022ddc3fb1396267a156c0df0da21d643af8c690eaa03641e2873081bf037c15680b9196e312c14e85bb15e229bc59b86210bb2299c6044621996e1eb44d687b10c7e32f447445bb98960b543d689ad0f6223a45e38c97069e32b2156c0df01b2035405c82ad06ce22bc2dd43678dfe1f944068c690f690ab616a87b5115e325a06fc0b9055a037c203829d0af60d3c56b40df855a02e41b380b9080e037c625846501b225cc179862101672ed4059462188ca188401980eb027602440968311150228b42fa85d51591188606084ed02a203ac028893286cf1194208829d178e23a41df836715e229bc064864b166e18fa1b3cbc7077e101c6258465082231ec65940df85e603645d480c501be1e0c06082f1185613b40a889a713561b1a06fc0d905b6037c1b38caf131d0ab605c82ad0e921d1447f857b8e7e142465f42ad81b20ab417985a3176a02cc06686f50b4613b43108c70842303ec10842ad878a1bd415682f101820bcc2bd86cf001e26ac0a884ec8af7002400384ed0c4224f21e2c2f301aa10741788039012a054407580ab078a044205cc0d90172094e3e487650df620241298bf10f65094e3b286fd0e8e329c3c080c104a613b417882f302a226ac07980450eed094e37e84ed05e20bcc0a889ab0eee0114156893c83b7094c66440b983b61f3c05c80d90b461f1c23285a30f8e2a6c062857a83b702e406c81db0dbe1ee451e85a310451b7e26380d9053a168c66681791941076e06c80b90b46076c384882305e6119428380b381de03b417880b30129)) (q (ReplayFast.packedGroup 6 0x247634387bf86420c9c261468793ee1a1c03e807508d204f45668b9116220c442ea82650cee28d2343c0cb0c8e192c324861d0d0e06ac0d683450c5223bc4ab41fb8a9203640fd8c510f7e23d621587c7178e233e23288a10bea13d426488ce89eb119445085f509ea13243e547bf8f9e1b843de87c3084e1f040c784fd06662ff426189cf0a76111c560468b866624722d8c46509ea31045e385f5099220c21e2cc4106162d1c0ce8245136507ee2a480d903921dcc3c387750daa1dec620819d078a101c21385b10ef2145427e891d02f6061c3df878303f614343c283d7123e098434541fb83de136c01d81fa8f7f2bb40628c410512131c25781af069623d44a785bf0baa28da1e2c42b0efe0d3c2328bc7078a1a422d8c7730f0e1ccc2a4877b0daa1dd4634877101ca039c620819d15da03640e48407084e25ec3bc851509fa24740bd8187127a1e0c2d8878507ae1a2c477835c8b6322344b7850d03da257414187bf0b6124f606284c7035e0d2c47a8421088a333a48ec4fd1379230e0c78a168a9302ac3c686db0f2a1e3c36c80d90a921cd43b78c690f1603040fe873d032601a448d8b8b0236259c0a28095102f099c60645498f1a1e543c786d90251142630e8b350c7504a616d8af106160c3412482570c5218ec0948449091a2c042f94129949a1fcc0c1829a81b304a440487e10df602ac3cd87650f9220ac37a882701b20aec5768549018a207445785088deb205c37a421984321f6a082c10505a521ce2328b910b6e16d42ea85d70542210c20585f5092e08cc26483d59422158434686bd07aa190a059c55701651e665908b010be11b7e2fa85f30ab629dc58045bb94a20c422bdc3fb01950416098810489eb22845e38bad0be907f607f82d3040a07f427a8111022a01b422880148abb14fc50e445b81fe2f8400a4367835213cc268887302f30cf457f412982521d5c06c817886c70a240c68997080a16fc19a8ac0840306342018ac1098505e63e780ab0f1a1b8427f836308ba11943e382010f9605e446187c086c71b843de87c30be623942ea82a1054606940d08363018e18ac51a89ac86c7239415180c5180a1f2c3e388af127904b657082a0825304b4398812901b21d344d88aed0e9203142bd834f115e0d8c3a24165895e139423088a706660cd41b385f1145633642ae8165027e095c18843678baa17b45ee4201895e13a40d48c39018a106419e84ce83972254012837282f30d1c20f80c506cd04b609480ab040204b43af87590da21dac3b1846508b61a445c885d50bae22842dd85f50466112451a868d142a2c42096c201025204b44118179039515261448aed018a031c07686b10276096c188417988ca22845e381790be90d7e40a89451001072e411883115b60d8a096c1290402072c09642ad84660a820e5c34f03960d8c1af881e840304a405582bb01b208043af87590da231a43aa8aed12f603142a4875d135e030436f86c0840304a405582bb01b20804384818d194e1e1c4b989b110620d1c47d87b912f603043ad804b082e31d407988eb0d5d0806094840701560aec06c835f04020ab41a38367018a22ba1b3c29f054606742db89c90be10ab61b382ad15da25ec06080c50d8e1b7e02580ee840304a4096c4ff025a27dc4614179833a2472096c9f70fa61fd409641298252101c05587a10ea605e40e58200825302ac39a80ab02521e620b2c9ef02ca229a094c0ab0ea61b6c3ca878f0db2036415d8c69194e1e2c3b780c1040225ec39e804b00d204a463a80f3012a04ec0fe8a8106221e7c1228c6a840308043a940d9937e1b7c39c86df01b21cc250ac13d188d27de016802f053d27a607d81148dbf1b7c4dfc7c9105602ac3cd87650fc2202414487db0a12109c40e80c713e20634358825b11de0752284c6fb10561f8440487fb0a1206341998bfd098616cc5c889cd074a10d456049bd914e198236fc0ab0dbe1d5c4df86d10eb21d7c4de8c690ea926fe1a784270ec6116c34849bd81561d4c3ed80c50eae10ac3ae8549935e0304199876b09fa1d5c4bd86c1000e01a44de89670236046409d814511d604041888095084209140fe833d0a920d4c1eb8768937b111422c8451139e29540bd891a935f1d4443a82db168d26b624a8cd70925080610087a092f7033c5c046df815603643e187bd0f1a26c449e834f084e1f1c5e383430d061a1435b86de927b1ef43e186e10f8231ec3e740d981b224f421380ab039621f43d08465114206746628b9c871f0e3c1a141cb869e131c05586910f32201437b87dd025b072c45081a5034204b249ec93d12e7200438387ed102a25162808c78927b13fc05582010512072c4508aa9034a068446187d30fea04b60c685cb04b60974184861d168204b453084691267175460348c3831a0ccc4e784c30892111c2d9832714ce2b0227ac12b0605080636c878f0f2a31ec3c940d9815603641a7842704020d8e1b186908403080440f41798f421e640bc879c81b302ac2158407118603644c7883109ea200206cc0d90dfe1f944068c790ff923d65e58acd193d230e3d086d90f1e1e543c9898f18f122e619a899f11630e94262488d82022a3a427c0a51389205e0d484f3180a30e410d89bc8deb24546028c390522049c47a80ca8abf028c2af46df88ca28b447285f50baa) (ReplayFast.packedGroup 6 0x188e5e2826f03d10d561aa835d09e20d12310c5450bd1172e2a58a1a8b6311642288a1a809b01340558718883713b413e8846857b00ec0f6425b81821bf4523845b04b6064c1c9425b81821bf4523845b123601a41c941fb8a86081410f416588a2307a094c85104c9036622483d309310136055872d01561c9c05586c90e36036412d80ab0e1e02ac3908c690e2e04a44ea818d031e013438981fb0e2904a6055872118d21c5c5a3871502ca04a438881fb0e25096e055870f01561c6c3648aaf18d2036438b81650e2204a438981fb0b621c520fdc1fb01820bcc1788907040105965788b3714de18a460587f305350366055870f01b202ac38d86c902ca0b54055871705b6096c026caed018a31040ce894f01560a7415e841b0e260304026818711b50136388894f088e112434584030e3e2e0456084c30e3a13840c9804d03dd0b062ea86a284b702ac38a871105321c84223844908062b0426188a709fa1a44394871f17b21c920b2c0ab0e361b2436f8165053a3104576891d08362abc310416581560b5438b80ab0e2a02ac06c871b0d920b6c055871305e202ac179871103f60a640608aaf0b761c7c100813b02ca1252100c9ab023601a438e416588ca05943928bd90e5107ee060845908a2116c4e9871d0a8608144cd40d9815603640fd894f0e361b24224844709fe08020fdc6df155e1c6c38a8c41123a2d0206cc0ab04b61cb405582d50e2e02ac38d81c90582253c06c419b874222c206cc4ff031a02ac364844505b611242238c7901b214b40fd819b08d204f42bf89330be5096e055872d05aa02ac14386c90e2e2abc556825a850f175c629425b831a13fc12d83351399096e27f818d0dbe02ac0e482c105b603640fdcbb509da025c0fd85d50a3a17c20fdc61b10f21ab41258acb050e14f206cc4ff031a2b04260403d807a2d02055c1fb01b21f4441680ab0f4620643f8870b0e9e096c5788549878a2d1a284c055066e009a27ac1830a110f16185830d1142028c116862284b71f4416d82d50f121eec06081fd0d86064c034891b04a62e9422c887283f702ac06c876d107220b43d188190fe21c2c19c883303f60f144128c7b04b50f1641688190fe21c2c27f8c79100625dc45741fb81b220b441c80ab03f62094215834f04b71f443d188190fe21c2c0c6884305121ac412d85ca867326c43d141fb81b220b441c88190fe21c2c2138ca281b307ec3e480ab0f36036427a87b305aa0ce402a83c50a1e14444138a3b105113d60fd83390e8e07ec3e480ab0f36036427a8c510f0113d602a81fd01821ddc0c980691236009c19b8a470202114408c4339815607ec3cd87c90df6202406c87db188213d416d82d50e8e1e043d981fd01821ddc024819300d2009c19c83b108b2249c0cd44f586160c3411680a302422712252c4f90a6e0f5c4fc42538202114425241fb84a615240fd84f48cc3040422884428bf713944a345bb89fa273a27ac6e10f7a1f0c06c81c911421f6c2dd8465178e28b406385f5119e13d426485d504661f0427089ad146a199c3308169036516ee3ed80c511421f1c2dd86e10f7a1f0c46d45bb82d206b434387cb115e1f022d8c93d08360c844cf441b88ca16ec58342538a920364129874d0836208c3ed80c70b621e1c06c84650e0e1fb440a8549015631045e385f30bea28f426485d50bae08cc3dc83d50bf6111424945b188ca16c46208bc70bea1324418850f0a1a200446188348bf717ec06081fd0eb601240c98069004e0ce4439c92719811b7e2348c5e8c43236c06581ab13d5094e2a481fb01b202ac4fb8aed1882253c062841b197204a42dd82530efe1d1406081fd0d9e24f4024819300d21114075891b023204ec0808311001a09144a045bb929e27dc232887311ea210c5e385f5027e0cfc11986df0c41106e2a48aed018a31044fb81fb01b2072405584070432106c20e8c510bb217542eb845d11d617d41198957127a11142dd873b0f4e129406081fd065516ee2fa894f146a16ec33b8a150aae0c442af82648b7711242fa894f146a1a3450a85ba92af2fac3b8493d929e310457689f7155a2b3406588db0c9606ac31f891d827e0c44053849891eb11943488bc70bea239426482a083f7152406c81fb11ea1b843de87c3080e109c3e08687030e1f6c46dc62b0c4a187432580cb00fa01d45668a610baa28d2343c7cf0dc21ef43e184fd0666319a0fdc1fb01b202ac343842b11b621f43a68afb0bf7015406081fd0eb6064c034891b16ee129408085fb004d236e06c8687085615240fd80ab188206744a78cb9069e0a2448988db10e61a44421813f11ed236e02a874504a603040fe86cf032601a4013891b06d20cdc0f78a9f01ca2232343c54903f603640558407084e1a1c48e81870fb6310406287070fda067446d86250c962bc4065491d884e1a1c2a481fb01b202ac3ed8c41018a06745a388db8e120b543a687b9018207f446d875a8d0f109c203854903f6036405589f715da3104062819d129e247434387d318d224f2343cc4115da083c0e4868706460c8455684fd05320c3424883528d0f253c27e8686923b253c620819d15da0314213840711f6247449e494f87860f042fa493d8e7e1eac06081fd18461ae446dc0490326190407288db1931247610781c909fa247248fc19303d9))) (q (q (ReplayFast.packedGroup 6 0x137c363464182aa01240c988c50c810d5e3c186eb09be137419e87790a2a0d5a1b2c7670576135c26f851906ca03b22f6c5eb0d0e080423684f708de1a1c05c8c410fb60a2424585ed04c2093c0ce87310e761b343a08083024e031c2f985f50e8a16cc2a785570b061d2425f84dd06661cfa2f6c46f0d0e02e43988c41033a1cec3a0848b06221a6c52586fd091618b43a4869b0d9a1d0442782ab0b1e153c26f86eb067a0d1c39f833306ad0b0605c871108de17ac343820108da122c27b82890fb631040ce85ed04c2093c1608127018e17cc2fa87250b66153c2ab85830e5212fc26e83330e3d0b0627b871b0e421b24041c0830c8618fc33286ab0c960b042bd81b302d205bc06588b9161917b623785eb0d0e080405c846d0e2231040ce84f70e361c84245831114961a6c31687290bda1bf603b855b028617c42c686570d53175c55145ed8e421b2442782ab0b1e153c26b84df0a1e0cf41ad871e88df17ac3438201060e1cd438a815508ae20ec3b781fd01822722236c3070e5a1d340aa845708de27e205cc46d017217b454887b88bdb080434385eb08da17b405cc50513ee02e234dc12114d216dc15145ed860e1cb43a6815508ae1aa4237c1fd018226ba236c2010f421b64533412d8ab6069409642c18aae11bc51542018dfa08043df830712c2310c16a86dd0f5a1e9c5ab82c104c2093c2f687b50d361ec45de846d08d618ec14c8a5a8bdb29643dc42c186221bf44b082d50f4e1eb436e8687060e310c10087bf091618b43da869b0f622ef4236846b0bda01dc2ad81430b1e16342f88657073e0b022f6c5ed119d1a6e0df82b701aa24fc454869a8bdb048c2f6884f0b1d233e0df82b70be2153c46749618d0e122c37e830b04c2093c186813b04021efc15b896108ae26542ec828b143126564a7868709160c3409d86dd0796271409088e90f6210944ca4961929e1b345128736919f245c37546fd8d0e08043df8a39056e0c1c41d896109ee253c37e8261049e29644de8a6108ae233a530c307182e1d224dec245056e1e0c36a8775037e0ac442680c501aa013c5d581e9153611b40bd846b18c11bf634382010f7e28e441d84f712c20c4409d82b70916253c3168a6108ae233c15b87830eea06fc158884d018a035404b877f153611b423581430532296c32b462d929e155c515858f0b1a1bf42fa85d50bae0e7c05281230c5925862bf883b0d0e08043df8a39056e122c185830d12c204ec4a789bd14c2115c467830b049e098418682b7060e1e0c36a81bf07962714158812101aa2a6c5d54a61856e1ccc4ed874912ea0bc41798095037e279c15880cd0d8926f64a78557145626f42fa802f0b5528e63a68457147227e641d87868f7f27e43df86870916298416a89010dba299e28280b894c30c2c5c9824f0ebe1b443aa8a25879627724fcc7bf0f722a443b547bf93f21efa100c6870916080438b85d912af1c8436488ef94ba17cc16a83cb861a0c2c051895684031cb427b870f0d0e115c10082590e260bc406088ef14c216cc14c8a2509860f2c19989a90ddd298638785f10b060a645128937079626a438f4a598aae12bc5158b170bea17542eb82990982070429a8a5886c702d41b143c585320f122d7c3fb0b5d0d9e2e88366946f13f45fe49558ba228da2e4c50f12a90eae1d483ab0bd113d616d84f48b5f16bc55341798b9205e23ccc94f0f31086605a82188d63174c35848f793ee23da1eac3c307a9191653d864491eb0adc47a4623976a188a34bc2b30d2d29660188abc909f0ef442740b38b9202ca528c327158121365da884c948b001c66d45ab8b56327251bc4e91691227e0088aa4876b0ed444f4955884e255236fc5cf0dbd28a60188a28929b173c4a649b382ba2ffa3edc0b50fb5228605a88a0902708e440942018e1e20ec38980c105e21a1c22b8201062123be41d87130e1e0c34100c13b04011efe3438a37148a074c47780b90e62115c0608cb50e4502e60c687bf017123be3438a37148a074c41d87510eea02e612e8311129e1a1c245818d164e256447789b314d216cc2eb84c314b60ccc05c4a458ed61d3422b8a390f0e0b6c5c94a398e121c8a51bc6870e1e1c4422b825d062204ec653871305e22896060820092c3091415b84e1107e258459d49f989ee27ae27d876a93d31cb42828710939b013c0f449c998ba1cf20e9c02b005e1b4412e850503a526fe5df8786937b1a1c24585570bea0c2c186812304c2093c4e2446f8bea2c542db85d70546102423745858be21614185420193d208024d9c2ab0286067c42e8658928f03044a342ab80560aaa4d7c11b00d21d6a4d6c44f180505e658a8179054524ee00a800d1275266e229854b0bd125de2a58a3e92e711345004957824627124a3c115023603fc0348018928305b40d940f986420c9c25f40d781ae03e406148518a2209bc5cf809481df10a402a885101de03541a6493d884a24e2499c0d301e123d63d780f091b7013c079466384b22be20d8c4af067e0fec14e85bf11b628945d8828d0c96198c0d848738b6621cc62c48eb89ce20c246dc29d18b2260c23680c8919f259c5b448b18a5a27ba441c335080921ce2f684ca90a3144444146fd86460c9c26546df87f60e32356c18b17a11a4602a851115c51a2e4fa8a590be11a1e2f583070099) (ReplayFast.packedGroup 6 0x1aee523853f10511aa609582fe8d37014c1b8469389d61332348c60514451a360c78b2c8ceb0efc1e082aa8ce30f7424c423d8a5208f42bb466189f63122236c47d0cc10f2e1e0836484cb20141324365877e2c2c40242ab8b8a2c2a132c7dd0dee21e2117ca51098507de14981f711cd04be08c811500c61aba082c0c10edd03be07780770d2617ac1838105045e0b6c1b2860f05aa04bc22b8a23183617a43b88a1d02022fac601412f845e1a4c03b80ef020a04bc16d83650556183c16a87330e6e151c13b899b0d5209940c9871d06761a421b2c2db0e961e140aa845705aa251c3db42ab87961da2117c2ab01de04bc349848b06ca0d5c2e0807713ee253c185830d014608bc34d85b712ca27121e5c60f0ea211b4398436585561a4c24589f7129e0d5c2e0830d0d363382117c0a30be229a41178674855703bc097810500ee1a4c3cf87350d5609943c9412f820a0d5c2e080770d26122c27f894f06ca27dc1558671025e17c42db85b30baa175c15081a1031a2302097c3570b821a4c03b84ff020a122c1b282ab0ce227dc09783cb0b6e16cc2ea85d705420694346833515c919c63f4873b0eea1576307846c87970d5c2e084ff0d2604141b289f7025e01dc144818d18822b2c0d08997000a16fc35d84b10ac10aae1ab894f09fe17040c58251039e0c440ea81a50d360aaa1b2c35700ee1e7c39a860f0d5619c43c941b1897e0e94202412f86ae170437a8323144d041603b86930e2a1cac307870f08ae288c628871281df1bf434981b1020a099407782db0e3a0fac355873106ca1cca077c07701de157438e40ef86ae1704185830d0146253c245818f04920a6c2db828d11ca29a41e5812f0dda0adc50980ee84cb183c1ab807709fa0ccc132835b0a5a17a422284050532265a1adc299146d0996307848b06b611b439d86cd04c91aa64cd81fb0bd21a744b9435b96be063c36a877504c904163078357060e329c33886a90e3a10a43558c430e660bc42a3899b0bd2113450082f3040a250c082800f019a0d6a38ec60f0e7e11b43bc46a986ae329c27f860f00ee15743544671831a13fc32ac333146e14b44cb8891080915761f584290c1e0c2c1868245027622f4255844d08ba17d42a7855d0b4906c61ab869300ee1bf424587e90e061c743b4874b02aa115c0d8882f0caa284c59d865d0666099232ac2d505b61edc4a3878484cb0c2c1868b5f0146061c0c786190caa19c40a1807d04c906c634980770e9605543b482b7036210a44eb41b186ae139426380770d2619741a581b1127a208238eca8d194e1edc3a5878502aa115c4a346fd86ae170403b869309161b24390872b0c1e1c3c22b8a230e260b6c0c78ce1061a0a6c2db8a688ceb099433a81428de3003c003871c8d57183c45f46a9831a2d8c34584c1066614b434e873e8d270d5c2e086868d1706345b184c28ccf1e0c060845b0d8d149e29382d28cbb01dc3ff46578842190643b84428c5b12d426545858b9a1a2a237c0b500990d962888b6086b71bc40754025804a0ca21abc0b50bd60c1c39680ab00ee20d4307836510620d5c3b5850d06b6063c3c38547111e2d141f3856713fa11342f4435b8e5a02d42f5830706b602aa1abc077106a02d42f583070e5a02ac0c6835686cb0d943d085eb0e5a02d403b8835060e02ac23785848bdb031420e446f8c1e0b6c23745858c1e2d1c0c7846f8f0e1d34236c5470d390d9603b8835016a17ac183872d01560d9426382b701de11b439683650392131c400834b11d624e40d8882288db1cb41b281c9098e02d42f58307015610a42128801104623ac0d8444b807e061c54c41b1867e02d443981b086cb1cb405a85eb060e02ac3b5818d06b701dc41a83578c1e23ec3dc874d02aa1a744468b8e858315146084201806200bc267409d813a07520fec6670d7905e63d385d914c902e6190832709ee130a03bc0b500ed020e4a1836e80ef07f403b8b570bb20b542c240778d0e122c0fe894f010601dc03e824f14ba2c142ad81430f4e17c42c6865714961aa2041c68703fa0b04100848b01720a243ed817906ae31040ce894f13ee0d9416a87a70f6a0d6c1308083024e031c2f985f50f6216cc2a7858309ba2ca425f435b8d0e07f4160820109160a243ed817906ca0b543da8357188206744a789f706221a6c42782ab0b1e153c37584df09ba0cf41ad87aa86cb253c4fb830b061a098434d89c482f3155c51d8b170bea102422e87b1084a05e2100c687091608040fe86d90f2a1e2c2ec88ee86af1a1c24580b903fa1d542ec86d10ebe29742f9890107950b060fe87170bb21a1c245895683fb17ac343820108da13dc2f6868708ae0b040aa846f0bd6080405c848b060e27dc4a7883b06ae098412782890fb63104062819d06ca112c0fe80c10c820c7c0418127018e17cc2fa86cf0b66153c2ab8583097e1b1c19984dd0d71112e0ce87db0896049c06385f30bea1dfc2d9854f0aae160c3c184dd0a2a12fa225c7750fb60a244a789f701050d963a881fd0182317436043578d0e122c23785ed1076253c188869b06ae01dc2ad81430be216342c786570cba17542eb839f0d261a542258aac86af15fc343848b0bd6080405c862d08de1a6c4a789f705820554183884f0556163c2a787db188203140ce836506ae07f406086410656)) (q (ReplayFast.packedGroup 6 0x17a4296818d146d10ee026882702d6184c3e543e582d61f2c02688270c260b8e394816b0f960ae4026882702c21c0418e881b04e60b8c3c182d90f690936394804d104e05ac3e587010c2609343c183e50ece0b244d787b485930ae4164827f087d0f960b587cb123221bc3da828905be1e72126c729009a209c41884290ffa05ac3e588ad0ece263c199868a83fb07f42b2416b8e5203bc419816b049a0134413874902aa115c537811a849b20c4126883b105d0936026882701de20cc3038749009a209c34e852d0e52013441386ab0ffa080e0c78a3682d71ed44d780ef10660134413878302d6080c2a1854b0c5a264a101c0ef1066013441386070d3a1d220b5c04d104e1e0c2ae874881ef015445b85bc80bf1764346404d809a1d9c02f818d13420a6c3ce828b0f6a0b7c026876700be02d44d0879d0e52122c3e583e50155013602f8729009a1524417848b016a20c441f8749013a114422c87831326150c07b80ab1496199c1028a6f133103de3c180b50fca1bfc13988c513461ed4304828b10660a6c2ec816a813b21ac0c7853713c1017e026805f08b21d2202fc9c90e5220c402680b50e92054c228899300be1ed416c87830a86080c04e82b904e61f5418e86c70c1220cc2ec8a3d0be6207c22e8817019e330a04ec749009a152441782030a861ed4222851b0e52054c40687e50e021bfc3b38505087614ac0fa809d1066193c177806315a22e541e3409d851602d42ec8a6314ba17cc167846101ee284432886530932302c31f824d013910ee39481530a921c04494824305de284c4ca81968407150c39481530a921c0400982030a5631fc49480630c9d017e0268749139210ec0868c2105be1e74380843f0fb6017c06280c30d8d10ee4e48749118a1e0c394883102a60b944198549105e203437f883f031e14dc26084c5066a044452880f5087523163808543118a1f5a4e4c549105e1ca4418804d091602d43e580ab05b60b542f587830e921ed4228845914de199c4c9891b1392064c54a404d809a20c2462c701118927e60278c8e902f054c15c80550127109c079404d8a9220bc41f8749102e02d424585eb009a203438086ff0e52054c08a811b01ea10ec04989971182101419a8a510982097c29b87b50f06259c21f409381ea0a640c782970f0601a403689f901261ed240bc72910661d243808817154e1e0c4b3864e954f26bc17287b4902f1524417883f0f962a543948833154a205a54ac8330a9220bc40687e50dfe1d9c1f2825d031a25144ac8b270f3a293c46081a1034a293431886b50082159454a4aa585b62a8e29b84d0902f1d243808783149629bc060811b179226dc3638193102d2a663148a9910f12a7602a82b903e52a665ae8a4e94e312442c7498996ba1a3a2dec427131115262a487cb0c221d245388767106213fc2de87b5051606342a487cb016a203438086ff128e1ff414d82d90f06288c460899708a211643948405132621b419a851b0c9e306441945bd94e21d9c2de87fd031a203437f894710612a3e547831c8b7b15243e587490e0229c42de843f050a055c548c31d05be0afa2dec5490f961d243808153125e22344c98c1b0a7e10fc14285bc951f0a1421f4a718a921f2c53882810e92268c3944a7b85720b22538c5490c221f2a2bec3ef011214442d3857d0e3928e615789b2918b018c21f42cd85160b322a4c48b118a1522519cb371465231605a82d505b61d243da87830a8e1a1c419869108a2116446289928a930c1c24580b50a9217ac026454990661ca42a4879d05ea0c2c3da88fb02f60a2c3a485490f3a09140c6886b0ece1e0c5148a3894df1e0c38080630ef9152657880b5101a1f9437f854894cf18d435e40e786e2039c1b64a61901e0c7252cc34d06e210aa525c7b50f9620343f287010dfe0b54145829b0e9205ec50e879d145228e413a879694730adc4e686c7163e012407149cd856e06dc4e68c8e94530adc0668a259492323a50ec2d5016a286657883c4942709a404a8063163a2b42334c1a10cd207e24fcc1010ccd27262bf883e938b142c2b385a081a7034c075490980aa143c0f743b3816a105c484847d0155008e01183b30675097e05a828b0bb216fa126c24d04be18fa473c0cf08390b2618e815d087d04be080812e82d70b2447385f10a4605ac505468d859227d447385f102d228320f3c1e706d906560ce88a082e706540b986ea8b97172c3b944d189ee1a320d3c559034e13424dec5d90be1172e2a185ca88df11bc3e8497387de169a316caf312e515462a8862c935f0a2c0c789ad85b20a6a4cac00905ca193c02f8c7e8faf08143eb8222828f0b840a3497388ea31924b2c96d0f2d258629b89ee85930b2411885f08b07160c488495787120e542a6446b871e11ac429438f87f60e3c205440d881a102c0638a288cc30954330489f836e227a4a3c4fd1182273a49ec18b0ead24e60de8c8c9257049c3ed46b382be17fc055456387861acc2b1440f86460c9420748ef8a963112475c1bf18c5233e06287da890312045a548c5840a15a429548c18892111c201822e917f11d44d6445588aa113c1cb48bd823202b408a4877953a287429f878490e7011c0c98026909f08b418547bf879a162a38ec3ef12551bf63c087fb031e24da37ac28905161e2a32bc47d0cad) (ReplayFast.packedGroup 6 0x1072003c0070e11131e263857c847b131c11e404d938a0132346cb6b00991a2e49c804c82e705cc026466797ae013232dc9090099194e44e804c8ca323ac02645858b0a01322e4cb6f009915de485804c8aeb30940264573898e2cfa2b8c98d009915b6641804c873b0e74026456b992201322b3c97d0099157662d804c8a93231c02645418b92013228bc6970099144e375804c883f107c026450f898e24a2286c4c7184d142e5ec804c89bf150402644dd91a6013226dc9750099136647f804c89af137402644d597360132269c90300991156584804c887725740264419969e01321f2c7f700990eb6478804c872f25bc0264363920a01321a6c95b00990d2e4b5804c868f22bc02641bd837a0132171c4d3009906e60dc804c849b0d1c02642478ada0132117c575009908b62b8804c83f7159c02641e58ae601320dfc1bf0099078e286804c83bf143c02641c7898e145a0e2c50b009905ae26385768243131c0e340e589be0132042c4d9009901b626b804c8073136c026403789aa013201ac56b009900ce263834c8053131c2894011898e0d2a007c84b0099001e12680e5051201b4019808500521154003800f0a9221ac36b400f80da00cc07280850052241c003c011000e003c16d86bf006a181c4cd88bf072d00a60198029006b03bc3864029810a00cc0728039006a00dc01486f908f2106421286ca806f0044003800f05b6115c303820b0d7d00a601c803718b60134019830d049a0a242e3829b0066039437486f3005226a437786df02460f12042c011000e003c362403381ca26a437186cb038a1be437780330dc603941ad83330a5a267c22286130bd100ce371824d01ca00cc0088007006a003c362815b010901b60088007001e0484371806d0d8904860088007001e1ea412685c70dd21bcc0148bd511f6023e1e287db011b0484186406d81ca056c046861300d902361268033006a021636580e905722684369406d82b60044003800f0f52093414e808f011a021401c803705b20f1c35f806d08ae17a42ae820b072e045422084a9094e0c14094816b06d6136a0edc32f06a907160198035084a224a094c3ad07ed03960ed8011000e003c37386c503be04ec07281c50dad039611783e503be039409d824d0022001c00787770dce00dc01986f30052083c0f181c90fb62284188822d048a07a40f8817b09c223040f2891d159a04a20f2c4f70022003c003877701b20f9411786e90de600a4527894711821bbc24c8495084e0f7459886f883c70f940ef813b049a171c0088007001e1b9c05586d3049a00e401b89b115021c04589870483bf093414e83e5006600d407482bb049a171c0088007001e1ddc37386e90de600a414481df0dae0b6c50c829a83bf0f94019803501d2077c12685c7015608bc0088007001e1ddc047808d010a00e401b81e305c6046c011806d07f2091c4bf888d072e150c62d81fb040a079452c8bbb0a550b8e047808d010a114422c8397048e25fc48d810d17c1091e1268011001e001c37386e90de600a450e88fa83c7093414e808f011a1a44493827708a20e5c0fd82fe83bf0f94019803501d209342e38011000e003c3bb86e701561bcc014817b048e077c0f1828905362f5416d888d0d7e251c37783630d22151c30285a90b420ea4171436387ca08bc21386f90022001c0078777010a00e401986f300521c1427b88c1133e0cb41b883f9137624c2123c24d053a0aea0edc007001e004436283e5045e1ddc37486f30052076c37c84270dde091c15c89450da5091e1f2815313b5076e1f28007001e00443628153006600d40ed80e90572065a0edc1db041e09342e3822f080e10ac1a78007001e004418383e50eee091c36984ff1342063445c83630cf20b7421d86c311420d3c12685c700721ba4379802903520684380838f0c56231c22f8705149e1a52316c1cf013e07421b1c24d0dd200a4319885d0342073c0e8809f0081091e01b80331109076e36b824d000e003c00886c507ca054c183877700661ba43798029006a03a415c86d309fe24640c48acf117223041b18a9b092a076c06389c71682091c0e74363849a1ba4379802908ca117c31385df06c5152608d811500da04041cb443b88ca27721f2c0110de1050632d8140845f00443788033006a03ac008800f000e1ddc01c8033006a04ec1178495093211741e684190df2267c196836f06661bba117c13b0022003c00387770892111c36281530dce100c003803900661bcc01483e5045e251c27088950ddd0f9614c830c849b093436d8037006a0ac400882b50de1093636d8037006a0ac40088007001e1b9c12686db0d960adc54686d285c715a41cb424d8db6023c046808512fe0bd43868011001e001c16f80ef0dcd05ae2a1816a808f011c48f416b8a5a013431683970c9e058c13c831d002a003400b8a430d820ae44e9404d809a209c3288831009a209c0b587cb0c260934394870105c61ed416485e90ece14b40c684ff16c61302171c04d104e05ac3e5824d0e520a2c4d78783115a219c3b3424d849a0134413872902d61f2c0b080b50e02184c171876707ca12b425385e908ba14b40c6883109fe15243fe83ed098216cc32785f310650f960268651104d0936394804d104e10a43fe8831049a0f943b3843b0a92194622b87488a93))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa1cec25d18010d9605a87810fea0d94390842707950d962b687810fea077c1df87950a161f0c390805506ca1eb416a830b048a22844da88fa86cb1e043fa80b5102a15c428587c30e4201542b680ab07860ef4384839d102213dc04e858b0ef614b40ef83c10e821f5444a824d06c90e76302839d0d5d1c261e183bd048a300440882f904dd142e40a850b0f5a1c84183879d102213dc54182450e12253c53c479d8c220a04384450b902a15c4047856d0f021fd405a83070a161e5e40883e5129e2062285c3c107860ef427b89bd0926162c53c8b74877f15b43c087f5102a0f041df850b0f2d15c64a785708f37093401c4571902a0f041df85710f2f0aac40245718f021fd440c856d0ae11e0e0df89168f0320541df83bd09fa278a2b6c815095e02d4272856c8efb0a042f1456d877e0f0c265446f8a8615b2055c46f016a02ac077872e878f03341e3477784ea099c04a47678e1a003a3b2c00919111aae45e86ab0229023614480b5168e023415147478a222e82110c92304411c9e0ae88da8df7057432746bb83be015428b4687856e19442b580550691178e15c895e8a7b093447343db806a180a168c1e30109096e0fd852a844b078c30882810a7e07ec2d0420792c62282050c57f150a1342047c2070eca02843e483db0e8e089416885e908a2116412d808e85a302d43e48687105a1e040c782db11f6313c16887b289a300d40f18134844b1d1c05a80a10f921a1c416882b044a1ecc29e87810bc614b416d854509a220a22f1c5e70f02178c1ca883b0d75178e5238101117a1aba29ec5430a96291c2f3812e844b0b0c4d7808f0f01081e1ed80a10e8e14f43d981c9016a1f24343882b13e20634103852d044a151c3c082db165908960e486fb0fc220a461489ef15260892103c1c9105627c405a87c90d0e20b439385e908a211645238207105202743c0856d13620b4617a879a840f1abc2b48151176e14ac4bd82d1040e2ee43bb453d951a1f2209ac6030b42321c09c86af046e1b0417f40db826a036a1accaeb05a502861ed872701421d9429e82c90f6609fc2f183070c9e20a44168a3b06b11b8e39186e28e1b013c36545e3850214f64d1874681430f6c41581c9014220a40c685e313e214f41f289b105d61e6a371c2b50cab0c7414286ca8bcb067401c45e3839227c4416818d0a7a1bec3f088090e8e178c296853f0a8a2a4c26284c1148e0cd4258843310a5178e0c68bd30bd2114452389970bc61ecc4d7825f0f0212bc13d804c8bc72f4c2f48451148e1c9c18388e10e1a0ad421f879b050a26c4026453d8caa1fea050c18d0e4e0f6c050882d060e0b943d989190f021d1c470892f0a7a291c22889670c9d14f60e485430c9e018c5688b9518fd0286393830701420f6c48c87670f021e6c15a87470dc61b6a1edc53d0f9221fc53983db0bc60a2c2ec89190f021d9c3cd87270e8e238418c86cb12ce018c2f28bf502211d9e48c80b514ba176437d87e113ea26f44ee81a10aa624ac37ec28b141627fc16745e38a7a21fc1ed87c914e60634050c7b310561f2405a86fb0fc20b7c3cd8289168e028416e867910ba0f460d082a08143141405a86fb0fc2202412a85e303aa05f430e863101422d0402087db024e17cc2ea85d710a614e41e885908143095405088988bc7095462443db8eca1c9c29e87c914e621fc05a83590aae178c3cd89bd0f661f241ed87c905721d1c470865b919e03a22f1c53d0f9221fc539835905be28ec3d94409816a26f21acc82b06b206740df88a10f350d6627b80b50f920ae42f1879b0ece196c3fd833306b21ecc37e827308111bf63c085370df9102615c81e907b7013c21f4359816a29744d789dd11ba1e04495827303d200ec1ac835d08120f6c4fd4767851202d43e482b902f60a6c3a388e10fb6031407489b3007601543fd833306b610fc1ae87b30b0226f22f1c2b90df61f8436586f1012e013c15882df03d2031406a87b302f6207452e8a4f11722744474453d816a1a1c543882d0e4e20ac2f184f70e8e02743c0853d011d027616d809c8d3f17f4289459d856e06fc32d453d92ce1aba047c0b50d0e20b439387b3151a23ec3b2808f06361d1a047c7b305aa02d437d87e11012023c3cd450d948a0f160688094863728a417d8c8f0e02021c18d408d811a0f1204fc7690a1a30b42ce89a10ed206a428684af185a244461a8a430986255410a809f0a3a0e8c02086310d3e14f23a4c27f130d1ca62ff8987087d001e0038a608593001c16440f7800e03da391c007116d1c360038a8e8e13001c53d46b3800e1aca382c0070fad04be003812e828f001c0a34701800e26da37fc00712c9009600380248df3001c47a46f3800e214220dc00708351bc6003880e8ddf001c39145ff800e17fa2b5c0070ad5145e00385168dd7001c40d46e9800e202a371c007100d0f9600383e484df001c13746db800e1faa36bc0070fb109a600382688653001c1944391800e0e42369c00711490e4e0038392870f001c1c346cb800e1f12363c0070f5d1b0600387968d5f001c3be426b800e09aa138c00704e11aae00386ae8c9f001c32744ed800e13b221fc007087d02560038094846b08d40e141058f16041439a40658f1a1cd4032879e8d3b11a453484948d3709542c646978a220fbc34d457d90c2) (ReplayFast.packedGroup 6 0x29d40d943d185121cec1e887db018e135c3a580770812148439c44d7914206844d884d708161f6c06382890e762fdc39989af0a431ac439b8097087d135e1fd86cd0e7600f42e3844508a611342028a010a360ccc19a846a87a30a2448a81c905121b3439d803d0b8e1f7c27f840b07f60f2c26b83d10a42066c44145218b8e132423544d78baa1482264c333146e2dd44cf440b81de1ce21eac0a50f2a12521a8c2ab133e0d4424943a5814a0fec20289cb08190296052849487431d5438b87a50f6e1cdc14086111345026e38f89a30e7d00f623284070b8e27dc6258841145a17d447280c70b6a175c2ea854f0542102c0ce8233067a132404283d509c2124c04d8549081a1ebc31783a106ba00f401f409b88ca171c51685d713ee101c62585f50baa210406388e5054208cc2da840b09920f54249819d0a9e0cf404284e1074a2d34201835c8133026404d8496814b029424943a580ea11942038c4b145a17d426b85b50bae175420583d50686124c34186850c7e1adc1d285910ac1135e232855e866317642e08a2d0e8a17cc23085f10a9e298c366873b145606fc52e85530f3227ec1ea84d706621cfa26fc3cb0ff9131e30387fc88b7186c317418190ba1eb40c08291034205c219cc3350f65051e060814707160e5422d86c300d2150c38242a580c610fa0a3c581028e1e42142c289186a2704152411f815615fc3858285067220e408f87d10bd2115c393818d031e1db44448806823f20e419c82850fe21c2c2f484450b02115c19987270e42061c202876d0b6a0ff426f811f0f750ce6142852d0a8e1e240c78a3710710a16294876d050a1f442fb880b088a115c41c84c706721e22294c2850fa2200c2fb85111016115c2948838850b0a143b68281100d0a164078789135e20343dd8285087d203e13d880d100e1db2406c8030bee14fc02689b10e5e1b8c3d1480b983617da404c3eb02aa10a425645f7815616045118789031e17dc3dd828b1359201e4d1872e8bef16042f485450d562e922c0c45119a914a629f84df0f7626bc47d878902f609dc10f85290b41137e29f83950716306c22284c70f1209dc060845b0faa1b0a19cc72f0fe21c2c3908a8d10061eec43684ed0672137a263c7f10e16063c16d8aa3135e21ac62885bb106e1eec14687a3100618741798631098e1db41288b3709fe158e020822a898f201c26382f1012912ae05584aa89970cfc25783330dbe260c4a684cb12a617dc1a98127046623b42c085628b7b16f406a848b0e85061629d85330309201e0f181bf087506160c287b281af033452480d701290e9e1ba83a706e52016278833f0995047e16a828b023e216c165415982b20252263c283098d1ff63658163000d1fae1a48036815b089c10f80ad025704ac3f5426b84d616920a7c14f02c602523fdc3eb06e91fde1f886ca8feb056c22784a88fd708ec04a407f8a2201fa029c05303d91aae08086aa8fcb035415a816101e21f8602886ca8fb3110424245a78c0e058c0a785a68faf150c4bb407980f22622046c07901191f2e03c8a988f9301e4519446b80f211aa3e2c07914ad1f0e03c8a408d4301e435047b580f223023d9c07910a500f603c803c89eb01e427a47af80f22c023d6c07914a11ac603c86b08f2f01e450a479580f2271a2d7c0790b5d1e0603c894a8efb01e451a477b80f22c0a3afc07916811a8e03c88708d2b01e4517468f80f221e233ac07914fd190e03c8a5a870701e41c1461b80f2186a313c0790c4d18fe03c86a28c7701e434a463980f2190a314c0790c7d15b603c863a8a9301e431c44a380f21a3a1e1c0790c510f0603c88f6877b0f9c256439d85360a2c39b4081879602021bec0ef14350dee1f6836e86f30fb40b1808e86cb0fc43274265894e02ec25140798ada01e2040c4530bd101fe1f585a880f301e43c087f480f30f043e180ef07821f0c40a83650ebe0df403c808100fe0de41bd867504ca206412683c3077a15241ce88108ecf11e44ec474186ea0dcc1d3800c87830c1c1e083c30e8217d453c47418e821e5a2d3c09504e2091c2d34749885205842564741902a0d943af837d06f60de4040807f00f20f0c1de85050b1614b42f48445155e115c55f45d38b9a017a1c7c5d3071d10362e9840c8e4f1e044a347218f022512096c5cd02591c260178c928d670ae43b3438d8b9e0e320d3c4ef034d185e288877c8c2b0ae4393453d884e14f2309c15d0e91183e2e689dc81ef0ad407b40078566001a245c0890d6502ae30880aa8857122c2154431891610c2216c48b085912ae245861687eb122c1fa43f989160fe21f9c48b07e5121624584848907122c24144878916121a047c4ab011d12a6254808e894f129c04744a38946023a256c4ad011d057e0af808e82c7058c04741498292023a0a6c14d011d053e0a7808e88e711cc047444f889e023a226c44d011d05860b0808e884b109404744238846023a214c429011d127e24f808e8943128404743f187e2023a1f6c3ed011d0fae1f5808e893b1274047447b88f6023a23bc477011d11d623a808e88f311e404743e787ce023a229c453011d182e305808e82ab0554047415982b2023a22bc457011d126e24d808e8c0f185404745718c1e023a285c607011d056e0ad808e8797184c04743bf83f62432055c6050c1e)) (q (ReplayFast.packedGroup 6 0xadc06a88a900320b0c16c8c430ee60abc11f86e680cf0b5415b80d51152019c45d8c31055e08fc3d44067856e035417982f1012a013c17a80b501d9003e24580190f8e236424580190f8e0adc00781b713f20bd43d8806717e6188a033c067001e06dc1b1877f177e2082033c00f036e0d8c3bf848b056e2f1400c87c70d0e208441184f708c5003e039848b00321f1c15b800f00ce2dec4fc802503de1384311882108c60adc245806716f627e403980250c4607bc0148073056e122c0338b7b13f200940f781e906d21b1c079406780e606fc007832d031e229c411400f80e6122c00c87c7056e1dfc00782f516f6323c3d8827502e62fcc033417380120cea033c38b0762019c110400f8efe01cc24582b7004a0ca400789e70d81003e3bf848b13f2003c03982b701c606fc3a287010a1a03cc5d983690051003e15b82771046003c3a3851280e7122c15b81f3104601cc41081e30a22138c3bf81730c0e07640c98b7b0d9d181e2458173091617ac00c87c7056e037c4fc86cf0e8a038c03488730a19144e245817304ee17ac00c87c7056e151c06f89f90d9e1d14071841b163d05ce0c8817289c707cc03988210a22078c41187f9099f063c0e04073904601cc3bf853718660064039877f0f8e07cc27081bf08c7144c2a7866280e701cc0df836389160adc5bd89f9191e2f144f3889f0d9d01ce2bf81f30052015400c87c709160adc6478087113e01cc367806110e507ce24585eb00321f1c15b8463191e021c027836303e6227c5d986cf01be208a0f9c3630916323c3bf804f010e1fe415b84cf104209bc0f9817b104607043fc44cf8a6e254a1b1c34906c5118e2458c8f0c0e208402a80190f8e0adc23181bf03e209d44118aa30efd118e04b8055069e1f7437b8033095e138c1b983710ae610a41e680bd077607cc0ce817b099a133c2ac83410d061a2432186390f2e118c24b460789160adc64786ff0d2e00cc0df450d856e1432245c0190f8e03bc41243b7884a1d9a18cc0c501d10b9e15b874f05ce209406a88a911450b9e2e1870b0995037e01084e50b86037c647870b0e9e0abc2658824855f0adc48b81bb01ad037e2e1804f019a0adc06f80ed891603a206fc04f00e7033415b82f5145203a46188906804301cc00c87c1004228a439f4073856e01cc3ff80df100627e415780ed0d7206dc133c02903dd038e13380e281db01cc3ff82af01be200c4fc82b7005207bc0f981bb05ce1ddc06880ec85cf1ffc5df8778855f05ec17386b903260aba173c17b03220abe4b0877881bf00643e0865d00e700643e0807301be1ae40108173939a0a0c64740df80e600643e08021056e012406f877904ee07a40dd82af01db0adc522873e81bf00643e0885f031e0b6c14d407380321f040bd80df0d72064c3bc82db01da01cc40140ed803203bc3e040df82f600643e081910ef20b6c010807390be0a6a010c0ef1005006638682b70d66245c00c82e701d9006635982b700422dec00c40218e461acc17486eb02e6002c0c880210c2e0bac21587f70c0e1b2c4c383b7134601ca010c17303221acc15b82e90dd607c406f802908520bac16f831911a228f447e87b680331c8c35982b705d21bac0f880df02e60064365802106d610ac378c3f10051006636780df05d60b7c36187a9147a28ec26380188d670abc378402180421fba07bc74d02a6037c359880101ee208c02a82b70de2102c36582eb055e25b441c88fd10691bc615b82e70de11ace15b86b301aa0b9c38686f18bfe03a2359c0df0d660314411857316711ace15b82e70bfe1c3435980f08d7706744a646b390461acc175883901be131c4a488348d670d3c215452990fa20021dbc3b70a5118562d984cc878b015421480f082e705cc391800681db17fc15b8615078a03b228bc04f16fd0c66410882514761ec20b9c3190c22037c0b982b70d96013c01481f282e70c6402a82b703d228e43654113887a120a06fc2b7037e1bc406f870d03d1037e386851709c205ec0df82b7122e0bac089819102e6153c16f86bb103a02d441485f101be17645b94113837e0adc48b82eb05620334365815d0112145c270817b0de21acc16f86bb103e00840c987ef01e60f34413854f0af20e2c1ca83f31242127c089874b0b1602d441485370be217643b8482b9002285c3c348299006285c3c44827837e144a40fc3930af2144a40ec6f10d6620d440e81bf05be1edc40f82eb106e17642f8854f0a25207e0df8b64903b0adc2e185c5037e245c410481b88661eca40cc15f029a02520c1c2db11f62bc40c1885d102b092418547df8e5603bc41b874b0fbe31444d7879f05ea1eda3efc7df0f3e1e1417a87b711f60c6c6164811884a2032407c3ed0129203613284a70d53180c36086af04861aa2405c4790d82201e0af87fd87da023a124c25704920f0a3efc7030fd21ebc3db87850e96030439580ef106e1e4400c825300d21f7c006806b02a21aba3efc46f1236064c04f47af85aa02323c8c6af05ee0be40a889aa8e0b06e43cd461b946202522fbc4a9094e0fac217452987120f9c254848982721222290c3d10e1d135e3b0863a881710a44eb43d187a21cc401e84d70e9602ac205816105720a0418e44d787a21cc4366873b007a171c1fd80770e720f2c1648737147627d412f8a5d02de) (ReplayFast.packedGroup 6 0x1c3b787870b8e1ccc144814d00f201dc3c4844508a2116412c8a0904de0ac411688a105af001c3b78775033a1d7c33387508563001c3b787870b8e0a24222826f00f2096436a84eb043615b452682af835a228210dc845035e086a137cacd0545096609f8670829b05343bc423f8d7a06b42b24221861202320a6c78700f2140c03b87890daa0ccc0a684bf0b72101422285e90a16112422387ac83e7115c2f4414d80f214d429783330f0e01dc3c487750daa05342f4850b0e4e061c31581d98f661df455b414d8666111420285bb07fa2d743e240798e261e1c0f787710eea1b543c280ef0f1218140f987790a2a13f439981d90e421c9c3a881870c3a18c44f9833d044214b42f486af088a114422c8097080a282401f83fd0a36053403c422192a61a320f9c78501de1e24302871303e6076439941f3800e1dbc3c280ef0f1218140f787710e6607cc2f486af08a211641f78a090ace243c28889b10ea107ce003876f05121ccc3c280ef0f1207bc3b887750a7e21dc23681010efe1abc42182d3012e0f04575834a83df001c3b787750daa1eba0ecc45702aa17a443b847501be165430141bb8922123c1d280ca83630f2c2f4413382a61e1c003876f0ef200f43bf8427026603aa059c0b308ba0d9a099c779009601440a98b590f0e001c3b7803d0efe109c2f589b1083e04cc3ec40f182a6001c3b787870572015407884270efe00f43c4860903332bd43274137880216fa07bc58d026e162a003c0f7000e0ad4389415d8c221e12079c429019b014407940bd82c210a43f2831d05d60ba436580bd100e2fa42564007800e03dc365815d0e25001e07b82e905d61e2416f87710bb21e1c2e087750daa06640d8831d000e091413887510f0a14142f98a5d14c6118434a852d019a17a20d8c0f705d60b7c3b886cb012e18443c485d90f0e170407b83070eea1b543c285f30be22974531846116420506314814101b1066607b83cb01ee0bac3c482df0ee217643c385c10d960c7405e85f308ba0334254414d87460e7c1ae41438a321faa09bc0a70f01048e30682ed029e12a207bc0f70ee62a34091877081ef03dc3b9812385ea03bc3c440f78ea21dcc3c380b50eea1b543b888bb051603bc3898789056e003c20380f70ef213f414d8b5d099605ec3998659037e323c4fc81e9012e0544524824501e60314189842b1536048c0a140f78e26003c14583fb016a1dd436a805501ee0a6c0bd81870b3a12bc31585bf0bba176c31d8335036103de3c384f709ca1e1464782830b9103b60ef8704819b0c1c3c38445016a1dd436a873308a2116422b8a090a361c4c00c82eb0ea21e24143887509fe265c2028335094618ec3d687f30cfe097c5c14073826e1212024c47709510086396876b009220d401081bf03c601ca010c0210ed603dc3e78049106a0d5c41c800f080e0adc01980cd100201542888073037600740438c8e803b144413786f3012a007444b40cd8ed6003c35d876b056e003c20385730562031459c407381ee1f3c1ab8839056e21a464740678a22019a00ec3ef003901263b580f70f9e0d5c41c82f500420124039801300120662039c76b00421e1c3dc804902f60adc066802501da2efc039840b105501ce0df80b501ee1f3c1ab8839191e013c00782b7094a20040ef83bb00e60dc2076c0f70f9e0b5c12c813b061d03363c38bbf036e003c15b80cd03be00e405a8072819b05ec41540498ed600840248787031e20aa024c9bf0b3900863b580f70f9e0d5c41c802105f61c043a64021809203dc3e7835710720adc01080cd192a323a024c0f70f9e0d5c41c82b713f203b2010c2b70eb601240c980e300421d34034850d01e621cc1b48bb280431d6c02480f70f9e0d5c41c82b7191e23240ce81bf1002003c19f84070ae60adc07b87cf06ae20e46478bb309c20124010842b01e2031456240ed802606dc4648c8e81bf11d422684a881ab194c01a81c506920392039c33d165e260a010c021027605540af814d012a0bc4618830c804301cc0108357191e20e2010c073056e00840788b71019a025444f81bb01c6064c426817b1961008603982b7004206fc42680ef191e1eec16a88fb02f624d40f44021885201cc272802101de037c36082e680e702d400782b701aa10a403980ed09ca008419f81d9033a0c6456241d980420adc13a81e902f60702076c2b7010e227c00781bf16f6279c35c8333133e11144b386c480e70adc03981bf16f62322039c42910020adc043889f001e01cc3ad86bb16f5035615b80f280e709d45d98061017e0fb4378406780aa10a43fd400f856e003c0ec842700ce00443c14067801e019c15b893f037601ca033c00f01aa108409c8173056e22a40338391090a28943624067801e035415b8049166603b4033800e83b30764007813b01da019e033830c83b3003c06a82b701e201540278917037606fc0ec809482e7003c06a82b7084a245c0dd81bf02e61d0c04a83c503b304e400889d882e7013c0af80f0820f2ccc24a40ed801e0adc06a88a9003203b4373893f0b4606ec0df8427002201ca076c0d5056e012407480ed01121d0a076c019056e0354522873880e70adc2d1842501aa035c0618bcd026211043ec82f5020d019e03380d500320adc05a80730f4a0bd417882f3012a013c076407380ce))) (q (q (ReplayFast.packedGroup 6 0x2ba40d3436990020da441143b987d61d22152c15b089e04041528116876310a425343a5802e003400a832a8747174459e4121916a04821c8c45308ae28021bcc5c30c29023e40c808e8477150c295823b040a0bfa1b4c2b505d61f842de4367896e068c5bc43638db6001a19fc5cf067e2b6436f427b84f6001a198c2b90df60cc21aac78d0f8e1f4401e87ce868b25e4104823900d90c4e189874c86630c7417786ea86270c4c3a7870f0c120ae44d7800704e61bec18e431386620c4c39a85210e8a17ac2bf82c30c1e28ec22e870f07960ae40b08425094e023c22989c307ee09b420f433186261cd429085d9051e171c0e48a3b11ba22843078a6314ba10244d784610aa6222c167816d110e2502189c2eb09be1d3c27b86cb012e0cc2165c2eb00321cba158c4af040203bc265425784360c4c57882570ad9099e2308afc84432f2c1ec8435092d086e09e813f0ad907de2238404835310141fe87b2826b106401a85a104e204d20acc419006a078c26886eb0b4105260a4815883332d4c01f415d990a0fd2099c79300321d72081c4f700e103c6397803d0e49029e2ab83410d0a03c446a858d014e0f4c3bd40f18a6214e45748afd094502ce12a889880f3176416c8289016a0b2c0fb85f314c627fa039c0210f4101c60c784c4804b17642c2400780f21dcc01280070ef21e1c1e581990daa0a643934025800e1e1c3bc819906b614b42f48445053216ea003c0250efe001c3b7878700e200f410d8787000e1dbc012877f00e200f403c8773079617ac2f4807312ae1c4c21481610912129a039c787004a1dfc003876f00e200f403c877307960fac3a4871280e301c410d807100f21dcc3c486090e2610a4176822080e301e43b987890c121e1c01281990e661c4c03885e90a5a01cc4ab83e5053227ba039c0790ee618240398525125e2822039c60305de120a038c0790ee6001c3b780250f121ccc389815308b21144504807113621d4402a82b9000e196c3b740718c1208b417781130c05012e22f838e804b00942138712804b1ccc389802500f21dcc0a9807300960ae407883c4809701e43b98153069e1d4449780eb00a2012c038811b08ae04cc327878880e703143c380070ede0a242e382a2804b01e43b980250c121e22012c0790ee605743c380250ea2001c3b782b100e6001c3b788a1033a1e6a039c5050aae06a40594025804a1dc451d80250ee2176415880070b0a1dba012c2b10bd6099c2bf8345004a0934081834700e6105a012c267004a0934003857c804b1c1412680790ee6150429e805505721afc01283a706ea2f3c1fc4345800e1dbc3c384eb06890ac63c380070ede138415881df068b155c2e38a2b0b6e2c5c1518a0f0be90ac6003876f0ea226c4003876f049a17b43ed426780f20f2c3b941bd837a178a0ccc0790ee606643c28611000e1dbc4d0875111120d9a0ccc787000e1dbc4d0875103320a2403c87730b8e1dd436a857f09ee0a6c0bd81870c56187438985d30d1218c415c877105920f2c01e877f05420d8c0ce87790a2a0f5c1aa89f30076099c1a241998f120ac43a880790ee618243998713057206621b3c73313461c4a1b1c0790ee61ccc40b8712847f108c11f42b1800e26843b7423f88f20de43274221829e129c256847b101d07be2bf88890a2216820a6c8070d5d01e63c382b1029a14b403c807709ee23cc0f7895313020ccc1eb825d049e2b1c1ae858b0aca299c01f41ef83de0e64158814d0a5a01e43c384f711e61dd436a8221070208fc2c683630aaa1f2a11fc78700f213dc1108a4f0eea1b540c3861d00f209743a8824f04421de40a681ef07620ac4296878709ee23cc38980070ede171c36a86830ada210c3bf83410aa21502110c779029a07bc1d88399056214b403c878709ee23cc003876f0e26171c3ba86d5047e09741278751051208841b3856d108609bc3bf82a10efa15040d6862a86cf0a2431f864507fa111c21b8a4d0b7e05bc450423f83de0e64158814d0a5a01e43c384f711e601dc003876f0b8e1dd436a858d05120d8c156856d047e22821b1c13d062108fe11982890c7e111c1378a4d0c7208fa1a5ca4315262d542b28403149a1ad20f7c0790afe05344ab81ef14110c3e1fd84f711e6171c19a830f160a093c2c685910466123c1508291071d0c3e598840c83df053429280790afe255c15880070ede1e1c0f787710a5a01dc3c487130bc2149c30182f90d5e120c45087db0e66067406280ff061e254c4f7877902f6109c56f89a70d7d0c3e3c384f70aba0cf412687790a2a2f7a158c0070ede1e1c0f78771029a01e403b87890afe171c3ba850b12ae0ac450485250d5e0a2445087db012e0674301845d08f21dfc58580c7067a0f0407242b1829a1c4c22983b90e66055408d414d80f201dc3c4814d0a1617a410dc4570e650536003876f0512053403c87130f0e171c3ba86d509ee086c421813d04de1dfc06c88a10fb6111c21380c5068e10740d6833d0aa21eca10dc1ef0ee201e403b87890f0e001c3b784f705ae1dd436a82b1043615b445081ad0c390ac6003876f114207bc3b8807900ee1e2416b82b085cf153c55942d7812e1aba158c2b1088e11243c3807909ee05343ba86d505ae1f2c2a78b05049e29c2158c2b10bd2053403c80770f1209642fe82d68563) (ReplayFast.packedGroup 6 0xe422a1c0c7054514e60d681a30ea5048609081f08a631b2436c86e100321b42293c0790ed1149605a84e5095e0c2c1868b6d01462d6a147c28f04dd0d1652784c5098614d43da84b3035108ee257833e800f08ec003420f841e0d1200ec20f0039038e0718006828f051c00345158fae001a135c26b000d144e3c88006815b02b4003446f88de001a18dc31b000d14363bb800689df1d940034047808e001a26dc4db000d138e477800689bf1a4400344d197c2001a265ca23000d131e3ea80068837106c003425384a6001a25ac6ef000d03060608006894b30bc003449193ca001a245c20f15d509a6134800689132fdc0034477908e001a235c9a5000d11a64b3800688c7246c003444f91be001a218c20f119910be447800680c7018c003406180c2001a0ffc1ff000d09f613e8006840b081400344238a86001a1f2c20f0a9901a6034800684e709cc0034209841e08221e7c859000d088e1118006872f152c003421f843e001a113c227000d0e0e2a380068327064c00341918322001a13ac275000d09de13b800684f309e4003436188a21aaa0fcc4af1009076e21284a680f301e43a5416b848605aa03cc0790e5505b62228a4c80f301e415c835a80f31f7c3e6815300f20f2c22b89a3022a04c437540798fbe1f34198883702a605b400c879f0fd21c0c32d8079009e10fc3db416d906a1f7c3e680190f3e171c1988837007a208440b87ff0512054c3f487030cb61f6c45082870076013c21f87b70bb21024531860f0466222c167816d0a460f3c0fc866b0cde1a140ed838286b71f7c3e643318c120cc21acc2331141087610e800684cb1e34007875684c7170414342198baa2ac2105c3fd0af6193431d41f38c660f0a053c4af0aae173458c884504ce0d0405386890d0a19dc3e2858b0b1a0f7413140f183d6014c0f9872b0e2a17ac07887db018a183c22e85d91456086426e843083e707ac38a85d900a617ac07882190c1e1174029843103d61c542ec85eb01e2173446e85f1018a153c5ed84dd08422b4c1b0887b0e2107ae396817580a61b2438d80b502ea1c64105872b05be1c5c0f584f703e61cbc52e8a630d960a1c04b86430ad907ce0ba871904ca18240f941eb82ea1c6413282df0e2e082c39581eb14760b2a0f5c05309ee06fc0bd82b3031e001c13981eb03d2077c01d8a9684cb27540ba871905be09921a9c25515f10c1631880410ada30dc4ac42658e2e082c39580b500a627a452781750e321b244cb87b5080a0cd418284050bb20a1c33a420b82ea082c4ea871109fe1b2438d82650a5a14fc2a284c509822a4c4e983350962206a132c0530e320a9436487270e3e0f9439780b50e2213fc308871b0bd211141328997096612c4143833908090a9618284af04cb1c4427f899704be0b7c38b420b82ea1c6430881f38dd21c3a0c1c4650bb2294a0bac1750e2e03bc17a872e82eb03bc39780530d921c6c16a818311f6001c5ae814f0e561814227414f858e2bc40a4c30b049e0f0a029c0530a160f2c397812f81de1c62029c72d00a61cac364871b02921c540f98719029e1cbc0ba846904ca1c94387815b0bd214b408a80f5054a063c14c8007183a082c0978716854b13dc05a8a4f117227bc26084b308d509960ba871f0846053c39781f30e321c3c0ad84a7095a11741f6860f047f10fc38b4175829e1cbc0f9871902ea014c395872d1186001c14486c90e3614b42a58543126e0d6c4e9870f0ba60a9438b414f83e61c64144872d00a61cac27b80b5072e180c121814f054603141328725047e108438f833d00220ccc1a9822d079a118c254426583e61c641cb82e50e2e26bc00386030486053c327840706b2113406f826507da10ba1cbc72d00a61cac364871b08ba11d423c8725072e0d64003439789ee14dc0c78bbf11861304259838e86b31c3c105c457041617a42a589d283e71b2438d80ef0f5e1cbc38b8c510e1e001c22b820b0bd2152c4e98475180505260f987190e5a014c39584f7013a001c077872f0d820bec387845702922e12182c2eb0e5d07ce26f870f02b6115c16f8a0482eb07cc38740538ae211b439780ef0e3211a45fb80070bd214b40c7872d00a60fac51b871e80a715c423485e90e5a11b439780ef0e322fdc003818f0a5a27bc2b884690bd21514396846d0e5e03bc38c8bf7000e063c60d89d30a5a11dc0f18281098e0e5c2d384a9027228dc2208095060a1c7c0ba835900a511de2b884690bd21514396846d0e5e03bc38c8bf7000e063c60d89d30a5a1c4427f8a370e3e07142d384a9165a11dc16c827115221c5a236c57108da1224231890f093a2b0a244c571090a14b42a285470a7e001c4e9847507b612bc39684e5187512162b885e888db15c42348c1b0ae211a423686030b2617a2236c57108d211d431089d288d3115c3874463889a11a2227c5470d8209f4175871905ea1c5c396844f0e3e1c74231444f889e133c00385470d8209f43878063044e05ec5f2444f85ea1c5c1a782eb0e32113c1a4865108c511a622989d2889f00d463684690a7e113a234c15908c72a34388444f8a8a274a215c60b08f20f6a20fc1c509a5106630e821a880314fc2a2837c87b306ac45043c18b8617ea047c3eb011d0eee23c8810834f155c2fa84ef0aae0f5c1ee83d308ca11a435184b5143e)) (q (ReplayFast.packedGroup 6 0x6d2056c359040d0226288897280df170452e404f83be0154076853d0da5011e03780470e6a013c16f8738809f01bc02381a70e69011e027808901861d3c07780ad00de011c3a684ff0b8e0b0c39d86cd134222843ed81a1034a217431286790d6e192c16e80cb159e24ac2b085f90b66175c431853b0f65030e0568745009e02243a580470e9a13fc037873b0d9a10ac3578097031a22843ed87b5159a1d7a056c04f01121d2c023874d00de1cec290874f0c0a0f6c357845d012e2a6c06382890d6102263a680470e1e13fc0c68a4f00de013c39d86cd015a1d141e8874f0112030c45c84c90e7e0e3c025842908ba0532061c1a11141012e02587b281131d34023870f07a21d3c0c6828909fe171c39d86cd011218243da873904ba0964137875f164d02b602380ad01860222056c74d008e1c3c0c684ff132e013c06180ad0e7e0ccc51b8b75080902b621282890e9a171c05640c38e9a1c3c0c682890b8e013c36687270e7e109c056c857068d02261e5850b0e7201dc3a7404781121cc40278c5101de1d3c023808b81560e0c0ac4047832a1cc4044806f18a2013c077874f08de1d2c045869f01121c3c398874d0b8e01bc62880ad0e7e015402781df01de1d3c237874b01161d1439d86cd02560b5c1338a01008e17944504047809e01bc26d874d067a0aac4c1845d018a180c17186af04ea011c36286d70185099e2e382890a8613dc1cc83ab072e17a41d78371067a0aac1ff87cb055a07a61278b0f160904ae0378429029a117423a8b0b14020cf41d340ad80de013c077874f08de1d2c04587450e9a13dc398870f0e761b341a78333133e02b4222850b0bd213242968397030e1a2c5638a01103204aa045c04f01de1d3c398806f0e1e0c1c3a6873b0d9a022c39f80ad0a16151c1dd40ad866613dc16b83d70e4e112c1ae408b83be0154213824d07660e9c50040898e621ce4037843f0fb603144d9870e80df1cdc027873b0d9a02d4145806f0e72310c077870f0e9e2a344d788fb0e6205ec0c380050cca022439a82a1109e06ca044c1bf056e323c4fc827503d101be39b80890e620c4c037874a81130a2c4d780b5031a0a6c38780ad0116099c3a788dd0e6a154c05583cb01121d2a133c2eb05461cd2056c74d09fe297c07185d90e6a0bac3a7408b8e9a02d4145818d09fe265c12589af0e761b34056808b14d630f2056c74d09fe1d3c05682eb124a1cd2125c5db0fcd02b639d86cd04521cec3668a0b155602b2114c5b30bba0ce426140e394be06841628984815b1d3c39d86cd10ba0f0c04b864e81171d3405a8925031a13fc1458997135e1cec36685d904be148446e8a5f0962282c3128aab15dd02263a685c10a0a298c52e85d90e7606341318643009e1b3432f856d0c5a297c0da404f815a022c62180ad0e7203bc3a786af01c602b439c808b0e1e0b6c13a804f0112025c1148735095e1d34272824b0e96211414480ef0e9e170c36682670e7e0a944538403114206b4526856d0a8609bc3a2850b1032109423c87fc854b0a640454267869e0704014817b032a07b2125c0ad0e7203bc3a7874d01c6022c16d80ab070609dc357871d0e7e0a640e04229815a069c39c40e3811602b439c80e30e6a310c0d3c0ef05ea1d3a079c45f1515038e4d88730811702b439c808b0e761b34046408b8e761b34068861d011503461468b42811702b439c870f0e6a1b3439d874d01c6022c1a780f30e62003c203803300aa0adc323830d027604f410d80c904522a6c246848f133e0cb407480d1012a1a5c3a584eb049e2c8a079c4f3166e049c30c861d0c5e0104079821b061903ce1258c54811702b439c80e30e6a1cec366873f01e602ac3a582c707ae022c0938969164a1062045c73f07ae1d34278870f0b861cec398800f19a2022c58d83ff0aa20cbc22d803e81e71cfc07187350e1e03cc0d3800f0e61069e39d86cd0e41049e0bf828d053503ce3a6873f09e2038c056873901de1d3c2e1873b0d9a0fec668838d067e260c23381a681c71d34056873901de1d3c39a870f0b861cec366850b01c61cc427980f30e7e00441db874507f6334409340f3815a1ce4077874f0a160bf4387842910161d1401983fb01e60bec04a894307da0dec4ef84ac81e70bec40c40e38e9a02b439c80ef0e6a1c3c15b800f080e00cc133842900aa019c3a58aa301c620645b880f30129038e17880e302f60e72133c70f0e6a003c1fd874d0e9e142c2e1873b0d9a1cfc66884e5024f0e3419f8983024e069e25b8c3c82571864317843301be1ecc1e683f7065e0d7404b803e815b069c3a58611015a159c0d3874b0c221cc438789b10dc61cd2056c1a70e96099c037c70f0e620a0439b861100320ae44d7838309120cc418e89c3025602b4111819300dd099e0e48737034e1d2c308874d15a61cd40c689190aa60a920d3c74d09ca170c39d86cd0aaa18241e5874f0aae099c15e873706261cc40d3836710ba1f1446a42bd8aaa18243a78557057a255416f8734857b1554304874f0e9a13941e589ed033a15fc183873b0d9a1cc416f8735007a029c1a783330382254c1eb802902f614dc1ae8273057915562aa873106261cdc2b3c2c90e1d15563a685550e6a06342aec9550b0627ba2aac70f0d5a154e15a872306c5153612188188a9700c45134547889a) (ReplayFast.packedGroup 6 0x4d627280828263062c0e040a18ae20282041c1550105048e37a8b890535037e29f825b1026135206ac3350ce902861f581c5077d01fe140807e8107020c5c7808f810227f2041c0830ae2151c2f4408380a6151400b800d002a0ca419583830a5a063c51b88f912760fac0e2842906d900462b881550022020c29685450706023c0508475171e063c02983b9146e24ea050c08f00220d94091408f8bce020e041801108da05840aa857101be0e442b88011024611ec13886010b49020e1b280118ae20044098808308a60f9c1de8147103211b2041c131090a0554098815f011e11e423d8571093a020c0508135006a035452a84e10b4a09ac0ce82451891020e0aa815f0022274c00a8017001a0ca4195808f08f612742b88131028e020c49d8479034e2a7a0a3c56f046e1692047c1890ae20f6c0aa815f13fa003400b80150656274c0088603082e15bc0a3808f032a24ea0c4c0110ae220320afc0110ae2057a098c131002215c40af8b8e82630e0c0c788b10261057e23a844d101904c61c1854502aa15c42bf83db085611d44718017001a0054195834d01aa1a34270815e802305542bf801108f211d409885450706238c5c78017001a00544e9832b085224ec27e81890d1a03540afca55033a094462441318ae2004424d85e8802305542b883db02be0f9c1f883eb093e1b0400884250c3e15cc301854f0ade0254098844313fa07e454f4189899e27f2008c57107b6057c1f58011093e0f9c0aa89d30cae057c2b8849f094217da0afc1890ae20f6c0aa8053085210940af861f0952037c2298147034f27f40cac4f1047506260aa85470ae21aa4254415582aa05ce22b804682ab15c460d4147889a114c54f411f8d5e09f423b40dd884e0372085c1df09a5024e2868193043901de3c680770f3d01c61ab87ce80a300fc07786e100a2063c05a807101261f0408585b9023e1d5c27f87b5050e1014093c3350f59047e3e684af038a16cc01f804f0f8e0d5423281bf00da153c5fc410b807e03bc028807101261f043e686e10f7a063c05a811f0eae042c14e828906aa21ac02788a713de0cd42998213050e1ecc0d68984809f109c02a851108aa093402783b30e81047e02380ef0dc21ef40c780b509fe1304567852d0a7617a42d882870f66049c10a81cf033a068c0e2843a821703bc3c687cd0eae099415b8055080e042c01981bf178a15aa085c10b09ca15d2085c3fb01de097c1d084c3065a0bc41798697012901c602380ef0f9a115c40487c1066613f4510807081270ccc27e80ef0dc21ef40c780b500e2130c299853b0f5a16cc25981a9086a17ca028c0ab007e03bc3e6804702a620d401f80ef0f9a0c5c381818f0a4e03bc3e683cb0e4e1ffc48c87b7087e014408580931041042e01e82df0f3d03ee0aa8046813b09cc18e403f90721cbc085811f095603ec04e803f0eda02ac41b8173051202d43f8870b031a26842ae8a4f008e1ed40a387bb124a038c147885d02b71adc1e185651371047e04e810b02e61fc4385887f0f5e056c3dd410b82e6047c211810b0bd21114183851b007e1db40c680fb013a0a2405a87f10e16011c459814705361eec14780e3124a0f5411486fc821705cc08f8423007e1db40c680fb013a0a743f8870b0fa20aec3d787bb008e17a410284450a560b4c4e781310486042c40189430cb5047e0238173023e160441b85e90a5a0e5c5d28433007e1db40c680fb0fe21c2c5278a9306722d520b9c047023e20dc01f876d031203ec04e870b0a6e1a6c0568a4f069503ee01f84ff0ed900fe01f809d0fe21c2c07d87af0f7631440adc047116605544b840fb807e1f4443f815a8183030402340ed884e013a01fc09d053a1fc438580ed008e05cc3e884ab18a21ebc3dd803f0a5a17a42c0820509a214ac07d83030a1e079201fc09d039203b429384f702e61f4438587f1007e200c09f8195149e0cb44f7830f0a8220920cac09d0fe21c2c25e88f3015a061c14480b516ba18ac30e83c30d12197c137884311421df41a08551036504fe27b8345030e2d74315813f11e602b414c8af1078504fe297853503b100fe27b83330e4e25440c38b5d0c3a18c401f813f04421f144794173808e0724076852709ee0654401833312a200ec0b94195808e01540b9c1530572196c04e415b85921eec4d7815984e605364d1804681db047c023409d8e5e03b43b687a300321f440a687f10e16011c08f8527013a1eec47d82d501af2d740a7409d81da1db441c87a300321f44023811f0a4e13dc04e82b701820bcc17884ed0a1a035c23486c30bce131a0a6c0ed0eda1e8c05a8839029a1cbc00c82b702e61f440ac87bb11f605ec02388b3023e055408d8527081601a427b8803056206fc5bd8bc506022e343614159829a1e8c178872f1032262a0a6c83901da1e8c4d787bb05be1f4416d80471546047c29340ed8e5e03b43d1814d02b2097402387f10e1613ec0c6815b05aa1eec276809708d2111422b88390b762a040e7813d060a256430e8041033e07ca0adc0ed17260566023811f106d03b602387a31072047c41b872f01da1f440a982b50fe21c2c0a3855310fe1c8440186cb05d2014403183c701d105360238839023e03b441b412b82b6011a076c2550a6e062c27f89ef0b1a030e29b818b0cc22b2c5678a9303fa)))) (q (q (q (ReplayFast.packedGroup 6 0x6d405a8307088a137c1ad8041008a0a24554802a808302d416a828b1552035a018c1b5060e0c8c3728aad0f1e0aac14c844515e2137c1ad814f0c92032c3ed401b800606d400080b5008e0c1c47d801b008a0a245548093051202d40158495014a124c13788a10fb600c452686470436032c0d78351071d00c60d581ad078619240dd402b836a0c1c222840309be04fc1ad401b85b60a6c5a3828d0f1e1b6430e80610d3201d409e8b2b0122125c39383e0800706d400080b5008e0c1c0f5802b00f601f447d800301a211142288495014a124c09d83cd020a0374018835b10ee05bc5038b510036065c20d403180620f5c282825d039e075402086310c5e18740cf8548820b0adc0078a9b018a27e407440dd85ea1d52068c047016a00ac0da81eb11f6000c03d830709be0d6c27b80310e4e037406882b7001e2a6c06282f50f5601543da810681bb293c12e81cf04562d3402083050c5e18d42a4877d033e293203ec047000200ac0da81eb016a0c1c03e80dd09be04141ad82d503e600c40a7885d031a1d6206ec00100fa011c01581b503d602d4183844509260f3406e82f502de0d6c53b8031155a05b43aa8901029e07cc42e416d8a362ab40bf816d035105be055846b04fa1b020b6c51b016a0e6c3d983fd052e06343aa84bb17c503762288459031a295203ec02b036a07ac02382f5063501ee01581b503d60a7405a8047060e01ec03e813d092a024424b8445088e137c1ad8b1101ba047c0018105030e06340078b0b0c3a1c243d683110d06161c3498342823f0b545784105831a034206ec13d016a0c1c01581b5008e125422284df06b62c44223807503d623ec05c84f70c861a0c31880dd001e034412e856281bb04f4588849716160d0c18885891745034625a8754805707ac16d802b15e20342015c0b5005600bc208800f039a1b42068c1eb01a20c8c155800f194e1d62068c18f00c30b6c14d87f3102900060f2845d008e0c1c0da800100c20d6c0558ac305ea1b743d38b5109960b6c435830d06161fcc09e824880c300040f580b500622a940304031805a00c40ed81d280c307940008061036a07ac068848f01ba0a5418640dd83ca06d400081eb008e018406883d3091e13dc12c8003020a2c1406e4105836a00040f58467001e0c3454082f51201037605a87cb07020372068c4f7016a09640238003093204ec09e80d11802164428e853505ea13bc18581050d1e0ff421b81f7052a2ae2082c2330ab22c9c48082b7032a06fc5be40dd8ada1a3c30e83fd086e1f8a068c24f061231341e14061808e07ac0018445088e112424684f7096a2a043aa800f08ce0c4412782610f95000e55687a7088a12d2000c1b503ca02d402383070002000c1ad8aa5008a0a24554806101271c6c55687a7088a01ae23486ae80c324ac27b813f00c201ac201825880d721741e1406186b207a2022c0470f1e1e2c38a86d9020a144c39e82f700d2094c35787010422145403080450ea60aec39080e918ee03743c94003836a00040f2845d00d6000c450406b8156011c3c58361058217a430185691715000e01781b508ba02ac1ed8047125606bc00180d101260c9c27a817b01560a6403540d1836a17ac19283fd07f611c427a86a502da137a049c289016a24ac22e85bf086e05ec05581b50bd6011c14c806b09ea095c1bf863c80d70e0c08f81d880072d1c16d84df088a293448e856c80030a3400181e508ba02d402383070bd6034416d81f906b601ac0b4816f012624ac0d584f7051a000c00080b5027e293c3da8997066a09642df84370d1d024e41e84c3149e265c19a85bf086e189c2ef406b860e011c22e80d105b607e41ad828d02ce0794450878b107a1c5428982f7030e12cc39e87010d5e05c4260806904a601ac04381f50a5a00341d6809317da1d4a0fcc0ab09be0f6c3018569055e2e2a0f2c45d016a0b5414588fb03ca07e4554814f16ba2ab4246830c83f302d416a8af1053a07ac0f981f9001e101c65b814f0c922174064840e83f3074c0a7885d155a1d64246896883e7061c47d41e581de00fc183835b11f605ec16a828b0586011c055886b03b1076e4c1800e83b30e0c26f86030ade15a400d820d126a087a030c0870a1a01840c9822683a30bdc01f41c181de06de357803e836b03bc01f41a780220d6a0cac2b7032206dc4e68bc50a1906261d483f2804f064c0134125824a222a0afc39717a50576102852a82ab0e6c1cf84c4828f00ac01781d0826b11e401f411b82ba167a073c5950b26039a08ac11b008d028616c89a0811f18441c1843f01070fbc4244081902614aa03fc501100101462288046809311cc0ed401180a601442b8844d002212240b083b900fe10941a480470bd2012429682b9022a11043fa85990b2a00dc43289530eb901260088051089a15c42f4831d04e2166c024407f8ae20144226801102c201c6253844100cf0454023405180ce0046008803f00e215fc02880470ae2115c265405180a2014a033c571010613840338b8f01020a0403f85a910020f9c4fe84e7044902060338b8f01061dac274850110020284047406781061394033808309fe13f43ae80a114aa15140404067810604d411281470a8a005c0068015065613f435c806700a5051e09a82250502020c270857100fe16a41f384fd1275) (ReplayFast.packedGroup 6 0x82a05bc36302ae1b2a048c27f0025020e0318094810303bc04180810f8e0714008853f01560efc1e6808791222bda041c45501de02060fd838b0dc21ef43e080110a7e02ac08d81e30e421d5a03fc3ef0b4901d659d807d09f2200202bc1bb01020392011c0c30205007e0de85fe802f04d401f4013835e06ac04a400b8c22002401a81af04e206ac04a820d02de05fc01f800b087a065c2448349006e03940f1819d002622840914013914210c2005c611001200d40d7827103560254005816f00260e9400b803701ca078c0e14013802200243088035035e00fc241816f04e206ac04a82250a7e037c2d28413082a02dc05d831d01d60afa006c2d90f71002e2a283e90b490026005804d00ea0024126833d038a00442bf830700ca082401e82308017002c043843e8017004403a8009049a073c02b800d0bce04042214009801a0e2403a8611038a00e401b8247009a002400982b90386002c19d80e70445004e03a81c5006e091c00485ff001a184418e8597044500260268075038a00dc1238039001a18440098281001207740eb88ab0de500260088075038a00341c4803700ae165400f842d00720e541c1848b009a004c14080b5048e153c219834f0afe0dc45d780230012036c210845d088211fc1698095012e02fc09d81790bde125c04885d50f85015e117800c8027091c1c48611038a00440e182bf0026002c19d807f010617a402b843d06e610b406d84dc80ff165c2ca831d070a0dc2026c6110dc607aa00fc36d003e0dd2006c075038a18440bb800d001201342bb801507c6151446580830bd208ac12383af06e2015c37181c3007101360bb8075038a18440c082e311960e9429f807f0106013421f820f04f506060bb800d00ea071421d8221002905de03a8611038a080c0bb843b030105de0e2817705c601fc4658016840701d40e280370c2207ec0c0c21d002d026e3b587b901421e82006c075038a026c0c08203087608840064231804a1ec2104cbfb1045080e0e2861104060fbc1f1800d03f614fc03f843f0b4208e4104827a840707140088611077e00342a28337045616a42cf823505c61b8c216836c830301d43088455043a003204dc075038a0e4c19583290eb60e1c04d841f0f36091c0c081c30d2e03b404a80db1785060630886e313a5026e03a81c50022184454f803d147e1b8c2ba842d06da0dcc1f7805680eb026c03a822d030214b4101838283030604117c611044508b63b58185850218440a6872c80eb026c03a81850c22063444889ce844701442f441858a5a0ccc5aa409b830218440c2875d0502026a0c2c0510e3e12240a9891900ce04043d541818c2200442bf830704460e2c28d822503f614fc03f811b03ea13840c286ed0fa61d7405a8891031a1c7c4cb8287080a1b8c19a80650302128a0c2c223002208940c287ed0e0e1c843b54109808e089c5ca8108830b18442e08011044614fc1c581fb023613844488aad00fe07d4112857f060e0ccc2dd80d7080a05ec2da85b90d3a12fc0c2818b04f6089c2d2806307e906163688185030e0a6442d815d059a0e82115c1e31259088e11182211275088e0088611044227f400b8015001a1a0418f872114aa078c140872702f6063c1c1842f0163089c05883f48443184410ec54504210856308821183a617a2106c1c512e5082e2ec82cf13fe17ca103c0110f9907f601a82d083f3109c019411780c6045a0fbc45d018a13720f9c3ff09b21f1a0f4c9af0f4903fe07f86e683ab074c0ea41e581fe13420edc29b051a1eca0ecc9b10f1906460c881930dcd05ae0b5803e83ab014450d411183520252023c111008d045e08b8046823304640234145828a011a031c063008d01a6034804682af055c023415182a2011a0a9c153008d074e22c804682030404023410d821a011a07ec0fd008d03fe07f8046839f17ac24341cd8bd615e201fc603007d070623d803e837708b401f41b585f200fa0d7c2ef007d06ae176803e83530bec01f419f85fa00fa0cbc47d007d0656117803e82ff0b9401f416f85d600fa0b6c569007d00d601a803e82d3180401f416585ea00fa0afc605007d053e304803e81c70a4c071414b8b7216ba09fc5c10bdd04f613987288253141434d41078b861a4a082c50312a102ce27d80b2820713ec1a940dd864a082a06bc3fd03ed02f615a80bc81a314dc081409f80f2027a065c02d061902261418088814b10a4403409385061c72045c02d168d01fe29f825a80fb01e4153407b80f230b203ac4ff00fd01ae058812880c32a943c6404584622832020c475007d00b6016803180a60004396402d808e0b5416d8031010e018c0168041040a108c231822302f6091428680ef007e01ac23782f508ae00043d089110ed501060da82db05aa011c018802d02a2018c0b2804108ae116400089fc80830b6c16a8047006201ac016c7b9005a2d442344031836a0b5402381c105b61ee4016800116a2142c0af8a03090211d430d402d8846000422b80ef0bd200ae285803e8037101c1a780550a52220454e86eb029624ca000c01b031e0002001c02d005e0a7c36c40018036000c0da8001060e00c40158495027a018436c804505aa1f243a98b5d008219cc1ad85250115018605a849505122aa4450829902d22934427821a80570004001801b0062)) (q (ReplayFast.packedGroup 6 0x1e03c829d070629b42f481d502da001a013c0170f9e1ef4370808303921c64021878d04ca0fec08287c100aa01140b287a50f9e07240e784f7095e0a2c2df85dd04961ef43708027010b0a6c0c38b5d0f661f14224805c804f0a2c3e781c9039e12bc2df824b056e1ef437082c50192059c0c38171114e06741968b7b0dce01a4013405b82a2051404a4045856e06fc5bd81910b39010e02184af0e32072437087bd0f9e073c14481050f82015402d87a5010a2d1c0c3862b008a0fec12585bf0efa177419c899e808b13dc5a381870c561a245ae86a7095e21141a083c10aa201143be828f07aa11c421c85dd0599021625787cf09ee0a243de86e1014602141fd824b0b7e032614c8228810b1f3c27b87c10e321ef437087c7084e021409d885701d5028e14481ad0541021606c84af0296092c2df85dd0f65016e06080850dce01a40c9850908c6286c0ea805a810b0794064405d866a2b52021c71902021e940e486e10f7a1f3c27b81cf051204143e081df00aa010c09d80d3014607b4122850d023a01743e383fb049602141ac83d90b1e123c1c7408589ee1e541ee8c010b22153c2b28535010a1ad419e83ff0c7d028e0e486e10f7a1f3c27b8719039e04143e0817b0326293c4cb80ed0f6a1f1c14788b9009629f41ec85dd0f2a284432180a315423002069c1c90e32073c14481108087072437087bd0f9e13dc38c81cf020a1f0406c8043023205ec0c98a4f01da1ed43e3828f093203cc02583d91421010e38c81c90dc21ef43e781cf051204143e08055048a143408e814500860a8a02ec42701a5010e3e78719039e036437087bd051204143e080c501d6109c3e383fb01e6092c025863b07b218dc31a86391422017402180a8823307240e781df00aa0a240f68111833a0a82082c4f706661c9c06b8105030e2d7430c87c50c5e0662080c0c9011b108c04640fd80d21d6a071c11f005a2d740a440af809e1f1a041c0af01061d5c06dc001002d02be041876a814b0e5c0c54083802e020c00080a502ca2a343dc4007807e04e400340a5800200b44d087a0813f05b401f819f090502360dd815c8107005c041893d12321e940b287cf09fe2b3c37087270f1a076414489970f6a101419a808d0a5a14dc04f8a6d03aa17a2046c7cf09fe2b3c3e087bd0dc22a4c0c080a48107005c041808d02ca1e92046c6e1031a1f3c27f80b50516265c12587bd0e3202343da8405097216fc1148867058a26140d18727066a17742518685068618ec326829d0f8213643e380af130503260ea8036815f2b34064408d8f9e13fc370818d0e4e1f0405a87bd13de2a4c26284c1066a100c2588a4d0f661a0c1a181f281071f3c370818d0e4e1c640ec80830119029602587cd0f8e036c20f40838f9e13fc370818d0f1a1ed44cb8405066a0a244d080b50f7a14b425c85bf0a3e027c0ea80370f4a038c1144037806e020a04fc78d0f821ef43708057037614ac3e381f5009606844c2408d8f9e13fc370818d0f1a1ed44cb8405066a0a244d0872703b21f0405a87bd15261304002885d096219f402582a105ba1f1c0ce81a5051e1e6c0ad81c50f99016e0808118806f05440db402b88be1f1200bc02b1512004c0b18017063a02bc0e040178056005c15c8052802f005c0b7802a802f0afc01b842502e6005a01bc08d005605fc01b8431024500de01580131512016c0528349002214640468315013e00dc0dd801102e6037c25483ab07c9016e046805b00562a24009813502d205cc008806b0286027c3a981310f25027e0088bbf013d023601583150386004a03ec4f700f9016e0158a89002600440b982bf106a016c461880100d70fb43a4405b82560432020c5530f4100ae02d801100f201040158aa50281010602d8141039200843d08c510057014c01580fb02e6067c08d81108057016c0a080fd002201e4029802b000602340358429005603ec0b985e9094e010428a406b802200ac07d8173022a17a40358515008212a2046c4f7011a05cc51080f881fb06d407e4195835a1eca07ec011005605cc2f48423072e27f40208443020203f401f816b032a0bfa0dac1c90041050638c805b002201e40da87cf031e05020dac719002200ac0b980fb0bd206d42e541cf8f9e17142e38264834f06fc0fe418b8846295200bc02b026a005c2a684a680b7014c02d81a703161d5c0088aa50a4d062e00881a700b6062c1ad8aa5028314dc5518a3705b21f040a087a4834f03ec0d3802b002205cc2f48423072e29540dac041094e12a4214806b0229015e1268056834f016c0da802d1726069a0dac0fb005605cc2f4852d0b9601040c684a7146e10a43e0405b8ed61f3c00881b501f605cc41a802d04a2062c29b821700b604520dac76b0f9e03ec0c688fb0f7207440da80950387018c0e0c173022906f619984fd0f5a12fa041c1b503a2020c08a414182e600ac07d8429094e12b40e083ed03a20252046c02d0119025e18386cb012e05043cc418184aa30fa0bbc1530219046e0318114809311340b08048822f110408b8012821b0454081c0630025039e0808117087d009628c8349004a00dc020854f0f7e12a2072c27b0922087c11381ff021a018c0348095133a0e4a06fc1730bd1011e0a9811501d2011c028892081b7153c4aa8034818706843d940bb808a) (ReplayFast.packedGroup 6 0x4a006c00d1002005e4618026801b003400b81c902e61cb400083570f9e0f2c05e806b087e026a00bc00106ae1f3c00683cb02e604ac3b580170e59006e12081cc802f1f3c440806b04da0f12006c72d004e00041ab87cf002e0d3c4f580430ed602d40a987ed0e0e0034411846500361e8415a87e10081006e000802704aa05f430e868306862fea006c00106ae1f3c0a980b5069e101c21383690f422644006801b019a10fa00dc24d084e063c00d80270a6e1314196836f079a02ca00dc42701c2107200bc72d039200041ab87cf002e010c0ef801b02a60154411800108ca02d40204043977e009a020c50701d1006e126872d080e00041ab87cf10fa006c02a81ca807f183c0fb88dc806f0044293402d879602f2015c4490a760172013c02b004e00b401b80110e5500de00080ef0056009c0168207002205cc1e580df0a5a0f2c015818f146e1ffc05e806b0f3e10fc05087b6805b00dc016872a806f000448c80ef006e054c01687b7007e0b7c032403f8fd21c0c27f80010b822b3c0c7803d10421c9c4cb87b5007e1ffa016c037005a002a01fc287080a109c19a80c3050900de016800109fe03bc3e686e1010202ac0ea85e90a5a10044318b550866049a01ac2df0f6d00b60c78001114e0c842e08a430a7613fc2578201159e0a1c0ed87b304260a5444d4027805a009c2938001001200ca016c527002200ac013800101de00b40f58064806704bc00040278a4e004401580270a4e0004004800101de1d5c0f180330f1a09940df82b710d2213451e87a480671b840c78001007a1f1c02787270f81009e293800101de009c0198065005a0042019c153056a184432a402d831e00042e084e5114e0c84257820113de14cc29d8289189e084c143802d0f65009e00080ef0002004405587570f7a1b840c789ef0a5a14ec29988a717ca0cb43e0851100aa009c1e68033010e0992019c0010b8213942578289132e100c2df8493050e06542d5402b80661e8400083570f9e00ac16f89190f7100ce015800106ae1f3c41a89b1001500ae00083570f9e08b4293402380c6184a00bc08b0e59004e4f084c10b5a2aa43d640018082008c0008017039200ac048814f010609e4009402b802e00040a981c90002008c08685e700a2008c000817f035e004c13480630211005e0008023002e00ac019800b00fa1c441658035088a2ab40e980510016149c0a786c913a606ec08281af007e1c7c0858112806b1c540a785e908460e5c296800b0a4e0c1c36489d3015a00c438f80370e4a0fec01a845d022e103409d809907ba2d342af80a8806b02b401f854f01ee031c3ed4033802e00ac00080230e2200d42bf84e5029e09cc0418033088a179c021845d092612541e6813b0026018c05f81e1044d010e257814f007e08f40098063094900ce0a784e5095e00d42bf85e90a5a0e5c2118953097e05ac19682730106274c38f8117032e055c019842d07f2079a01ac273029e149c1c18489035605fc01a8103079d00d61398043010500ae000814f0046005c01a85530eb21b4405a802b0016149c082875d02ee0ed402881d300ae2952015c001006a053c01185530ea6005c3688759060e12bc272804b0a4e2114082806d088a00ac0bf803f0eaa117414783d4805712bc3a98527108a1b443ac83070a9e041c1e0817f0a721d54526828f10ba1a0c07b83d500560d02036c14f006a054c2f48423014a045c0b5404b800200d40a7802307060844111806d14a90106000814f00961cb400080410046005c3f6870706be154c0e481770bce304c02bc05703760222020c72d004600044d8804080db004c0b68c8700da071a01bc1970c8200da025c00100f21cb2021c0e502da3052011c023000226bc03f402380020234021800b00fa063c00b80350096024c29b8023053a000c05c818081270004021800b009624640bf87b6809726bc025409182de0afa046c001135e05fc3dc408b85721daa044c1af022600fa041c31d02ae004a021c00100862efc18381eb00ca313c16c807f82fe1c5a03cc0350ed501b60d7801304e201fa021cbbf0002010c0b78001060e01940c78b4713620b64025c17f0ea9010e0008035829e02440a6402d835a05c2013c37703f20dc200ec8d702410006000802d0e310006000802d031e020c3de86e1004e005c00e87cd00fa14dc50b87c100aa2efc0688a4f0982077c1968335096615043e3804b0f1a0adc0df81f105ce01b200ec001005a063c01380830392005c01a878d04ca101c00e87c106922f940d3401d81060adc02a804300660004041819f03520072021c19f0ad500d60af818f0dc21c9c3e08043006a022401f8139012a07440f4404382be063c4f78b470a5a0b6404981b70f4900b606d80278106072403987cf18a20002003c0af0f8100060418017000e009c03c827702be0e0c0e485e903a6014400089fd004205b402185a10b4a144442a83f4804f009c00380830392036c0394027804e001c00b80010fda1c1c45081ad005a326c30e821b0195010e060804303ca0e4a021c0690326118a013c007002e00040134037832e1372018c33301ae2b5422481bc804f001c0188007002e009c3dc87070fda0f24071808a804f02346098036800f020c00b80270e3201e453681c9000e1e341328407070617a40ea8051013d))) (q (q (ReplayFast.packedGroup 6 0x5e000800d0b82000c00b85d914ca0056005800d09ee000413185d90b820054527899701aa0d1200bc001001a17040098003000a00440bd80150f1e1d640bc802d0e35005614b8299000200342e0800b09ee098c5ae80850f8a12c42ea8137158d004e000800d0b82002c27b818d000602e45278263068a004419a85d914be1eca008c00b001a000427b80b904c6293c0778005068a0cd431d876103b50036005800d0e0e1fb4390872d000203bc3e780110f42001416f82b510021f8402380630d95004600080ef0f9e002c0068289002220d448a800880230a24005800d031a0a6c144800b001a13ec05a818d0e0e1fb400080ef068a265c19a80110bae0072008c00101de002c00285bf09661eb442e84610cf2183c16e400b80160014029800101de1f3c0b08011079605cc06f80e709c50046005800500a6000407787cf02c2005c002800101de002c3e787b900260724029816100220f2c0b980df09c6108c0248ad3002a000428c81430692006a00bc0290f41004e005800500a6000407787cf02c2022c00b876a801f001400089f5081219a455d400b803e03ec009800f000203bc1038173000a002c3d2818d00021b843de84ff00de008c5498a4f0041008e002800b0f4a000403785d90dc21ef427f85c10a5e297c010c06701ea0a2c00085d9000a282c167401f8066004e02980130256001400883cb02e606c403d852d10ee28dc0108015885201c2009c00f09fe00040778005031a02e4527801305860b7c001802f031a001400089a1025a0a2416e86790cf6217433684b303420162009c00f031a02e402984ff149e04ac00283cb02e606c42a9852d072e108c0018a9316aa0cd43d98067086600545f3400f800a007c00080ef02e6081c3ab86e10f7a1704009878d00a603ec007800b07f61e9412f85d90516297403384b10966282c07a82ce80270004077801f040e05cc37087bd000a008c00587a511ba009c00085c101de007c103821914d6183c52e85d909ee1b843de800500262b5419a8024802700042e080ef003e081c10c860f051213dc37087bd000a10d435080130335002e060800a804f14bc29a80010b8200142ec88dd14ba183c535802581ba29f437e40238002007c07d812e803f00dc0958005000215fc27b8023079605cc0d8852d014a039c50287550056009c00f8a3b0c1e009422e83b0804704ac002802300a500be0b9812b0362039c28a402d857209cc21f8517114100ae0b08029856a0f2c1b1402782c21d4c011c2b9002d007e1e58049003d006e00d8038804300443ff401f814a17a200bc3cb0139002e08a806700d203fa003c527000200340778005000e1b443ab83830c22002413d871100161d740e38727042a16a40bd80b0801700043ab80050c22154c3a9803d05121d8c21380010ea600f43b185c10eae002427284af000a12241c186d10eb2074c028828714aa0e8c28d80e50a7205ec3d98335114d001e0068527000203bc00280070016005c00f8032802f0ccc2938531004214b400b801900c9005e13280ab1122267a005c007000a00040778889001a149c00b800a803f019415980ab016d007600280010baa176426b40178002005c15c80190f2600740044017800200143e0878d04ca0e0c05580550a220adc23281ef0b9207c42a784e5033a0de409f4007800a00040778889001a149c14e8003000e1c9c0bd80210a5a005c00f8227000a018c00080f1047d008627e8030803f001400b80ab02b1005e14e800100061c9c0bd82890b8200143de80ab0bd2087c0ea82050f4a004e14c805e800f001c005c033000a000438f851101e2023c38b4007800200f407780130016001a009c28900020a74001803d000a03bc44485c10026005c2ec89f50812299453181ad0175005e15c829d000a222400b801d80aa144400e40178f3a1eaa009c4e5095e00042e080ef000a1f043e3838301560154288842703de153c1e084cd067a06740e581ec801b1cb43b5800d0026000407787cf0116002c2938001069e03bc3e7800b000a007c3dc80170bb228b4411401f82a610fc1708063027a062408a4017800a0f5c1a7800b00ea0ccc00b8153003e03a402380cf01f9007e0dc844e8027003419984e7000203bc3e78005069e022c009852700520f5c00c8273003a005e01d835c8027000407781850f9d00363b58801000a003400080ef0f9e09cc05a808b00aa077c2f1801f00e60674144831905510036400800101de1f3c00c800504e600340458055002621f42328a530bb21ee400e843f06d6008a009c00101de1f3c04587cf02a6275c400400d8116149c3b58801004209ec288800b00aa0072002c0170026009c006857f00fa14dc0c7800504aa02cc0aa895916a60f7a002c013000a00040778053005604cc3e0402b8002014c077802b008600b4000812f0eae077c0df8001001a1704132859d0852015415b81cb03e20cf45e086f88057009c00680610ea6014c0b082b908150016013857f001a01f40c785370002170426084b3015a03e41448913177e001433281b30541004e015800d004e000435682550afe01f429b81290ab62c9c54980f9005e004c087402b8026000407780270afe003403e818f0a6e000426084b3149e03e4015853104c61eca009c0270a6e00342bf807d000200ac14e818f04c6) (ReplayFast.packedGroup 3 0x194006800b0006001c000803d0b8200442ec8925081223745698287024a003c2918aba80230004006800b0b82000c00380ef000a268416e867900262172001c003053a0004006800b01de00140088531002a1ef43ab812f04ca04145b387c1018a015400b87a50306011200bc2b705e2016c0744015800600340ba8003053a000407780110a6200342e0800b00320b7c3ac875504c6297453180968023003427b818d0172051c00a80108027068414882a080070004006800b09ee15fc07780050026000c00b87bd0eae04bc03b803d0f8e04143e080a700aa077c213824d01da072c1d9803f074e01a41be84630f49)) (q (ReplayFast.packedGroup 2 0x75414384050a360cd43d9863b03b6007452f87608013000c00280090fd22ab4222848880130024001800f009a1c0a007c009001e013400085d9001a17040058003000e13fc03d828b0f6a265c143840504960352007c003009a00d2004c0010016000c00380ef00ca003c381854b0011003e001800101de) (ReplayFast.packedGroup 1 0x2800101de0024006800306b60e0c37087bd0b82002c00384ff031a02ac2f487b5132e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271736 : (runProg 6 (evenMask 217) (s2271736,get4 s2271736 0) p2271736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2271736 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4111 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1054,(R u42 (R u10 Z2126 10) 42),(R u95 Z3257 95)⟩,⟨(R u7 Z316 7),Z1226,Z2424,Z3613⟩,⟨Z635,(R u95 Z1603 95),(R u50 Z2663 50),Z3930⟩,⟨(R u50 Z868 50),(R u37 Z1885 37),Z2862,Z4010⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1125,(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨(R u7 Z341 7),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2479,Z3746⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),(R Z3949 u12 12)⟩,⟨Z919,(R u37 Z1910 37),Z2907,(R Z4047 u124 124)⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R u71 Z1174 71),(R u101 Z2317 101),Z3388⟩,⟨(R u65 Z424 65),(R (R Z1446 u90 90) u124 124),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3866⟩,⟨(R (R Z779 u12 12) u14 14),Z1787,Z2783,(R Z3969 u14 14)⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),(R u57 Z3000 57),Z4067⟩⟩,⟨⟨Z285,Z1202,Z2385,Z3501⟩,⟨Z580,(R u95 Z1581 95),Z2647,Z3909⟩,⟨Z803,Z1849,Z2829,Z3989⟩,⟨Z1010,Z2034,(R u126 (R u122 Z3195 122) 126),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),Z2188,(R u126 Z3294 126)⟩,⟨(R u71 Z321 71),(R u57 (R u26 Z1239 26) 57),Z2434,Z3651⟩,⟨(R Z651 u69 69),Z1620,Z2667,(R Z3934 u124 124)⟩,⟨(R u26 Z875 26),(R u101 Z1891 101),Z2875,Z4016⟩⟩,⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1129,Z2267,Z3325⟩,⟨(R Z360 u136 136),(R (R Z1367 u31 31) u155 155),Z2485,Z3756⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),(R Z3955 u12 12)⟩,⟨Z926,(R u101 Z1933 101),Z2911,Z4052⟩⟩,⟨⟨Z181,Z1184,(R u42 Z2340 42),Z3425⟩,⟨(R (R Z514 u9 9) u12 12),(R (R Z1469 u31 31) u157 157),Z2613,(R Z3895 u12 12)⟩,⟨Z788,Z1813,Z2795,(R Z3975 u14 14)⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57),Z4072⟩⟩,⟨⟨Z290,Z1210,Z2392,Z3519⟩,⟨(R Z593 u74 74),(R u95 Z1585 95),(R u50 Z2651 50),Z3913⟩,⟨(R u1 Z814 1),Z1858,Z2834,Z3995⟩,⟨Z1017,Z2053,(R u126 (R (R Z3208 u94 94) u125 125) 126),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1077,(R (R Z2195 u44 44) u171 171),(R u126 Z3305 126)⟩,⟨(R u71 Z331 71),(R u57 Z1250 57),Z2450,Z3666⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2692,(R Z3940 u12 12)⟩,⟨Z891,(R u101 Z1898 101),(R (R Z2885 u64 64) u184 184),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4159 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),(R (R Z2275 u106 106) u124 124),Z3352⟩,⟨(R u71 Z364 71),(R (R Z1391 u89 89) u123 123),(R u57 (R u50 Z2493 50) 57),Z3813⟩,⟨(R u95 (R u71 Z745 71) 95),(R u50 Z1724 50),Z2757,(R Z3960 u14 14)⟩,⟨Z938,(R u101 Z1937 101),(R u57 Z2922 57),Z4057⟩⟩,⟨⟨Z185,Z1193,(R u126 Z2365 126),Z3445⟩,⟨Z525,(R u95 Z1487 95),(R Z2619 u179 179),Z3899⟩,⟨Z795,Z1819,Z2807,Z3980⟩,⟨(R (R Z994 u28 28) u148 148),Z2023,(R u57 Z3014 57),Z4078⟩⟩,⟨⟨(R Z296 u69 69),Z1217,Z2408,Z3545⟩,⟨Z597,(R u95 Z1590 95),Z2655,Z3918⟩,⟨(R Z833 u145 145),Z1867,Z2843,Z4001⟩,⟨Z1021,Z2057,(R (R (R Z3233 u31 31) u64 64) u191 191),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1115,(R Z2218 u105 105),Z3317⟩,⟨(R u7 Z336 7),(R u26 (R u10 Z1305 10) 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨(R (R Z703 u74 74) u94 94),(R u95 Z1641 95),(R (R Z2699 u114 114) u124 124),(R Z3945 u12 12)⟩,⟨(R (R Z915 u90 90) u114 114),Z1905,Z2897,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4166 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R u37 Z2291 37),Z3382⟩,⟨(R u71 Z368 71),Z1437,(R u50 Z2547 50),Z3823⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z1759 u106 106) u114 114),Z2769,(R Z3965 u14 14)⟩,⟨Z947,(R u101 Z1941 101),(R u57 Z2926 57),(R Z4062 u124 124)⟩⟩,⟨⟨Z190,Z1197,(R u126 Z2375 126),Z3471⟩,⟨Z535,(R u26 Z1505 26),(R Z2643 u113 113),Z3905⟩,⟨Z799,(R (R Z1842 u44 44) u164 164),Z2813,Z3985⟩,⟨Z1000,Z2029,(R u57 Z3118 57),Z4083⟩⟩,⟨⟨(R u7 Z306 7),Z1222,Z2414,Z3601⟩,⟨Z626,(R u95 Z1595 95),(R u50 Z2659 50),Z3924⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1873 37),Z2856,Z4005⟩,⟨(R Z1046 u5 5),Z2061,(R (R Z3237 u31 31) u191 191),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4113,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1056,(R u42 (R u10 Z2135 10) 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1227,Z2430,Z3644⟩,⟨Z644,(R u95 Z1604 95),Z2664,Z3931⟩,⟨(R u26 Z869 26),(R u37 (R Z1888 u5 5) 37),Z2863,Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4144 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1126 u94 94),Z2254,Z3322⟩,⟨(R u7 Z342 7),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2482,Z3750⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),(R Z3950 u12 12)⟩,⟨Z921,(R u37 Z1911 37),Z2908,Z4049⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),(R u95 (R u71 Z1175 71) 95),(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1447,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3867⟩,⟨(R (R Z780 u12 12) u14 14),Z1788,(R u126 Z2788 126),(R Z3970 u14 14)⟩,⟨Z964,(R u37 (R u7 Z1974 7) 37),(R u57 Z3001 57),Z4068⟩⟩,⟨⟨Z287,Z1203,Z2386,Z3503⟩,⟨Z581,(R u95 Z1582 95),(R u50 Z2648 50),Z3910⟩,⟨Z804,Z1851,Z2830,Z3991⟩,⟨Z1011,Z2049,(R u126 (R u122 Z3196 122) 126),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),(R (R Z2191 u44 44) u171 171),Z3298⟩,⟨(R u71 Z322 71),(R u57 (R u26 Z1242 26) 57),Z2435,Z3661⟩,⟨Z682,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2679,Z3937⟩,⟨(R u50 Z877 50),(R u101 Z1892 101),(R (R Z2880 u64 64) u184 184),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R (R Z2270 u106 106) u124 124),Z3327⟩,⟨(R u71 Z361 71),(R u95 Z1372 95),Z2486,Z3757⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),(R Z3956 u12 12)⟩,⟨Z928,(R u101 Z1934 101),(R u57 Z2919 57),Z4053⟩⟩,⟨⟨Z182,Z1187,(R (R Z2353 u14 14) u62 62),Z3427⟩,⟨(R (R Z515 u9 9) u12 12),(R (R Z1470 u31 31) u157 157),(R Z2615 u179 179),(R Z3896 u12 12)⟩,⟨Z790,Z1814,(R u126 Z2799 126),(R Z3976 u14 14)⟩,⟨Z971,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57),Z4074⟩⟩,⟨⟨Z291,Z1212,Z2394,Z3521⟩,⟨(R Z594 u74 74),(R u95 Z1586 95),Z2652,Z3914⟩,⟨(R u1 Z817 1),Z1861,Z2837,(R Z3996 u124 124)⟩,⟨Z1018,Z2054,Z3211,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1085,Z2201,(R u126 Z3306 126)⟩,⟨(R u71 Z332 71),(R u57 Z1253 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨(R Z700 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),(R Z3941 u12 12)⟩,⟨Z902,(R u101 Z1899 101),Z2886,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4161,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1148 7),Z2276,Z3353⟩,⟨(R u71 Z365 71),Z1425,(R u57 (R u50 Z2497 50) 57),Z3817⟩,⟨(R u71 Z746 71),(R u50 (R u42 Z1726 42) 50),(R u50 Z2760 50),(R Z3961 u14 14)⟩,⟨Z940,(R u101 Z1938 101),(R u57 Z2923 57),Z4058⟩⟩,⟨⟨Z186,Z1194,(R u126 Z2369 126),Z3446⟩,⟨Z526,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2639,Z3900⟩,⟨Z796,(R (R Z1839 u44 44) u164 164),Z2808,Z3982⟩,⟨(R (R Z995 u28 28) u148 148),Z2025,(R u57 Z3015 57),Z4079⟩⟩,⟨⟨(R Z298 u69 69),Z1219,Z2409,Z3547⟩,⟨(R Z598 u74 74),(R u95 Z1591 95),Z2656,Z3919⟩,⟨(R u65 Z840 65),Z1868,Z2845,Z4002⟩,⟨Z1022,Z2058,(R (R (R Z3234 u31 31) u64 64) u191 191),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1121,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨(R u7 Z338 7),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2462,Z3691⟩,⟨(R (R Z704 u74 74) u94 94),(R u95 Z1642 95),Z2700,(R Z3946 u12 12)⟩,⟨(R (R Z916 u90 90) u114 114),(R u37 Z1906 37),Z2901,Z4043⟩⟩,⟨⟨Z141,(R u95 (R u71 Z1169 71) 95),(R Z2299 u173 173),Z3384⟩,⟨(R u71 Z369 71),(R (R Z1442 u90 90) u124 124),(R u50 Z2551 50),Z3824⟩,⟨Z758,(R (R Z1763 u106 106) u114 114),(R u50 Z2772 50),(R Z3966 u14 14)⟩,⟨Z948,Z1958,(R u57 Z2927 57),Z4064⟩⟩,⟨⟨Z247,Z1199,(R Z2377 u106 106),Z3472⟩,⟨Z540,(R u26 Z1511 26),(R (R Z2644 u113 113) u123 123),Z3906⟩,⟨Z800,(R (R Z1843 u44 44) u164 164),Z2815,Z3986⟩,⟨Z1003,Z2030,(R u57 Z3123 57),Z4084⟩⟩,⟨⟨(R u7 Z311 7),Z1223,Z2418,Z3602⟩,⟨Z628,(R u95 Z1597 95),(R u50 Z2660 50),Z3925⟩,⟨Z864,(R u37 Z1879 37),Z2857,Z4006⟩,⟨(R Z1047 u5 5),(R u57 (R u42 Z2067 42) 57),Z3245,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4116,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1058,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u126 Z3292 126)⟩,⟨(R u71 Z319 71),Z1228,Z2432,Z3645⟩,⟨(R Z647 u69 69),(R u95 Z1605 95),Z2665,Z3932⟩,⟨(R u50 Z871 50),(R u101 Z1889 101),Z2866,Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1127 u94 94),Z2256,Z3323⟩,⟨(R u7 Z343 7),(R (R Z1365 u28 28) u155 155),Z2483,Z3752⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),(R Z3952 u12 12)⟩,⟨Z922,(R u37 Z1913 37),Z2909,Z4050⟩⟩,⟨⟨Z178,Z1182,Z2329,Z3422⟩,⟨Z493,Z1456,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3868⟩,⟨Z785,Z1791,(R u126 Z2793 126),(R Z3972 u14 14)⟩,⟨Z966,(R u101 (R u71 Z1988 71) 101),(R u57 Z3002 57),Z4069⟩⟩,⟨⟨Z288,Z1205,Z2388,Z3505⟩,⟨Z591,(R u95 Z1583 95),(R u50 Z2649 50),Z3911⟩,⟨Z808,Z1852,Z2832,Z3992⟩,⟨Z1014,Z2050,(R u126 Z3198 126),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R (R Z2193 u44 44) u171 171),Z3299⟩,⟨(R u71 Z327 71),(R u57 (R u26 Z1244 26) 57),Z2439,Z3663⟩,⟨Z687,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2680,Z3938⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1895 101),(R (R Z2881 u64 64) u184 184),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R (R Z2272 u106 106) u124 124),Z3328⟩,⟨(R u71 Z362 71),(R u95 Z1373 95),Z2487,Z3810⟩,⟨(R u71 Z740 71),Z1712,Z2753,(R (R Z3957 u12 12) u124 124)⟩,⟨Z932,(R u101 Z1935 101),(R u57 Z2920 57),Z4054⟩⟩,⟨⟨Z183,Z1189,(R u126 Z2358 126),Z3430⟩,⟨Z522,(R Z1472 u157 157),(R Z2616 u179 179),(R Z3897 u14 14)⟩,⟨Z791,Z1817,(R Z2802 u114 114),(R (R Z3977 u14 14) u124 124)⟩,⟨(R (R Z991 u28 28) u148 148),Z2011,(R u57 Z3012 57),Z4075⟩⟩,⟨⟨Z293,Z1213,Z2401,Z3522⟩,⟨(R Z595 u74 74),(R u95 Z1588 95),Z2653,Z3915⟩,⟨(R u1 Z823 1),Z1865,Z2839,Z3998⟩,⟨Z1019,Z2055,Z3225,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4126 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1091,Z2214,Z3310⟩,⟨(R u71 (R Z333 u69 69) 71),(R u26 (R u10 Z1294 10) 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R Z701 u74 74) u94 94),(R u95 Z1638 95),(R (R Z2695 u114 114) u124 124),(R Z3943 u12 12)⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 Z1901 101),Z2888,Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4162 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3359⟩,⟨(R u71 Z366 71),Z1426,(R u57 Z2499 57),Z3820⟩,⟨(R u95 (R u71 Z748 71) 95),(R u50 (R u42 Z1729 42) 50),(R u50 Z2765 50),(R Z3963 u14 14)⟩,⟨Z943,(R u101 Z1939 101),(R u57 Z2924 57),Z4060⟩⟩,⟨⟨Z187,Z1195,Z2370,Z3469⟩,⟨Z529,(R u26 Z1501 26),(R (R Z2641 u113 113) u123 123),Z3901⟩,⟨Z797,(R (R Z1840 u44 44) u164 164),Z2810,Z3983⟩,⟨(R (R Z996 u28 28) u148 148),Z2026,(R u57 Z3116 57),Z4080⟩⟩,⟨⟨(R u7 Z304 7),Z1220,Z2411,Z3548⟩,⟨Z599,(R u95 Z1592 95),Z2657,Z3920⟩,⟨(R u65 Z843 65),Z1869,Z2850,Z4003⟩,⟨Z1023,Z2059,(R (R (R Z3235 u31 31) u64 64) u191 191),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1123 u94 94),(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨(R u7 Z339 7),Z1341,Z2463,Z3696⟩,⟨Z705,(R Z1658 u94 94),(R u37 Z2703 37),(R Z3947 u12 12)⟩,⟨Z917,(R u37 Z1907 37),Z2903,Z4045⟩⟩,⟨⟨Z160,(R u71 Z1171 71),(R u101 Z2304 101),Z3385⟩,⟨(R u71 Z370 71),(R (R Z1443 u90 90) u124 124),(R u50 Z2560 50),Z3825⟩,⟨Z768,Z1765,(R Z2777 u62 62),(R Z3967 u14 14)⟩,⟨Z950,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z4065⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),Z1200,Z2382,Z3475⟩,⟨Z545,(R (R Z1524 u14 14) u62 62),(R Z2645 u123 123),Z3907⟩,⟨Z801,(R (R Z1844 u44 44) u164 164),Z2817,Z3987⟩,⟨Z1004,Z2031,(R u57 Z3124 57),Z4087⟩⟩,⟨⟨(R u7 Z314 7),Z1224,Z2420,Z3603⟩,⟨Z629,(R u95 Z1598 95),(R u50 Z2661 50),Z3926⟩,⟨Z865,(R u37 Z1880 37),Z2858,Z4007⟩,⟨Z1051,(R u57 (R u42 Z2070 42) 57),(R u95 Z3246 95),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4117,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,Z2170,(R u126 Z3293 126)⟩,⟨(R u71 Z320 71),Z1233,Z2433,Z3647⟩,⟨(R Z649 u69 69),Z1606,Z2666,(R Z3933 u124 124)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 Z1890 101),Z2869,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4148,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1128 u94 94),Z2258,Z3324⟩,⟨(R u7 Z344 7),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2484,Z3753⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),(R Z3953 u12 12)⟩,⟨Z924,(R u101 Z1932 101),Z2910,Z4051⟩⟩,⟨⟨Z179,Z1183,(R u42 Z2330 42),Z3424⟩,⟨Z512,(R (R Z1468 u31 31) u157 157),Z2594,Z3870⟩,⟨Z787,Z1799,(R u126 Z2794 126),(R Z3973 u14 14)⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),(R u57 Z3003 57),Z4071⟩⟩,⟨⟨Z289,Z1209,Z2389,Z3506⟩,⟨Z592,(R u95 Z1584 95),(R u50 Z2650 50),Z3912⟩,⟨Z811,Z1854,Z2833,Z3994⟩,⟨Z1016,Z2051,(R u126 (R u122 Z3201 122) 126),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R (R Z2194 u44 44) u171 171),(R u126 Z3304 126)⟩,⟨(R u71 Z328 71),(R u57 Z1248 57),Z2444,Z3665⟩,⟨Z693,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2683,(R (R Z3939 u12 12) u14 14)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1896 101),(R (R Z2884 u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R (R Z2273 u106 106) u124 124),Z3351⟩,⟨(R u71 Z363 71),(R u95 Z1384 95),(R u57 (R u50 Z2490 50) 57),Z3811⟩,⟨(R u71 Z742 71),(R u42 Z1723 42),(R u50 Z2754 50),(R Z3959 u12 12)⟩,⟨Z935,(R u101 Z1936 101),(R u57 Z2921 57),Z4055⟩⟩,⟨⟨Z184,Z1191,Z2359,Z3443⟩,⟨Z523,(R (R Z1473 u31 31) u157 157),(R Z2618 u179 179),(R Z3898 u14 14)⟩,⟨Z794,Z1818,Z2806,(R Z3979 u14 14)⟩,⟨(R (R Z992 u28 28) u148 148),Z2022,(R u57 Z3013 57),(R Z4076 u124 124)⟩⟩,⟨⟨(R Z295 u69 69),Z1215,Z2404,Z3524⟩,⟨(R Z596 u74 74),(R u95 Z1589 95),Z2654,Z3916⟩,⟨(R u1 Z827 1),Z1866,Z2841,Z4000⟩,⟨Z1020,Z2056,(R (R Z3232 u64 64) u191 191),(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4127 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1102 u150 150),(R (R Z2217 u105 105) u123 123),(R Z3315 u124 124)⟩,⟨Z334,(R u26 (R u10 Z1296 10) 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨(R Z702 u94 94),(R u95 Z1639 95),(R (R Z2697 u114 114) u124 124),(R Z3944 u12 12)⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),Z2889,Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4164,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u95 (R u71 Z1163 71) 95),(R u37 Z2290 37),Z3380⟩,⟨(R u71 Z367 71),Z1428,(R u57 Z2503 57),Z3821⟩,⟨(R u71 Z749 71),Z1751,(R u50 Z2766 50),(R Z3964 u14 14)⟩,⟨Z945,(R u101 Z1940 101),(R u57 Z2925 57),Z4061⟩⟩,⟨⟨Z188,Z1196,(R u126 Z2371 126),Z3470⟩,⟨Z531,Z1502,(R (R Z2642 u113 113) u123 123),Z3902⟩,⟨Z798,(R Z1841 u164 164),Z2811,Z3984⟩,⟨Z999,Z2028,(R u57 Z3117 57),Z4082⟩⟩,⟨⟨(R u7 Z305 7),Z1221,Z2412,Z3551⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),(R u95 Z1594 95),(R u50 Z2658 50),Z3923⟩,⟨(R u65 Z849 65),Z1870,Z2855,Z4004⟩,⟨Z1028,Z2060,(R (R (R Z3236 u31 31) u64 64) u191 191),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1124 u94 94),(R Z2221 u123 123),Z3320⟩,⟨(R u7 Z340 7),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2472,Z3743⟩,⟨(R u7 Z707 7),Z1659,(R u37 Z2708 37),(R Z3948 u12 12)⟩,⟨Z918,(R u37 Z1908 37),Z2906,Z4046⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),(R u95 (R u71 Z1172 71) 95),(R u101 Z2311 101),Z3386⟩,⟨Z386,(R (R Z1444 u90 90) u124 124),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3854⟩,⟨Z778,Z1773,(R u126 Z2781 126),(R Z3968 u14 14)⟩,⟨Z952,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4066⟩⟩,⟨⟨Z284,Z1201,Z2383,Z3500⟩,⟨Z579,(R u95 Z1580 95),(R (R Z2646 u113 113) u123 123),Z3908⟩,⟨Z802,Z1847,Z2824,Z3988⟩,⟨Z1007,Z2033,(R Z3129 u62 62),Z4088⟩⟩,⟨⟨(R u7 Z315 7),Z1225,Z2421,Z3604⟩,⟨Z631,(R u95 Z1600 95),(R u50 Z2662 50),Z3929⟩,⟨(R u26 Z866 26),(R u37 Z1883 37),Z2859,Z4009⟩,⟨Z1053,(R u57 Z2076 57),(R u95 Z3247 95),Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271736 ok2271736)
