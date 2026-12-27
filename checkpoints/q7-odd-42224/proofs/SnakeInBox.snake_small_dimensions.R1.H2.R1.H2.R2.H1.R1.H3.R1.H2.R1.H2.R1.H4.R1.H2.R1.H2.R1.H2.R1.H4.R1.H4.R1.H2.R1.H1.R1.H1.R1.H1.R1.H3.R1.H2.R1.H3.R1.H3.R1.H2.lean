import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 12101532530699875680264) (lf 1144045712696787118)) (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 119311307530437) (lf 3293443)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 1581225) (lf 16980287645) (lf 3244349)) (node (lf 35736342732817) (lf 96114251527134608856825886) (lf 128108608643271) (lf 3539313))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 7315529805) (lf 1007715)) (node (node (lf 10805715085) (lf 138551351017536) (lf 10805715085) (lf 10805715085)) (lf 3288670225) (lf 999917878962176150) (lf 3358995)) (node (lf 1269787) (lf 105015911276699) (lf 140202699579551) (lf 3424585)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 7047274537) (lf 10201653272))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 1695943) (lf 7986667575)) (node (node (lf 1677893651) (lf 17047249022) (lf 1677893651) (lf 1677893651)) (lf 3959840803) (lf 14564384981) (lf 3244321)) (node (lf 10478020867438799962132) (lf 4362575917) (lf 15772459235) (lf 3539285)) (node (lf 11476983971) (lf 1630403) (lf 16040943787) (lf 1105999))) (node (node (node (lf 756683911430455428) (lf 12214362166) (lf 756683911430455428) (lf 756683911430455428)) (lf 130303739076749) (lf 5839151123) (lf 17114710206)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 14967070875) (lf 3457325)) (node (lf 12819112095) (lf 139101174472861) (lf 130307766132933) (lf 3375461)) (node (lf 55528088969221) (lf 1026937276964839618) (lf 130307900350637) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 102265050841116) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 647245) (lf 7449976881)) (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 119311307415701) (lf 3457285)) (node (lf 7896026205551422750854) (lf 1531963) (lf 1135026967093543068) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 131407143526567) (lf 3449251))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 11342766245) (lf 1712333) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1777753) (lf 3408153)) (node (lf 50031738740763) (lf 855787295844221082) (lf 53332689952801) (lf 3162443)) (node (lf 123708011454609) (lf 4362592289) (lf 860201) (lf 11275395112))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 6510223437) (lf 8523833403)) (node (node (lf 15944596496389) (lf 14362992726) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 15101272277) (lf 3227943)) (node (lf 10537361557) (lf 4094009373) (lf 15772442787) (lf 3490135)) (node (lf 8338730055520019054755) (lf 5704884293) (lf 7315742821) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 116560447045686) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 14698602707) (lf 8523849793)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437512784544503480342) (lf 15101288605) (lf 3473717)) (node (lf 14966579355) (lf 1564735) (lf 1062977070778040484) (lf 3506533)) (node (lf 95119098552483) (lf 6912925767) (lf 130307497500845) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 10469629980) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 1925325) (lf 892977)) (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719405) (lf 103367511432038939215151174) (lf 3178765)) (node (lf 10330320810210796666888) (lf 94905178124558541550665754) (lf 105785658228184424664121374) (lf 3522881)) (node (lf 106113677910169) (lf 140200686117023) (lf 1071984270166769830) (lf 3391869))) (node (node (node (lf 11074183301) (lf 13892911144) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 13758931085) (lf 1859763)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 864788446778294416) (lf 6510288983) (lf 3522841)) (node (lf 102814874558611) (lf 1548349) (lf 1013431976446263456) (lf 3342667)) (node (lf 2617548835) (lf 12953575585) (lf 15638241449) (lf 12214919222))) (node (node (node (lf 2751537157) (lf 117659287601196) (lf 2751537157) (lf 2751537157)) (lf 1417261) (lf 123709085556881) (lf 8389615677)) (node (node (lf 46730922074117) (lf 15302516836) (lf 46730922074117) (lf 46730922074117)) (lf 169328817618980) (lf 1008925627905638552) (lf 3424553)) (node (lf 4228128799) (lf 106115557187757) (lf 59930162274341) (lf 3244383)) (node (lf 55528088969251) (lf 6778560517) (lf 7315693645) (lf 15301640199))) (node (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 48933972369477) (lf 1024097)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 12282388631) (lf 15101239501) (lf 3408183)) (node (lf 1318945) (lf 35738356211759) (lf 1892455) (lf 3457383)) (node (lf 125905692598437) (lf 4765294601) (lf 7449960551) (lf 10201194520)))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 1925315) (lf 1007735)) (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 119311441748167) (lf 3244303)) (node (lf 10330573015638421438472) (lf 105016045559979) (lf 140202833862871) (lf 3211591)) (node (lf 106113677893785) (lf 140200551866543) (lf 7047274597) (lf 3539325))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 647239) (lf 8523800663)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 417827) (lf 53332287332377) (lf 3440925)) (node (lf 981886983952621714) (lf 4094124077) (lf 6778806307) (lf 3391829)) (node (lf 11208532131) (lf 581699) (lf 16040960235) (lf 12886007872))) (node (node (node (lf 2751668233) (lf 138550008840236) (lf 2751668233) (lf 2751668233)) (lf 130304007577771) (lf 5839167571) (lf 2089087)) (node (node (lf 5704425477) (lf 16913129596) (lf 5704425477) (lf 5704425477)) (lf 169328817504276) (lf 1827035) (lf 3195179)) (node (lf 4228112407) (lf 139100906021037) (lf 13134568224772871192612) (lf 3440993)) (node (lf 24741763391493) (lf 55531042021381) (lf 7315497005) (lf 16912449543))) (node (node (node (lf 112711552835717) (lf 12482797626) (lf 112711552835717) (lf 112711552835717)) (lf 7449468971) (lf 1531272257522515988) (lf 3187075)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 1581239) (lf 15101173917) (lf 3522871)) (node (lf 53328528793625) (lf 34638576148511) (lf 108203214755541699262988326) (lf 3285391)) (node (lf 1026913085091496068) (lf 5973254153) (lf 140203773485287) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 12101532535097922191368) (lf 1144045712428351662)) (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 14295916741) (lf 3326211)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 1581209) (lf 16980222109) (lf 3309885)) (node (lf 35736342700049) (lf 96114251522628260181950494) (lf 131407277777095) (lf 3359091))) (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 5167947789) (lf 1007699)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (lf 4362477585) (lf 972895731106496662) (lf 3227927)) (node (lf 32437673631771) (lf 105015911211163) (lf 8265145767599913156766) (lf 3457353)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 860261) (lf 10469212167))) (node (node (node (lf 1122439) (lf 102266124582956) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 1827023) (lf 1908953)) (node (node (lf 46730922074131) (lf 14227767375) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 15101272279) (lf 3359011)) (node (lf 10478020867438799912972) (lf 4362575901) (lf 15369789603) (lf 3359063)) (node (lf 12013854883) (lf 1728707) (lf 15772442795) (lf 1695879))) (node (node (node (lf 756688309476966532) (lf 13087719478) (lf 756688309476966532) (lf 756688309476966532)) (lf 6936768500368374268044) (lf 14430150867) (lf 17114579134)) (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578662) (lf 14698569883) (lf 3375413)) (node (lf 14966595743) (lf 139100905906333) (lf 130307766132901) (lf 3391845)) (node (lf 3020201989) (lf 954875284410613892) (lf 139104127639725) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 12175328519692063703106) (lf 909361)) (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14295802005) (lf 3482023)) (node (lf 1253401) (lf 34638576050203) (lf 1826911) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 140200686117051) (lf 1071984270166999238) (lf 3187075))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 15637749927) (lf 15906513101) (lf 679987)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 53332287348821) (lf 3424537)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 12986944728738332016672) (lf 3195211)) (node (lf 8264866511433774596240) (lf 11806208975238779502624) (lf 15638257893) (lf 11543085063))) (node (node (node (lf 1122313) (lf 11543371820) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 663629) (lf 8255266875)) (node (node (lf 1946361877) (lf 15033172047) (lf 1946361877) (lf 1946361877)) (lf 12550824099) (lf 123709622493337) (lf 3309863)) (node (lf 6936696433977169445004) (lf 8389107757) (lf 8634112179769926238370) (lf 3539287)) (node (lf 1351717) (lf 6778626117) (lf 8389501035) (lf 14362402902))) (node (node (node (lf 42333143932933) (lf 117659958689846) (lf 42333143932933) (lf 42333143932933)) (lf 8707709974640019669132) (lf 14430134419) (lf 1040481)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 16980336853) (lf 3506485)) (node (lf 12819095703) (lf 35738356244535) (lf 1044961022799544484) (lf 3539301)) (node (lf 125905424130211) (lf 98531217821735768159698950) (lf 139104127393965) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 13892812828) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 1794255) (lf 860209)) (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 103367511432038939215151126) (lf 3244301)) (node (lf 10330573015638421454868) (lf 94905178124558541550600218) (lf 105785658223678075989245982) (lf 3547567)) (node (lf 123705863954585) (lf 105015911309487) (lf 1071983720075411622) (lf 3416479))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1941709) (lf 1728691)) (node (node (lf 12013707411) (lf 15301640259) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 53332287348761) (lf 3244315)) (node (lf 120409073885339) (lf 4362575931) (lf 1859683) (lf 3457357)) (node (lf 2885984291) (lf 12953559201) (lf 128108541542568) (lf 12482723847))) (node (node (node (lf 22541666230281) (lf 123156845821996) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307651620) (lf 123159329751244) (lf 1711436586065690684)) (node (node (lf 5704458261) (lf 15435874383) (lf 5704458261) (lf 5704458261)) (lf 169328817618964) (lf 1794139) (lf 3457321)) (node (lf 6375612447) (lf 106115557187741) (lf 13134568226422340206660) (lf 3277151)) (node (lf 3020202019) (lf 55531042086981) (lf 7315693613) (lf 15301927012))) (node (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 46734814781461) (lf 1024065)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 12819292327) (lf 16980386005) (lf 3424567)) (node (lf 18144022470681) (lf 35738356211743) (lf 61029808365639) (lf 3506535)) (node (lf 125905692565637) (lf 5973270537) (lf 8523735143) (lf 13892780056)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 1925339) (lf 974947)) (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 3288703017) (lf 122610110881991) (lf 3260687)) (node (lf 10805780631) (lf 103916399648939) (lf 123710025162911) (lf 3342663)) (node (lf 123705863938201) (lf 140200551866527) (lf 57731273498665) (lf 3383707))) (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 778319) (lf 8523800631)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 417811) (lf 5973385241) (lf 3490077)) (node (lf 1286173) (lf 4094124061) (lf 7181492323) (lf 3424597)) (node (lf 11476967587) (lf 680003) (lf 15906726115) (lf 1105987))) (node (node (node (lf 84122371432581) (lf 139649520484396) (lf 84122371432581) (lf 84122371432581)) (lf 103915460059301) (lf 6107603027) (lf 115457101795695841518534718)) (node (node (lf 86321931657363) (lf 17046683727) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 1794259) (lf 3244331)) (node (lf 6375596055) (lf 139100906021021) (lf 13134568226422339960868) (lf 3490145)) (node (lf 55528357437477) (lf 97926681115943859833552900) (lf 68726792429613) (lf 16912539772))) (node (node (node (lf 112711552966797) (lf 13087752250) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 12544182333624451366932) (lf 3195139)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 12282306713) (lf 16980385949) (lf 3359035)) (node (lf 18143888220177) (lf 69823216705591) (lf 108203214782563847118569510) (lf 3441009)) (node (lf 1026915284316102788) (lf 7046995977) (lf 140203773485231) (lf 125354526933016))))) (node (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 12101532535098593296392) (lf 909421)) (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 14295916693) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 139653412798566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1384601) (lf 1135030266031145164) (lf 3244351)) (node (lf 53328528744465) (lf 106115691405495) (lf 131407277777063) (lf 3539315))) (node (node (node (lf 78582687194285503361908741) (lf 100066832859176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929608) (lf 12249124497688531337228) (lf 1007667)) (node (node (lf 14026940553) (lf 647235) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 999917878962077846) (lf 3277079)) (node (lf 32437539397651) (lf 102816351084699) (lf 9371954918371161129118) (lf 3490121)) (node (lf 123705863905425) (lf 1581121) (lf 7047258153) (lf 10470088732))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 1958095) (lf 1900760)) (node (node (lf 1946329107) (lf 14228774996) (lf 1946329107) (lf 1946329107)) (lf 12550856883) (lf 123709622509721) (lf 3457315)) (node (lf 88521223397517) (lf 8389140541) (lf 15772475619) (lf 3408215)) (node (lf 15235080355) (lf 1859779) (lf 1071986469458690218) (lf 14227767303))) (node (node (node (lf 1155085) (lf 12214460470) (lf 1155085) (lf 1155085)) (lf 8707709976289488486564) (lf 14698586323) (lf 140203706269886)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503578646) (lf 15101288661) (lf 3391797)) (node (lf 10671579287) (lf 864795044787617948) (lf 128108474179749) (lf 3424613)) (node (lf 6778363941) (lf 1026932878448541828) (lf 139104127590605) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 1695949) (lf 893033)) (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 3514795)) (node (lf 18143619768341) (lf 94902964506261946789871642) (lf 53332690034775) (lf 3408193)) (node (lf 88521357631641) (lf 140200686117047) (lf 1071984270166999206) (lf 3219847))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 15637749925) (lf 1679557) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 864788446912544936) (lf 5973401685) (lf 3473689)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 15101321433) (lf 3244363)) (node (lf 8265006124671624773776) (lf 12953575613) (lf 128108608659625) (lf 11543830572))) (node (node (node (lf 22541666164741) (lf 13892943916) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 794705) (lf 8255135803)) (node (node (lf 46731190542357) (lf 15034081376) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 14564368537) (lf 3375401)) (node (lf 2214846491) (lf 8389107741) (lf 1876069) (lf 3359067)) (node (lf 24741763391523) (lf 6778691653) (lf 59930565189677) (lf 15033171975))) (node (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 1040449)) (node (node (lf 30238247673875) (lf 125358687682646) (lf 30238247673875) (lf 30238247673875)) (lf 12819292339) (lf 14698586269) (lf 3522869)) (node (lf 14966579351) (lf 35738356244527) (lf 1062975421309026468) (lf 3359079)) (node (lf 125905692565667) (lf 963883583311200390) (lf 1067481769849749676) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 1925327) (lf 663601)) (node (node (lf 1140957193) (lf 13893107776) (lf 1140957193) (lf 1140957193)) (lf 4362477615) (lf 103367511405016791359471638) (lf 3162383)) (node (lf 10330573011789929414664) (lf 94905178115550791936065562) (lf 123710025195735) (lf 3227973)) (node (lf 123708011454623) (lf 105015911309471) (lf 1908841) (lf 3441021))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 1679501) (lf 15168323762)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 450611) (lf 5973401625) (lf 3277083)) (node (lf 102815008776339) (lf 35738222026797) (lf 6913040483) (lf 3539277)) (node (lf 2886000675) (lf 869299194305052832) (lf 1925227) (lf 12483354682))) (node (node (node (lf 1677860873) (lf 125355869110316) (lf 1677860873) (lf 1677860873)) (lf 90673421238059478307602444) (lf 114912791199888) (lf 16980484285)) (node (node (lf 1946329093) (lf 15436734566) (lf 1946329093) (lf 1946329093)) (lf 169328146415636) (lf 6376087579) (lf 3506473)) (node (lf 2080595991) (lf 139101174472891) (lf 13134568226422340206628) (lf 3318163)) (node (lf 6778298403) (lf 46734412128261) (lf 8389501005) (lf 15435874311))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 48933972254741) (lf 8389402689)) (node (node (lf 47832447000599) (lf 125359358771296) (lf 47832447000599) (lf 47832447000599)) (lf 12819292311) (lf 15101239453) (lf 3473719)) (node (lf 35736342749213) (lf 69823350956087) (lf 108203214782563847118798918) (lf 3539303)) (node (lf 774711505958748292) (lf 7047012361) (lf 7449927727) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1053962173398220994) (lf 974931)) (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (lf 4362477613) (lf 122609976631495) (lf 3293455)) (node (lf 14563877013) (lf 103916399648923) (lf 140202833862815) (lf 3375433)) (node (lf 106113677893777) (lf 140200551833775) (lf 860263) (lf 3441023))) (node (node (node (lf 188423) (lf 138549740404776) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 909391) (lf 7986798679)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 6510288921) (lf 3522845)) (node (lf 18143888236565) (lf 8389107771) (lf 6913024035) (lf 3473749)) (node (lf 12013838499) (lf 811075) (lf 15906726059) (lf 1597575))) (node (node (node (lf 92918464454789) (lf 102266795671606) (lf 92918464454789) (lf 92918464454789)) (lf 130303739125925) (lf 5704933395) (lf 140203773386943)) (node (node (lf 117108257235091) (lf 17047347326) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 1794203) (lf 3309867)) (node (lf 6375858207) (lf 106115557073053) (lf 128108474425541) (lf 3514795)) (node (lf 2751766533) (lf 125908377247941) (lf 59930162339885) (lf 17046683655))) (node (node (node (lf 918828891648401540) (lf 12482895930) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 1531270608053633044) (lf 3227907)) (node (node (lf 84023517438318590189256710) (lf 126459138850916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499305) (lf 16980287693) (lf 3391803)) (node (lf 35736342732825) (lf 69823216672815) (lf 108203214782563297027211302) (lf 3457393)) (node (lf 1368103) (lf 12101532535098593296452) (lf 140203773452463) (lf 126454038577176))))) (node (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 12101532535098593280008) (lf 7449976913)) (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 14564368581) (lf 3449251)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105565331456152) (lf 1008926177527169180) (lf 3277119)) (node (lf 53330676293657) (lf 106115691405487) (lf 128108608413863) (lf 3252619))) (node (node (node (lf 11074084997) (lf 102265856147496) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 14027432133) (lf 811091)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 999917328870719638) (lf 3375385)) (node (lf 50031738724379) (lf 855787295844221098) (lf 1843297) (lf 3539273)) (node (lf 123708011454617) (lf 4362592317) (lf 7047258153) (lf 11274616839))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 1712209) (lf 8389615675)) (node (node (lf 5704425491) (lf 14362001487) (lf 5704425491) (lf 5704425491)) (lf 12282388643) (lf 14564384921) (lf 3211559)) (node (lf 10805813403) (lf 35738221912093) (lf 15504007331) (lf 3473751)) (node (lf 12013887651) (lf 1613893) (lf 1941613) (lf 14228185172))) (node (node (node (lf 24740957921293) (lf 13893025846) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 14295916691) (lf 1040509)) (node (node (lf 702645114753925252) (lf 138552693194836) (lf 702645114753925252) (lf 702645114753925252)) (lf 11437512780695877238806) (lf 16980386011) (lf 3424565)) (node (lf 12819095707) (lf 1135012671898730652) (lf 1062977070778040516) (lf 3457381)) (node (lf 6778298373) (lf 1630279) (lf 139104127590573) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 1794253) (lf 893009)) (node (node (lf 1695919) (lf 12885450816) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 1761367) (lf 3547567)) (node (lf 13745439023113) (lf 94905178124558541550665770) (lf 53332690001951) (lf 3440961)) (node (lf 106113677910173) (lf 140200686117039) (lf 1044962122311188646) (lf 3375485))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 15637815465) (lf 15906480325) (lf 1859795)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 864788446912512144) (lf 48934106603545) (lf 3490073)) (node (lf 102815008792731) (lf 855786745484361882) (lf 15101321377) (lf 3293515)) (node (lf 1335331) (lf 12953575601) (lf 15638257833) (lf 12214255623))) (node (node (node (lf 1677795333) (lf 116559775957036) (lf 1677795333) (lf 1677795333)) (lf 1053944579064422562) (lf 6510223377) (lf 2072701)) (node (node (lf 1677893637) (lf 15301640271) (lf 1677893637) (lf 1677893637)) (lf 837769598262853778) (lf 15101272217) (lf 3408169)) (node (lf 2214846487) (lf 95509714830349899919622172) (lf 55531981545509) (lf 3539291)) (node (lf 2751766563) (lf 5704818693) (lf 8389501029) (lf 15033491552))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1433647) (lf 1744981) (lf 8523620417)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 12282388647) (lf 16980336797) (lf 3359031)) (node (lf 14966841503) (lf 35738356244511) (lf 1062977070777794724) (lf 3408231)) (node (lf 95119098552453) (lf 1035941177349128326) (lf 1957999) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 1794243) (lf 13577299093589848621104)) (node (node (lf 5435957261) (lf 116561118134336) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 103367511432038939215052822) (lf 3211535)) (node (lf 10330573015638421454856) (lf 105016045559987) (lf 140202833862875) (lf 3342661)) (node (lf 88521223381137) (lf 140200551866551) (lf 7047274597) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 663631) (lf 8523800679)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 483379) (lf 6510288981) (lf 3375389)) (node (lf 981871590655615122) (lf 35738222026781) (lf 7181475939) (lf 3375445)) (node (lf 87650737709102135901454371) (lf 565315) (lf 7449960491) (lf 12885426183))) (node (node (node (lf 2751602697) (lf 126455380754476) (lf 2751602697) (lf 2751602697)) (lf 97318390292645) (lf 1728595) (lf 16980476092)) (node (node (lf 5704491029) (lf 16912449615) (lf 5704491029) (lf 5704491029)) (lf 1387141673934684180) (lf 12765696389844703002650) (lf 3522857)) (node (lf 4228112411) (lf 103916399599773) (lf 13134550210374361710628) (lf 3408225)) (node (lf 3020234789) (lf 55530505150469) (lf 8389500973) (lf 15436144742))) (node (node (node (lf 95118293049477) (lf 105565599039546) (lf 95118293049477) (lf 95118293049477)) (lf 4228243499) (lf 1531272257522516036) (lf 794689)) (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 855784546461073558) (lf 16980385997) (lf 3506487)) (node (lf 35736342749209) (lf 34638576148527) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 1026915284316102818) (lf 5436383241) (lf 110621361574202983892762670) (lf 117657945423896)))) (node (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 57727649128487) (lf 5436448837) (lf 974899)) (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 4362477609) (lf 999917878962176198) (lf 3326223)) (node (lf 7969714099905612644488) (lf 105015911276715) (lf 140202699612375) (lf 3408201)) (node (lf 123705863938193) (lf 140200551833759) (lf 7047274537) (lf 10200743943))) (node (node (node (lf 319495) (lf 139649252048936) (lf 319495) (lf 319495)) (lf 10994736881380318601250) (lf 1712335) (lf 7986798647)) (node (node (lf 15944596496403) (lf 17046683715) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 123709622509781) (lf 3178785)) (node (lf 18143888236557) (lf 33539064438813) (lf 15504023779) (lf 3490133)) (node (lf 15235063971) (lf 1614019) (lf 16040943843) (lf 647175))) (node (node (node (lf 684626317392527492) (lf 105565330604086) (lf 684626317392527492) (lf 684626317392527492)) (lf 130304007577765) (lf 6107619411) (lf 17114710238)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 65424633159703) (lf 14967070931) (lf 3440941)) (node (lf 10805829783) (lf 139101174472877) (lf 125909316706469) (lf 3539297)) (node (lf 6778331173) (lf 125908377182341) (lf 139104127639781) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1531272257522401300) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 138553766936676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499289) (lf 14295867549) (lf 3440955)) (node (lf 53328528777241) (lf 69823216672799) (lf 131407277777123) (lf 3482023)) (node (lf 30239321546787) (lf 12101460473105837752328) (lf 1076488969238724782) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfba031c04300c5293e1428a4e955717cc554c5350aed2a9e22c80f509251a6e34d807e8cf719ec0004aa5840e088a4b9c24504c91bee3cd86fa814f029c4b94aa38c5215523c1c79b0f052a8612183268cff036409680010cfe1aca54fc4d90cc52a76219843504d12a6e022804705ed294643f8a50953316e432f4a978c5e171254ac2c515270d5c5474a91858a2a3e1238326951b1f8c0ef87fa9517028c01b4a898b721982543c34d067a2022239c47308ed1afe03f86950f161afa542c0d310012a0e2fc86609503110c21f853094ff081c2f9857a81d303a408f477981d6012c08f470785260a841c0c3810e0e01fa34dc7790d3529f60ef885494f710cc2824a79856a26f253bc4dd065129d603a814a94e70da41da4a7186a20e2c1da450982761422537c0eb05cd29b616a8a6b8da60882239c62708e6155a534c1010941299e22c847894cb136c26c849e94c708c434382d094c307940eb883894bf0ad449e4a5d81ae1f8252dc39d073e024252cc4590929295e29f858a94ab187c529c61d146529463da8090949f17041264a4d83d2090c1314a4b84860722524c2b7067a0b5a38ac7870e29291e07a8114948b19c444d4a4381da0452520c5470c6928fe1fe849103f61c7251ec4a3094a11a42924a3b920a18fc43a4a3991e6190443a4a3793fa1bbc08b4a3589861282519c2d31463250423c4a2f868a228a516c0cb143d1cc6398840a9457118c2464a2985a61b940884a278972034c50f4a2583be16941134a2383fa0bda510c5350b3626dc4f28554943f046450ec6e505a5286e15b833305a5286615a82e6942f113c2024a158c5e164a118c6250c52194c11885549427116425683cd08f628464ba8552941f16741e78a0d0af215d410485f11221283629d853d1221282e31184788cfb01fc34c86950f0e1e2c33e86bf000202fc0c54a0981e203b44934a0783be281615a82d494070cf449849e3879a278a500c2d513ff18ac23c49718e861b4e4b886d28e77194c39d847893fb03d432082e493f716c42b549f987d215e24e6c2ab054e02423b3c5cf0aa508c611887668d6312f44e646ab8f121aaa347c68f0d611a5e34b807e93ef243438f49f58dca04624f9c30113a527c618188a293df248416b468b8d161b4a368c7890da127b606689cc93d70af41b58207137a2574112472d8e5a102a4f4c18713cf0a7c02c822702322516369877f0d591ce64a2873893cb1d8c36749e38a6a154a4f0c3cd0b46156a4efc0d713b127761e689db8aae189c23d49d9896e27524ebc3cd12d927561e6847e93a719dc45149cd82fe27324e8c67711f5273e25d89cd80b204624e5c1cb05a92726069847a83b3076411349c780f609b2495c20306ee0b8a357c75d0d5d24562a089148dcf24ac35546878dce1ba4343868b0f2a1d9c32986210aa92716263896093830ce44e049c386b2091c13549c1856e24f24dfc5a9089a10124dec63f040e0b8a4ddc5950aa6156c29a81e503be215c2d78822937300f401f82e6936f166c1038220936b18d4197846502ca04da4d9c2070b42088a3a1c0d305b107ee3cd874283ef07dc00381fa93630d2c16849af80fe0e0c383c69b0ef21c1a4d6c51508d2127a4d5c11b0a6126a62a085668e53039424646798cf21ca420549a7856e0ccc16849a58a6a15524d1c2e505c603e41058209124d26862dc860105160a14193499f81a612ec169862b08f52676324830e9337188431289998aae265e49082d0932b06640cd889a8e771e543c4873a932718ec1bd82e493230e4c048812f072a0ca21c9c24107251aee15e836b06210e4e1c983268d1b1a3435d479786661e5a4c7c399073602424c6c5190cc5262e121832c92ef0e1c4bb4989854a02424c3c38f072202424c2c94108f5260e22c87f693030d041a2885892ff250416b497d8a7e159a4bdc5e70ad11e5e1b583aa84631dfc3cb421183d20a94108823092f324842ab4977871202424bac7670efe1cf24b9c27d02c202424b8c68b0dd11af634786bc8dc31dfc37047638f261d8a4b7c38b065125b622c847a92d71b9c3c486de8eaf1d5c39c49698bce195a4b3c90d0e191b663c686d8915322a400a49658f8e231404847658f121d9243dc87b0f6a00524b1c8f5120223b428c865e92c316ac322495f85ce257649686cc92b705a409b46ef8dde1e6c353472b80fe102c34b878d0e55256631784810ad51d6e3ae875a92af159424647578f261d5a4aac46309451be634786f892a71e74379c7890de525462328634929f0cc44a6c5c70cad252e10385768ddb1a3c376494988c6127a4a3c1150dcb1b944a2c7930d51250e1c6866292831cfc37547838f0618b234fc07504d91a1638d807f0d0a1a7a49fc075012124f60eb82d092770d2c49cc1e505a124de0ef82d0926b0adc32982d31267243c3ca473f8d1a1cfa498c2b705a524be13682690376093a3c8c7930f211db63cd876c925b1e6c377492b8f121c3a494c143028201a40928123124f000403f867b0f1a1a5a492c0010cff19fc33e49238aaa2486374891f8efe1d9a48ec2b505a51c463478710923703ac1724919871a0e5c1b249178f261ce248ac4e709ee1072489c083010a0e82488c001081619f43c3872c921f1a1c373490d8f261b92485c357064609a220cc4190029242610585f50aed) (q (ReplayFast.packedGroup 6 0x2dae0ef855496d317bc2ba4b67927a075c374868b13652d961ae83b496c7163c2c58289042d2d86261864496bf1ce408a4b5d819a05f44e7442f8b5610ba460c63f097611641f480f511820b9a5adc7250ded10be29f858f0b1617f410b800703722b8c217856a96b3214c1ae881892db12bc4b64a67895e299a5abc4b908f12d561bc83770d011a7e155869e96a7117423d4b518a6e2bba5a7c14f022929ce1478a7292570af44954731857a03c43984b4d8c4e15e20abc31502ae0c3a5a5c6d90d2d2d2634b8b47839e19ea5a2c2bd13792d0e3ee88bf0e552d060bc80f1022d2cfe1dd83b708ed2c9e29c8b26967b11a431a41d980aa0462026c04d03b12cee0e681ff04412ce61718aa705c92cde10182e2966b150c2b64b33844e06c411247778396089a398c37905c917de3bb85f68aa317442e485510e621a0c22e80c308f52cc646c8013001200443b84787918a1e1a14cc299044d2cbe029817b02312cb615b8ac096570da4330437f85360a7c422437d86fe0df434b4b2986620d7c3a181d710852c9e0e8855494470da45114b258442006c1124b23962a0af44304b2187860f1431a470380021c0a58fc04d0046089a58ec67b0d8d2c6e0bb815b02252c6622d8478962f034c50d418b8d7e062a58ac3bb077a1e0a588c83116212c4e2e8872c9623002400980110e112c3e06989dd83be2772586c6c9041d2c2e2e485370aa9022e0458083055d1e1e004878695ab2b543674b098aae1dac3b486ed0e7e0b5431589c8960f049418a467984aa094c03782390cf21a42582c2f910812b1e44a8ac693bb12ec4ee4b038dca273a559c009156529f60eb8a7c96031bac39f89c895ff00f401d811495fb1b4c1134afb83ae2b4257cc6c30dd12bde29a859b0aa92bd63b1871e95e7247c2ab4af1923e1552577c1db0aa92bb60c3817d10312bae4338013001200443aa4ae989262b9e0fd86a695cb12e40668478817302e431a4ae38a7e16ac2b44ae18b16163c144860095bf14d456ec3cd0aad2b6e22c84b914612b660fe822295af034c16a86e90d1601644d980d305aa1bac37486af0e461a2c25c8ad300b216a44e78223137e05e4101868493bb169c4ee4ad5921a270255bc009156d2b4e029818502312b4602c85a9044d285650a84a6959f08dc29e81b6959b01341114acb8532019c12a4025879e009255cc00915712b2622e8478958f004c00880090e9d2b1636b872695872af408c4ac181a60b4a55fc5d313c12af635086ac8b6f16dc55dc0010dba08f255cc0110026107255bc013002221ea55ac059137d2ace00980110e652ac602c84bd137d1e1e0098786954f080c553477d93fa1df41b4850b0cc52abe11a8926955b03d444c4aa783fe2822547c3cf08fd230637b872509291a1621c868507710cd64608805066a2022507c5ab0a7e26462b58569085f10bc1f148c1866e0d1c42148bd8c760b8a45cc5f90b1522d60b280b5021122c61ab807504c522b645788cb0f9a249a454c3570d3d22462fc85450b89218e1668a8f0021212615a878b05a620b648686f0901f150431a47ef858a0e5c19747c7859a0b2c20b47c385720aec49247bd858a0e5c19342a786a20a9c155879a8f5b14dc3c147a58b9e20e23cdc977012204bc195479385960cb23c6c80303be206a3c5c2b505c91e2615a82e28f0f00443a647858c7e283a3bfc35713211df63208aa6802b1f3c00a47718fb61dc23aec7a10eb91d563d887548e9f1ee43a7474d8f8e22a23a4c7cb0e991cd63eb87488e671e9439a472f8fa61cca389c7df0e5d1c263d48712883b1eb438443ef8f8610721e0c04907810fb622083ec87d711041f743b988720ee41f5441d8f7a1072009c01308390026004841c8023004420e4015916200523b8c8bd00291d763f780148eab218c00a474f912200523a6c8ad00291d2645c80148e6b203c00a4733916a0052397c8c100291c4e41680148e13212400a4417882e00521e0c3c100290f0e1e18014877f0efc00a43c5878a0052341c7090d05102e3aa840a80ff1d5403f40018eaa0002364c7870d911a8e3c386a28cf71e3433d46898f161a2236bc7130dad1c863c487208dfb1e4c37e47258eba1d22391c75d0e491a663bf86988d2b1dfc34a40258efe0092362c77f0ef91b0e3bf87708d431dfc39144d78f36135a0dbc79b036d02b63cd80ac8c5b1e1431644d78e9a135a34ec74f09ad109639a84248d331ccc212440b8e5e102a0dbc6c3036d1a5636281b6815b1a84056407f8d3a01fa344c69500fd1a0634c807e804b1a2401240018d020002341c6830001283e1e48a0e934718f44d14929867e24a2383c29f0e0d27a62d489e8941300f450449e78b52279a4c8c2c5132128361de8a0c93db12dc4f649a1888a2682553c4af154d24561e28914921318fc48449c38bc6270a1c9c2c50725264e15e8992841f00fc107420d807e08322fbc43d0bed144e21d85128a2310ec28843db876e0f6a1f5c04107d503fe01e80fe81fb00f407e43e3877e0f8a030c04300c1017e021805e88ab10fc22a4453887e114a083c045020d04260228108820b01140824219808e08622ffc4450bfd085e02382168a4b110c292446d878611b21f0c3bf07c10f961df83e48c0311143004603888a180a2a5c3c50a95148e221852287db0f041f643ef8782) (ReplayFast.packedGroup 6 0x1645de8b29856a1bbc08a81fd0d52163c486853f140e221a381c2b5051222140698adb05aa281c58788868a530be442e82b516520a24442830306021fa4413820700b214a44418703110229ce26086448e070c0c3f48301104e016417c885d040e0a2444284bd0c7e0ad459483a50c9e1ecc43c80d30dde03b45df86af13da0464404817106c21c0c37186e9125a1a2c4de8a7304491c0e0698ac105aa075c0e781dd0e060d3a5dfc059040e0ad443c887d0dee1b544de8225136609cc0e781dd05422822377c2e70dde0452294c4bd0c7e0fa407a82e70dea1bdc35086af0e4a101408b8529092d2ef626685010fd2032c4044ba388b211e424889170e892ca618085a9104d2c3e0e581d715c6179c4214ab78602209a43fc7250dd50a26279888105120c0c18082f90fd2209c42e80d3056a2ca437586e90d5e1cfc48f887f06620d7c42184bb00b22c3c08a8b67110e03d44448883137716ac5b0487f851213cc44083030fd20c0441382f910ba2ca4374891f0dd61cfc069887f0cae2e8c2e3888709ee139c5338ab71106178c4dd8b609653034c5948a071746221a5dbc6e90d160a6c1134b9b927a2c06374868b066b0a6c5684289866a0a24440894389921912144c3350c8a133c3f4828910ba0bf44138943133f221c1bac5a706e9250e19a828910ba0bf44138645099e1fa44cf88771746179c1988843053a2c040eb8ba086eb0f344a14289866a191426787e909522d844418459133e21dc32080f50512221c1e68b9b111a0dd43c589c90e7e1bda5cdc87f09ee139c2968a99156d0a2619a8b6111062edc4448645099e1fa407a86410f6a0fb44cf8ba30bbe2e6c29f83310b16163c14486010a2e198c1b48bb8976f267c2e3833516c2220c5db88870ae22ef443b4bb78b322eda5dec5df173619b44468bbb8a2e198c32f828b0bfd2ee60698848976f14d422c84ad079a154c5d9c97508ed2e863698ad0866b267c5d083349603075c49e8743176d26ee1e689ba866b13cc4408887133e171c43b887f09ee13ec2738809156e178c4218335079a2c043b589ba96031bb45808827060a1fa40698bb183ca0b62580c6ed03b6035c16c499f933e13cc440499f9762221c43b8bb31602220c32b887f133e2224336888d0a32197c27b84e70bf22ada4a1c4bb01a6250a4cfc7b50ae2267c413830507d6284c336888c933f14d42ca833103be0f342ab876b0ed21bb439f899f05a22ede3f482b505fe2172580c65708b20cc41e684ad16021fa418282ff104e21740ef82b505a21bac39f84769767221c5d986568e731ce40894bb396c2220c5808bb30fd12c0625683cd08b22c0440480cd02fa25b43a0868f16ba044c41380f505fa2172580c33106c6210c0f28b00976321fc5d1891509e622045d888270b6215a40f88bb589f60d92580cb010e852ece2678644976321dc5d887e9053e133c4b088890b3e2e8c198887f122a0bfc42e82b5040e19b444684fb1012035c53682d303961b8c375856d125a1cfc1e389bd08fe0da4256898d11052ec643b8ba3066221fc48a8bb109f620225d8c4bb019a05f45ae89e70d52072c48689170ada0f1c4cf4baf89262b9c0894bad8b3e081c2f982e716fa15da5d5c4630c692ea65738494974f05fc0894b5b87d22d6a5d2c7250ee52e8e32b8ba189ce2e6a5cfc29f15a12da65b4865e973b07b40f98418973721fc2ef85e5156d2e6629f858e865f0cbc1938353026d2e5e0698a32972b25041694b93867a21da5c8c4c112912e3e14382890cc12d261e685a713b225d42ad428185022d2200dc0cf00360464354890d122e0b5401189c89707079c16a401b803600745c14b8b970e1dc4550c2cb15412e1e166813106512d260e0824c8eaf165408587db019a1d5c5a4883d0b5e16c448183eb11fe181c4788a13120e0c0433688a09427130c28c849f094a11ac4c682fd02d60412303c3cd0a6a12ec31e83e9142625b439b873d0eda1a842ba860707f92e16386890d122e267a5a4c7570fb62e1447f85ab07d62d24357873f00b212ec066811501d6299c47884c30946115c23c4b49970a23fc2d589030b2a1bdc36a86eb170e228402c88d711761f645c582a105260be4439863f040e0ad417389b301e203b40ee8b48971b03345334b8b80b208941038b8985f221ca5c3c4bb019a2d741a186a913ff0b4c48b89fe970b03342ca84bb079a250e0ef89430c52189c5c1c98505a92e062b885b296130ad4536494383be2c223abc8f90eae21cc5c0883d0b62250c47f4b81819a16544a188ff0b56240c31f820700b21ac435386a90d5a1db448b868b044a182c2bb862715c9250e0668b8113b11d5e47c817f097203343ab883d170611344a14757897216c447f844d13b21d5c4a14b838ebe1a3c4e749438a56142c33b866b1142250c4834b8189721d04347817f0232044c39e891f0e6e1db42ca88d711761ac41e68055009e20f42d789030a6a18fc2a989090aae181450481b10aed2dfe10389bd0af62df636186f496a302dc08445cd8b9a2d425bdc45f08c224425bcc2c705920efa5bbc0f301de249a5bac1db0536174c5104b5b8c7e16845ba86290c4e26f45ad849096eb18fc10385790eea1dcc37c8725137a18ac24844cb89962dce28c894896e318bc2464b6f8bf619825b6c63f040e15dc2f78b2b05c5))) (q (ReplayFast.packedGroup 6 0x189c2a948278bfa0e3c33046c98d921a023dac1d503ce1f0c33d87b3818a0b4a3c0c2d10c52155a381c1d51249124e0ef855a886b06740c7809080fb052c21a807c86fb136454f8ab70cbd0a262618a130c8a16bc1f54153895e03d415a80d3128e2b02064c0cf018219ea04dc09b104e0a24445830117e102760bc850f15d2045a04dcbfb17e62174144888b013a22241be87030c8203d43da85950b56221c02c84b50b9e220c3a5876b0136077c2aa86270926054c0ae8a3681370a2444587b50cce2fec02c85950e060df45f9885d0f6621f404d86a70d5a24b434589268137027444487b50b56221c2ca82891116173c441876b164e1e043a58667111a2fe45f68bfb0e0612d402c8bf310ba03d4320837d0f6621e443e8115022e2dac31384930a16026c37a868b133e0a8414980c8933f2fec3da80590b2a2fcc5ef885c813703d432089fd05ce0da438382030cca0e042f7809b0c2d220e144888b0f6a199c5fd8703096a01642ca8bf310ba0df43d9887d0df21b5c441892793fa1c1c5ef488381ea1a3c37c811702a227f233ec947140d032633e80c90315220610181ff124d1ed63da888112862fd23dacbf310ba2fec38180f50c82123c04e88890f6a12bc06983ed00b22ca23b9c16d02091c0e441809d11122fec5f9885d0512222c02c87730b2a190c2d5888706ea173c0ef888108c6267c54384f5110a12f4381844d017a12341e3840715ea156a4cfc1df17e62174144888b0f3b1a1c5de477391062fb45b088848de7072c2b54573925a1db4173857901d60f9c251409d97e621745fd82070b42304c441828911162fdc04e437d97e60ad442e409d97e621745fd82070b42304c44180590ae21ed41f5837d0d9a1cdc112822305420a4c2b982b5013915ce07584a308ae073c60a409d97f62fcc42e85a100b2081c1be86cd044a027431f82e70dea1b0c305857686fb02745f9885d17f6081c2d08c13110615c43da83eb0c7e2fe443b892d0eda15dc2f9888d133e22044aa80eb143102765f9885d17f6081c2d08c13110601642b887b507d618fc5fc88770512222c3148773013a0894366892d05ce03ac4aa837d110102765f9885d17f615c43da83eb0b42081c60988830ee614cc085809d0ae62204231894902da041405b86348ae71dcc2d08bf910ee0a24445837d933e2fba04ecbf310ba18a41038bfb0c7e15c43da83eb0b42304c44186270a7a1dcc43e87b30512222c02c8621013a15cc5f1891705420a4c60a82e70de61e745fc887710f2255425288810a1612ec4cf86ef111a30241be865a982b2fec5f9885d10f221f40758a0912aa220425d80d1079e11ea5f1c2070c7e1bc436782e7137a089407886670e0d1dce5f9885d17f6081c2d08c1311060a245fb888a813b2fcc42e8bfb040e168402c863f013a15e42bd86290bde182c11286cd125a26f41b485f30cc2223204ecbf310ba0ad42d08bfb17e6217402c82070eea1b5c11182250ee61c8c37c8c13110615c43da83eb0c7e0b9c4de80eb013a12a425d8955110102761398bf310ba2fec02c887910fa100c2028023013a2f8a609c63f01ea12d41f48c0f092a18ac31382e718232df42bc4c0f8c7e1d2c3a386f90d860b9c3148578981b146424f84a508d604140b58662981718fc07a83e914b1302606180d10cf502fe05f8924980f146426184a4980b154c57a83fc97f71fa41818bfa980718fc10389b307e215e2600c5cf0ab528fe1e68a3e96d3142c5b449f593ea0b625ffc6970d0219ec3e180c105a52ff62e781df144a1b3c486876315472a8c16849a58b9e077c4d24bfb90ee2fe614486731115058e0b1866297eb0a245fa888a97ef130c5fac67111092fce144888b05f22fc6339887697df199c4464bed851219c44454beb8b4a077c1104be984da098c2de824e97cf25c45cf4be18b3a0fa42024aab8b2e2aaa4cfc2f906020c0c42e88270fd2034c322887910fa12ec02c8be117be0a841498be5111216ac4cf4be580b20ad431f820713661bbc0ee8be3839e28225f0c0590976034c3da86cf0daa243448b86af140e045444380eb01ea16ac44183eb0946129422b851916ae22125efca25044a221c10385ab11112e965d2849697bb150c2b585690bca0f8a5edc4a3093e05b4057810497b3075c1134bd78a7e10442ef8bc195c61a465e085668d131a24348806e97a3179c5e84bd588b212425e9c76d0e392f460f88ae2962717245894bcf81d612925e6c4911797189c2ba4bc98a8a18d25e3c6270ab12f1606586b095ef077c57b4bc38b1e06e45b14bc1806a0f8a5dfca1d02251c5e285865e8a531a0c38b428985122214294867710ed2ef615a8936961f1dac37682d8956f0e3c2ff45298a520c0c3f44529956e14a417c885c8a5314a406580d310121404440452985122214294870311120ad42ca887910fa2c3c16a82d3140e075c198888712d2210a587c2b5097a081c31f80590dde1b8c37586e9125a1abc34589bd15a626cc11281cf03ba09cc50447038b2a21e443e85ab110e281c0ef844d00b212f437586e90d5e1c8c345811515a6101c11183d1154d14a614488850f660be442e82b50a522224322830306021fa44138703110613044408375110e2c3c56b47038a522224180882706061fa432284a905f221743da848f0c8203d4381888107da) (q (ReplayFast.packedGroup 6 0x155448185330c3607240fe82150f1221ca644c3691541314e1ab800d000e1f1c1218261014e0b2c1358269039607a414782a718a623fc41e88a1191230a64818c630f7a0c9c4398369185132261ab8aa118a60d5c130824304d607a441e800d000e1f1c05388ff00be239c1ba87ff04d20a9c450827d055e020c17f8c871122004c27c8c6698a70d5c32b4b3f967e031c33d4c29936e257453c4c0b868a217a130c35704c22a825f1c21318a526260068a4d0552262254cc89f127f227442f8c0b134922d6450829f1169158e47e8a0710e10bee338883c850f199c41f405f89ea017a053c1ed042209aa02fc5630596090c00680070f8e0d5c02f80e3099a24fc3178327065a09840b3852305f6029c1348263042206e414384ff1532004a45ac83d10e623fc5108902850f133414385b30c89029e0b380a704fa0244051811f05ea22d217dc26104860d5c0068a4d05f60aa44c78c8680bf0d5c02f8aa097bf0a7c41b49a1907e2fd4400405f801a017c12182a70a022f8c33b8c288ac7118c260893e885719c433b88a084231784644419d856a27f202fc2610a020b2c121800d000e1f1c1ab805f0422018c13482630ac606e40df85b317be004c4d0842b010a02a421a8c2b033926864c782878c6a26841434bdf8b7218d4143c59308c60fb2130c243001a001c3e38357059601ec03a801312ee263c2a4879302ce1dfc1d18287051609842e242118486003400387c706ae0b2c0f48a4d116201ec00985490f260a1c645405f84860034003835717be07a4458805f04221e4c645c16701212f7e280824306ae322c3de838517bd113e02c844e991f2dac44d4c8b800e018c121800d06ae0c1c1d8897700ea09a464580a8991b17ac2f18012991710ac2294c898bd2004a5efcbdf1851321e13e8c8698170ad460589bc990f0a9c1d14c858292123249fc243001a001c3e383570596321464381ed0a860a1c64483dd002617843c9826b02ce24fa644c54303da15b427f85e10025321e121800706ae305c0a48792990b0d5c5504c29985223e2641c4c707d932062198656819331c408a80c90d2d22f61bd88bc98ff13ac27e8aea8f8703543e1498b8dca0b623e3c35702661f1c4c54c7d81a611e263dc38b064d31e61c3832a98ef04142514c7583c61f0a639c7e706ea21a2638c18500a6045a500c917140124ce3238a491266194a637c375104931b6120826298d704cc1944a698b7a0c9a352c51908d629a207fc69b0d4a03fa35fc1dd039e24920cfc6bf031106760ce819f18d32284633c67711f131961ba88fe96f719dc47c835715220b1446c832916f604cc27c800898c719b44834c6193ca278262fc63318bb197c2c1849e98b70da43314c538596151c0f48a4a9293118c4a48bdb02da305c002810497bb077c29a82b50c7e081c17386f10dea1d8c34586c317ba155a617c3570651302e37c876a97fb18bc2b3444f8b4a2ff2158c055089d0ab6156808505611e1625b878495af0ad456b4c038b42314a5a6c64116992f762d08c0296cf0ad45b3444f897a113a5e5c3b7185d2e9625a8ba486fb106c1be4881807e22025d6c63b17592dde01e8b7696ff18fc5bf4b938c7a2f2a4d2c59f13492e2e0038bdc96f70d5c5c543bb87762dea303c59d0c0d2d0e46d8b428f370d4c3cd4acf895a302a4f1c2c1159d25ce2f089728b3316644f14ab9868a2e4a34fc35d0d3d1a1602086849173151445c484d909a2ae22c3c0470b0d0fae02483ea92e707b44b94c4191ba00246204c598b3e0a7c1104c578442315636982d098a726cc56284048f0b1b8c375876d0e461e14607444f889e06142028abd022d3146123832c989f0ccc1b58848989b178c32b4c4b81ea12cc5d34c0f889a16741fe4b4d85ce303c37a84950d862d325a3c2d305a203545a34c45840e3112624c3d103ce155a623c051136531162d08c12988712d45df4c4191ba004c0088712884f109c22a4c3f80e60014013825b04ae0ca40548147026d30f62ce83e9179707ec3b68bcb092930ee1e6847a987301ec4974c378b5a2e6261ac5df0cad1d7e376875e978314fc2c58ae1082216e45e043ed80920fb2619c1e50ba62fe2618c5470426163256fc59915bd27e62cc853513f130be1e583d1122119a640087eb0cd21ffa616c3970cc130ae3388c298ce6226a3acc7590a55309e236863498231c943b442eb8c7e30441754c25892e1c5e2f787169847174c0f289ef17f12e9631f83e901ea2e942ba4c218696079416b4c1f8936197a60ec0710295306e33987fe9833198432f816f0a45305e246842d07c905963388872816b02d40b24c15858e0b243a74c098ce21fe25fdc5cf17f314d42cb8554955718dc5554bf78a6a165c2bb44ab89562fdc47084b311bd2fde25c84af11d512ae3fa87f909561fda5fac187156d05960b2810697e7033c027811884771cb411d868097e3145c33145878b0e0faa5f7c83706ea23d25f6c8fb0cce23e25f1ca4511412f7e33b8b6b8cd6228a594c005001e07e257ac0d701961fd2574c34d068622824edc9170ec6276a559c90d0f220b4431286529027204c5594ab780b212f408c428785060a1c0e44a37867e0c424cfc3ef0022004c1e183c10e921464253849f098a04124a3c013002200241f782cf1641249e0ef82bb01820b52441c47b10fb) (ReplayFast.packedGroup 6 0x32662d7864498ab16bc2d588388dcb1b9435844458cce18ec33684450cd6315417c8c9390e613cc4364c55914213cc44d49f78c3e159c2b483c70396101c4fb82d0945b16ac53944458c7618dc2228a2d18a70be44384a2d888a18ec5168bc185f221a2516c66b145a16ac32c8bc107da2d8431d844516bf0be44364a578c36187c0ef85a50b9e248c16a4a2d86ea111431d8a1585f221ba46ec66711fd111633686390c6e196444f8899112e111446cc375113911162d5844516c2226a222c5ab0a7e225c069861d0c3e12e45e0805907ce26fc393871f0dda245c22248d591be0dd447648d192820b52466c37511f9231630d88c4919316942aa48c58ba6169457748c182fa28b244ac6d3173d219e47c84c311e120c630f8c55044d1fce30f87f311c2140440c8aed01960d0c51447f38c3a034c25d8b5f18f91f0e47685e710a11b9637282d48de7239c40f84ff09da2cc2364c50109d613f4409444593920b541e386f288870f344e4408d91ba02343368894811b0c0404644418a9618d221fc3550cad10561f48c0e88271a0c38d440d81ea2ee2046c08d10610cbe1f48490834f1f0c16c408f8d92083a046c8dd1936225404687f3034e314a046c8dd011a023c433866b119a130c26488c9118a31141ba88d514ae2342047cc9b05f22252046cc9b112a0be446e840d10ce0dec04d843f06d2326c44a821b0882110c24f88c901ea311446a8a5711a212d402c8375118a023c0468005182e02f433e408f8882023c22286310596085c2c9408d91aa104c047808d082a18d41978547049a0d44194813709ea314a21fc10b081a0da446e8c9b112a086c2208413011e0234222862f0c660be4433837b013610fc4648c4511aa164c10b88c1001e0cba460c1c1042d10fe220808d08863262206cc9b112a103415a843e881b326c44a840d087f0be4433440d881a104c20a8c9b112a237433388d90cd6233427d8813034e1fcc065863b142a1bc437b890d0d5e281c4688a57087e235464984c3040e231446088c8887f103420984151936225446e866711b2110c21f866b119a13ec40981a70fe6032c298817109e6273c4624a15942a27f44644c9b8cda237252bc5ab14ad3266252846b0209069e26781a6992711042218b9119262322540c1d705b122f615e88bc942b11042218445137a0b8c17288d503fa03ac50a41a7834e2a0264bc6e90d1632562d082209927133462287f2991b077c1114a578882111452b4c8b852e075c12942bf857e03b41734c6183be265c57b4c538cd6233246ec4450886197c46e4be38cee23da54cc341056a262661981e5132d22d633b886c8f8f19dc27d88fa8c070ad4168456388c6239a24cc49907d90a1e26183ec80bf022c02f426182b2044a02fc8b506ae090c02f87bd04c22932053c8e301a61fea02fc05f06ae003412180a704fb0a9c54e426184860d5c00682a7153a017a053c05f06ae090c13080a703d210cc13540a7916a321c1ab800d000e1f1c1218261014e22d455083691311017e45a8357001a001c3e3824304c2029c0098aa10a920da402f82690b8a0a9c13e82870ac6180c3de89898ce62a623c9c95d136d158e02f824306ae1e4c0978c8b18a50a1e1218357001a1e4c097826100be09a415389891919017e1ab826104861e4c0978989116a0b2c5f1805f105231ec143405f86ae0984121800d000e1f1c5f180a700be0d5c0e58263054e077c44e405f97c60d5c00680070f8e2a841b488b504860984053805f0116227c52687bd127d017e00680070f8e171c1ab826104862a841b488b500be029c1658c7b18e60e142b186671201158e2b18bf9150b199c48245638ed61bb43b082e9150a158a174c92d14f2199c43a42e185d2187c1704be38ce622d20e4c6d70449022e63988b506ae003400387c7048609840538be30116077c339889c811722d43398357048609840e4828f0116098a0e4c357001a001c3e3824304c2029c639889d17c622d42e7805f112e151c165808b039207f46308bea811706e4639808a97c731cc5f18c8d990e22d2645c24306ae1ef46398a4d1169321e339882898e70d5c6398385154131ce165824306ae22d45f18c7b050e321c165824304c20d5c00680070f8e029c02f88b5054e098c0e582690b8e31ec1818c8b140a31cc4374c8b8dd2247c333890113c223a2643c2cb04860d5c02f88b518f62a161818667150a23a2614c6e50225097e327867117d9022e02f88b5037e0d5c00680070f8e090c045825f0c9e293454e8505002616e4645408b86ae00341218261116a09a4153808b0f7a2932045c1e9048609841ab8269001a0a9c0458c2918a7090c130835704d2003400387c700262a844488c8698530d5c12188b5001a098413482a709f230aa526c6730cce228a45ac05f06ae003400387c7048609840538c53191a239c47f8c29149a20f445a8c9186060dd43ff48b586ae090c00680070f8e314c64682611852293441e8263037e06e40e5805f0b8e029c54e80130a0a16e463187bd116a322e32f85930a320fb2631cc63114130a60038357001a1f1c1218261014e314c64685c705960a9c12f8c29107a2624097832c9853228414788ff06ae30a2644c6290c360b8a614c5a504860b2c0ef8c89191608840fe81c90a8e30a2645c1df0d9a1b3c496876315ee)))) (q (q (ReplayFast.packedGroup 6 0x16bc2778645158e17e460f88b8948b0cc4640834106862104402863f09de215c42685af0bf222e460f86448eab1d541a083228eab21043208850863f018c18082fd063e1d5431f892f0b5e158c5b08c69068a2912209c413077124be4818345113d1d5660588728ac7218c1a28322863f02341988c810cae25a42f1856309de0c7c4a345638712158c2de83430de7217c31f889e8b7b201c31f881c8ac70cc432b85c70c3a186c2d78b610c8a12a426085630686227464f88968ac7202c1c9c67710310e2655c83430647217c3208898863f023432b85e300be13ec2778ac70012004413ec6770029093603183010662111445183c502930d041a1885b1042320432b84ef0bc63102031c331088a042c1c98149060e018c03d831f067a0d341a5809b108220141c5863f0c822e1c330866310ae21442fc85fd0a4204141918389049a31ec13e8583093619121c4c2cb14810c8e428851910a61eac411884108c61274427842f14fa2b5a18fc44500f621cc41e87d910b2218c31f864103ae0ce41a4890301360e2c4c6866111f217e418f864515ae1304473407b90b60d2c483406382920e4c198807b01360cf419d8063103d0c7e2d588ff06ea1bca031c08d10e618fc481810b060e111448388630fb6209c18f83af0722261c03a8063082210cc4974063811a01d43ed8827086a20f4085838900c60014191803117d10c8e0a584dd0271018e03a8063064602a21c4c08d0a8e0e2413181c7048a2cf4009438983da06f447f863506ea158a191c075042e0c8c12785c30b7a17e434f858d0b5607e2191c26303f216ac5b08452863f111448388630eaa1984331851f151501ee046810b02920c1c1c98331088a0c7c03d838b07620ebc48387df069a25dc410807507122a74191814b086600c434f438980c610a4054407b863e042c0a4830707260cc41c48755069a01ec55c898d0ce22062468c2930d0901ee085830715422e1c03d80030f6219043a4898d116319c400a48a983be173c2aa427d8c6218cc5b18643094501ee046807b0cc61984208827d048210d453885ff139a096412b8521025e2b8c0a584ff017a22a4320883514ae23b213ec08d04f922a6412886f10d2034c52b4755811a198c30f8873107a1f6c431863f131a148448188f9139a209c1da8091086a028440f80cb0d621aa448682d5140e072c47f85e904d90e260468331063e042c0a483070726111441f89070fbe21d41a6863f1042241403d8389048210d41da89cd04b2095c0978ae30296240405e8a568713023403d87df054e10cc134431f811a042c0a4830707260cc4222875507160e241c383b1075e20fc48387df10ea0d34048863f0c82208403a890511e631cc10b88a9188211a427688e906ea234448081cb0a7e22c418f8634915320fc2a2824704c609a42dc85e10b1a24040fc864306ea00d401888e90296118c642475591522a7c3aa4ab9900e190440b486390e619044784755811a19841988aa110c62a2c1a68ab90eaa000c3d883ef0c7e17e439a4ab9900e204c31f85f910391d5604688630cc62a843aa800900ee091c54482a704d11d5604687550c7e190439a8749104e148421a89cd14e12a2e4398b310c7e17e448148a9811a0cc455084450c3a20fc48387df10ea0d3431f8641104224144798b870e2601dc4548c4102660cac19482410c6210d40a584ed09d202f4018803311d223ec5ab87410dda281c48085ab0ad522a6046844515422e1c38980770fbe091c193832b054e098c31981f3006a240452b80d311d21304642414987260be43bf81490f7b2604450834b10891dfe04d8ab9066622820a4c08d07260be45178445078a0cc416283970f7a017c54d8329170e1dfc099812f164201cc6528149085a10cc2148c3f151622a253bc34516f528be574881f068a202a1e2ca2f120d0e4e04683310726320432b8a77078a026c19c833b1046201428084ef109e251c2ef8a7d11a10f1653b833102160e4c1838657190231dc1c5808d15122a7c00983c498ef111441f885b03ae0d24410850111a223a253bc08d0662042c1c983070cae32044b485e314ee31dc04d8947067613ac2778803102a0dd440d4c77811a0e2c54f8aa1078b004400483ef07860f1463b4a77888a31042738a7698ef02343318a9f15d6002431f86410e6a0f043a48b630a42190c63b4a77888a20fc3ee88fb10ea2404620864103be13ac56b88e89397023453b801100120fbc59043938662111417c89cb06820d0c1c98ca99902195c27d84e71026178c40249cb8662228c640865713962b1c2f185bd108a1ef4653c3390135272e54f84ef072e0e56405833b01350e4e198844506820ccc04d839310b6320432b83970f7a2a7c2de884c87270234222833301360d0c1988393194e0e5c1ca87df104223ec0488075195223a425c80d3088a208430e861f190213bc63e8c410e82270c37689ca995314044104ca78666026c162833115362a8419883410666026c1938a7719023294527866110b532960468a9110c600245904c9b8976326c5604c9d81ce305a64dc9410885111631d8c9d193618e443584c310da111441283010cde217a64fc5a3193d234630f80d311a2328e30e8ca1897631f264fc44314230f345084c9b8c6e18ec2228c9b193b111417e82f90cda20a264dc871104a) (q (ReplayFast.packedGroup 6 0x2e5c65248c191ee18fc436425f93ee12a4031861d0c3e2e5c0858721060e27dc32182c704be018c434864111be2d84470842f07ce126c4608ab58ce2239a460c4a90c3e198c1d68ab512d21c9c42786ed12791c8646082c700c6187430f87211066326c41c48d98dd61cfc221472191820be458688d911820b1c03185a90e412c3603188c1058e238c17c88970b4a1c82460c2f913ee190c58688c1105231dc5b08b7a961b27dc32184a9058e097c031861d0c3e14fc460883315821bac39f89c9078e159c17c8829195a0be4414853f0c86177c2f28b110cee20dc1438bf105e6163a460c9f70952018c30e861f172e2302349cb0d0d25230616389f705f2225c33984a9058e018c02c88c118e6075c14b85a9106127de16380630c3a187c32289f7173620cc4128ac10c7e1bac41d873f088631525cdc9f7173619142ca82c700c6187c6518c8511c52e6e16380630c3a187c4b08b9b194932be481863f10e53296434863f11c927de4fb861f00c60b1c17c889719472b04375873f194527de163825f00c6187430f89f710662b04375873f194a110c41c4cad8ce620f2221c4bb088532964b083eb18ee2bc45bdc677106d27de339864513ee16cc1f586450b2a0b1c12f8063053e016441881d716f6329425d84bd15e22382652c059058e018c30e861f11822e5c639c8e7109e20545f4c36312d1230630f88c096f7187430f8b7b0c7a237c5cdc0d3097628ca5bdc61d0c3e23945ab8b9695e314644c68ab985ea12924fbc595058e018c2d58721853e016441881df0e4212ec47147218216187430f81df014e28cc47142c782160b1c39082fd0602217c31f86411132130455c472184be0b1c39084c117d2018c02c89f718e6169c57849f7899227dc5cd867116f52e6e16d867116bd27de2608b9b0c860fb429f858f11722fa426484a913ee2d8c0e181b912b218d24fbc2db05f20bbc5af88a1089a16a44fb89510bca2b1a64fc63f10491c8632287210b660b1c5cd84630c8a097c08583eb12aa127c0b68519193e3294655c2f91855327e231849f0a3e25540b68c9f194b2f6c082848d016e157431a4c9f85f20bc445086350a82307e27e8ac697371d6417c875f9736307a3acc8990c7a227a390c645058e097c08587210ce21d7c4148be90eb220da3afc10b04be0b1c32286710ebe16540318c8580b22bc23afc5ab113a31cc47a875985f2303428c85830cbd1c8632285ab058e097c031810b0c3e1c84414883d17d20be44a485830a0213cc32f8803106e142c065817f089a12f4169875f0a551c8632285ab0b2a0b1c12f80630216016457888ff113a31cc17c894907ce160c280865f1036142c642844d097a2ac4390817f0eb12bc630d861f03be0b4441886e90c222bc2642c8ff09e623d2639c89d05f226825afcb5f11352fa6414883505f2190441242c78ce60b1a5abc4b511dd0b1e12f810b058e0bf433b8be8934321bc32088ec8fe700441f7800916410b1e1d2810b060e19dc3f98643099223e416386e90d1626845ab47f38cee097c03186450b2a1fcc41e88f9053e31cc47f81df00b220c2639c96107d6240c31e8b7311e11fce1d2810b060e0b1c374868b0fe631cc279883703be23d263bc83b0c7a20d2639cb9f09e620da3f9c25f12c20fac6398463093e255428c80eb106e01643f942c780c6187c16982d101960b1a639cc730c7a13cc4754c7392c231a627988f6973718fc5cd4c1f90e219044774c0b803e050a5f4cb7b0c8a16bc1f58be90c7e190455c4be990da21c46068b9b8c7a21aa5bdc4c1099223ac320886c858f072c16385010f192d5e264883711ea2ba60ef8b9e9343191426084c911d620dc5ef863d15a223dc0e589a0957319142d885af07d623bc4a4c4631292128a53eca6114fa208a163c5010d92177c5398541101e15b416382c907be1cca539c62f090615b24d0c4c107da14fc2b5858f09020bbc31a4773859a0052222c773093d097e22289a111f629cc12f883e94e70bf443a863f0c82241447985af16c1097e222825f10b6018c30f81d7173528b62d78a7293431114031861d0c3e268417e88750c7e190448288f30b5e191425484c1172e23a24d0c44500c6187430f89a111d2034c25c8a329343187c031844504be216c41f893d0dd2247c4d088c512012686222867711460be443a863f0c82241451688f284bf018c222861d0c3e097c17e830110ea228c31f8641120a23cc2d7864516c212a426088fb11d219d456089070dd62f4439f844312010c7e167863484bf018c222883f13420be443a831f088a1904479863f120a018c30d890704be2d842ca85ab1202077c5de85cf1245097e222825f120d0c7e1af831e94b7173c63049a1888a26845268906811b0dd4480405f811a017a045c08d011508460468210933f02344cf4947811a251a21ac08d0869002604680088023023400849cd811a2732153c08d054d1e6e046879a802702340094a57811a296a4c7c08d131d261e0468986947b023451e4915811a24524bbc08d12ed0246046809093431114451883f00c6187c18f83631042032c16986eb0d5e268447d84f316ba23a24d0c0cb088a042c4d0431f8c36187c32b89690b8e24040ef85a5049b248c168406380c60bf4180824d063e29163de875506623204522885f108a18fc1a4889f1016) (ReplayFast.packedGroup 6 0xc8a1c4c19701210c8e3f386410fed08ee04585af0fe618e4031834504760e24191833100c6186c3228b610cae0c1426085c70ff21fec3fa866f0b4628421c4c063148a2f44191c3050ffd08ee19885630eaa31341c4408b8fe618e4183832301161bcc11d84510ce632ba228c4c70c8a16541f58c9f0c3a187c14f85b30cee230428c898d0996197c24f8ca5051618bc2ff85df09f616f406b82d314aa1bac374873f0d1611f41e383f90eee15b211dc7f301161862072c5df1099022e31c87f30476022c18383231052217c07288a10b52114444e88a912422ef2228c307138a0c8a072c4c70c3620c44e285a9113a077c5de89990dd20f1c1e6891f112e155423184fd091a171c6588ac701ca03742a288910832071c31a408b847618e43f98829060e0c8c26385a908a228bc3de877f0116315444d89950a321a94298865f0e9e10a427485f90011114619884c70c3620c46408657138a2b1c2e3889d0bf2178c0ef865f108a155428c83490ed2226c405873f0a0219bc44b423b8c721fcc228823b195a18e43f9845104760c8c18389c50cee23124b1c67311fd23163f98639064619cc66f88f909e2139428c8a8b0cbd218e004801100261cba11dc323060e131c418823b0cee20dc28c865f0bf213dc58848318c8a147c2348c5c8b0b0d6432b423b860e0c8c26386450b2a271430d861f053e19dc431809b12c6077c4cc858505a220c41db801d007e1b8c37486fb123e155446285c70ba2195c4d5886d1196214c1b581ff06c6015c11d88189357146432f84e709ee17e44a34963891e19644b188f50bfa160c28c898d094a267e08183a090c7165430d861f10c6077c4cc82d10dd2247c2aa88c50b8e195c1ac8853079a13cc4274863891e19644b188f50bf2160c4c689ad073613dc2bfc009133d114631c87f3068a0c1c191833106860d04199809b0afe1f6c51784c70cee23e428c898d033614c432f898f08a217e42748b308aff131c3228c810cae27142bf80c990060324411457f8b8e165430d829f10c6077c2aa87650ef619dc51c8c5f0cbe17bc2fc857f0b06185c59e84a5088e26ac6604a398a32147c4d0c8530bc63302431c81b10aa13bc04585e3197d18663798345068632bc2de84fb0cee23022c2c61f03be0a7c2d28c5686470c1c191875f0c32161451c8c83099a336c63b842f134216a40ef83cd0ce626641c488629473161430c875f06460fb466d8ccb1471334e2d58b98999716a43af832312c226840ef8677071226641e68c7713cb13cc2758cca87130cc41c48c8119a613bc3208cc28b0b0c8c18381fd13ca161451cc67310c516163af864514722e3c2c2865f0a2e085c00781c3148213cc23649e58c321d7c64184cd18ee10bc4d0829f03be2fac4f28adc947319145c78585042e198432f81c3148205bc26f85228c33209432088348477186430f8311061e04940938123124a08ea3f9c2fd0c7228e43f98a3b19c7130c1f58af09477130c28c8b610cbe160c57847f380c61fcc17f8ce28fe7018c586863914720bfc51d82ff00c61f8c67387fb151a018c30f87f305a21ba448f8add09e61fd2673c0630b5614fc4b083ed1172163c26482f305de2fc460d84f70c6a00442364ce5901e32ea671c7f70c7a1ff24ccc61b0c3e266251cca3900c62c3617f87ea9477018c60d4a3980c60bfc334c6770ff118e6334806319c20c1431c466f8c3a0f3425b84768c7328ec51c866f19c620fc43a86390b5624045868673120d2c360ef84f311d22b743b586ed177a0d0c5864ce38cda28e231cca390cde2d8431c4a3b947618dc31d88709473228c31d885e8cdf274431d866f10d918e651c863b0c7221aa670c8010c761f9a334c2fd0cd133762d783ea95bb186c2d38adc95e719cc478466995e6018c17f866895e73384031861b0c3e0bfc40087eb19ba18e43f987f716c216542d587fb151a13cc16887f50dd20f345794ce180c60bfc40087eb0cde1fe23f9c33106860d0419987e10fca1fa402f82c51902195c27785e30fe5337e30d861f11ce23fc0ef83cd0b4e266266ec8010c6e1ff266dc5f90a8a164a66cc39713190e561ca8cd786860ccc4044cd5912e0d144734cd389de140c5754cd18bbe15b2667cbdb091933364908558999713f46604cc982663302663c397058a0bda602c5c7180933162758c409987002400880130e91330600880090026005265fc01100121cba65ec36112d2195c64085df09de0fbc0088009002607d41df856a99770f7c1ee83ef0022004c1df4cb98022004c0048734996f002400a48a98c3622a265ac2c50c6932ce0e5856c993f327c41d4cb1808a01242514ca386ea215264dc677190b19cc47c4c7791be19044344c6591fe0dd44734c558ce22282163c83f058e24025cdc8e109f620525cbc8fb161b13ec4104a53902a27de427872186c6195c64085e309de1e1a16fc8e718ca20f2163c37511d1032627785e31621018e30f806319460b1c0648301112e0bf465285af10d2190446f8b6104bf19dc47040c9858e018c30e861f13ee12a40648b971065032606480d313ee12a430f806314a5032612f872113ee190c25482c700c621a446187c5114e238c32081df177a237c37586e916c21abc34588e100b2169c5a0822304060b7c0ff80c884bf1c844fb84a9058e018c30e861f04be))) (q (q (ReplayFast.packedGroup 6 0x278a689c81f09f223e2688c8f1131a23e2687c3270cc61984640851f0b82004c4e5496b83ae23144b587429a1b142c1f88bd488f72c5c15b86e30dd6287c0fd873f17aa0fc423d4a9b85b60da404d89af058a331c0498a9b171e0242573c58307d51d56257848f0eaa2b9c57f4d0982ba3422685c5c10b7e2e8e3f780bb196909860a882608afb0fa45d143f58bd22b8a00dccb10dd61abc371876d056a034c0318a1f02260b7407683f50c4e14f400d88ac87eb15f41fa85769a1305440ac8bae9a0f034c65884af1a0b03d461448d591aa20d2681c4c31819340621c8bd5118d256e270895a99ff214c4c68850978f2f1c23e4cfd8fba1f344c687c899f70b0411b899c8d231a442b44cf981b2078c16c466981ae19a267bc00b00061d7267ac2e305ca082c1048a088ab318a42ac4cf383be0b62678c4670ee1069e15181a691b3116446c8b169353121c4d44cef8bbe1e1a57ec1df0b4e2bf4676c1df134d33ae40b8807188a2072674c0cb13e9339e475886d188a23da29dc53b0ae9338633a886c99bf119c60b4add898225224edc4bd096a23aa43cc05115b9154643c86491645138e06685a509760f345ae89db0d5207440f089170ec611ec441845b0aa102ee05d84e298af00240098b20987f035c1a1891c987b0f4c2e8887c9347103c4d14b3f81b22cfa04ec4b30139006601d80188b3718fc2cd49a3810630fa170c2e1134511ce2d3847292cf0d044b3409d81e6027200cc095003123061ab88c0955318f461e484980c6212251cc2bb1551166e2cd8a3893f319044fc40c988660322206c641081928860ef8a20989f018c6274bdd8b422f72499c33d12652f5e2d58bd69773018c5dc4b9586b22e522d6c53f0b59295631e8c568f170d5c52a478980c61e2a218c0630f1100be218802e99a3031c15d82d2999704841944cbf82fa03340894915874a1dfa11dc915047526462b489910bd217840044cbd8946115c22149d789f6205a39cc4bb02fa033439c89d699630ad45604caf895a275a654c5e51099327e1988343068232a24ddc9bb14e9322e622890298ef32242bc49db8b4a12ec1e68b9f13b61b3a63ac059044931ae6358b3098bf0494488487d90fa11f262ec91f157d315e22c84ad065d1a2623c83f908f90ef61e688f481ff00f407f401980321a221dbc3bd076e15644594c1f8bd62b1a604c6a90d612b262d88ac8980b140c2778ac692cf0a5c0eb83ab12ce0b62096c45b08ba04b25f4cac118ea1d0a5cac5e3048e0992500c90d1401291615d8a449553031c5ca8aa8976725e430145478dba08fa109c5af0a8e084a5a9c20718b12b7602b88808f271e4c4de47b58a8233422d6c5ad0ad5069e34b86810f6a069a564c5410bbe15a20d8c1b10419250606c83d91592250423f4a45818e2912564c0d917052aa60638b528427084c2c7493d868224f22a4c5491551059e193816706592aa6165863481fb116422e80fc9517031c564416782ce04da239c4b708e529d61f681b894ab0b340988c510021291622e8a329473081c5544a11840e22f24fcc20713f10f9606b891c85c300f401f82e0805f00bc1f241b98b5606e24ffc6570b8e2ecc24941b98a7e2d8c2c780070372283a4d5c5e70b09068e03b814b006e13740d14999982e00d4246424d8c4a1884126497b89d6307a271c4e308d91ece097897a8eef1ddc15d87b2932b0d04540493190ee0e54498438981c2036c00a418d831a0e224c2c90d13fd25ee0c6814a8bb313bc2ec49698a063102491c03d0082125a462c34119152306005813114ea0242454c343100920c609e83108fe705d40c086808eef1afc0d34755807a010452c87c8834f069c168447383be11ca394c345107911ce1e68763122e11cc4ec46a58d4a274c47d46a58cd619b444d466f8ec61e02334c34305b110be21786628c7313f430c461d90b20d7440f461b86be25a230cc009002618722ecc5030011023e01f808e8ac7038402d8197023d132e1ef872888a320845f4885a885f148404843238bb201b412a41a3885a14120c8c3df03e615b2045c1a303220242031c08b0606018c19182f908a10c8e181832300c610bc3fd84cb06020be43f187e70c321ffc2b1859511521dac3768bbd067a026c1c5898d1811158e031842f06022a343f183230ac61fea30cc06305f21f9c2178301151a1f8c19187fb0996186430d87f515ba1dac3b486ed0e7e281c57a866f0c3f1f8427d87f88c37190c03187fb06021f8c2d382f90fce2a3430d89490a02160c3f0866107160eb404d86570676171c4918bbc8c33018c2b1c64516c213043fc87f50ac62b72191c06305f20c8a217c4cb00c616ac29f896105f20c0c18084a906462d8426087f9085e126c30c86710ffd186618180630fea0c043318cbd07161f8404d833b15ea2952265c0630995158e4ba866e89970c0c17c8ce0847707c44bd408b8fe6018c045823b060a11463f3863f0ff908ee045806304760c143f5423b81161fcc11d8563060a11442d780630ff6132c3ff867516c21fe2265c063091e16bc2b8864516c212a426087f90fea0f342658af5018e036430c87e08c3b00443ae461980c61e7c3f6861b089a168c4cc81e503aa1f9433d83630e32195c1dc8c048ac71fcc0458451138a018c2d78b610cd1132e30e861f130a0b4a228c063060a) (ReplayFast.packedGroup 6 0x1c3c33b87cd11961bac39f86e30df6034c14e812c8a230d6c1cb82c50b810f3e1c180d3021a11bc08583cf09ee139c4098511102e05b422c84af04322022288c5190cbe17e4671416d872e05b21e7c4fb021904b61d58177030612ec15b8a0b061e0c4411a869b0d6a04b45194383821a006c1d2810b079e201c20688170cee20641c180491a050f3e277850309f6034c00d846f097629144c286f10d5219dc57f88af119621b466082b5196210c42da8a330dd6116c39f847f079a0f241e788f512222f5c10488f688f71034475428789ee177c4a3426f856a0adc42e416182c20e82086c673103e319c23d84bb05fa20f42378c6517ce072c0eb8859021a25842d5853f050e163c4c882f317e1043600d82fd107a0a7c2d480590a220eac0c1817717ce075c42c81dd039e22ec46b87d91206338c478826f0dc61bac0fd873f021909be58b8bff013609bc1cb8a9518ad1446069870d0e1e243435586d1162e0454112809b01d607f4663447b8fb6006c1d2810b10e610341c188f08753130c57843a789863264183438385120c1a1b6cb1b0ea2144213bc40d10e107166588187856a1b8c50f892d00aa013c67a410d88b218f41f48495021a299a07fcb610a32340c573865e80370e9c1b6813b030e19b4339801b120e0e941c181c501fe0c241b285e711b2240207fc1c50cda006c0c3836d02fa341c43a80cd08b212bc0318d090706171c3398907111a0d6442d80ff05fa20fa07fc18702fa341c336801b117e236c3ee896b04ee03fa0e2c01b0cda0db40668187095e11641b48c7d14661d0415982b70d7a223466581c487070db4066817d0cda061c25784590ce6006c4838d0718fa28cc43a8741056e1bb444687430b0a216c17e81d7107d0db600d866d10420db40c384af08b219cc483836901a60e0c1ad888d14622c5a1c1cc8109de28cc62082b3056e29a4446436d830e12bc22c866d0ce6006c483865706b6223417bc0d304330adc51941c582fa03340a041878cee006c3368673120e2e5c25d866d0036061c1b48673120e071417e883f01a626143548b5c838b0cc41a083331902195c42d888d1542178c16289ca82930cc40a441878cda006c47989d10cda006c43a836b111a0dcc1b883a50ce6241c08584fb104205f406682b506862b0437586e90d1a247c5b084c3060e32642d88905120212ec2cc8a1f0b8e13ec410858509ee139c42d8a330286310422d806d012a16d45a1401b8cee0ea400d416d8cc6198416281c50b8202d40b683590fde041c0078a4e803711bc00d84af06d20bdc331850b08b2034c031848f175e03ac0c381c501360ccc23d41c58cc619841628cc70b820bf40e283590432293c2c48ba2830f006c069845900c612bc1b482f70cc6142c5d780f510da2fc40c384f715d5061e2858a830afa21c207fc0d3070626bc382806717d21bac346814280370ea40c3809b06de0db400d836905ee19dc04d8b170dd61abc19982db0cc2198c07f88eb17e2147425d87cb118e034c089857f09ee330a296cbb50cad03fe25d8661131a198c28f852d0f9e232c290809b162e1bac34686af06660b6c0698113023215fc66088ad19fe0d8c40c8a450286025407f48ad874a094428183648aff17ec0488093148a03fa296cc810cae16e4660418780360bdc1b4846f030e15fc33b866d06d20bdc331852108de006c0c382c50b820d6467e8cff09760da417b866d058a1704198852d0e861ba434586eb0d5e0a741ad881911960c240698261197e03ac6638a9b05fa07f413b8837044218344b5452d83ae0bf441b4187858a19844c68d0b17e213dc26f401b874e0da400d809b06d621ac4c68677153d006e17b8369030e006c435898d1169061e0be81870a5a2bb4277835b1902195c5448cc08a5b26344eb401b99621bac35783a505ee12ec06983690216044c16e852d003615fe33b88ea80370bdc1b8837306d215fc1ac867706d2198c28f8cb10dd61abc069811301da0ad450f86e9123e19842f78cff00362fcc02a89cf115a20dc0e985af157e23d451a8a83198128d621685e512f915fe331851f1902343c32b82cd05962a2433b8cb68037034c15a8a1f11ee015400d452d8dc61db433085ef0cc6018c4c68bf10a3a13dc2bf8a8311de2fdc29688ed0c8a16c4183477d83ca2afa1fac51914690bde1d383a905ee19cc3be887305662b04581867305fa20f217bc3a706d219cc68880d300c611bc3be88731a2a123c22c83a90cc619842858677175e23e40758bf105fa0bdc41e8b030e8633cc1fa81cb03ae23fc40f88590eae08642c489909607034c58143f58ce60da4688877d1a2a0ea4331846f01a621cc22c867711f20bf441e80630a162ebc07582f7171e31ac1b6888b091e0fd2635c6730fb61474048809301a6018c22c8d0911ae1f6433689af162e0adc37186eb143e07ec39f8d0d12d90fd63a18cf30396075c47f885906ae2a5410c83f518d5345633983691a29344625c84af1a211df61b486730efa345633b8d108efb32c437181fb125a0ad43be4c578bfe198254fc88506d621b210cc66304320bda2e0c661153e320432b85b909bd0a162e082850bfd309e3bd861689bf0fbc62b4219971e08640e2c00f038a18d426f846c8d3b07140078c268a1b143434e4c578022315a4f1c5a503b608820e6c1cd0402)) (q (ReplayFast.packedGroup 6 0x13cc032425f83e22b22117c50106b216142798c810bc62bb42758c7f0d9227946618343019612cc114422b80361c84117822b0136097c00d810b102a2bd419b84a902fa130c46f822905fa21a2115c01b06b2161464085e3045508be00d8721102a05f445388c30216191464c82fd0b2a16c4116822f194a239443488e30a6a0d0c57a82b5123a1b8c374890f125a247c3878c4904ee026c1b58797054633d213bc359172a3204115c78709ce097a015c02b195901e6681896107d501763a58775179900ae17e8c9b0056026c2c48277053a017427a80cb00e719cc40f405d989e03d4579402b84ee16b401584c900ba3384439405d84ee0e9451786770992006c40c847b075100ae1d285ad145e162413b80ff00560174032c6771032032c032405d853a19142d8822f045a16541158c99074a28bc2e0800300f2263c2df854b00e6017406586f1078e207c40e881b0ec614d43b3407980062fc42dd86630cc201cc03c851d001217ec04845c1982e1704319862f1495170633985c080570e942d68a2f0b1202f4015867700cb2bb443688eb13b608a2015c5ad0b1209dc07f810b0056039c0078064805709dc322822f045a32641d280bd0b5a28bc2c480ff005616ec14e85bf923a20b42a545bb97e219842788009048e16e4133454b856a005c001806306d2263c0ce8093118e22ac67a88ee80cb1914117822d02160e9405e8a2f01ce119c16686350a9616ec2df85c30cc2099c1b48065053a247442486eb01ea1a3440b817d028517066788c168b5b09dc27a8c9a8b1309dc08584508a97250c2648c990b62152a206cc2912390e4e48680cb123903fe1c980ff05fa19cc41e83bd89e62dea1c9c01b01fe0bf441940ff874a042c07f83068513042c18340ff851210342d680ff0726210406583bd099222d21dec645193216c4438886f1866079458743938b1205f41c983bd10a10e4e2e0839288f705f423d45c182fa0ef21c9c67711d60e4c2d889428b5b16240be801b109e21a446f83470779162600d810b08a219dc4708b6119ba284a206c289003619dc20644e381960ad450e8c4a88f70ad406580f509522efa228c4c10c8a16c466e8adc881b20544028807103213244a18c990b62207454c881a879f03ac42443bd81ea0ad40658c428753238426088ea8513006c14483a905fa140441943a9995a0bf414443a789fe13b466043838a02213a144c2890a020e0a1c9c8eb11da132454c8c9911dd0e0e1448677003604ec5cd436d83ca180a144c2890a4e19d463342ef83ca2fe2163c4bf16e50a261d2810b060e0a5414e828919090a763398872852b19cc42c428984ee13244a18c990b6219cc4818a9911fd09de00d82718ce6239a11dc50b0bde2e92114cd05123904360f38702803719b400d810d068620841d287c7078903fe1a088a88037006c0868343193e0e4c0868c9f06820cc432b8c8109de19dc4d0401b821a24544c083430ce6207c00d8729021a11bc0858c650cee23e407f88f107da08a41cb8a76845321cc0dc8c8a81ff336407f401b8036319c06980630fb6042c14482fd11e221cc22c84af01ea1e2437886f7122e1abc39289c9022a069e1f88a5880bb01740f78036825b17bc2cd410d821a19b44e8810d0cda04b4336810d0036069c479840d05fa21d20d3c10d0cda069c096c673120e19b4086883f08de0b1c5f3812d03ae11420d3c2fd021a19b4261801b074a042c43a8cb117721bac075873f16c20c1c2d88cdd197a24020c3cb33044a08145bb410d8cee061c086822905fa069a0e2c9851811069e0c3801b034e19dc11d41a7838a061c086848f0ce6069c25d86770ae203340be801b10da08a465882b517721b8c375890f143e03c449687230e1e015421883ab04e2184c14e86150d0a214c1fe8bd1077908ee23d886c838b061c5f184bb030e0434066817d003619dc0e24229825a20da0e2c063115e232c0e2886c834f319c0c3c4bb021a11bc0858187034e0bf4114848f04ee0fb40b6809b04762f5c29f85ab09ee163c17982ef17e2137a114c1a7030e0bf408680cd02fa11bc11482951476235214ac01b08de153429f89610b5613dc2618691106a259c3e14229821a08a432286730ead08a6293867310cd069e0d3822908b2123c0c3810d019a11bc085827702da086404d4277825a32b211dc23b16ba1aa44868b168477236441c4229830e069c08683eb075204b441a41a785fa061a096c17d003604b20c3c10d08de0e940858383030e0e9c1f6823b034e26ec1e7886f10c21ebc43284e31049069e066817d00360f3c43087af10ca08a44378739195e03cc3a087110dda0eac14a81a68453006c5e88c37108208a414e85ad07560f1c5c2423b87da15c4066817d003621ac1f282b517721b8c375890f143e03c449687230e1e015402c8431075620d40fe82710c2a184c61b868507fa0f34476418782160e941c1810d07d6340c183875f019a006c0be81870eaa09dc293866d079e2184303886f0b6208ec420829d07561c2c386870f03f6243448b86ab14aa2fa458c836c825b0a7c09643cf803610320c3c75f019a21ac46388ab11de061c1f24383821a006c339875710e62d8420688f0825b0eac3738b5c821b0f3c1c983cf07060434288809b0cee04b42bfc85306c6140c32b84ef134104b600d8b17121e) (ReplayFast.packedGroup 6 0x162437545638212158a026c29b009905ce27b84e7186a32e2089c0f102e6044a1d4c3a9157d1c862f18cb88e23240c1a6870d89ea2072382c66d00562412365c211166916fe2e985a50fd6075c3828aef0ed61bb44e088770d960ad43358c551146217c2df83490a22202a365c5d30b4a1c14577876b03ae1fac37686cb18a91c1662a829b0fd6075c5d086290fd6075c365c03505a91a960bf8ce884c311a424f89ad0a3e1a920d8c0f501a60ad403187370e8224b40fd86ed0d1e06741738a5905aa0454089826104f6026403f83e90d9606c2379c649062226740918125155d025e2aa8b0b0c2e14e404b86db969608fa2b0c26f05a115263dc83450fb5108e14d8a6c83d307a442243f38bba0954211855a843b016457e41b1843a06c20ddc33105a20b6415b80cb10ee0d6c40541af8bea08142bd4157840e167c03183e901f603e42bd86bf0eea1a0436b813d80ae04061508224803f13cc32285ab07d6227c2d888290b2a226c647865909fa055c0dd885f0de6081c32a801f09d62b1c2808a73101e1ed41e387050946127c2b0850b01d6202c2a085b51052217c1038331089a1ee43db8893111e0c1c15a84cb0202040c173874f01221bc437a86f7035e15240e38093121a1bf434586c30eb621dc1b285c504a217bc2bd85770c4224c43bb86db16aa0c3c188823d027a0a4c29583f304491c1644d889909620fa460c85ef0af62f4c6074703878e0ffa373c5e90bc22b1a35ec84506fe1ad60eb82208d0b0fa45a645618aba32ec2b085fb0cc20a0c2e24639840e167c5bf857b0eea1be436b82e7044203ec383461593562112309c055030a045a305c0cb189507a62f18c1e83770bfc3f587b905fa20a40dd81e907be2de424386450aba181e24186348be314fc4b084810c69170e24d83ec81a3034454745c18b4231d22dfc03505b116ee43f8ace8b5b25e416b41bf83ae06fa2c4c73f13bd14ee305859a88eb0a84149872a88a30c9c14286608633075c15a820714d626c213bc96105f213244dd425b89d618e2125c2fd08a109262f8853a845b0adc0f2833905a107de12382a704d107c61ab8435048231e20f4c157066213cc44d84bd006a25ec28087b510160d940e581f102fe20a40dfc05913e906ee28089ab02ae202c42283310196075c16c86e90d16038e422837f15f5037e33688e90036200201ac0d30196225c280880a803f228c10d81cb0cae13ac198850109fa202c563801f108a0dfc06f889f0b3e07dc01a82210d9e243416c80cb0fd60bfc52f885e81bf224454181bb01630c64141824a806b15040fe820710be00d4319846706ca24640f486610492293a01accb506c9007e27588a309fa2b1c32b87b904b6224444f801f113a2e7423384eb09fa2b1c2a080af0c6a0b2442f803512ae191201ac4cd09821fac6228898803f228c27584fd158e007c32b825b1122227c1ac8877056e1404405833109e6226c10d80af039615340fc82d1006a1b8c375876d0d5e037c2f7859b0162217c0658b0c81bf22442798a970b8a198432f848d0c6205bc26082768163166c42f82ff0d621faa00fc65704b6224444f859f00c60d6443b82b70b6a1404405833109e6226c0e587b71126223c0d781ed037e06f444e85c50a6a31842f782d10ba21b8c37586e90eda1a3448f859b0aae217c17f86350fd6115c0bf80cb0f06050c0a0864d003e317a057c0df105202bc1988031017a072c2c4889d045a228c23a87eb05b21bac37486af0d162b44071837f1016039c12d86b10162226c18384f30fde0d9a23ac589113a00c406e874f0a8611d22c4c0df0a9a00c40fc81bf08eb06f42428634845b196435284f303d7199c45041e9998e0e5c4da40df81be003c01880af060a039c05e833103960b64374891f03d607a444e40df80621d3c0578331039608b405e82d90dd61abc06f880b01ba1fac32284c109920bf444d885f189622621cac5e90bc2004208ec59b0c1226da057c031017a072c08e8395114211d416c86eb0dd21c8c3458589105216a4071854b0b56190c44f83eb0b5a1d3c05780dd12aa1fac44c805915a212d430a8be08b5b00c40e5800f03da039c1bf82ff0442081c42f40e38062072c07180df0fd61d3c56881ed06fd1626116854a872b04740abc657190213ac2ef8ac6823b00c405e81cb113a168c2c4882903ee07e459481bb037e06f408e85b30ae2055c07382ff10be281c1ca84411142121427e84eb17922b1a220c5cf0d0d055e0d782511052168c05e87b71126038c02f87eb060e21dc02c82db056e0b5437186e90df61a2c48f8ad104462c2c1508293041e1b1c36586d900fe08f428088a10efe191c0ab411d823a14042a588a0823b039c08e8644872b11041ca4589913a02f40e58305045a0bf442f8a050dd2247c0f48589101507a601880df0e9e07a44228c33113e084c51683ec8b1302f442f8a050dd61abc42f87eb1286226c62584511131152e4a18c2a896713041f6447b816202cc6284475806228bc3de80df03da1d3a220c95102cd0ef6207841b0bd90ea64ba8cae870b0a6c4f143378ec21b8c16c84750f010a8e1b58b4484ef148c20d8440845f0e5c1c28c6282b7056c3c4422b83ee00c4016835d029501960ef82268057006c0158065077a20ca032c2fd01fe00ac1158501074a042c228822f072a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e43eb40e986061c12055c00d0016000c382404380861ea4006800300160c0403ec74f0cda1c4c182802b19ed010e03e852d04360b6c14487a100fa02ac001800b00fa104404380810086011412785030e4213f40d680e8849f0034005800300fa0f3c3a740ab801a000c005874f099e09f203ec7d5021614b416d8049001a000c00583dd0fa601f456e87da80fb0f743e9800d0006002c3ed87cb0156103c04384c90a4601f209cc38b0cc501f629680f507ba1f4c05584a900b20ea410d8411081e02240438081001a000c005866303f20e2c1d783b1075a19f4127813904ca02f4065807d0e650f7610d852d05b618043e58c450fae29d42d583dd12f91806055852d02160ea410d841105b60224024800d0006002c68184c1002a1d340dc80790bfe149443d82bd0c022cac4de46018a5a081c2088089001a000c00586f50dee1a2c35785c113da0a3c14d8733083a0d7461c452587161982055c3a9082214b404480490072003400180450016149400a860112c201e42ff8c450f9625543a68ad70cc2072c0eb838b075e0eb4055841c8c030034001800b0752149400a84bd00b2042c10d840f0a5a0b6c0448087010201243e981f906ea259456e87cb0a4603d433e80bd01961ccc331838b075e0ec41d68139138e01f2292c52d0112021c04087670f9631143eb89610fa60dd4278896487531044044808701020124023800d0006002c30087c30a4a1f3c3eb85930b5618bc3e9830319ee190c1d4837512ca13d464e47db86ea1d321d4c00d0fbe000c00583a88f9f1f3c3eac3030f411f3e3ef852d001a000c0058c450f96164426183a88b2314b462287cb0fbe081c02487bb0f8200340018045001625543a684bb01a6164436685c1027a0a4c5f245918a5a02240438081125a22f43338a51087e1f6a292c089082218043e187df081e0124023800d0b2201e41818cf70f9e1f4c322852d188a1f2c02c8087009200340018045001612a426180150a4a1134253862f17fa15a41e381cb080e2b1438647cf8a5a081c555876f0ec61dd437c8089010e020445e8a51087e26943ed47c38092011c2ca859f0b221f5a3d8c5950092011c2d085a70fae2e643e94549801a002c001874f0a5a27e43ba86ed177a327c2a4476780920114603475f856a0d0c3aac0d714651c8627384f707dd1c4619d83e48e1b01645524675819e2e0a2d9c5e7083914b60068003001616cc3a687b1001a0bfc67b801b0a5916ce2d9867509e61f3a33ac00d0006002c33a87058cee1d3a33ac2f90f6116ce3d883cf0a5b0be43dc43d586ea1f4a1e7c6730fb50f2633a8014875319ac00a42878092011426089548157093c132407980f202ac3af426983ca0ea20bcc6610cc605e4527832704530cac166895a82f3003c165895b065102ae386817911ee02ac134885706b219b44828c8104521c842c2426984d205e46344269868201e40bc88f711ca19b448284cf05fe191427d8871060a165440e82b510760fac06b83e5052e075c53686eb0dd207fc39f868b044e014414384ad11de263428c826909490a1e0bc88f7120a234c45b87d509ee08a465c85b5148a2c6423f83c9122109a61b483ce8453106c5dd40ab911202ac12883a500f205e447b866d099e0bfc4828645060a14b42d9817911ee177c5dd8286815705e447b84f311ca0ccc15b80790216018c46988b70faa0bfc18284f710e220ec27384fb06d60a7c65c881d0b6a035c1f28c4f0dc61bac487892d0df61cfc38782e312560eac0ff817503021fcc34b86a30db203f411e847d061e0c3432680ab0e560f544404173869a261203cc7fd00f220ec382876680f305cc48187fd02f223dc3eb807906621c441a6833d069624bc472881d1112215c13484f909d232e40fb85e1119901e642e88e502e6240c114817911ee1d5417c8871123a1bac35784c90ffa0fac02c87c3129201e454247c38f861ff242ec75502e6240c3fe83eb00b2199c48282f90ffa05e447b88711a06054c47747c391de2d5c5234755913e05cc386c673120508a63fe80d311ca05e447b80cb0e1905ce3fe817911ee05cc44f801b0451104e44a82d882e705e447b8173045313cc472417398a605e447b87fd060220ec1ba88fd02e6016425d83eb01a608a447784c3123a1bac357811501d6128c22b873f194105ce0bc88f7066205ca114c7fd01a6234c3ea81b114cd05e63aa86770ce219ac44f8903120a0df40bc83310cae320465c87c70b72215c3308339071622220bcc67112061f0c33b889f116e1f5425e822911ca261435486cf0e3e217441d88670dd61cfc5338ad300b22adc20989bf02f22344568486791ca32c4629485d8cee1d9a114c677113e19ac482837d0ce2240c3e184fd19721f1c42b822905b2072c0eb81e510762b2447e42298cd619c44818677113e2414280881d02fe12f43e1810b0dd61abc3ad844d178a14ac41d850b0496198c477838d045221c2209c1dd09721c8c39f8a8b08251f0e06580d30f851f1e1af8c4c8f872394280881c84d3017c3eb82688f031cb448886bf16661b4c39a47678602227a3aac7550ff91d7e181889e8eab0c0c3aa4413839e104c55847558cee227a39ac2b7067a0b42217c987085d09a603a807712ee2e1c39a4145886a07c4120814504d11d4615b83148e7312f402c8ce88b13) (q (ReplayFast.packedGroup 6 0x214c30d8bee8233034c41b81d71602281204bc33b05ad012e47c804b012e279207fc3011135025e336889b0f8e214c280881906920c0c3fc80cb012e0c0441b805901fe23d42ef85930b16121c3d040ff83ca0b64374868b0b4e067a04bc66d0196226c180883703ae021c02c85a1176d012e47c88fb00961fe404b809b01fe140440c80cb067605e444d802b15da055410d80590cbe198c1b48bdf07562794387858d0d560a2408c8b9113b505e63e389e482ab140440c833b01962bb40aa88f513ca05e42c9858b0b8617e20bcc059056e0a245148a1f01d612a44aa89da82ab086c5ef821c81ff23ec47c804b012e026c3fc885302f2226c07f81d7052e0adc0aa8ad08b230bcc1f5419f853601920bcc7f90a0220640658301106e04fe0eb829b1742021a04bc8fb0a0204fc04b814f87160d540bc409791f604fc42985011032012c3fc889b012e03fa09fc5850bc6279204bc0cb03ae2254043404b91f6042c18184cd060a0bfc44d8645106e21b42ca804b10a604fc18485011032075c15a86450b2a1f34465814f06d20dcc1b886610bde025c47a858b040e31640aac6cf121a24f204bc34103ae0a5c49c85d30dd21b8448f86c5118a025c12a414f8682075c14b82b50f9a232c296859311ea24e42e986e30dd2243c496868b0dc2247c38784310f122cec4628acb16160eac101814f0db504fe1a081d7052e21b415a80630f9a232c04d8a9f0a5a164c47a8ced15fa174c37186e9121e015c126892d0df61b84387831112561e2412a879702aa04fc0cf452d840e26f44ae8c588097140440c82ff0606226c031852d153e335c04d825110da0ad426686450b2a0c1441b87cd115e232c14f804b0b2623d467681df15fa1b8c374890f00a2015c49686fb123e1c3c218892b16161e5c0ff87f302ea249434b81250db208f4186404b853e140466b82b50b2a018c5c0820713d626f42f3804b0de21bd449684eb0dfa1a2c361870b13ca31643cb8541039605c42b68a7319ca122c08f80eb016e0b3c12285c50bde15dc3108831109114b612884fd09d626842c2444587d218f452c8c110b3110be02a8a1682cf003c121805f02cd000e001842e828b000c0a241f7800607da0f8c00303e10636001818c8117000c0454435800610d220ec00316f110660018b9c882f000c59043ef800627321e4c003082d0f0e0018418877f000c1e142a780060a9a143c0030f3509f60018a5684cb000c4c741ad800625da048c0030121055e4ad866281570cfc37940898752162c2b5408786922a02040c00306ae10a42198077025e273454e826d1216090419289a3012101f60658ba6808f000c00d874d008e1dc420c867713c901e616d83068093130401c404780361d3402384c90791011e001801b0e9a042c1e183bf091a039c27a83c8808b032c021c34d123900e622284a2801b282c329400b8c4a18ac39d400380720034001800b00f2005418080aa8073000c006800b00f2005401c86710ee100e6006800b000601e400a866b001a002c00180450e9e00e414387490e12010c2968049008e1c4c181875d188a1f2c27583ee8073002c001800d00721d74181874f008b0034001800b00f209f201cc00d0016000c0408089010e2594384807d0016000c00680810112021c4b281570e921c2403c80150a5a010c0248039008a0f8c0d68643094a28f42518ad70a3e18bc0e581d707de15b42f0841c835b0034001800b00860f8c0408089010e259413281ad0ee109960068003001601e445841ad801a000c0058079002a14b401c8ad70396075c2d9856e82af003400580030102022404389650e1206b403ec3750e5d01e6006800b000601e4267875d0992130c132874880f30034001800b00f2086c03e830100f300340058003008a01e4181875d0e1214b416d804300921ec40ab8277188a1d242528c0d0a2a16441f785df0bc21dc420e854985360c620abc00d0016000c03c83030eba1c2402c852d05b60224043808100921cbc1ba896515ba1d2407a84b50cfa032c27a873280f3000c006800b0e12003400580030e9e19b438987670e92022404380810a9201e40ab84ad12ca13cc12741578a5a0ad4103800d0016000c33687130ece1d241f487b1169a055c2b8cb5b0e2e2dfa0abc52d056a0fa4320866d001a000c00587130f761f0401c836906d60dc433085ef02ae18e22a4c00d0016000c3a7866d0e261d9c3a48049008e15243e58721049f19cc3b840798fa6093c03c42858ae20a1213bc27700f117c62f8807888a315c4228483b979201e2413ca3500f120762b88ce68ffb15c467547df993201e23edcc3100f1084e10980788faf2f0c03c47d594ea01e20dcc1b900f11d662b887588f9f2a0c03c47cb99b601e22dec5710b791f0e41380788f73283c03c437d8ae20df23d4cae100f11e864be80788e0b2f5c03c460196c601e22ffcae300f117f644880788bf322e403c45af948201e22d5c9c500f1164e4b08078842b085403c458f8bfa01e22c6c5f900f1160e2c180788b1716ac03c45818b5e01e22a2c5710bfd14fe2c98078881f163403c43eb8b1e01e21eec58b00f10f562c08078879f151403c43a98a7e01e2144c57107d50996006800b00061d3400d87b906021ea40d683d4808710cc021424f8092011c66941ad8a5a0b6c024821b188a) (ReplayFast.packedGroup 6 0x235c0a281510fe212f425d800309e6230a0a8c1f902a2051446b84f3118612b4463830302c505461448145095210f421c8063000612dc25888c3118e0bfc23184a3060a219432280eb105e0ad410385950af62df41734145828a230c0c7882f04ae1fc400d815084af0514461818f03f30c14417418f887610f421c8063031e231c68087470d86168407f857b0fe2081c17f8864831f10f421c843700c616840b183030fe20164202871d0eda15ec10382f910c9058e2d0843d0872224c336801b11b61fc417f8865056a2dfc1b4898d02af19dc001414591ae13cc001814511b6055c0c788c70512058c5c8851f0982118c251830305f22f6c01c8949091a06ae05b8ce4831f13cc001806301fe1fc418181638cee224a0abc8db105e0c143f8802b02a30c04449414591ae04d6279866b000503fe21d8439086e01642d084050e3a07ec3b684910c4e03fa08cc301105d04461a4893881ff10e421e857481cf23fc4458ced107902ce259864481430acc31a404b88c602cc60b40319902178c6624015801e001c073400381421c8400a804b1856000c1818289006213042318bda814300540258c2b000603fc05088f50b261224260808907da055a050c04b18560c0c3fc80ff106e01642d4872110da0ad400a80bd00c6199c46588af0f9a173c0ef8a070dc61bac374892d0d5e1a2c48f8c8d15a2124c593820305420f4459c8a09022205444998706802b012c3278bed185603fc41b86b5002a23d40ef80a1134a1d843b5876d0dda1b5c39a853b110a21b41a8874c814300540258c2b0c9e2fb4001830301421304231864505f2305c246842d1292001400383d50b061aac29282ce8143012c3398b5f009630ac3278bed00060c0c3fc89db11d603fc41b8059002a23d40ef85a50b9e04d407a867d0196206408c80a1110a0e2c3e783a6802b00540258c2b000603fc0a283a90b1602242c982f90902130431a83ed0c02070c1f54145809630ac3278bed00060c0c14480310982118c5c8895514ca148424682f91976041405b880e8063012c61583030ff203fc0b18836802b012c615800306061fe407f88370d6a00c447a81f303da00542338145091a13041f6815702c70be440e41578752162c17c87d6828b1ad40f6804b1856000c18180ff0ff220dc2b2855f0c8a0be426083ed103a1802018c1cb009630ac18187f901fe20dc35a82510b9e169409a803116b20d4406588851492243c3ca80a08063012c0e585cf01fe20dc2d28135023200c209ac6510499046602585cf1856193c5f6800306061fe407f88370f321e5437687650e6a2fec46488850c520e2c16a87cf01960e9c40c40318096173c2a6864f17da30ac00180ff0d6a0284442838b154219840fc8653069a20641d385b90061028602585cf067a194a045c4b517c1000e0258c2b0d6a172c44285d511f60d441c58aa10006005408c896f026a0fbc0908c7b0482012c470814510320e941a680d714e205c404581410ff21ae44878cb116bd000e0a285cb110a175447d838b0d6a0d44002800302ae0caa001c04b028a20641a680030b96221435a824111c2175447d838b01fe20dc538817101161fe40b181ab0142063c0e581f30e8623d42e785a50d0d063e0a2881911c2035c025834d00061ad42e5888506a203fc41b826d0b8e12ec02c800b143d000e2e588850d6a090415585d511f6000c47088eb08b2012c0a28819069a0e945af8303056a12ac3aa41458b9622142ea88fb0d6a0d441c58aa111c203fc5c3801500ee05140c7822b0482095c34f8091025e25bc0a58631071200cc2b68bef0ff1095e2e588850d6a175447d835107162a845c3801500ee0514115818f04b229c2115c351054e098a0c7c351031e10d41f78c6c828b172c44285d511f61ad41a8838b15422e1c00a825d00631ad40f9803104ae01dc1a880ff028a08ac04082a884af095c15345d58cce012a12ec6b50b962214025864f04ba0cac0998a7a8b972384025833d0e121fe4596890f0f2a1bac39f80d30c8e03fc41b88cb115e1f3432985d50b96184430684bb00b2034458c8a450f011d2629a81df0b420f345d942a98d6a052c0fb8cc8846308c436d42a585520a9404840ff8e9203fa3a6c2c5072e11423a4c67300951cee12385e104d51cce09780908e5f1b4c16c46b58d6a21b4390ccab00951c5e06e848c8d6b214c38487f900960ad438b89b10dd21a2c35a8335106d1c5e3fc81d7106e1ad635a80fe8e13012c1818c2a8de70ea431a46db8d0e0b5a35ac66d0cd223ea355cb3d10763302334c21b005519060ed8abe841b22f44c9820d01da2c7231cc2b706760b422fcc2830741057e082816b02be0ed22e1c1ad065115fe1a48bb08a7714ec4db421d85361ad208cc2cb0ee5012e02588e111f2046400d87f9043a214c2bf881901ae0c1441b85b311ea26ac0aa809b14361b8c49682ff10da2a7c53c45b381ae077c33486eb0dd21cfc48f83cd0b4e155c243c62708f9087602588e1023223e424388f503ca0d0433688fb0a220db410e886c8a23079462e86e8890f0d04470801b0ff20554182883703ae0a5c17f886d14be081c64b421d8cd2269c40c85110135067e0eb834114be05e63698b5282ab0ea42c9858b19060bfc18287d71716180208cc89b060623e4025889b11c21fe45af80ff0232))) (q (q (ReplayFast.packedGroup 6 0x2f8424a8497009e1184287892509cd054e17885e7108a11bc29481530fd60c1417f83f91052217c2cf820706fe075c58441538a4e0a4444c82f10bce211429484af0692018c3db813f10520bf442f8cb10362054c07a86e312da07ec0d3429185e211bc2f285df158e0fec3f582910a3e2dac1ff43fb860a0bfc1fc84c705120982148c48f05e2179c42283490a5217942ef8ac709a6171c3db813f097620a42d882fd0c8a217c0a282b5196205fc335844d0dd61ba4513840d11461cfc3ad86c500aa03c432f847f0a5617bc1fd85130c2e1d4c14884f48a4f0bc42ef85268a5f018c15b82d30dc624b43988adb13fa341c0a983770132062a294c2f10bbe035c293cc0510150fe62d587d485e3149c4148529112e195c198852f0b26167c178803501ae1fac40582ff06c6217c4228a5f040e1ba434586bc85e3149c414852f0b26167c32b82f110160d8c1ad884506fe026c0eb82b7138229b437482070d16217c11382ff00b21faa178c5290a5e164c44b85271052018c09d85310dc61bac374892d0d5e1cfc34582890a762264532855f03422b1c2a082f108fa11e41e384bb07f21ed43f581cb1366130a178c4570c56189c251849f0c6a03ac12c82f111462eb442f455f8a76226425b89ed08f21fac22b862b0986128c1038a6e8a77116425684788a5f14a432b8331112e149c41484a90c8614bc602880b01ae261435485310dd61cfc23c84591132131c0a289ed0fd514c640580870c2a24c2297c4110a821a42294c01f0c8614a2293c5b105fa0c1442f87eb0a4e007c294c9a912f5149e2d8888f0f6e225c0698657066232c4375873f14ce226432284bb028a11fc5228b19078e159c2b787a10a82072c28c8c0507e21a94405408f8b2605143ea40298052023a0d8c0290361148e0148b1288eb00a423a40ab805202aa0c3c029030d14860148910890300a4240451d805221e200cc0290031146e01487f28a3300a43c2451780522f2a28ac02911010eee01483ba870300a41c0450780522dda282c02916a9062e014818a89f700a459c44f980521caa27bc0290cf1102e014840a89eb00a434d44f380521a5a03fc02900fd13c60148aa689d300a439644e780521a02272c0290e0d13460148a0c899f00a450442e180520b82264c029125107d6002800f03e913163678ad089870bfc181885e897f201c06b88688967205456087e089571f9400d88448923096417a849e8913096432f44818c7e33d2229c34d0ea910f62d0870c80bb18f402e442f897a10ba197c63d065d06be2cf81ae827b16a409e443b897a184a1b6c34106d910e60ab8b9a886f149c28344358a4e1412204c52709a1101629384528803149c29140038a62000a0d2c1a5000506a60d480028327064c0014195832a000a1ffc51500050fd62748002874f139c001438989ca000a19bc4bf00050bd62628002858f14bc00142a98a36000a13bc51d0005097628b800284b31464001425789e2000a0d1c4f90005068627b8002833713d4001418f8336000a0b1c4fb0005055e279800282a3133c00141458986000a07fc4c9000500ce0d08002805303fc0a2882f02a21fc401488930036230c02c8163017a16a40c787270dae00cc0a887f10052224c00d88c31286055a0c7c439086e101420084a9096a0f1c51588c682c705443f88145105e03fc01488930036230c02c866d11b60c1c21c843702c61c9c0c781a3119e169c20284b5097a231c001898d08c60bd41fa41a38036230c2c58593128612a44f48002831f05443f88145105e03fc02c8439086e072c0ef88cf0b260224254870282c703fc0a887f10052224c00d88c3028a20bc34786d717ea000c4a180338b162ba44674029828a20bc0a887f101fe0be443282b502c6230c0698375119e0ea42c582770006063c39386ed0d1e0b5465886b1156e072c0eb8331102205c42ff856b0f72212c01980290bce068a0c7c0ff028a20bc0a887f102c6230c1ba88cf04ee000c21c8ab082c70be40b188c702a21fc40a2882f00b2219415a80ff087210dc26084630c8a164c2ca88cf03be063c558840100060f1c27a84f3091a204446b80bd0b9e0d3436d418f828a20bc07f8163118e13042c988cf03be19142ca846310ca05443f887270e3e1bb43b18a07017a032c2468811078e140460088d682c705443f88145105e016443282b5114a10243df843b087210dc03184b501ea125c3a587470d1e1be4350811505ce0ffc20280d30182033c0ff85a70a520f6a0a8c3031126054433988d682a30c0c44982ff10ca051441780ff00c616a40a88593119e058c0c788c303f313cc0ab418f828a20bc33688db01fe164c46781df0c8a0ad421c843700c60f341fe84b7095a000c4638c9f131a146419b83690cbe24b41728583179d058e39386ed177a19dc64f800282a310ec21c84370952133426388c302aa231c4678459147d051618287f104360c04449866d0056236a07fc14501fe19cc44940ff860603fa08ccbbd15f2166a07fc0ff028a19c400140ff8fe2054403184a90986132446388c3003603fc08c889282a31fc40a2806302a20be443282b50cce0be4432843d0872236c3228595060220bc1038b7f0af60da43ba86f905ce03d44c688c682a31fc40318893003619b446188db0056054446384b501fd054614482c6828b) (ReplayFast.packedGroup 6 0x892105c30505fe0fe2104c63f125a1db42bd85790bde2cac64441ab8c7a0fa40fd876d16d22952024c2f914ca118c4aa804915ba06ac0e341a787d21c8c217863d182603d4104820b034d045e31e81170d4e07ec6128b928bff1f3c17987ca8bfb0a3c14d83b506a30d4407245e785ba04040f084ce8507178c2c685fd0cbe0a0c13b83a08bbf171c2e985d58b0a03922b5c399064d145e198835f13120392286c5c70ba6195c27fc35f01c913c63e386c888bf032c2bf4401924a03ec273432f87d20cbc24b845f01e613e2095c50101ca13fc419889706c21f14453813b05f20c0c27888690fea238c53e85a905360ad45ba805915a2174c36786d50dae24343b186af1382249c33a88c9161610045938517124a19ec31086270d661c640b184bd07f62d041dc812b0a1913fe180889689e3140c32b84ef19dd13a62d185d3080113860a9889c880307942ad416989c205a420042e586e60b9224ec15909c9111608684e88707167c53f42f195621c9c37681f10dae01642d482f1140a088c15080c10a2907061d483dd0f521f5c2dc85fe81cb039442c867103810bde28a80c109e219f214ac2070b4d09ce2c587a0838f130423182f9199d039607288450cee0702072cb05060209cc40280e5104621540e38375070509ce0e380e510aa070406583011046281c37586af1789039618082f901ca20144118841052a071c06581c1108e016425e8bc50d4e1ab4496868b0d4209cc1d485a9089a26fc20383e7078e1f5c2b54273897a016415a80630b42081c53c89b30dde170413981cf03ba04042674295856a071c06580630382211c3d585950b16081c02c84bd178a1bbc35386ad01e203b4496868b14f226cc08085c104e609ea0e0c29505ee070422284f501fe127417c81b8893b111407f884f0382208c65181c6888b175442c82f70382208c0e3859310aa0dd424e42f78baa216414a81c709fe12a40a280ff10a2213c22c8445087e210c32b833105ed1116222884105f20a52222c5c709fe03fc427814510a212a42ea8859038e03d42228855074e177a27fc2950baa216417c88410c7e071c32285950602208c10382b509fe21541448c1300b221440ab884f0976034c37780eb094a128c1ff84570bbe10fc32b8843066208622efc5df195113fe14a83011046081c0e3854d0512304c27f45e58362110a2eac295038e0c0417c8823108217540a280ff10a2213c2558ca28bab19142ca829505f2210415a80630602208c0e380590baa162c2558289040e21442f3884f01a612ec37780eb094a09642f246038202062a2f3c1c7052a0be41808823108219142ca85d5095621442c58289081a17922eac82310aa29f41ba884f10aa173c0cd880501960d343438a0689ff214414a8855038e042c17c8add06ea213a255c21b091e31142c980ff0fa90a562558295108912ae0e3810b095612760ab884e838f12744228677038d127618187e481cb0d84640865709de03920e3c7e50baa127442783051046071c42d82ff06062104422837f09fe215453e85e70c1a171c4f086030ed5183632b80b1074e068442645e78e92253c51044ff893a213c3f285d510b60c0c42282ff10820c1441181550c1a1d2c27f8a790de224342f344ff86d213fc62d460d893a213c3f285d50606211417f88410c071bb42f3cc3f02c620120e3c7e50cda071a2f2c66710b517563f28295038d13fe04a850b14aa214224ec7e5093a216418181f9108912763f28673038f0c0c42241c186020c1442287e50cda19a442d40b18caa106c3e7858d0bfa197c0b780b1038e003c2d781c10f96127427f815708d902ae0348067057a02aa2e5c6eb0dd21cfc48f88828b57049c09184f8862718a43108310861b0c34312831289db0adc2764097856e025a2b4c66b104102ae67d80aa8a5323cc55588ec89ff136420044ed8672308a206c33708c614a20c9c1a5032602421cdc467077d0e1e128836482c3197c331827d04ca0a2c0b042a786ae01dc276873b09fe002206dc35701b62e1c13283990736065c4604287924a146a13dc6bf09cd07de1d485688227055c4834099921a19ba046c2dd04f6032c48e86eb0d5e044c08a840d01320e0203dc64f067a0d3403d888d011a20820f8c1dd019e28120a3cb410a2902360468303100102360a3805f0b56104420d878b0e26091c03b822b06a2009c153808d11d2066c0f88287080a02a20f8c3870769023602f85ab0822106c3c58713048e01dc11581ef107e0d440fb85e10119051e0a381f08b57008c48385ab188219c41fa45ab8ce2068a018c0310cad07860f08acc8b4f018c50c410180a60402173c2b5191a1de4173402389de25a2010c02300420b622b7c2a3105a269a2afc145093d14c612c84a48a570e9c0d087868a4306541548002824b04940938520873f0e7c13b86628a53096424f41a9832a06a4048449599021252293c1450c89144e1a484f782fe1ce21b7c2b500c6257c64641298c8e24d204ac2590cc500760ef824d19da0adc37186e90df61a2c370891f00ca094c12a849307e6007411a8019012a0dbc27b81290621143e44b8cd506820d0c529417982f2180a27ac14507d912561d3878687f7075c14d82f0827f032c09f42f195a22b14558429181fe19120a9c2f10bbe054c4bd8896834f0fa422687230e4a)) (q (ReplayFast.packedGroup 6 0x8a42288049103e32041be8813186a1ac45ba881a8093201c15a872b10062a1c0248a5b103501261d28807056a1cac40182070b7a1f843d183b30d6e0a245c880590092205414982a101a612ec33886ef143e03c40c54451826a201c3958307056a0cc41d6845110360ecc33144798ce2207a228c3310e56200c28b8c610b9e207a1d9c72b10061adc02482590ce20a6c30d881e8093201c15a872b1006081c3f087fd0b820a243678049121a12ca114c72b1006167c1c581390a4a0a14114835507660d4440f85fd063108a61148450826b1f843958803104219b440582f9100e018c15a81350be6081c35b828900b215a40a2872501a612ec37780eb09461294319845708d6142c4ad860d10121ce4194836908f226f239cc33116ce0d4223cc7e101a612ec378891708f11c9621c87248dcf1f84395880310362b741ba8814826b2084336880b05f21f8409a881510421cac40183751036162c33586e68e5b162c37383fb0c3504d64108667026a207a395c30506021f8440586690cda2082392c667103d1c862d18554888b07b42224713819603d402c867c8e1b21d4622883e8e130e9c30a470790ea24042f288f28e0711dc41e46e78522023a2ddc5bb196115662ed83cd01a607942ac84430c56189c6668c208ab307942ed87410e7a1bb448f8559184114be069852e8a27075c28942e581f60b9236dc269102d0d7e1af87e685c31ffc00d88e6852f075c14b8ad5044d056e15a892d03f62954285815b0cc6316c17082648d9719140a886c9829e1ffa35ec82506ea1f9a2f2c4b508b21792024c4c10091189600986248d73178c4bd462580220024312447790e611dc3ff46b78ffa1f82312c0470eb909a62d0826888ef311447840e588ee039212dc25b01c90ef631280e485070a0c072425184a20ef2095c251025502c612880b089e313c407240db81b603920c8c19101c900c601880e4854f0a9c07246b58e7603920b3c16701c908ae11580e4854b0a9407241f584a207d2359ca9301c91ac63e380e48103020407246ab985e039223dc47b01c91a7e37380e481c709440714395872a039234dcc5101c91a5e4d580e48d231e2c072468784a21ef233fca9d01c9017e02f80e484230844072467992e6039233acaa101c90ab612882ac8c37186c072428184a20a0220cc41901c90dfe128837e87df0fbc072466f94e2039230fc251149d17b654880e48bd7270c072407580ea0392123c24701c9091612280e48bc7178c07245e18bc203922f4c2510bd901de03b80e48487090c072436386c60392135c26b01c9099e13380e48b0b17a4072435d8bd60392136c26d01c90d661ac80e483df07bc07241f383e60392155c2ab01c90d5e1ae80e485330d5c072405380a60a62061c0c3148515c614585448a1b032c42440c7818e19fa1e2c1510483000c214845482bb0904072415b82ba056a131c26301c901ee327807b078911f63f080f5102d11de1f78b6488e326f41b4809488bb0a2425244458d96039212dc7c704b500762e9801c86bf0be43f5825f8cee053e1af87eb08ee19142ca814f0fd20adc199825f0ff61e7c3f6816302ae19bc3f087f50b6a2bd450d86eb0dd21cfc48f8c3d0a1a11141e6847c888b189c238845d08b611142d6450d8fd6286c375873f13a911de07f87f5028a1fdc22c84a9029e1fa41af87eb0666058c52e8218829f053c07285850bc619ba12fc14f01ca0d7c3f5816313561f843f4815715ea1fd450d86eb0e7e097c2548145130611e212fc35f0fd619b40a780e502ae058c3f08af513561fa440087f514361bac39f866f04be164c18382890a761fdc1b2c259157202520a7c14f0cf109a625683e90ae1053e128835f0fd619b4400814f0fee025429382690ff61df40b6876b01361bb41cb836d0fcd09a61af87eb0cda200434385b1060e058c48c414f829e187a0b6c77d124208b20a7c48f08de04ec57a814f04d21fea0a7c25106be1fac33688010d0e0d940a7816d0b1616c43f3819f0fc50d7e23b87fb0d0e0d7c07283310a1a03fc17c83010fce023c33a87e288ef143407f87f5079a05143fb8459095219bc23b87c70e7a039448f86410d030c043f1450d8d021a1c3fd86910fbe2a340b181570cde1f843fa87c70a1a2bd44f080e5124215fa348c6810d0e1fec17c87e702c6055c33787e10f8e039415a8af503ca30cc1a489ee8d0f30d4337468186be039417c83550fd20cc43f383010fc619d42c987fb045a1ba448f877d0cf3055c3fa4675840e167c10e86cf121a297a337c3a703421862170c09305c1053e3f089ab0cde053c3f5466f8fea1914254867505fa1f9c3af84590cde1fda33ac3a5060e05b4337c6770a4d06ce47f85b1107901fe19d807f09f21b74093864d02821adc35c86fb121e1d4416c81b30479196e2dc86568cab0e9c431465187ea185231fc9010cda2272294c4f50b2507b60f680e48447004c00480110781078630580cb131507462d280f51156081c29486cd0dc604040f0863f099e0744111810f140d18fe29486cd040e0a4c5f5452981ea1db4103854d0a52169429a892d056a2db22b9c63f0ae5051e63881468c7b00ac3f1462588ca1b9c53946158c2a068468946159662058c4094613857a0dec4ce460d8c920dec50889530cb50f762dc83dc8383162c0e043f98d9a) (ReplayFast.packedGroup 6 0xc407280e106b613bc28180090cae2a2413280818642307201bc037010217642f185d4806f038401b81f30c6613344cc4081853201dc07087b301ca052c16280df01220b3426e8321054a08ac21a808118a908ae1158030854b19b401180910cee08ae0a880950ac5037e14c807701c203940a584dd064a0c8406f80090cfe09fc33080308333217c5ee889c806f0a6403b80e101ca052c26e832504d610cc004803701bf021406f403781c201dc14c87b30122016c01b80e502960c9413584dd086600242f085eb0456066445083e103df19dc0cd419981c201dc14c87b30122016c01b80e502960c9413584dd086600242f083e10ce2066a0c7c2a503de098a072c2d7031e06640728c04831f06640c78c5505af19dc0c742698ae61b320cbc66d0045063644e834511fd03960c6819701bf037c011826516dd037e32c803080f70f3416b85ad0dd6189c39f8c3a8063039406f802300f600c4335866d02a2191426187df0606165431d82b51052223c0ef83cd05d209a404d864906f60bbc198836305a2012437186e901ae24b437d891f0b5a24ac309831113c22c2c29c823d024e1744178c40b0db90bbe1d381e90cad0ba6320876b0dda04440c540df85d2026c07280df0062008c0b1804906760c0c2f9866d05fe0c1442f811910510ba607280df004600c433685df04d20bbc3b586ed006201ec0b1804901ae15fa134c5d5074e0c0c0f440e58046199c0724177831e01220a4c6b10227068432a403180620c0c07280230cda054c31f40e5804619b4072407b8062008c336807b01cb0c0c450407b80f6055c06fc66b004501ee011866d0606225a019c19b145d00c63338023804623a401982f7060a2002011c031120e008c2ca8671052100ce01185a9107d00c6011859501be0b6c3ee864f00621914293811302a223a4400870705ee05da018c0230b5227cc41f4023804623a403d8033100219dc33888a3120e0c04280883f009204fc27f8030806700cc03dc02311d2044c03d883f0602293203dc02311d2044c03d8303149901ee10d802311d2044c06f80e5040e2004089807b01fe037c16d870d051223cc23184a301d6169c0cd86f107260122072c07b01fe037c2c989010b9e01960ef879c8047008c40080e505d2241c1818305114620fc134890102920192134c305107e0c0c451846f01be082c0cf81630d2e01244468c3f105a0a8a032c29f01be22fc3ee83cd03be2ef45d9899b0dc61ba429c85370df61a2c48f806513c2190402885d10bbe09a44468049024a1aea174c023100219cc4f842d586ae0122072c023100200ce18189d28047037c15a801b01a6228c1788049006612e4338890706c2195c2e380230bc630d448083cd03ca172c16a403385e200cc5cb89068067006c451830101be01ec65886e9123e1a2c375873f0dc60bc4024801b1146034c237883f006627744804033907e24b401980df05b6023c1748207052a0da410e80eb01ea039447982a9028a1172178c01b1146034c23780df05b60bc448082f7107e0c8c03d867119621bac374890f011e1cfc3458795040e12ec2e0861100190c8e483813f0c350bde00d82f685e3006c45180d305e21bac374891f0e7e006c06989dd107e0bde18088a285e3037c5038301107d0a0e1a08349025704ac024426986c6195c2f180228453066c02440df90ea037c17c88a281bf0e94526867705fe044c06f41f18d7e1cd20e4c34d01ae08c20e0c4b10829064e14d81d70645062e0b18048830700cc024417791e60fb438681c08163026c0ef8638813b0fbc1da40738c961eb2024c0490606202c33b80490606202c03980490606202c336882105fe201c15a872b1006193c0bb8439074e18540588359013602741b587cf012a1b6a04ec1770e56200c024830310160bfc403866d10420e9c3278615087202c41ac82b506d20274244881704d20a0a058c19f016102760248303101619b441083a70c9e185404e815105fe201c39588030b1a17ec32e8179033e064c0e5878d0d2e000c3da8913084d05de02483031016193c17f88070872195c1d38615186a178c40d851106d904e648f877c813b0124181880b0c9e0cc41a086570bc61c22024c7e100920be4405801b102a02743398157103d008614f806300b204d425a801b030605dc273871500422e7c59981dd0d7e141c060846117520452010c6cf0daa24343918be10806107c01083da826b06bc10281c90ee9027633b880a80931cac40187e1009208a440a80590316206c2d28807026a20343d183070f1a04e404e836f08fa03c437383e705e1027617b892703e212f402c81ff0d061c6c04e86ad16820bc428a83b901ea10ea04ec2f703e2249c0ff86830e3612f4226806300b2169434586a1123e28944df840716160a841dc83cb0a2a0eec04e42f7897a113402c85a50dd61ba435787230d162d042038c8d144a0f4415082f682731cac3c682b500c6200c02c881b0b4a20340ab881f0b9e04e437186e9125a1a2c48f8a2509260a841e884fb04ae0e241b487cf102504e615a8bbd13622a1c09c87c304ee06a41f7866e84531cac401818b10360dd43f0418b80921f84395818b102a023c11483e70036202c39588030e5a11e2114c72b0372062e2c583a9016618043eb83eb0112070c2f84049900e04d43958803060e)))) (q (q (ReplayFast.packedGroup 6 0x19142ca805b051210340cd83670712095c00784cb049e03741ca8011101e2d4408f80610146027c136400f801e11142a182110026042424582450b8a19e408f85fb0285016e04d80150012018c02e86730fb222ec439883d053e067c2b7836b054627ac0ee81cf0de21bd44968057121a1bf4361870b19a20f943cb86bf0d8206240a68313061a252c13c85b6808f0084015c0151835008600a825f0cee19b401181f902aa0c14010828900ba002403182ff02a220940b182b50092035c1f286e30dd624b439f853b106a09642988c5b1235008633b8163009219dc33682ff00421ba4370868b0dd61cfc371892d02a2008c0fc8155051201741d280d700561a5c04d82a30a7621ac12c809509121294145899e8057035c496803d0eda07ec14f85a1051219b4011800900c6075c038821d0326089c430820500ae0144015886b095a0fa40d58b190492296407b84d08057124422b8688804307e402e8021056a09bc34b899502c612fa010c00905a6035c0c540158cee005400d815700b90056339866d004600ac10d801b00ba042c00483a5002a23fc33b81df01fe0c1c0108047017a104a023c66d004600ac0ef829f003601740858009091a066c1cf863308ce118c0248107019605f416c86e9121e1a2c3878beb14460eaa010c66d0012008c015801511fe16940ef83c701022e7a00ac66d00360174011802b04360e9400a867707be042c07f8645060e157420e8606802b006c02e88bb0fb2005433b80ff03361234024846301960084478401580360174242866d004600ac10d810b074a19dc0cd82570712012400a8307166204fc2a08191101e0b2402340218a9a19b4011802b001212d42d4805b0b260fa4010405b80360174232862f0cda008c015810b001206fc4f3805b1965017e12e802280b716142f086248013002402d834300920d0419886570bc60d7427786248013016c1a083310012178c32b4009832e0d0419983430092016c04d80db0012017c2ec8416806300240188265062a1ccc355405b868a0d0c04280490cee016a042c3a50efe0d0c02481ef00120d141a086b3010a08bc4394085874a0d041a180490efe017c1a2841108361a443b88077048e0cc40f780090d3604bc0c78729031a09c4042829f0d660da416d82b50746085c2968187086a08f20c6c77f0662072c0ef86b5031908f63e5823d07d9061e43982b500be104420d86910ee200243598369030e23fc0ef87930f960f3c5d583ec84e30d0c0248341074a1dfc0f780090d66099401841ef868a0b841a181ef0091061e0f982a682970dc459b414381460aba09ac141028601a40924117819a05fc0a1403d807a00fc2d387ae81df0dac17140b5818a0a1a03cc2990091017618b87f50cda008c33b831100ba14a42c583a907d619a404782f30bfe09c202ec66d004619dc18b87f5074a19a403c886900ba0a240a2836480bb229c46f83170fea19b401183a50cee00ac2cf850f062215343e283e90042018c14f8059026a12d4334807910d202d404d811700ba03bc079827d0ce60a5c0498c7309ce032c35f89e680bb19dc33683a50622008c18b87f50cd200ac03c8869073e229c46f859f0a1e15343e283e9004212d433086630bde142c18e814b0122024c0c3805d0d1e2fca0c3c59f053e016425a83e90042017408b86d7030d0c7633b866d004609c6331825d0f0e068413840b5872e30b404a82851a161fbc2a280b5171e331a18bc311060a0bfc105883310d20c5c04d8271033e1a5a18bc66d0cee008c18882ff10d20ad41828833053e0e94105830904e20a8c1b581a1125a14b438581cb0f2e0e9c07081710a821ed41f18005000e0b3c31a846d04b2025448983c486230c44336802304e219dc18b87f5005604fc21c431791c609c433b866d00460c743308369062d0c560ae856a86230c443fa83150ce6239c33b831d8cda008c0a88645060a2e042c680e081ef03dc27c4315862a0c443fa88e30cee0c5e1d2850f00c619b401188a705fe1224434830511be0ad4419829f177a1b8c374892d0d161e241728431144a03e428e431586221fd4138867706d219b4011866105fe21a41b5809b06b2196c24a431191c619b4011810b0cd218f40ef867311ce27dc02488950686032c16c42f7883e10842ad42c184b2008a095c0cb01a604aa043c0cb010d007614f83330b4a007210fc6230c560cfc0a1830f00ce08dc11a84ce836f076c29c823705822c9c0db821f04a50b0e27384f9124a08e41618b0685e30af4189831506ee2aea16bc8bd105a1c420c8c5e103210ab62778048854b016c024427f8696297a11ec58d091108ae065822882970e745b7412790d221ac5c687e681d30c3c188823d024e0bc2072c0cd163103860ab852a81bf0c3c51b82350b550266414801b1065020604c86ce80e3075c1038c948017034c2578459001628ca004c2cd0596002403883030e9e19cc1e183c902761852038c2cd05960024074405b8276194201bcbd91079002607080e50062020406f80370596198430f805b00e20cac1a9842b0062198c12e827701222dbc0d1800880e3016c01880e101ca020433080df063a04bc099809116de09fc00483b50856068a02dc03101c203940408037059a0b14041805b00e208ac1818305055a02a421484048103099418b808081bf) (q (ReplayFast.packedGroup 6 0x14cc072882902a20bfc42f82b5014a22640df84a301d62eb203dc4bb01a6038c4508199051201ec44e80950a8218bc03186710cce06fc0f688990a1615f2071c07b09c1025603d889d02a6025205dc1d701c61b4c09440b5982a18d204ac8a10ce20394414809510be22840cc828900f6227423780b5121a09fc0528899028a07ac0df82c108d611a418384a50322008c0f6869f0236040c142817d082210641e283a10a1201d403c826a814b199c15a84ad08b2114c0728829033231143f581770b3e081c1f48b4d01f603e407580b5122e2434031888f0f6e02940dd874b0e8e1be436b86c314f204f40d784e703e20e02052c15100060f14052811f017a14ea05ac19901ca20a410382890b3e018c378876f0e8a29e414a836901d602ec44c83e914aa02d42bd810d8a1617bc0c640bb828a129433382c0812b22840cc828901ca20a462a82ff0fd6034c02c81b30976199c04a87450d521c7c0dd811501d602ec0a284a481772284333846f11320704045860f0015025617f87eb0976034c237890d012a280c43b82c500f2052c08680ba83830cc43bf82c5029602ea0d2c4bb00b22d3c4e74199833201ec0f7889c833301ec44e815303321dfc19880e508de0ea42c58527011e0fb416283eb05e602ee05d8634833301ec44e858b02a622841d480e5105211bc0cc81cb03ae07dc34f86710cce149c047805f07da16440c8419983321ba4345807b113a162c0a988a10752039441481a50fd619c42c985a909ea016456c83ea834b01ec009889c83331d0c16887eb056a0bfc42f40bb81760ca203dc0e5105207543f581990382069445084b700f61dac3768bbd098501ee1e681df0b4a19044f085570b8e18a432b807b01ae01220e0c331033207543f580e51052077c2d2854d0f6e19c41e68473096e113445086cf0e3e0ff41f381c10cae27fc2e3862708b22d24464889907721da426382610e321cfc26181e9167e07fc10e41c19702070432284c711310696338819983f222840728829034a26943b586ed0b9e07543f581df0a9a1edc17f873510be24fc0cc8667093a28820d2c1d50fd6039441481f902a20bfc42f85a51142173c0ef81c902ee018c4f087610ed624b437686d7140e02f417381a3034a07f45638667040b0f3c0c380230a7e0b041f641f983aa1fac072882903be169417f885f056a0f3417482ef066201245de80d70dd616b439f848683ab03941ba8828821b0b040a5819081cb07e444e83cd0b46081418287eb01a612ec10887b70bca226415a888f03aa051410485cf11420bbc3ef8331009214d46588a390b5a1bac086873f01ca148a104c7b7040a07e444e83050fd6179444c83cd0b46034c25d821103aa172c658833104161da439f844308ae149c1778cdd0411082e0fc889d040a0c143f580d30b460f3425d87b70bca226410881d5028a16643ef41d583f2227433888a1089a1edc10283050fd6179425d80d3056a168c1e68063111e082c4ec89410e6e1d0439e892d0dda1a8448f8a0507fa07544a683e7079a16642a98581077214cc38c83eb0cf607f415f42118ba607942e58a0484170cc40248589196108260f581be840b0bf442f41f983de0c142d882fd0fd61edc42f80ef0a4e2262077c0d301de14ea0f7c15318a907b60118571032106fe160855e8377142c1608a55113106ce071868703ae25c209dc13b070d06c609d8436835704ec1b34137827604da024c3630091068e0d18048834b0fd4024407580ea012203bc0770091067e280804883370d4c024419786c201220c9c503009104ce0998048826304c402440238cbe008a0c8c6630045063e3308022831b1994011418984ee008a0c3c58d004505f62fd802282f30e6401141738722008a0b3c38f0045058e28f802282c3163c011415b8716008a0a6c38d0045052e1cb80228287248c19740df867e037a055c33f0155006e00d852e818f035c063412f85b612aa094c0150375042e31b860c821312d43894107867a04a207bc00902f1012e002804a81df12bc0d840e3802a038a06ec1c30d39036e15e80ee81a30d240c940b9869a143205ac6370705025606b8172810b0b2c0b34081858a20ea038c4bb01a100d600a803480b715040c8404789fe1872020c05d112d00ee2ea80318342251a010c10916a202e2007c677001d004e10584cd0b25003e009866d0046003c02381510b260a24322859505fe008414f803b0ce622ec43982070062010420688f107d2082436686e30e1604f45a98b25039e0ad414f800900c60b4c3bb805b0dea1b0c0d784e7016a0dcc1d5405b82960b942734041856a22ec3368023001201740bc83e503ba1b8c496815b08e223c2018c021008e0bfc0a88593001e004c3398873001201240cf81790532072c018807507ea1ad430a403b808200ec01f87af04120fe2009c04702a21914010854d0025003e02381510c8a00842a6800f002719cc0d9400f808e054417f80210b26003c0cf829c801f011c0a882ff060a00842c986450b2a016c007856503e607b4127839b0e2d003e1d2866d0046011c00781a5058e0582007c66d0046011c007808304ee0f12007c021008e19b401182ff060a05442c986450b2a016c1d2819b06ce095c1c48289081a003c009862f073606444a34013874a19b4011804702a20bfc18280210b26) (ReplayFast.packedGroup 6 0x2460ad818e80cf20e418187fb00ce298404883a505362b44095872e80cf20e418187fb09fe019c2f1835d10c613ac05388e30122052405184b90389024641c83030ff602441418a6106920a6c069818b0972280426240918662019c358835d10c6052405184d90676026c335807d82b60642033c3030ff6019c32b81970d6204fc180883880cf02bc431806709fa238a033ca15015e218c0c9843f110e320427f81a106760adc06b88b30fa20f9437186eb0dd20c0c37d86af0d1a1cfc3fd84b902fe01f408b8ae5028201a40338627043e0b74048830b03a61a52057c3a70cd6195c26c83ad032101d60bc80748147195c64085e3055a218a04fc14d031d00d6224803481230ddc28280bf099101de160819080eb05741934047808e01d403b81ad0cea1dc416681310b8500160028cde80c3243c3b28aa28023004411182c1093e129c17a818d02d601840a6810480470b04011408d83ca298a03fc6f10ede31da03dc17302ce0242036c22307da136c25040618c4a2b1a02dc14d0321012e140861f081d00d62ee806d07961a62019c1e501ae27641a4897e8043118c19b82c10941007e019802100f6010401a80af011222742d1801f1142173c05e80e500fe08c40ef805a806b007c4508671004201ec020803300fe123423183ed006a0e6c10988290b5211945b880e5003e228412b8ac7011a22742e780650cce217c10a8204806b01ec020801f114201fc0108033000e038c0258877006a12342328257158e199c030404b80f60104019807f091a119400f88a100960444563404b80f60104019807f091a118c1f68b710042012c44e808d8b160f74139404b856e007c450864700f60104019807f091a115c07280630b9e168c329878f0f32012c3c186ed0a9e1cd2019c033003e228403d8041085a040c563408183be265c24940338066008403f859280c3061c10287df031e05e40a582168097007c45085cf0f321e543768765092620a418282fd0fd6011442f4033803e228403d8041006601ec0208021079e120c31a801f114222742e7807f0096020442f85a300ca016e3ef88288097007c450889d0b9e00841e788770c8e194c3c78799125a1bb402d818705662274010807f00f6010416881df10520c1417e85810fb61fac42f840f059e07f40258aad0b4d016e00f81ea804301ec020801f114219c41c4808d113a152c2d8882904ae08a4563854100421fac183813f00b603cc05a4021803e22843388119058e199c0c482c100f6010403f81150712095c563808d113a1504114854b0b62165408d82ff0d3e016c0798021091a18d408f856500c2028c04f826d04ce0c6c0d54119803e2284333807b008219c41c48257158e023444e854b051216c441485951722008c0c888990bde0da41f4811909860ad45bf4119803e2284338807b008208a42a585b110521fac183813f05da03cc4074115803e228408a841b006a199c02f81ec822b007c450867100f60104114808d113a04542a0807b008202bc24581188237007c450830505fe20a442f837f063104662ce808d113a007c450856d13f61a7c414837f027e0c6426187ea822b01ec0208ac7006a095a088c67104ad02ee16580ba820719c41c440f388ce10641de408d803e22842a6807b008202345c0854a811b0a2400f88a10b9e165c2a6807b00821edc17e885f060a1fac56e889901ea12d460980e50cce038c05c80cb020e0232072c01f114201ec02080338ce200ca071c07b0082007c4508671045102ee03c8243010a04cc19640a588c606fa04ac4b5148d01fe03d804101fe00d662a801f80f601040ab866b02a601ec020801f006a217c17f87eb105222740ef807f066202ec02484f702ad01fe03d8041006a217c17f801f1052055c2df80a4806b138415a801f105201ec020888f0f6e169401a81df00fe055c32b80a5089a067c4bd85c706fe0a0c08885b50b72093437186e9031e1bec34586e1123e1b141b48b3b043a0fcc56582530c2e037c1018095047d01fe03d8041003e20a401a84eb05b601fc071835903d225ec1e781870046063c2e2816f0bf1038e0ef85a506622ef4374891f16161b14370868b0ba613a41bf8b3b0276087411382530612080c1fb823f0c2e025636c85f680ff01ec0cf8040803f01ec02083050fd6092c44c801f01fe0bf442f807f06d2067437b86af0c16067a03fc07f00f601040c7818712f501fe03d8041060a1fac125889905fa217c07a8153113a168c15a801f01fe12d444787b707d201fc29a81a70562079c04a86f706d2120200fc07b00820c143f5824b113212d444787b7003e19143ef889d05fa165429a885f012a0da40ce86f7034e055a04ac1910476063a03fc07b0082130444c83e901fe1d6425485350b2e223c3db8095014a0cc402483590252032c0bf86a510ee1b8c02a82b70eda16b4621857504920f2c07985f500fd029603d80410d72195a04acc33050604ac5874035806a0bfc42f82b516ea02940f48657066204643028c60806b00d403d8157008100d63f585bf014a07a401a8094814b01ec2758040812b01ec02081df00c614d42cb888f0f6e175432b819f12f621dc058833102fe16d415b86e30dd61ba42d68c610eda1a3434585d10c2218142bb8141163e0804092407b81c6228403d87eb0ce2066414480950c5e))) (q (q (ReplayFast.packedGroup 6 0x1582046c0cb09da026a024c301001100c6181800880570d74015402389fa195c275802a8023012406486568013000433b801e80030004180800105f20022005c00b0cad002601180090321002e64080948013017c04c800b0002008c004814f031e0234000800b06aa00340cb809b00be02740088030813b032c276408d8342023432b85b9128d02660058001004613fc0c88189058e027204ac5b90bd1023632d843f190217a2011c00d0002002c0c5815b0136023419f83ad02ae059c1378657190209442f485b90046262410280dd042d02361d6815b074e1ac403ccc81128d007619582cd026d002e00583010001006e2e981db00c2093437f86df061e034411c80de8023061c0c7400b80360004181801d107a1b2409f800b00020be400e887300c6003441e801b06061b240658a070dc624b43b6808d01361cc403c85d1052216540ef86e9123e2c2c34588bb0fb22e04084805915a223c46468475014a118c0fe84d30b06095c1028010811b029c096809080f30a442ca81df06061b2406582f910e6281c374891f16161a2c37186fb125a0ad445d87d900c6232457b8493164e188431380a7013601641e58ad107a20cec398892b191a0a8409280e90bce02b428a401d801a000400582910b2a0be400d834d003a032c03c88250f4a0114375868d011a0d34083809b02b60d4405180a7012205c4142814102420caa03cc01d01960d3400681df05b20a442ca8440803b00041a6800d052216541818a8d003901ce18187e28017006c00588e7107a00341ba80090ffd01b60ef85a50b9e0722005c34d000201b441987a501ae0c0c3f1800b020e20d404d82c100f901b6006834d03be169400ec5cf14c5006e114801d001a006c036883d0ab220ca036c01b003a003403688e706960a6c227406d803601961ba800c8037006c00e806d00e601943f182ff104901ce3fa82ff10d101b603686c880cb0084000800d0536176c1a581e500c21b7c1298233079a05b4040809b056603ca00dc01b05be006c15a801d001a079449d86e90d16156419a883280370074000801b00830c0c364403b82da026a00dc00d0bb60d2c000802106060ad43f1801b0fe90076114800d0002007401d8bc105f231ba01dc01d05be00040c182d50146026c00685cf067a0034010803b00ca20ca01dc0d3020d0076000801d06060be43f3401d80020b540c1800d056a00243f187ff0fea16942e780a301360cf400dc3cd010100261818001803a0c1400d803b107a055c004800d0036000404c87e30082174c414834705fe054406b88250c8a165404a403b8036321a00ac3a71621002600d88290012010433981571079002600d8829002a1f8c0a88009001a018c3d3882b0002035c339883d05fe2094322891d056a165437186eb0dd21bb4496876d0e7e247c03c809b189e036c0fe80b5030205d401d85351212146c35180fd0c5a01cc3268c3d09f100ee0a886450b2a0bfc4128095040a171c1d3803a816b00543f182ff104a035c004891d00f2026c487870f02a219142ca87970c22025648e86e9123e1bac39f83cd10f901e62ea805d83420e9c015c5e31621006e00f801b0ce600aa00dc01f00ba006c03c815700d901e600685a503be03dc14f838902ae077c0048bbd0dd21a2c11081fd040a095c5984071818a02b202ec041003e00042d9800c80570054364401d803e007400a814e803b00ac00f4001803601e400f801b00ba16a4038800d0012076c0c582a50fb222ec2da801d0ba61df41e680610ed6020436f86ed0dae0ae415d88c519f20e1400082750a8d017600d805d00f3062c41e405d8036007c02e807184520102036c2ff10e5017614f800d0b4a077c02e8079009201b4073405d853e16940ef805d00db1ba4345891f04422b7c0fe8205054901760ef8009177a269c04d818b054a038c43940218b46003200dc673003d003605a80e5001a02fc180889c801b040c00d800d11c5006e036830305221fec02e886f003623fc02286eb0d5e032c41c8b8100b2025447680a500420b042c180eb031a0da405c400d90de006c02e88ff069a0f9448787950dd21a2c375873f0d5e035c0368839116616a418187fb00b212ec0d2807101862cbc00685150c220892053c3510122029c051401b8036040e17c806c81cb017446e401b90de03943fd8015113a006c180805d11fe20e413f86e90d16298419a40f382b6066c19340e5817e0c0c44e40e3829617b205ac05d0ce223fa057c4b900b2069456b80c304f5006e02e88ff0ce202d400d806d817e227200dc8870452238c16a818305f221bc02e88ff067a1f4403683b506060aac1f787fb003602bc476406d91c6017447f866706d20be4437805d11fe0cf43e8830306021fec41c8b2d00362ee437188ed01d624b40118145058229e42528187034601b205ac0b5017f01744b140b580f2017447f889d0306199c05140af828a14840d184548147056c033c191076a06241f7405d80ba019c33b889c80bb193c033889d0cda00543fd82ff10de0ad4365859500ba0c145308839127a03dc374868b016a087202ec067113a19dc033889d0cda028c00a87fb00c60c1417f883910de055c02e8c3f0dc624b4057888701b60a8c05ac1fd040a044a057c3590baa32042f186548147012405140a782c206a2033c30100cd) (ReplayFast.packedGroup 6 0x2026c08f0001004e009800080931bcc0004041825e000201fcc35000100f60aa8000807706e400040378752000201ac827000100c63ea8000805f162c000402b81120002014cce5000100864ac800080331c1400040178bc20002006c5850001002e2b3800180160002004c2ad00f1001e15686188003006400080070cda007c004802b11ce1ac40704009800219b400f83030002199c3648019000219b400f8009001a0c041ba8011802220f2004c0010cce0034364800906ea0004336801f0032005c180805d1079005e000866d003e0c0421f883c8013003404d800900da026c00480650d910026006800901ae173c083400980021924006866d003e1b24066806306760adc59686e30dd61ba449686fb162a1cfc48f800905ae184c4dc8275036a005c010820d03ce0f645e34017801a17442e482b706760004324801906f60b5c3098275002d00862cc800c800f00040188303000d005e0da80e8800f00ac17c82290d92032c01085a9001a018c0008c93140e0ad437186e90dda24b437d891f007a001c04d8551002d001e00686c90196008400c8c93140e1ba434581df06a2055c003838901fe042456888f1051e095c2318add044612344cc8247005e098a00bc00d03be2c2c19d80010c92018c00c837b132622f4309892b01da07fc55d80e90ba20f5c17b806b0849001e36480cb004200340ef806300320d440ab88bb10e6001c0848a07056a23c437186e905222b74496868b0b06161c568828f054200a41da838904ae0da459884fb010a11ec00b83c0805306a41d88028806703e420040218042055c015883c806319b400f402b8cce0002014c15d0519008e25e8055030a2b0c21740198002199c000866d003e002c00c802306061b2409f822880470004336801f001600640118c650081008e0058019000219b400f818b027e010200cc0010cce00640058157000219b400d801e80330064000866d0012007a00cc0010cda007c005801900350086000866d0602007a00cc00d000219b400f81e5056a062c1a482d106021ba409c883280130be4004400b8cd60002004c3011049000601a8000800b0c0c3404001801a0064010800900020c0c3ff801b03be00140658bc50d5224345028b88800f00340118b88800b0064010800906061ffc00680010016006c2d281df11761f641d28b8905f20ad425e805900560304067800511e203d41b781ff124a1c040a386a70d521ab4496890d0d16067449b8ad1069e0a8428240058002006401080090606003400d8b8905f21ffc014802b017a118c2608add0c8a305c00283d50b06001c048831e80571ffc02c84bd001a281c33e86eb01ea1c8c4788ab107ce2b72014c2b50b4a077c29a8207004600a414a810f03a2323423184c104d100a629a86f10dea1d8c34586c3023a2322011c2070a6a0ad42d281df140e29b437186e90eda247c2cd860911910086005800900020034018825b09e21ac427f84eb09fa032c26f82b30602008c0ef86e48033002400c83030ffe002418082de803300c4005800909fe0064000800d00c62bd401080290fea229c0bf86570b4a171c1ae85e30f0e136402d819110d20da40ad807b056a281c04d80930dc61bac19d892d0d1a020460584fa8053002417c8009001a077c10d8af5001613fc00086570b8e0d740d884d903220da40ad809b04de025c37186e9125a1bec48f83b70d7a0cec0ef8063086224ac2d481ff0102155412683d30a6e03a2010c2f900420c04419402189fe0c043d388250fc6195c077802b106a058c0c8815b0136162438840198012003400c80211922239a010c00b00120b5400680310cae0d742f182ad0c320dd43c340198012002c00c801b860220f200cc3010021002e00080330032002c01886710a261ffa005c019069200cc00681e500c6021c2e9829b0b4a018412686df01a22b2c12a825300d2002c04d80b1056e08dc11c82350dc61ba458a868b123e0e14464803f0c4e008400d81250052083c0ac86c700e219ea005c00906aa002c04840218ba607941a48a5f0dd2247c46486270d160e1410185a50b9a0a6c59d86e3056a018436f825500d2034456586ff049a006c092836906f20644161850b09ad0066019800d03ca002400080210062006404d80910bde174c2d2867105361ffc568844d0da2309a00cc00d0002021c0198021006219c42d2829b0ba60ce410d81e500c61ffc11680610dc61ba436f892d0d16247c0db825504a60fcc01b8385009a014c11a801900de1cc434940218066002400681970cae002c2e3819f013e02440c7809b194e0da403d80930606008413781e500c6158412680810dc61ba4591892d0d160f343fa8869009a13ea019c0330002012417d40358ce20002019c0310076002404383010fc6032c000817f0f4e20ac1a4800d0ba6079417c845f104a1bac37481e100661a3448f88351066130456e80210e42191401a8b0b0a72160c09a8091013500ce15a80328077002400681970092002c0cf8091007620ca046c2bd0a0a1202043c00900020034046808716ea0be40b24087811a00c4006809518662dd43b586ed010e0d7a04ac009011a00340cb86570016171c04f809104de329c630408d8002012417d800d009230cc3b586ed001200c43f181e5012a002c0cb83550119025604f8091194e)) (q (ReplayFast.packedGroup 6 0x1b243818053027e004400283010012001c18180030e06014c1a486c9106a20942dd81571065000e008800d06020c0c004859d000a018c005800f07d2000c3f6879f0fce00bc10380130136005437186e9121a24b43b6868b00fe0a542bc813d01f214f428289250d7e311a00ac01107d20ad400f8647040e0d3403180430e6a1ddc06a80c5039e2d1c00a813d0d9a1b3c3b687910af618143294015802213cc2828033024601fc17586fd0625004e0088007000a00340ad802106a2024403e805b032a0a1402f801d00e9000e0088005000e0c0c004800d0602002c2ce800f07d20d3403180cb027e016462284b510c2004c04d826f1406287c37186eb02f607ec3b687230e7e06bc124808b0896049c0a180ff0a16000a009c00501960d34003800d00420d4402d817100ea0acc50f400380220034002800706060024180859d0016003c25a805901960d3403e809b04de280c50f86eb02e21c8c00184470115003e00880630fee22ac3e4886b008a081c37186e9125a1a2c53c8295057e10f42e0810102b21afc28284e4801700440318835104a1f8c1f484b5008a03d401540098022001c181800d0512051416081bf094a11ac03b81730209001e17c8303002200240038671000a0c043818053027e1fb43cf87f70fce1134258802301360d540094009800e19c40028301107a20d441280530692138c0394007802219c40028303002a2bd400385a100161ffc3f38053056a0022005c0110ce200341818015000e00145e2813f0d4e1aa43568053125a243434587d910e6239c53c8295040e1c440ac84e50b8100261038018800f00440028303002a2bd433883010fc620f43d3882b104a20cc0bf84bd00a60ad402e83490dd629145198a270e7e116c23f83f10a3100160088301000a001c0c5800906060be438180110696175c2ce800b03ae00bc3f3800f15661b3a005c0110fc620d441285bb045220ca004c011000e060c00682890606051416081bf05f20904252846b01060412003c30305f200440038671003611dc0cb80130011001e17c867100161ffc0cb803f1902001a005c0110ce21134002801b053600342ce8289097a016400786cf0daa1b4448687230ef6101c1e38025012217bc142861701e6171c3188633002e190c0054025800a270404d401b860220f40cb803f19020ab4588400580220c04029830305f20b5400d8183004a1c0c0088027001a0c0c17c82d50036060c01280a304de026c180859d074a0cf400280290fda1e7c3f387f70fea12b422c802d043100a619e802910d221ac25d80d308b20862014c01100b2018c020820711be1f2425d80d315821bbc50f86e30dd203c4496868b1256180a013c01b04510096008800d0512051416081bf0482129423582ab02bd006e00882f90606014c180859d00c60e94338801b0ffe2e243ec88bb0e0612f402c82b5040e311400a88e701a62b5c37781dd039e03c4076867b124a1c0401284f30526170436686cf125a2434046834f1581009656989450201004e008800d02b60244009807c802b0044006828909822e4423181c702c600a2006c3030cd600d417c8011006e003433586670062062c09f83a502560c0441988250f4e20ac25d805d056a1b8c37586e9125a1bec3578027002a026c1bd84810156078c0278024802b06841aa803f002900de006866b0cce055c018c01b001e075c367890d05f221cc50280d30456239a006c66b006a00443358301001a00c4029866711ce1d5c41e852705f211da006c66b006a004433582d506020be401880530be6018c14486671712239c381883d056a081c25d80d3028a016437780eb094a128c28582a907fe042c1f7800d0136011c01c805504d900d633386c88063004433580ff06020be402982890cce1c0c5c88463038e0ffc014c017005100be2a48010805b00442ce82b507d2007c10384ad0d0a03e407d8647067a036401686cd0dc604f439a81cf006500b600880d908b20ad403186fb03f61db43c18bd5049214f403082f0805702e4371836903f62aa40868496804f05ec0ec402380220fa40eb82b70b3a081c601801f043a1a1402880570d9a0734019401f80220ddc2fa8b7e8033075c2114005904a20d400287a701de20ca009c169050a0caa008c001003e004401e802f006e0c0417c8645009a014c01a84a9003200ec20283e70932088c01180490142004c1a48af505a61bac39f847f078e00ac0fa81bd07820b3c025802d004e0d5426e832b035a0ec41d780a8802700440178035003e006417c830100760ab4111401180020be4009801f002200bc180803b00620f9c293806500ce1ffc41e8ab1157a27b2033c02f003e0c0401886710a4d004600882f90001004600f800100260044180804c8023000400f830100760f9c00886710ffe0fec41e4023803e1fd41fd883280230004335802f0c8a007c20483010076126c03e809b07ce123c03180650ce21f6445d88730ffe004406985a91562008c38e8727125a1a3c49580ae80cb007c55a406189aa031a02ec34907c9016e0d48020807311ac05d83be8013065c01f8008802f128c05b8038801b003400b8b308043056c1a88066803f000417c8001005e00dc32280b306021f5c30083eb0042070c2d740018002007a007c1d706690006007800080ab07cc00040538c36) (ReplayFast.packedGroup 0 0x20be400880070606001418080090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h36 h56 h58 h64 h90 h92 h100 h110 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u36 Z1841 36),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),Z2145,Z3325⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,(R u124 (R u92 Z1438 92) 124),(R u110 Z2374 110),Z3601⟩,⟨Z772,Z1577,Z2623,Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z992 u28 28),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),Z4077,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1201 56),(R Z2219 u123 123),Z3401⟩,⟨Z599,Z1485,Z2427,Z3654⟩,⟨Z800,Z1600,(R u36 Z2657 36),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨⟨(R u26 Z443 26),Z4102,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1253 57),(R u124 Z2252 124),Z3471⟩,⟨(R Z675 u46 46),(R u26 Z1511 26),(R u121 Z2519 121),Z3715⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101),Z3919⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4036,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1121,(R u57 Z2080 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,(R Z1362 u28 28),(R u101 Z2317 101),Z3531⟩,⟨(R u71 Z739 71),Z1542,Z2579,Z3775⟩,⟨Z880,(R Z1759 u100 100),Z2786,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3964,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u37 Z1873 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),Z2158,Z3334⟩,⟨Z545,Z1447,(R u110 Z2380 110),Z3613⟩,⟨Z780,Z1582,Z2633,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z998 92),(R u110 (R u101 Z1933 101) 110),(R u57 Z2927 57)⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,Z1220,Z2223,Z3433⟩,⟨Z615,(R Z1496 u125 125),Z2444,Z3661⟩,⟨Z804,(R u64 Z1616 64),(R u56 (R u36 Z2666 36) 56),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1067,(R u36 Z2022 36),(R u57 Z3118 57)⟩,⟨⟨Z451,Z4117,Z451,Z451⟩,(R u121 Z1277 121),(R u124 Z2261 124),Z3501⟩,⟨(R u110 Z685 110),(R u26 Z1517 26),(R u121 Z2532 121),Z3722⟩,⟨Z859,(R u36 Z1723 36),(R u56 Z2754 56),Z3923⟩⟩,⟨⟨⟨Z264,Z4041,Z264,Z264⟩,Z1126,(R u121 Z2102 121),(R u64 Z3268 64)⟩,⟨⟨(R Z491 u90 90),Z4139,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1366 u28 28),(R u110 Z2359 110),Z3568⟩,⟨(R u71 Z746 71),Z1553,(R Z2589 u122 122),Z3782⟩,⟨Z891,(R u36 Z1773 36),Z2798,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z944,(R u101 Z1892 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1186 56),Z2191,Z3372⟩,⟨(R Z567 u28 28),Z1470,Z2406,Z3619⟩,⟨Z790,Z1589,(R Z2645 u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),Z4090,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1234 u120 120),(R u36 Z2228 36),Z3439⟩,⟨Z631,Z1500,(R Z2486 u128 128),Z3670⟩,⟨(R u1 Z814 1),(R u92 Z1638 92),(R u124 Z2688 124),Z3906⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4009,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1076,Z2052,(R u64 Z3162 64)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),(R Z2271 u100 100),Z3510⟩,⟨(R u7 Z713 7),Z1528,Z2560,Z3753⟩,⟨Z868,(R u36 Z1728 36),(R u56 Z2765 56),Z3927⟩⟩,⟨⟨⟨Z284,Z4045,Z284,Z284⟩,(R u7 Z1135 7),Z2119,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z499,Z4145,Z499,Z499⟩,(R u92 Z1370 92),(R u110 Z2366 110),Z3574⟩,⟨Z758,Z1558,Z2594,Z3789⟩,⟨Z903,(R u36 Z1822 36),(R u56 Z2807 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3973,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,Z2198,Z3385⟩,⟨(R Z572 u28 28),Z1475,Z2414,Z3644⟩,⟨Z796,Z1594,(R u36 Z2650 36),Z3879⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2236,Z3454⟩,⟨(R Z651 u69 69),(R u26 Z1505 26),(R u57 Z2497 57),Z3708⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3910⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4015,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1106,(R u57 Z2067 57),Z3211⟩,⟨⟨(R u26 Z460 26),Z4129,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),Z3519⟩,⟨(R u7 Z722 7),Z1535,(R Z2566 u58 58),Z3760⟩,⟨Z876,Z1732,(R u56 Z2769 56),Z3935⟩⟩,⟨⟨⟨Z292,Z4051,Z292,Z292⟩,(R u7 Z1145 7),(R (R Z2140 u46 46) u58 58),Z3318⟩,⟨⟨Z509,Z4151,Z509,Z509⟩,(R u124 (R u92 Z1427 92) 124),(R u110 Z2370 110),Z3579⟩,⟨Z765,Z1565,Z2618,Z3823⟩,⟨(R Z914 u90 90),(R u36 Z1833 36),Z2843,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u36 Z1842 36),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R u110 Z2148 110),Z3327⟩,⟨⟨Z526,Z4160,Z526,Z526⟩,(R u124 (R u92 Z1439 92) 124),(R u110 Z2375 110),Z3603⟩,⟨Z775,Z1579,Z2626,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z994 u28 28),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z366 71),Z4078,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1202 56),(R Z2220 u123 123),Z3425⟩,⟨Z602,Z1487,Z2430,Z3656⟩,⟨Z801,Z1604,(R u56 (R u36 Z2659 36) 56),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4001,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z444,Z4114,Z444,Z444⟩,(R u57 Z1254 57),(R u124 Z2255 124),Z3477⟩,⟨(R Z678 u46 46),(R u26 Z1512 26),(R u121 Z2523 121),Z3716⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),(R u101 Z2745 101),Z3920⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4037,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1123,(R u121 Z2093 121),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,(R Z1363 u28 28),(R u101 Z2320 101),Z3563⟩,⟨(R u71 Z740 71),Z1546,Z2580,Z3776⟩,⟨(R u26 Z881 26),(R Z1760 u100 100),Z2788,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u71 Z330 71),Z4063,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u110 Z2161 110),Z3335⟩,⟨Z546,Z1461,Z2382,Z3614⟩,⟨Z782,Z1583,(R Z2641 u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1005 92),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2224,Z3434⟩,⟨(R Z620 u5 5),(R Z1497 u125 125),(R Z2457 u46 46),Z3663⟩,⟨Z806,(R Z1627 u28 28),(R u124 Z2675 124),Z3901⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R Z1070 u69 69),(R u56 (R u36 Z2023 36) 56),(R u57 Z3123 57)⟩,⟨⟨(R u26 Z452 26),Z4118,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u121 Z1279 121),Z2262,Z3505⟩,⟨Z699,(R u26 Z1518 26),Z2537,Z3724⟩,⟨Z864,(R u36 Z1724 36),(R u56 Z2755 56),Z3924⟩⟩,⟨⟨⟨Z265,Z4042,Z265,Z265⟩,Z1127,(R u121 Z2106 121),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,Z1367,(R u110 Z2361 110),Z3569⟩,⟨(R u71 Z748 71),Z1554,(R Z2591 u122 122),Z3783⟩,⟨Z894,Z1791,Z2799,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3970,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,(R u101 Z1895 101),(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,(R u56 Z1189 56),Z2193,Z3375⟩,⟨(R Z569 u28 28),Z1471,Z2408,Z3620⟩,⟨Z791,Z1590,(R Z2646 u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u110 (R u101 Z1939 101) 110),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4091,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1235,Z2230,Z3445⟩,⟨Z635,(R u26 Z1501 26),Z2488,Z3675⟩,⟨(R u1 Z817 1),(R u92 Z1644 92),(R (R Z2696 u100 100) u120 120),Z3907⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,Z1098,(R (R Z2058 u100 100) u120 120),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u26 Z456 26),Z4122,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2276,Z3512⟩,⟨(R u7 Z714 7),Z1529,(R Z2562 u58 58),Z3754⟩,⟨(R u26 Z869 26),Z1729,(R u56 Z2766 56),Z3928⟩⟩,⟨⟨⟨Z285,Z4048,Z285,Z285⟩,(R u7 Z1137 7),Z2126,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z500,Z4146,Z500,Z500⟩,(R u92 Z1372 92),(R u110 Z2367 110),Z3575⟩,⟨Z759,Z1559,Z2606,Z3791⟩,⟨Z909,(R u36 Z1827 36),(R u56 Z2811 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1195 56),Z2201,Z3386⟩,⟨(R u92 Z578 92),Z1478,Z2415,Z3651⟩,⟨Z797,Z1595,Z2651,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1038,(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z431 65),Z4099,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 (R u26 Z1245 26) 57),(R u36 Z2238 36),Z3456⟩,⟨Z652,(R u26 Z1506 26),(R u57 Z2499 57),Z3710⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3913⟩⟩,⟨⟨⟨Z178,Z4016,Z178,Z178⟩,Z1107,(R u57 Z2070 57),Z3237⟩,⟨⟨Z467,Z4130,Z467,Z467⟩,Z1341,(R u110 (R u101 Z2307 101) 110),Z3521⟩,⟨(R u7 Z723 7),Z1536,(R Z2567 u58 58),Z3762⟩,⟨Z877,Z1737,Z2771,Z3936⟩⟩,⟨⟨⟨Z293,Z4052,Z293,Z293⟩,(R u7 Z1146 7),(R Z2141 u58 58),Z3319⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u92 Z1428 92),(R u110 Z2371 110),Z3589⟩,⟨Z769,Z1566,Z2619,Z3828⟩,⟨(R Z916 u90 90),(R u36 Z1834 36),Z2847,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u36 Z1843 36),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u110 Z2150 110),Z3328⟩,⟨⟨Z540,Z4161,Z540,Z540⟩,(R u124 (R u92 Z1440 92) 124),(R u110 Z2376 110),Z3609⟩,⟨Z776,Z1580,Z2627,Z3841⟩⟩,⟨⟨⟨Z61,Z3982,Z61,Z61⟩,(R Z995 u28 28),(R Z1931 u46 46),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z367 71),Z4081,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R Z2221 u123 123),Z3427⟩,⟨Z605,Z1490,Z2432,Z3658⟩,⟨Z802,Z1606,(R u56 Z2660 56),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1056,(R u101 (R u71 Z2000 71) 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u26 Z446 26),Z4115,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u121 Z1274 121),Z2256,Z3483⟩,⟨Z680,(R u26 Z1513 26),(R u121 Z2525 121),Z3718⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),(R Z2748 u125 125),Z3921⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,Z1124,(R u121 Z2096 121),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,(R Z1364 u28 28),(R u110 Z2356 110),Z3564⟩,⟨(R u71 Z742 71),(R Z1547 u90 90),Z2583,Z3778⟩,⟨(R u26 Z882 26),(R Z1761 u100 100),Z2796,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u101 Z1889 101),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,(R Z2167 u122 122),Z3337⟩,⟨Z547,Z1468,Z2383,Z3615⟩,⟨Z785,Z1586,(R Z2642 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1011 92),(R u110 (R u101 Z1936 101) 110),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z410,Z4088,Z410,Z410⟩,(R Z1230 u120 120),(R u36 Z2225 36),Z3436⟩,⟨(R Z621 u5 5),(R Z1498 u125 125),(R u110 Z2462 110),Z3665⟩,⟨Z808,(R u92 Z1633 92),Z2677,Z3902⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,(R Z1072 u69 69),(R u56 (R u36 Z2028 36) 56),(R u57 Z3124 57)⟩,⟨⟨Z453,Z4119,Z453,Z453⟩,(R u121 Z1280 121),(R u124 Z2265 124),Z3508⟩,⟨(R u7 Z707 7),(R u26 Z1519 26),Z2541,Z3733⟩,⟨Z865,(R u36 Z1726 36),Z2760,Z3925⟩⟩,⟨⟨⟨Z267,Z4043,Z267,Z267⟩,Z1128,Z2112,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z496,Z4141,Z496,Z496⟩,(R u92 Z1368 92),(R u110 Z2362 110),Z3570⟩,⟨(R u71 Z749 71),Z1555,(R Z2592 u122 122),Z3784⟩,⟨Z897,(R Z1813 u100 100),(R Z2802 u120 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3971,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,(R u101 Z1896 101),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R u7 Z335 7),Z4069,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1191 56),Z2194,Z3382⟩,⟨(R Z570 u28 28),Z1472,Z2409,Z3635⟩,⟨Z794,Z1591,Z2647,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u110 (R u101 Z1940 101) 110),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1239 26) 57),(R u36 Z2232 36),Z3446⟩,⟨Z637,Z1502,(R u57 Z2490 57),Z3679⟩,⟨(R u1 Z823 1),(R Z1656 u128 128),Z2700,Z3908⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4011,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1102,(R (R Z2060 u100 100) u120 120),(R u110 Z3204 110)⟩,⟨⟨(R u26 Z457 26),Z4123,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u37 Z2291 37),Z3514⟩,⟨(R u7 Z716 7),Z1530,(R Z2563 u58 58),Z3756⟩,⟨(R u26 Z873 26),Z1730,(R u56 Z2767 56),Z3929⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R u7 Z1141 7),Z2132,(R u64 Z3280 64)⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,(R u92 Z1373 92),(R u110 Z2368 110),Z3577⟩,⟨Z761,Z1560,Z2615,Z3792⟩,⟨(R Z911 u90 90),(R u36 Z1828 36),(R u56 Z2813 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z344 7),Z4073,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1197 56),Z2207,Z3388⟩,⟨(R u92 Z588 92),Z1479,Z2418,Z3652⟩,⟨Z798,Z1597,(R u56 (R u36 Z2653 36) 56),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3997,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z440,Z4100,Z440,Z440⟩,(R u57 Z1248 57),(R u36 Z2241 36),Z3458⟩,⟨Z653,(R u26 Z1507 26),(R u57 Z2503 57),Z3712⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3914⟩⟩,⟨⟨⟨Z179,Z4034,Z179,Z179⟩,Z1109,(R u57 Z2074 57),Z3257⟩,⟨⟨Z470,Z4131,Z470,Z470⟩,Z1358,(R u110 (R u101 Z2311 101) 110),Z3524⟩,⟨(R u7 Z725 7),Z1540,Z2570,Z3763⟩,⟨(R u26 Z878 26),Z1755,Z2772,Z3937⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),(R (R Z2142 u46 46) u58 58),Z3321⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,(R u124 (R u92 Z1429 92) 124),(R u110 Z2372 110),Z3591⟩,⟨Z770,Z1571,Z2620,Z3829⟩,⟨Z917,(R u36 Z1839 36),Z2850,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u36 Z1844 36),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z327 71),Z4059,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R u110 Z2154 110),Z3333⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,(R u92 (R Z1441 u90 90) 92),(R u110 Z2377 110),Z3610⟩,⟨Z777,Z1581,Z2630,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z996 u28 28),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R Z2222 u123 123),Z3432⟩,⟨Z609,(R Z1495 u125 125),Z2435,Z3660⟩,⟨Z803,(R u64 Z1610 64),(R u36 Z2663 36),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,Z2011,(R u57 Z3112 57)⟩,⟨⟨(R u26 Z450 26),Z4116,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u121 Z1276 121),(R u124 Z2259 124),Z3500⟩,⟨(R u110 Z682 110),Z1514,(R u121 Z2529 121),Z3721⟩,⟨(R u65 Z854 65),Z1712,Z2753,Z3922⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1125,(R u121 Z2100 121),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R Z487 u90 90),Z4138,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1365 u28 28),(R u110 Z2358 110),Z3566⟩,⟨(R u71 Z745 71),(R Z1549 u90 90),(R Z2588 u122 122),Z3780⟩,⟨(R u26 Z884 26),Z1765,Z2797,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u101 Z1891 101),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,Z2170,Z3339⟩,⟨Z548,Z1469,Z2389,Z3616⟩,⟨Z787,Z1588,(R Z2644 u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1014 92),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),Z4089,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1233 u120 120),Z2227,Z3437⟩,⟨Z628,(R Z1499 u125 125),(R u110 Z2465 110),Z3668⟩,⟨Z811,(R u92 Z1637 92),(R u124 Z2682 124),Z3905⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4008,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1075 u69 69),(R u36 Z2029 36),Z3158⟩,⟨⟨(R u26 Z454 26),Z4120,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1282 u90 90),(R u124 Z2268 124),Z3509⟩,⟨(R u7 Z710 7),Z1524,Z2551,Z3741⟩,⟨(R u26 Z866 26),(R u36 Z1727 36),(R u56 Z2764 56),Z3926⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1129,Z2117,(R u64 Z3274 64)⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,(R u92 Z1369 92),(R u110 Z2365 110),Z3572⟩,⟨(R u71 Z751 71),Z1556,(R Z2593 u122 122),Z3786⟩,⟨Z902,(R Z1814 u100 100),Z2806,Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3972,Z35,Z35⟩,Z964,(R u101 Z1898 101),(R u56 Z2882 56)⟩,⟨⟨(R u7 Z338 7),Z4070,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,Z2195,Z3384⟩,⟨(R Z571 u28 28),Z1474,Z2411,Z3641⟩,⟨Z795,Z1592,(R u56 Z2648 56),Z3877⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,Z1028,(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z427 65),Z4093,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 (R u26 Z1242 26) 57),(R u36 Z2234 36),Z3451⟩,⟨(R Z647 u69 69),Z1503,(R u57 Z2493 57),Z3707⟩,⟨Z833,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3909⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4012,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1103,Z2064,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4128,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R u26 Z1313 26) u58 58),(R Z2299 u46 46),Z3515⟩,⟨(R u7 Z719 7),Z1534,(R Z2565 u58 58),Z3759⟩,⟨(R u26 Z875 26),Z1731,(R u56 Z2768 56),Z3930⟩⟩,⟨⟨⟨Z290,Z4050,Z290,Z290⟩,(R u7 Z1143 7),(R (R Z2138 u46 46) u58 58),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,(R Z1393 u123 123),(R u110 Z2369 110),Z3578⟩,⟨Z764,Z1564,Z2616,Z3820⟩,⟨(R Z912 u90 90),(R u36 Z1831 36),Z2832,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,Z977,(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1200 56),(R Z2217 u123 123),Z3390⟩,⟨Z594,Z1484,Z2420,Z3653⟩,⟨Z799,Z1598,(R u56 Z2654 56),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3998,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z441,Z4101,Z441,Z441⟩,(R u57 Z1251 57),Z2250,Z3469⟩,⟨Z654,Z1508,(R u121 Z2516 121),Z3713⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z3917⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4035,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1115,(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1361,(R u101 Z2313 101),Z3530⟩,⟨(R u71 Z736 71),Z1541,Z2577,Z3764⟩,⟨(R u26 Z879 26),Z1758,Z2784,Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R (R Z2143 u46 46) u58 58),Z3322⟩,⟨⟨Z519,Z4156,Z519,Z519⟩,(R u124 (R u92 Z1430 92) 124),(R u110 Z2373 110),Z3593⟩,⟨Z771,Z1572,Z2621,Z3830⟩,⟨Z919,(R u36 Z1840 36),(R Z2855 u120 120),Z3958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
