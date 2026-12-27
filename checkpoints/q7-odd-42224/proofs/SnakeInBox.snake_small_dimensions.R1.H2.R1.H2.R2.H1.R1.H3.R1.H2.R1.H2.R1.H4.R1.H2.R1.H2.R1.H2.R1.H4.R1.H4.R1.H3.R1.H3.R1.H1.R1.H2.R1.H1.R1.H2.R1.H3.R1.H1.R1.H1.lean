import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2449994 : Store4 := (node (node (node (node (node (lf 286725) (lf 35738356260897) (lf 3326211) (lf 286725)) (node (lf 1677893651) (lf 132506252353681) (lf 139648446742556) (lf 1677893651)) (node (lf 53328528777241) (lf 9445746397716005191888) (lf 53328528777241) (lf 53328528777241)) (node (lf 1450033) (lf 17047617775) (lf 1450033) (lf 1450033))) (node (node (lf 13221798021) (lf 112163609419908) (lf 3178789) (lf 13221798021)) (node (lf 10256777044239291965458) (lf 119311441666201) (lf 117661166649416) (lf 10256777044239291965458)) (node (lf 106113677893777) (lf 130857454854342) (lf 106113677893777) (lf 106113677893777)) (node (lf 16174686353) (lf 1007715) (lf 16174686353) (lf 16174686353))) (node (node (lf 92919001391241) (lf 110514274869385) (lf 3260743) (lf 92919001391241)) (node (lf 1286291) (lf 12839366271999406604316) (lf 1286291) (lf 1286291)) (node (lf 1368103) (lf 16175145191) (lf 1368103) (lf 1368103)) (node (lf 34638307680279) (lf 7986667575) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 1294480) (lf 14832738501) (lf 3244399) (lf 1294480)) (node (lf 4228112407) (lf 140202833862871) (lf 4228112407) (lf 4228112407)) (node (lf 468400752277372936) (lf 16175177933) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 105565532782744) (lf 572022031244836926) (lf 105565532782744) (lf 105565532782744)))) (node (node (node (lf 1089541) (lf 35738289143840) (lf 3326217) (lf 1089541)) (node (lf 1946329093) (lf 47834326425623) (lf 117659019165736) (lf 1946329093)) (node (lf 35736342700049) (lf 6913024035) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416572945) (lf 62129722695729) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 40133852209157) (lf 179227241021511) (lf 3178801) (lf 40133852209157)) (node (lf 118209782145171) (lf 6376104027) (lf 1835104) (lf 118209782145171)) (node (lf 123708011454617) (lf 130857387475110) (lf 123708011454617) (lf 123708011454617)) (node (lf 132504104607889) (lf 811059) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 9731940485) (lf 8560262142083443769480) (lf 3260747) (lf 9731940485)) (node (lf 1794195) (lf 121510666272924) (lf 1794195) (lf 1794195)) (node (lf 56628540137507) (lf 128108608430249) (lf 56628540137507) (lf 56628540137507)) (node (lf 531454995955236886) (lf 8523833435) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 5435957257) (lf 1712209) (lf 3187075) (lf 5435957257)) (node (lf 1319071) (lf 140202699579551) (lf 1319071) (lf 1319071)) (node (lf 8560081976655523119240) (lf 62129856929895) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 499741) (lf 17114710238) (lf 499741) (lf 499741)))) (node (node (node (lf 2483200005) (lf 140750441873568) (lf 3260687) (lf 2483200005)) (node (lf 83572884127876) (lf 531472590289027094) (lf 1490998) (lf 83572884127876)) (node (lf 87045020344130017658339344) (lf 61029942616135) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11215908654132681310224) (lf 508967238280806448) (lf 11215908654132681310224) (lf 11215908654132681310224))) (node (node (lf 40134926016521) (lf 15436792007) (lf 3326271) (lf 40134926016521)) (node (lf 13745439023113) (lf 1810651) (lf 126458199326806) (lf 13745439023113)) (node (lf 1351717) (lf 62129454243881) (lf 1351717) (lf 1351717)) (node (lf 3691405347) (lf 974951) (lf 3691405347) (lf 3691405347))) (node (node (lf 112710479093893) (lf 1786060) (lf 3342673) (lf 112710479093893)) (node (lf 51131384602653) (lf 69825498701911) (lf 51131384602653) (lf 51131384602653)) (node (lf 127005875314855) (lf 132506789159081) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352037526) (lf 7248511036) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11879456905) (lf 53331750363153) (lf 100065759117336) (lf 11879456905)) (node (lf 1318945) (lf 53332555735073) (lf 1318945) (lf 1318945)) (node (lf 1941669) (lf 69826572574767) (lf 1941669) (lf 1941669)) (node (lf 69823350956079) (lf 141303419248833) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 11074084997) (lf 178125984538628) (lf 3277079) (lf 11074084997)) (node (lf 47830836387863) (lf 118761685827734) (lf 1572928) (lf 47830836387863)) (node (lf 106113677910169) (lf 4353927054535982596134) (lf 106113677910169) (lf 106113677910169)) (node (lf 11879653521) (lf 9445818463007429755056) (lf 11879653521) (lf 11879653521))) (node (node (lf 92918464454789) (lf 468418346611163204) (lf 3227973) (lf 92918464454789)) (node (lf 17593863946248) (lf 6241869853) (lf 139654083887216) (lf 17593863946248)) (node (lf 11342749829) (lf 7584161865) (lf 11342749829) (lf 11342749829)) (node (lf 4026941460) (lf 8523800663) (lf 4026941460) (lf 4026941460))) (node (node (lf 253969) (lf 7315497029) (lf 3318163) (lf 253969)) (node (lf 990879889489035404) (lf 69825364418591) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1384489) (lf 1941613) (lf 1384489) (lf 1384489)) (node (lf 106115288719513) (lf 572024230805094494) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 5570207763) (lf 123709085556937) (lf 123155503644696) (lf 5570207763)) (node (lf 53328528793625) (lf 53332622835744) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449485359) (lf 13503584177088541573166) (lf 7449485359) (lf 7449485359)) (node (lf 11732696719620923834398) (lf 3227907) (lf 11732696719620923834398) (lf 11732696719620923834398))))) (node (node (node (node (lf 141839281831940) (lf 35738356162593) (lf 3350935) (lf 141839281831940)) (node (lf 1946329107) (lf 6107619411) (lf 100066832859176) (lf 1946329107)) (node (lf 35736342732817) (lf 9445746397715736690848) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737416622121) (lf 1974385) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 7231862348606289805445) (lf 1630279) (lf 3227941) (lf 7231862348606289805445)) (node (lf 100615582834835) (lf 123709622395033) (lf 126457259802696) (lf 100615582834835)) (node (lf 123705863938193) (lf 130857454854310) (lf 123705863938193) (lf 123705863938193)) (node (lf 106114751733905) (lf 1007699) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 110511187435657) (lf 8560262142083443769540) (lf 3342663) (lf 110511187435657)) (node (lf 1794205) (lf 123709890977949) (lf 1794205) (lf 1794205)) (node (lf 30239321546787) (lf 15638257865) (lf 30239321546787) (lf 30239321546787)) (node (lf 34638307581975) (lf 1040507) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 1187857) (lf 13758931085) (lf 3285391) (lf 1187857)) (node (lf 6375596055) (lf 123710025162911) (lf 6375596055) (lf 6375596055)) (node (lf 468400752277356552) (lf 1974509) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4362575901) (lf 140754603065566) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 1409359877) (lf 35738154827808) (lf 3162383) (lf 1409359877)) (node (lf 10182728842672787832836) (lf 52232641372183) (lf 126455112319016) (lf 10182728842672787832836)) (node (lf 53328528744465) (lf 1594332549051342882) (lf 53328528744465) (lf 53328528744465)) (node (lf 62126769446953) (lf 62129722499121) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 40134925950981) (lf 179227241136199) (lf 3309873) (lf 40134925950981)) (node (lf 118209782210711) (lf 6241869907) (lf 1884262) (lf 118209782210711)) (node (lf 123708011454609) (lf 1908841) (lf 123708011454609) (lf 123708011454609)) (node (lf 450611) (lf 679987) (lf 450611) (lf 450611))) (node (node (lf 10537279629) (lf 745549) (lf 3293515) (lf 10537279629)) (node (lf 119857371906194) (lf 1826911) (lf 119857371906194) (lf 119857371906194)) (node (lf 56628540203047) (lf 16175145161) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352037526) (lf 8188166236) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 3288604689) (lf 53331750395977) (lf 3219847) (lf 3288604689)) (node (lf 10805829783) (lf 1008928926708973726) (lf 10805829783) (lf 10805829783)) (node (lf 8560118005452542083208) (lf 69826572574827) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356211759) (lf 141304358904033) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 4630683653) (lf 140750441808032) (lf 3326223) (lf 4630683653)) (node (lf 1237015) (lf 531476438915268630) (lf 117659958689846) (lf 1237015)) (node (lf 87046201075363972919820304) (lf 61029808365639) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11216124826914795094032) (lf 508967238012370992) (lf 11216124826914795094032) (lf 11216124826914795094032))) (node (node (lf 40134926082057) (lf 1646665) (lf 3350935) (lf 40134926082057)) (node (lf 18143619751945) (lf 1827035) (lf 131955757547606) (lf 18143619751945)) (node (lf 2751766563) (lf 7047274569) (lf 2751766563) (lf 2751766563)) (node (lf 3691405331) (lf 974935) (lf 3691405331) (lf 3691405331))) (node (node (lf 13758472325) (lf 1679437) (lf 3277149) (lf 13758472325)) (node (lf 10805813397) (lf 53332690001951) (lf 10805813397) (lf 10805813397)) (node (lf 12215189671) (lf 1080992019110232232) (lf 12215189671) (lf 12215189671)) (node (lf 101167352037526) (lf 2089087) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14027202705) (lf 62128917192721) (lf 109961363914776) (lf 14027202705)) (node (lf 35736342749213) (lf 53332622934096) (lf 35736342749213) (lf 35736342749213)) (node (lf 129754184581260) (lf 69826438324327) (lf 129754184581260) (lf 129754184581260)) (node (lf 69823350956063) (lf 141304291786976) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 13221568645) (lf 13758963909) (lf 3178785) (lf 13221568645)) (node (lf 47832447000599) (lf 122060220711062) (lf 117660629778496) (lf 47832447000599)) (node (lf 123708011454623) (lf 4353900032388126785574) (lf 123708011454623) (lf 123708011454623)) (node (lf 16174686377) (lf 1007735) (lf 16174686377) (lf 16174686377))) (node (node (lf 92919001325701) (lf 468414498119122952) (lf 3342661) (lf 92919001325701)) (node (lf 17593863929864) (lf 6510321741) (lf 17593863929864) (lf 17593863929864)) (node (lf 1384613) (lf 7584161833) (lf 1384613) (lf 1384613)) (node (lf 3355738132) (lf 8523800631) (lf 3355738132) (lf 3355738132))) (node (node (lf 385041) (lf 7315628109) (lf 3309923) (lf 385041)) (node (lf 2214846487) (lf 12913153249393756520478) (lf 2214846487) (lf 2214846487)) (node (lf 26940786647049) (lf 7584194667) (lf 26940786647049) (lf 26940786647049)) (node (lf 101717107875993) (lf 572024230805094462) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1220755) (lf 132506252353741) (lf 131951596797976) (lf 1220755)) (node (lf 53330676293663) (lf 53332488618016) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243495) (lf 13503584176538450182190) (lf 4228243495) (lf 4228243495)) (node (lf 11732696719070564040734) (lf 3252619) (lf 11732696719070564040734) (lf 11732696719070564040734))))) (node (node (node (node (lf 1204357) (lf 35738221944865) (lf 3178761) (lf 1204357)) (node (lf 1946361877) (lf 5839151123) (lf 109962437656616) (lf 1946361877)) (node (lf 53328528777233) (lf 9445746396616225063072) (lf 53328528777233) (lf 53328528777233)) (node (lf 62125695688745) (lf 62129856946257) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 1122313) (lf 56630687899719) (lf 3211559) (lf 1122313)) (node (lf 100615985504407) (lf 123159866572952) (lf 131954818023496) (lf 100615985504407)) (node (lf 123708011454621) (lf 1071984270166769830) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607913) (lf 1007667) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 110512261243017) (lf 8560226109437932765320) (lf 3195211) (lf 110512261243017)) (node (lf 1302675) (lf 123709890863261) (lf 1302675) (lf 1302675)) (node (lf 30239724216359) (lf 15638257833) (lf 30239724216359) (lf 30239724216359)) (node (lf 531458844581576742) (lf 1007723) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 2214731785) (lf 15906611405) (lf 3309935) (lf 2214731785)) (node (lf 6375858207) (lf 140202833862815) (lf 6375858207) (lf 6375858207)) (node (lf 6789194545579406164104) (lf 1941709) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 532541) (lf 17181958382) (lf 532541) (lf 532541)))) (node (node (node (lf 2483101701) (lf 106115221553312) (lf 3211535) (lf 2483101701)) (node (lf 86321931657363) (lf 531476438915366982) (lf 131952670539816) (lf 86321931657363)) (node (lf 53330676293657) (lf 129757942939812) (lf 53330676293657) (lf 53330676293657)) (node (lf 62125695639569) (lf 508967238281003088) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 22541666230281) (lf 127008023060679) (lf 3211583) (lf 22541666230281)) (node (lf 1253401) (lf 549490837760467026) (lf 1966192) (lf 1253401)) (node (lf 2617548835) (lf 7584161895) (lf 2617548835) (lf 2617548835)) (node (lf 417827) (lf 549504032302579762) (lf 417827) (lf 417827))) (node (node (lf 13758505101) (lf 181426532859980) (lf 3178833) (lf 13758505101)) (node (lf 1286173) (lf 53332690034775) (lf 1286173) (lf 1286173)) (node (lf 10846928735012546469922) (lf 16175145129) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12349530278) (lf 8188166204) (lf 12349530278) (lf 12349530278))) (node (node (lf 5436088337) (lf 62127843418185) (lf 85772107743256) (lf 5436088337)) (node (lf 1302679) (lf 1843297) (lf 1302679) (lf 1302679)) (node (lf 8560118009301034107016) (lf 69826572574823) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356211743) (lf 141304358904001) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 4630814725) (lf 1153027619828400288) (lf 3178773) (lf 4630814725)) (node (lf 30238247673875) (lf 999917878962077846) (lf 126456051843126) (lf 30238247673875)) (node (lf 106113677910173) (lf 61029808136231) (lf 106113677910173) (lf 106113677910173)) (node (lf 11216124835161333678096) (lf 508966138500743216) (lf 11216124835161333678096) (lf 11216124835161333678096))) (node (node (lf 9740205143287027277828) (lf 44535120453641) (lf 3178821) (lf 9740205143287027277828)) (node (lf 17593863946260) (lf 1810525) (lf 126458870415456) (lf 17593863946260)) (node (lf 2751766533) (lf 7047274537) (lf 2751766533) (lf 2751766533)) (node (lf 4093943829) (lf 974903) (lf 4093943829) (lf 4093943829))) (node (node (lf 13758603405) (lf 6241787981) (lf 3244383) (lf 13758603405)) (node (lf 14832378013) (lf 69825498701855) (lf 14832378013) (lf 14832378013)) (node (lf 15436415143) (lf 7449976939) (lf 15436415143) (lf 15436415143)) (node (lf 12282282134) (lf 69827243663423) (lf 12282282134) (lf 12282282134))) (node (node (lf 7674638256168252833928) (lf 12396644407632368042000) (lf 1245208) (lf 7674638256168252833928)) (node (lf 53328528793629) (lf 53332622934048) (lf 53328528793629) (lf 53328528793629)) (node (lf 3288719399) (lf 69826438291503) (lf 3288719399) (lf 3288719399)) (node (lf 69823216672815) (lf 3162371) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 13221601413) (lf 13490495621) (lf 3211553) (lf 13221601413)) (node (lf 47832446984211) (lf 123709622509769) (lf 139650862661696) (lf 47832446984211)) (node (lf 88521223381137) (lf 4353927054535982366758) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953460881) (lf 974947) (lf 12953460881) (lf 12953460881))) (node (node (lf 110511187370117) (lf 468418346611163144) (lf 3211591) (lf 110511187370117)) (node (lf 7969714099905612644488) (lf 6510321693) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11342749829) (lf 62129453998121) (lf 11342749829) (lf 11342749829)) (node (lf 4026826772) (lf 7986798679) (lf 4026826772) (lf 4026826772))) (node (node (lf 148437157003280) (lf 14832771277) (lf 3309933) (lf 148437157003280)) (node (lf 4228128799) (lf 12913288357382577635358) (lf 4228128799) (lf 4228128799)) (node (lf 468400752277372964) (lf 7584194637) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 106115288604825) (lf 572024230804963390) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1237139) (lf 132506252353737) (lf 1277980) (lf 1237139)) (node (lf 18143888220177) (lf 141302345490641) (lf 18143888220177) (lf 18143888220177)) (node (lf 7449468967) (lf 140203907735783) (lf 7449468967) (lf 7449468967)) (node (lf 1581121) (lf 3260675) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1196164) (lf 35738289143856) (lf 3227913) (lf 1196164)) (node (lf 1677893637) (lf 1761367) (lf 1376296) (lf 1677893637)) (node (lf 53330676293661) (lf 7181492323) (lf 53330676293661) (lf 53330676293661)) (node (lf 62126769446959) (lf 62129856946225) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 22541666164741) (lf 179226167279687) (lf 3227943) (lf 22541666164741)) (node (lf 118209782161559) (lf 1794139) (lf 1753174) (lf 118209782161559)) (node (lf 106113677861009) (lf 127558852591782) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030800529) (lf 811091) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 86321394720901) (lf 8560262138234951729288) (lf 3244363) (lf 86321394720901)) (node (lf 1794207) (lf 123160135155916) (lf 1794207) (lf 1794207)) (node (lf 56628540153895) (lf 132506789404873) (lf 56628540153895) (lf 56628540153895)) (node (lf 531458844581576726) (lf 1007707) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 3288473609) (lf 8707854109071898083468) (lf 3252619) (lf 3288473609)) (node (lf 423372451981025302) (lf 140202699612375) (lf 423372451981025302) (lf 423372451981025302)) (node (lf 8560118009301034123428) (lf 1957999) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362575901) (lf 17181958366) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 4630585349) (lf 140750441873584) (lf 3244303) (lf 4630585349)) (node (lf 86321931657349) (lf 531476438915366934) (lf 109963377180726) (lf 86321931657349)) (node (lf 53330676293649) (lf 1892455) (lf 53330676293649) (lf 53330676293649)) (node (lf 62126769446929) (lf 508967238281003056) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 40133852274697) (lf 14362935495) (lf 3277119) (lf 40133852274697)) (node (lf 18143619768341) (lf 14967087323) (lf 2080894) (lf 18143619768341)) (node (lf 6644080675) (lf 62129454243913) (lf 6644080675) (lf 6644080675)) (node (lf 417811) (lf 1040503) (lf 417811) (lf 417811))) (node (node (lf 10537246853) (lf 1794253) (lf 3244369) (lf 10537246853)) (node (lf 51129505521685) (lf 69825498701915) (lf 51129505521685) (lf 51129505521685)) (node (lf 10847144912193109418018) (lf 15638012073) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12349530262) (lf 8188035132) (lf 12349530262) (lf 12349530262))) (node (node (lf 5436219409) (lf 62128917192777) (lf 92369177608216) (lf 5436219409)) (node (lf 1826975) (lf 53332689952801) (lf 1826975) (lf 1826975)) (node (lf 1450149) (lf 62129856897071) (lf 1450149) (lf 1450149)) (node (lf 69823350956087) (lf 141304358772929) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 10000343173) (lf 1613893) (lf 3211543) (lf 10000343173)) (node (lf 30238650343447) (lf 122060287959190) (lf 139650191573046) (lf 30238650343447)) (node (lf 123705863954589) (lf 4353927054535982596166) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953460905) (lf 8892402629997261095088) (lf 12953460905) (lf 12953460905))) (node (node (lf 9740205152083120300036) (lf 57729259986953) (lf 3195205) (lf 9740205152083120300036)) (node (lf 13745371906056) (lf 6510321755) (lf 139653412798566) (lf 13745371906056)) (node (lf 1315073083908046852) (lf 57731273269289) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 4026941476) (lf 8523800679) (lf 4026941476) (lf 4026941476))) (node (node (lf 918820095555379332) (lf 7315529805) (lf 3277151) (lf 918820095555379332)) (node (lf 14832345237) (lf 69825364451415) (lf 14832345237) (lf 14832345237)) (node (lf 15436529831) (lf 7315742819) (lf 15436529831) (lf 15436529831)) (node (lf 106115288719529) (lf 69826438225983) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1543675923) (lf 12396716465226405969936) (lf 117657945423896) (lf 1543675923)) (node (lf 35736342749209) (lf 436900847076114464) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228259887) (lf 13503521126143666995246) (lf 4228259887) (lf 4228259887)) (node (lf 69823216672799) (lf 3195139) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 11074183301) (lf 13758931077) (lf 3326241) (lf 11074183301)) (node (lf 10256777031044749778962) (lf 123709622509721) (lf 1638472) (lf 10256777031044749778962)) (node (lf 106113677893785) (lf 4353927053985891008550) (lf 106113677893785) (lf 106113677893785)) (node (lf 16174817457) (lf 974899) (lf 16174817457) (lf 16174817457))) (node (node (lf 110512261111941) (lf 468418346611146760) (lf 3227975) (lf 110512261111941)) (node (lf 1302685) (lf 6241755165) (lf 1302685) (lf 1302685)) (node (lf 1351813) (lf 7047028777) (lf 1351813) (lf 1351813)) (node (lf 1499191) (lf 7986798647) (lf 1499191) (lf 1499191))) (node (node (lf 1302673) (lf 15906513101) (lf 3211631) (lf 1302673)) (node (lf 6375612447) (lf 140202833862875) (lf 6375612447) (lf 6375612447)) (node (lf 468396903785332744) (lf 1639371844329750604) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 101717040758936) (lf 572024230268092478) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 1220629) (lf 132505178546321) (lf 126454307012636) (lf 1220629)) (node (lf 35736342732825) (lf 141302345490593) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449600047) (lf 16108085478) (lf 7449600047) (lf 7449600047)) (node (lf 35738356260913) (lf 3285391) (lf 35738356260913) (lf 35738356260913))))))
set_option maxRecDepth 524288 in
private def p2449994 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe21a4c34909cd15fe1a283268ab302ac030427184e20be2122c3c307b107462bf8290807f00fc10e8244834705440e840ed839e15640d180ed00c117be1db81f106ea0f6a2f6c03f027b04f40b645eb8786156a2f4c44d04ed15662eb820c82d70f0c15e855882cf059c038816a8bcf021423a45e5827a001a2f1c1e50bc3062c10345df857a07a404285388b770ae42dd44ed83b613b22eec17705f60bd403780e507f9176e21383fc8bb3020c0dc45d782420454030415382a6141a2eac363027613bc2e9c1730ba3007413182208b9f0d0429645cd85c20fac1f145cb80d2019417c45c98afe0a322e3c1ab036d118e09681b6885307ac0f6805d0852118c15b82bb0b5e064a231c05d08520f3c1e883c703260d7423145c5813602e406e851a8b87042c05c45c1828a050c1fd45bf877e026c11281c907560a422bec57d017116f615b85bb878e0f3a2dcc3cf079a096c2dbc2b7088d16d60c4810f041516ce0de81b7010e11622d8c40d07fa059422c80810371169e16b83b906da0f62198c3310b4d16b61ad85ac8b5f061c23184e30b5b0f141e645ab86e20dac271455d837a15740dc4101820213622d4c1410639169e1b783928b4b0cbc112823c8b470ad41e745a184de0be22cfc1e304111676112831c8b37009411e429581260a522ccc3a7062d165e1e483d88a1f02142874595844a0c5a2c9c26f067a0e4a2c8c1ed01f60822001c1c9038a000c0708419013d163e0b2843d044d069e0d380608b1b0e941ed458b84d20e5a0d8c1b1036605922c4c14702c1161e1dc82d107b1161610d82508b070674267458181b6038c17a437782f20dda2bfc3a7063515f60e1816088bb060c0f8820686bf0d7c126845c8af701ac05d4579831215de084820a889303e404b80b885831124160457586ba0f2a2b9c0b102bd065621481948ae304241fe456f809e008a2b6c181042515ae0c58569821a082a2b3c0e10169041608282fa8acb057400681608ac70614019826f02c205f41c94163804e00540b1441b81ba037c1ee41138836044a2b0c36d076e0f622afc1f103e60ff22adc3b70ab515361fe84370451151e016810b017513de019833d02c511ae019850888d3115c16d4467882608aa231c18706b6138a052c1d9041a130c05281ce88b7065c2a34459835a06bc1fc444b87a20f3415c82bf078a111a21fc1ab038d10ce064800680af007402b440188661002218c4330861107e219841e881310cc204424d88b20932001c4630005109e23384268847119c211443788ce10fa207c46b09ed05962358164881711ac21b405d88d20172185c45b06150936225824c80bb102c02e43fd881e0172001c3fd0005100620080028a87062c2a644b783b612da25ec3bf097913be1a2854281af0d34277407b81ae01ea208c41100b915760d781ad026a0fe21fbc09b039105961fb8002807300e40b2455b86da0f6a22fc14702bd108616583e887eb000c09b83f508d21082222c1a100c109fe04981410391010e021827e86ef09341bb844508d6117a055c0ab039d15660f483ce8aaf0f0c1e5455586c60c322a9c2d905ae138a20dc41b00b9154602e81110837102c234841a8a9f0d8c2a1454d830a063420ac1f9082a0172208c4630821152e139818d0725125e1d784968a9306ac26944d787660ed4249427f84fe135a2a3c1dd041915160d581c485930334164454382760c32282c0a7052d12de28281ce84c30ebc25b424384c2097412141d38126074a251c3ef09e9122e251833f0666122a251c4a3090915060d180608a7f010403a453d84de0e5229dc3c3079d08560d282148a7313e40dc42cd85060b34146453787860f7229ac4f30a6713ec08e80d88a6311a41fa80028873119c21c452f813602da203c467080d14b61be83208a570af41e7452983ca1272293c1ab03911496138823c8a470c1c18484c68a4308b4190451f812e02541fd451d84de08fa28dc09b0782071a261c19d00c106460c884c300b91036206805c8a3305440e64517820e082a28ac26f05f5144e05481d0892f0ed424b4447888e093214cc0a70531144605381ce8a1f0404286c033017512de1d884b688a7029c0ed81ce8893114c1ffc24d07fe1122285c05502e5142619e826f0479141e1168343064d134e1df84d289e30ee41e184f0885f03b4065407b80f60ac406541fb80ba07ec20ac41108c610ba045c00301160fd423484148a0b0294030450383de081a0d4c1a900c113a605384e88a0308c41a4822e89ff0acc1f444fd87860f321f0c23b00d208e21efc3e107360f7a27dc04b09e513e61d283ce853708b414d44f7888a093227ac2e107cd13ce05f806089e30b441ee44ef833604ec0b644ed82a205aa275c37d07c91106231844089d308b414c44e7845a0c9a272c13b069e05a2271c05d049a1034235844489c30d1419144df81fe082a26ec1470631128e19a84a289b70efc18c83a90391104e221840380ba100c20944d9857a0bd226bc04b00e913560cf821289a7051c0e244c1877e1302268c10d0411133e0258172899b041c10443fb800601741fb846b08190fe600183fb07f1132e0d581b8899306ac0dd44c7800609341fc8467088d131602e81930987102c23484288983051c18c83a9038912fe1e0809b052112f60a5836f063112ee14783ab038d) (ReplayFast.packedGroup 6 0x10fa29ac3b3044a0ccc18d453381ba184203cc079075914b61b083988a4f111c1e385b88a0b0cb418c45018186094227ac0dd0acd08de18f8319046e089a276c0bf00c201ec29944d784aa17a417c40ed89fa14ec12d82a901d90dc60f2837088370d5418bc307062d0dc62d385630102157214cc283051d07560a881d4852b036c20d83a5038d093e1b88145053105d60da8174800b093c002421f877e0a5202fc1e3043d001602f800486030ef41804263876e098a197c3bd065d12c601c8526887f00e421f44a38072151224bc3a5037112560d781b888ff0cec0b0447b871e0e4c12b827488f3063c081c103041511de07f859e824f0c3c093410981ee0422236c0f70ae11176019816088a30f0c1ed4109821210320aac13f02a90f561b183988793095c17d439f82f60c621cdc40908a10dde2e580b88693019c00685b082eb004421f8077040e08242a2806b02ea17e210fc20b0156087a180c337044a1722152c21d0619098e1b68262852b051c19a831d09b6088c14a42998b1a07120d0c565006900f601e81a0845b01ac1164297875a0f5418c41a1843a04fc0d0426386320e842b04261868a17942764247844a127a11dc04503b60d3c123821d000e08e605181ce83470ccc11285f7034502ce070828e815702ac059422d80de0be210fc18907f9043e187810e83970594212814c83470a341d381cb063505561b1844502e5049e0aa81cc81f7078c05580b308ba03ea087c15503a903ee05e820b041206242af40bd81e6040c1fe40b38ac602a2055c1af0bb102a61e481b6814f0ad4047c0d500f7023404780068047087c0114039807208ea023c11908b500e61da8491008e00e4093807a808f011c243403981660ecc23b83b3008e12240a881db029e028c0038039096d011e1da849100f6011c2fa860c808f02cc053860d008e0a7c23a404789320794023839b073e12a40dc807f0c0a0f3c23e82b50a69011e30680a702b2184c05981e108f20a94023822d0a5a11ea053c3b500f6029c24886130c1a0b8428240a7893201ec30983b507660ec41cd839f0c1a124425480a70662098c14c8297093e088c174833f015212b41be8341036e0f3409883590aaa111410b839704d208e2054c18b0372082c03f80f101f6043c2f08593017a05fc01284670a1101ee0598474808f02cc1da8471076611dc0c5833b097611b40e781cd015602a40a0815d02c201840038131004a011c061825106ca087c285802300e601ec1334127814e053a021c04309e50466093811900c10686047856e823b07ac0c382068087068408e8042829f076c0d140ed86aa0dda059c0ed016609841f7814f09ea102a0a7c14f0166098407684a30602135a130c0b3029e125c1808260816702cc11dc3b1095502ce25883310c2612640a781510c1a0d2423f837d029e05442bf8223095a053c1a2839f093e0ce40dc81b70baa04c41ac830d042e08ec11c80b30716082a23fc4e1029d0ca61948501064503b60a783b1076a11fc2c580ed0929162e23f83b5029e0c04248447f89520ec425584b106620ecc309814f02a2126408684a70a0e127c1a2857f0646088c1be84ad08fe09bc105813b0302166c0b444b5867217c2258c3b5092111fe25683b3094e0ce4283849e8663079424c40ed81da0cc2205c3b1076612c2180c1510bf5053e0a78486853b08ac11c414f829e0a7430983b307de13d4253429d8c2612a414e85df08f90a760a783b109560c04256833b07660e6c23f849f006609bc14e846b047e021c115843d0816086412c82bb079511fe1a180c10186001c3018250866312d42ef847e853b0cc414e846a86030fb4275429d8a8e143407c8466829f121c24c858b0c26053c14e84ad06020ec42e684aa86030ecc1d88608853b07941cd84ad07d609f430682e1053a168c180460d8766129a2e6c37d0b99182611784b10b9e12ca2f1c6150955053e1da83b1073e062c19d81e50bc6082c0dc8579036e0374059813302c205ec0a7458b89521264243810d07660ec430981e50c12183425585cf06fa0d0430a8223093e0cfc019820b03020d8c2c5823c8c2b129c256822d0b9d14b61a3852c8c270ebc257461181c202e2307c1770b61072e0a081ca8c1b0e0c304460b85f60aa416e4609890e15ac25646078316082a302c39b0a55180e1b2813f043e0c32300c2230475095617a825505f115de0c785768bff01a41c945fd821e063c105410584e604122fdc1d7039917e609683fa8b330d742cc45db86ba0afc1e843c9879206f20a7c5db029d17de0498292899b078c266428985120c6a2fac1d90a2117ce03b81c8812b06cc04a81c88be309bc1c6439d87520e740e245ed83ca13f22eac39b0799149601885248793022422c438587920b3c1ec838505e5170e1ee817f07b116ce01680b88b5f00cc24740a18822106405045a783ca16ca2ccc2bb07a1158e09a813307f1145e0d583bf028e072227dc02d0b8500be017852489d3066c2ea44e7831e16ba214c1ff085112ee0f1851687830f0425d4331867a158a076c1d701d90a861e485a684c70a842744171830a0cc201cc199007100fe1a7803e82df0d3c2f6405784c6015a06ac4fb01b100860608006800b01240028021003205bc0b8807504ce0354065432f865e08942cc8290827305442bf40398272)) (q (ReplayFast.packedGroup 6 0x7a42ed81e90b7602ac2d6844684d706a410941cb82fe05e4103416f892a072c0d684628103095c15340738102170201fc16f00e600fa12cc1db0a22129a01dc03b000d09560ed832d066612942d180d683a3089419983b103a1028e11880a2848b02f402f4215879a096410c41c183ba0852053c06d0aa20bd2009c013015a0ed427881ef05a209140b582550382126423e806d023e029a12ac16b076a0b44122801309e207bc13582b5093208a623e811f011d004e1da84f103ee0b44122816b06ce11d404d837704ee12c41478293002609ac0a0828304460c540ac82bb064a16ac18941c183ea07dc0f782d1038215441668255045109de168809b06ee0a4c0e0c2d1038207d40fb854d052e0c4418a828880270ed416884f1038207dc243847504d60cfc019809b016e02e41bb828f03920bc4142823f00261702135c4f103ea07dc0f782d1076a155c17a806d05e60d542a8826b01360a64271422985a2017420185ab09c61134221837304ee08a417c830501361542036c06d05e9065602e819486270d141a0848c83830eac0e0828e85130a240e4429785a20e9c189828c85130a2414b431387420c4c2c3406d80da0bca1fdc1ef02e90fce0c4858887e3075c0d2822d041d097e1ff846881a7075c205400583d200142404075826a021c2644017833a01240b940058b520014069850100aa030405f8007003e005c0b9825f00ea0182002c0050bae0352002c0c304a20304002800684c300b42c5418386ae0d541f5414f8b2216d41fe818303d6081a051c14f014609821f5c3330b29048e091806087bb0b14128411b82360b8c17f41a385a2068a1a8c2e107cd0c8e0a383350136136a185c3af0a6d0bf61a882fc854f0b741f3424d833203bc1f44057807204c41b5836d06ce14ec27e835906ba0e1c1268487068a13bc1bc8323092205040d581c503ee140c24c82a7032e16ac0b9806309e6015a126c039056a04c41e18135026601e415c82a908fa0f74153849907d6082c23a80f1011d01e601c84470aba116412684c7061601e2153c2a70572094423e85a90a150fbe12d83ee87d7126419883ea80870cec02184ac87df0d541af404386620cfc24f8335093203b407d847d008611d41f5c57906e2157a095c12b023601821ddc44108ad0a4621c84468053089413785a505220a4c014828505a60fea1dcc13902a2144c117437982a2138219ec5e708f90bf613e839883cf0a8c09482fc81e7079c07941a3876e068a14ac0dd05290cde19b845e849f0eec127431f867a1632182c3b908350c0e1a6854e85db0bb41f942c785da0b1a175c2ed05d50bfe18184a885fb0c14254412b825612a208bc1170951046e08d84a885870b0c2544129825212a214fc29f09510a8e15184a885030a04254427d84fa12a2171c2e309510bee17f84a885cb0bf425442e185ca12a216fc2df09510b7617084a884f709ec25442c5858a12a213cc2790951095e1f584a88247048c254422d87e212a20c9c3ef0951049609284a881a3026c14940cf81a2033c0dc40b5899606dc008813680cf177415d85b680b304340f2820b00b20f441e782fb078e095c1c5835e80b3043401c81e5016a021c24a820b09a205dc15d82b7092e149c1ff824d098e148c2d3845708561194096819306f20164033822d063e02e414582dc892f07942fe82b70576043410584d1016a149c2cf84e7010e101c01b8532833306640304239892e0f320e3c1db047105d60d580390b8e06e40ba81c68b5302fc26143e386fa0f8a0e9c36d065a08942d481d28a33076c20541758b9a05d2074c06101d20832275c2bd07a1001612e8265009e02fc2618173000a01820e9c36d03a60cba255c4eb095507560ea84aa881714642554139827212aa130c26109550c3e187840a89c31384255414f829e12aa194c32909550a6e14d84aa8aff15fc25544e989d212aa290c5210955054e0a984aa8b9f173c255448b861e122a277c4ef0955141e28384aa82a305442554345868a12aa1a1c34309550d1e1a384aa86ff0c3c1bf4157861e055a192c32509550c8e19184aa864f0c9c2554321864212aa1bec37d095508c6187823086830d042554353861e0d4a2e6c0db041117260ae806702bd117e019845e86ef042c1bb40ff83c603fa2d9c1190149168e02084b68b3f061c10185150b420adc07284e2827b01140ee816c807700ec09e40b5837206b40de810d016a02ec104820b01c2019c006860e823b079c08e4535878e0adc1e5424f83ea093a00cc01900e903f607e85b282030404266440d83d2132a1a4c3a9037103fe07f808508ee06e410581f303e206b40de834901750c0619f83b3028e08941808535059a0c7416983a906120c1c1ce81c902fe0274206449581021252152c34f0549166e0c2818d0821103629284e3081a09ac0b2802b0479027e0e481c501c2027a08ec11d0bb6040c0f680f2820716b42dd85db09c6139c081458d8062162e0c681608ae30d94128456f866e11722b3c18d030a138a076c3c3075e14dc1ed820709fa0e1c076441b85a20a4a1b4c3cd079e096c20d835e862f0da418b40f38b76081c10480f309cd15161a683d4887f043417a80e505f607941e883cf04ae0f142714101821a079c15e856902ee16ec1e883cf02020bec12b83c501ca01bc27140e381c6) (ReplayFast.packedGroup 6 0x61c1c48387071611b4050823f084e0a340a683190a9900de01c81e5037a12542de817d037206b41fa800d016e024c1d484cb031200dc0e5817b0a0a0754248403783ca16f41e3803902fa0f341e782a9055615dc1258037037a132c27a81fb00ae0f6201bc495007215dc043818d075206b40d5816f0a62101421a82190b62100407b80e10a66110c105828f006e0e241c3838b046e0a720c6c039075a06dc09783f4831307942de848702fb07942bb818b067617843038371089e11b40e5817b08ba11ea0afc1e50b75036606c847c8087010c24c833b02be05e609e84ac82ef0b0c1ee415f865612bc0af816b02eb11f412886030041057e257815582d6039a02ac05508f9010e25781fd0085039e061847c814f075c2ac4051894e026c248401381ce004c02883d70a91014605385c306ea0e8414c83de80470144011404f809e05520a1c039004e0a542d041338266050c26485730961057623083fd06f6152a0adc08508ee137c27a817703f5028e12c828705460114051823a824b049423e413d845a04ac26a410f89fa0f0c1ed830b05520fba064c10f018e01f4217408b866a0ec426585c7028e05d428b81eb026604d404585790a3d031606480c500c209440cc804d02e5038e0cb813c813f119c2358550813b066c17e4097845a079a035c27b0a5901a609f800680cb048c18c405d899e13ca01ac129014900c60be817f0945009e07280e280170db400140058aa20194035816080070014013801300160a7c14380ad028e0ed4144821f07420c2416582dd05c6000c1ec84b900621274094822d04d500c60fe8528800b009c0568147066a0ed4002809703da00c418e4005804e004c005829f050e02b40a383b502f20a2410f830905ba000c002849c8017027c0a38335076a0c74034800b044a129a005c097028e0cd41da84db01c2027418e8027015a004c0ae818500ba10140ad8035001613220aec09d071e0e4c1ae823504ea0e6c0d0409d831a17fa034c4a7066a051c04f8161030a025c26d80e1031a0ff40af809d0ac500c60f5818b0726058403482350062068204fc231013e12cc0098027015a051c1da82890612000c0f2849b029f04a4058c22d09a9000e0d581b7099604d400140af84fa0d2c1cc409f895a027c0098147066a0ed412b851705120c741d0828b07b212ba04fc3b5066a051c2ce8013004e0d8c24f82a304fa0d2c12480af0731025e19a84c08063101c1fe4013828e0cd41da84db05120c7426080e10612004c0f5803106020274145809703160624101805d09ad025e2b2816107f2172c1fe4031866a1304009828906120ea40a384db076a0c7401380ad03d607bc0708147066a0ed404b80310822100c22b8419088600bc04f822700ee08d426581ff02c1025e1da8205040215940a781b903660fe2018c3f300d200c401783bb044d00be30582f880270a241d483350982051c26d80e1076a009c056802f0262057404b859b0832004c04f80770991004e07080130a8500be01783350982051c26d80e1076a0c7401380ad095a06540098543016205720cac33502b206540c08177031a100c2218227046609bc1a9838d06b205cc2e8830c81630a2418383a1066a13040a384db01c20ed418e8027015a02c404e81950296150c1538566832b164c1c9822704e6110c20481a0816304d41448309074e0e841d48335028e136c1da831d004e02b40b28417013e052c1458523056e0ab2057c025052500be19a84c1028e136c0708383012e04c4017409782ba17240bb8194805f00bc0f4849908fa0d8c2c184f2805f0a2418383a10752051c1da84cb036e06cc2b185b8804f051c19a84db08ea0ed419180af063a025404b82890612130405881770622089c19b80330742009c0da851d002a00ba057c47504c2051c19a83b5012a136c144831d09820e841848027866a051c0588177012e02bc113843d088605942018027001615ea057c177012e051c19a8337036a02bc0ca82030a1906d6019806b00de143411f800b080210ec0da821484c3051c19a826309b60a2426082610626025c1d08309060e00cc2b78337015e02ec0c28113005e005411f826d0716138c15c83ca86270cd40a38261076a0254144831d09b60c240588227012e06142094311887a110c0b284030016151a131c18b028e098c1308565005d02c62b785650b1d02be05880af001615f40bb851e8117002c0d9808a800706cc0014305831a15420e9c03903a5031e27f80c708660dfc030804902a90bd612b82dd07c50bae1a3852083e30f0c2f781f101d90b562f685eb06ba0d6c0f881f30206158429d82a9058104f61a7813b02790b4e0f283fa81cf0b540fb8581052a039a0f3c27d03cd0b462d78482859f0ce429e40b385a602ca06dc0df01b60f0211ec2b7070a14d20a5c2bb0ae9003e137840f09c610f411583e1047a003c148402f828e0efc26e84db0612147a014c225005e0ef42df809b0292052c014429185220862153c2cf0b2d0a660bf839e824705ec0a64117822e048a14bc4a7002612420bcc33b06da051c0bc40ef856603bc1754263897a052c0f5839c8343068423f4205840a080c0ba417984c60b2c10f4011871a05e40c8400b801600440af41b3836617ca141c38f05060e32149c18102c10a261da833509b90a0e037819084ef))) (q (q (ReplayFast.packedGroup 6 0x93c045800e819306ac06440c582aa15c40aa80cb019a02860ef816b00c2031405040cd8276065c2e984ee8197054c2c284ee81930d040cf80c3026202a40dd807f0031031e09d819700750316035819f0419030e2e98554803b04ec0cb84ef02e60074003813b018903061a684ac81170dac1ad838c805f08ac2338437021611540174087828a061423f407d832e073c069820d01d6022c159807d010d004607c810b05e20042032c04f00c902fe030820c81270154133406f83ae01bc0548541012502f602c829a802300441ca405380a60baa05dc4bd09c502d6092821280cb02d4032405d824a003602e8213001a130a04fc36700d1018e03180a880f70364037809e809704ac05d4019809603640738015058e0064003406180f201ec03040bb832e075c10640b7833a02a205ac3670006014a054c06f00c1028e1da83f68143084403d84c3041d027e025806080bf049426a4049825208b417f400d80be003201bc033006d0066024826504ba00640b94017827e0d9400b409d80a6013c032409380f20832046c20f042604640ef408b86fe01a2044c015000d01c60388006810f03340654083858a11f2040c2c308f901ee08a847c8097012c23e4079824211f203bc11f08f901c6046847c80df02fc23e406b87a60bb2034c3e9095d01961f284ae80bf0b84257405d832612ba02cc2e7095d015e17484ae80a70df4257404f87da12ba026c09f022501160d580b48087037406d403f8766060a01ec3bd07d500de19c851c8047066c2a2400180021262010c421095d006e1848504802b030423e400d87ce12ba000c001095a005402984908003000400a8491006e02842434001801a000400a849108fa041c00d848703c612ec2658181067a0084199849f008a055c2724021802a1244000847d03c6171c26580890106133425d800d020e006c1d883f50612052418c83670002041c00a8491008612bc15e842900de108417b401b8a9207b40f5805e802b003402184af03fa006c064801500f6008a00dc00d003611d40e384b708a6076c12c8231039a073c0a08093000e074401f849e8037003400d84ad02b2000402181e50b5a016200dc19b0002006c1b0802108ea040409d803b80ba11f2010c34d038e076c01d401b808612bc00680c704a100262ef84748003010c257802100020d3412b835107ce069c16f806b04a1000602184af003607f41988021001a12b409d800106ca0dfc1f283e9049a0bec17082e500ba018423e8063009a14fc01e400183fa0cc400685ad065a006c248802102b20ec4280847d0bb616ec0798447081e109c054804f001200040448007024606e40e383a5075211d41e68319053204241c3820a809f108c0ac83b108b204dc0dc812d025e0cf418d82590146091a00dc1fd066200840068043095e06fc00d84ad023a132c23e807f022e05dc06a401b82760d3412b836303360c0c04e806b0442006c0ab81688043121c0108491006f00340f285490b8e145c26581ed03d601dc2b1824501150086006848703fa0084011c1e1024d008602184af001a0ec40f28021095a020412b84a707ce0b7c128825306c2008c23e85bb0156112c223818300ae127a011c043095e0084256825707ce0b7c12882c509d9008613b847d00f60052006c06503ca013c2d6802308fa00340108475022e00dc0be848700d20ad416080d506ba01fc11c406982760f441ac80c1054a001a032c1e5009e16b4011847d001a17f42de802108ea15ac2688569092e061c21f404f801a010c25784ad06fa0bac255825701de0fa2011c023095a0794021811d04ee124423c84870a3200f60ad84748047003401c81e5008612bc1c185cf0bc6088c2558257057a041c16684eb079e0f141e4835e801b010c257849f001a12b41be803d0046041c21084d88047127c02184af001a12b42e7822f06fa11f41f482e90182013c003400d80a612440f2800d037a01fc032801580460304034400d8672014c24881e50b5a01c40dc8539074a06b40d782b5079a0d740068277026a01e423e803709da11d2006c48707ea04e400680150c0101c6098807f0046019623e833d04ee1464243405383ca171c265811d026201fc23e80238186030412880bf000e014c1b28061004601c40b9403d8b9e0bd41174021807a0082021c043010e07941e1855b01d9010e0f2804300ca121c09d83d3010e0e0c1e181ef092202dc16a838106f102de295810d08fa082c280818106ca142a043c4ad03ca010c0328487010e11f4050c3630276066c02e408783ca03fc021406583e215e41b8846d0abe0822021c47500ca028425683d30086121c1fd849103b6021c205406580ca0fec248406588ea02841e183af03e20f3c15a8065021e07cc276847d01f6121c2628063096d019623a820b01e20f0c1e782b5011e0ebc103820b07860f3c0f883cd037e028407d85bb019e02f424383ef075206b421380650a3102861e181e5079a0b4c0f88491079e0ad40508207041607cc0788103011f023c23e40a186ba0d6c1e183af0316063c1c3848707b2154c12c408781ae011412a405784ae02bc1a88444806f0f1c0f285bd02be11f41e782b5006e01fc08b80d4806f07942de83c7007205f41e68495079e0aa41558577037206f426583a9035a0fd40068015017602dc07b8037040e) (ReplayFast.packedGroup 6 0xc240bd814d050610941ae840e802b001c0048005003e000c1b683c30ac20b5c00e81e90b5a176c2238423002a012c0038471091e02141a4803c802b001c1d880450292006a002c007003e0024256800503d20054242853b09fa00fc15c82bf06bd005600183f100721242004c003002a0022008c00707860db41d884510ac216ec2d685db00210056094845b090d00260048383002a010400a80030bce07a40194015803a121a008c0e504bd00260018009025202c42564009800e12b4001801f001212842448333002100260038005000612b40048333090e0046003819f045a030418180230276085c134823f004a035c0b481d702ad0026116801f08e612140428023081a0a04053848e800b12b40cf8003045a02d2001c003000a00bc0028009002a09dc0134005800600241c1800503ae01f403780038012001400880470006121c003826f02e207f42488019000d000e003801f03fa123c24282770006145c2a4836f0055004600380090706001400f81fd0022077c1a9802d04de008400b850f004d0086003847108de05c400cc1470a2e152418f8018802f0044016800704de007c00b848305a200dc2d282170926001c196802906b20d941c6802104a100a61868061026208340c084f6802f001c137832d03fa00a400b8489017e0604261839300ae027a016c01f03fa11cc24780170909004600f8011000e0cb40f482bd0062177c2cc852b0b5a16f4082851508e20e8407a80ba802300b400884748043016404f4011800e09bc0ac832d03fa031c1ac838d06ce0084003826f065a168400882f2805b007c24f4009801216cc016402f83b200ba016c4ad000a0024027802d033e0232016c119009e0702004c009005900c62ef8472805b0014256804f033e018410940278bbe11ba009c01f002612b2002c007000a007c24f802703b2068c2fa84a6804f05ac00a4013834a009a002c16b000e00c4056802d076e007c0fe848b093e12442438549028e000c00983d703ee07d41b982b70576001413884e280630284016c01f02d6065c0308027070601ac1094027827612b4060804c803f009c00f802d01c60e0c020402d800e00c411884ad005a0a8c00f809704fa0d2c1218049055e0b22018c02d054612b413e822d02360d8c0184027805a007c23a808503d2009c02080338996012c2484027805a009a018c1a9015d00be0938006805b00b42d9801f006208cc0198491000e0c3c0fe829703d2001c0a38003066a0af427c83cf005e134c0e483a1074605fc059831b082a0a2c0364033890e038c0164031805a007c07185f5050e08cc0fe848702d607a4017c00707620cd415e83cf09f20e842488007028e134c0e4831b0532038411381f90862110a016c009003f007c02840278696009a00fc01500ee029400380e3090e07f400f8491095a152428b8003001605fc015c0e100c6105200fc00701c601dc05681fd06c6067c1a5849100a6121c19a85490a2e051c001817f01c20d9c1cb806504d200141eb82f7056a00ba00cc0e10829005e00383b1066a01d409981470006152428b80950062038428f816507f200b4085842d02c2019c1b981f8800f000400b85b3000d005e0008007003e005c069802a802f007c02e801581ce02a41288079033a005c00a80910031007e000801f0076001c0198043027a0102019c01f0076001c0698343004e010200fc0010076003e0738125001e09440198055016e03640b9801f002a0242028c0e7001e0944019821b04f2024a01dc16b0075010e0a883450272075c11785590772014201dc001000e034c07383af0076127c23a8487067e0944129806100860d0403584ad0ada08f401b82cf02c60d6c14840518bca059a01dc00900760142029c21d027e0c32028c34302e9010e301808880770024073402b8002027402040078056001c01d8042809b0d8c0614043800201041168491007204a426a4041890e09dc256403b800200ac0cb813b068a124401c81dd02da010407440398bce1032006c12b001900ae0008007092200ac019c08101060942015c00f024a02dc01d8131099201fc03d4027845a09f40cf83d4803b031c007c36501ce0942003c0010922003c00e803903fa121c04e84ad04ee001c24f826f004e00ac23a8077009a14541798043059601a41b38593030a0c12015c287035601d401980510146171429784fb00e5009e04e84ad04de09dc19d81fd004e11d403b804d0a2a0bcc06f802b078a0d6c1e5404d84ee0ad4047402f80e201ea013c26f006611ac2248087005d001e00e8039001e0d0c243809d095a09dc0a9802708ea08a41588015058e180c0034027894e06ac03a8051014613ec0a083270446034425f8027050a1702015c02b0456110c21b841f02ba016c088402b8a121494015804d022205140c2841d0b2606c40bf81c4803b12440d58039001e00741a28053093e08bc06684e906420d6425683670969014e0cb84a702b207f4071809d08ea12b428d8051039205040bd84e50afe0ca4012822304820d9c2e280b901a213bc08582ef06b206441c8401d80a612b40d5801d06b20d9412880590116127c19c826f013e0e32045c50704fe02f2029c05309d1003e00081550ae20a5c062828702aa032c06683af078605ac248849f090e01dc19f80c9095a08f40a5814304de)) (q (ReplayFast.packedGroup 3 0x3400480050006001c007800b006a1242007c00707860cd41d8801f001e07a427e85bb0a76053c25280ab07de0da422a845107b2089407282da801f00442564009800a002413b800e8013001c00f8009000a0cd41e183b1001e07a427e83cf0b76096c1af836907de00fc1ab845107b211cc14c80ab05b20a2c07e83fc801f000c0074011845a017a004c0030012003c0f480108013000c0bc40058006002400281290026001c196836d0762007c1e1845b090a08942ad832f063a070c24181d903a5004e0098486800b001c00f8009076207f4002836d065a0054242846f08a20894150832f007a0c5c18e809b0132) (ReplayFast.packedGroup 0 0x10006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449994 : (runProg 5 (evenMask 217) (s2449994,get4 s2449994 0) p2449994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h42 h44 h50 h58 h60 h64 h93 h94 h95 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u86 := (R (R (R Z4008 u22 22) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u114 := (R (R (R Z4134 u42 42) u50 50) u106 106)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z4025 u42 42) u90 90) u106 106)
  have u62 := (R (R (R Z4138 u42 42) u106 106) u126 126)
  have u13 := (R u77 Z599 77)
  have u87 := (R u93 (R u86 (R u85 Z1051 85) 86) 93)
  have u81 := (R u93 (R u86 (R u85 Z1054 85) 86) 93)
  have u117 := (R u93 (R u86 (R u85 Z1058 85) 86) 93)
  have good : Claims4 f s2449994 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1609,Z3327,(R u1 Z6 1)⟩,⟨(R u26 Z443 26),Z2057,Z3979,(R u26 Z443 26)⟩,⟨Z771,Z2482,Z771,Z771⟩,⟨Z1182,(R (R (R Z2856 u87 87) u103 103) u117 117),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1760 u97 97) u106 106),Z3488,(R u65 Z71 65)⟩,⟨(R Z519 u3 3),Z2258,Z4106,(R Z519 u3 3)⟩,⟨Z798,(R (R Z2641 u113 113) u123 123),Z798,Z798⟩,⟨(R u86 Z1224 86),(R u57 Z2923 57),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨Z184,Z1848,Z3647,Z184⟩,⟨(R u93 (R u77 Z631 77) 93),(R Z2351 u42 42),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨Z917,(R u114 Z2674 114),Z917,Z917⟩,⟨Z1353,(R u57 Z3015 57),Z1353,Z1353⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103),(R u101 Z1936 101),Z3821,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87) u103 103)⟩,⟨(R u7 Z722 7),Z2414,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z995 u28 28) u148 148),(R u114 Z2791 114),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R (R Z1446 u90 90) u124 124),(R (R Z3236 u64 64) u191 191),(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3359,Z35⟩,⟨(R u26 Z457 26),Z2185,Z3991,(R u26 Z457 26)⟩,⟨Z775,(R u57 Z2503 57),Z775,Z775⟩,⟨Z1199,Z2872,Z1199,Z1199⟩⟩,⟨⟨Z156,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3545,Z156⟩,⟨Z535,(R u37 Z2278 37),(R (R Z4133 u42 42) u106 106),Z535⟩,⟨Z803,(R (R Z2646 u113 113) u123 123),Z803,Z803⟩,⟨Z1228,(R u57 Z2927 57),Z1228,Z1228⟩⟩,⟨⟨(R u86 Z285 86),Z1869,Z3666,(R u86 Z285 86)⟩,⟨(R u93 (R u77 Z644 77) 93),(R (R Z2380 u106 106) u126 126),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨Z932,Z2683,Z932,Z932⟩,⟨(R (R Z1365 u28 28) u155 155),(R u57 Z3117 57),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z341 7),Z2011,Z3866,(R u7 Z341 7)⟩,⟨(R u77 (R u71 Z733 71) 77),Z2427,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1019,Z2807,Z1019,Z1019⟩,⟨(R u62 (R u26 Z1519 26) 62),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1655 u94 94) u95 95),Z3386,(R u1 Z43 1)⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z2194 u44 44) u171 171),(R (R Z4041 u42 42) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z779,Z2600,Z779,Z779⟩,⟨(R Z1203 u22 22),(R (R Z2883 u64 64) u184 184),(R Z1203 u22 22),(R Z1203 u22 22)⟩⟩,⟨⟨Z160,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3612,Z160⟩,⟨Z548,(R u101 (R u77 Z2311 77) 101),Z4142,Z548⟩,⟨Z864,Z2654,Z864,Z864⟩,⟨(R u57 Z1250 57),(R u60 (R u57 Z3001 57) 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨Z291,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3696,Z291⟩,⟨Z668,Z2388,Z668,Z668⟩,⟨Z952,Z2692,Z952,Z952⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z2029,Z3943,(R u71 Z366 71)⟩,⟨Z758,Z2450,Z758,Z758⟩,⟨(R u86 (R u85 Z1109 85) 86),Z2815,(R u86 (R u85 Z1109 85) 86),(R u86 (R u85 Z1109 85) 86)⟩,⟨Z1562,Z3310,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1737 u33 33) u42 42) u50 50),Z3427,(R u65 Z64 65)⟩,⟨Z500,(R (R Z2220 u105 105) u123 123),(R (R Z4070 u42 42) u106 106),Z500⟩,⟨Z790,(R Z2616 u179 179),Z790,Z790⟩,⟨(R u86 Z1220 86),Z2911,(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩,⟨⟨Z179,(R (R Z1839 u44 44) u164 164),Z3635,Z179⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u62 Z2339 62),Z4164,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u86 Z902 86),(R u60 Z2664 60),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u57 Z3011 57),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1911 37),Z3756,(R u7 Z304 7)⟩,⟨(R Z704 u94 94),Z2401,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z970,Z2753,Z970,Z970⟩,⟨Z1426,(R (R Z3232 u64 64) u191 191),Z1426,Z1426⟩⟩,⟨⟨(R u1 Z396 1),Z2048,Z3953,(R u1 Z396 1)⟩,⟨Z765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z765,Z765⟩,⟨(R u7 Z1139 7),(R Z2830 u39 39),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1577 u29 29),Z3321,(R Z1577 u29 29),(R Z1577 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1614,Z3328,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u26 Z446 26),(R u57 Z2076 57),Z3982,(R u26 Z446 26)⟩,⟨Z772,Z2486,Z772,Z772⟩,⟨Z1187,Z2859,Z1187,Z1187⟩⟩,⟨⟨Z87,Z1765,Z3491,Z87⟩,⟨Z522,Z2267,Z4109,Z522⟩,⟨Z799,(R (R Z2642 u113 113) u123 123),Z799,Z799⟩,⟨Z1225,(R u57 Z2924 57),Z1225,Z1225⟩⟩,⟨⟨Z185,Z1865,Z3651,Z185⟩,⟨(R u93 (R u77 Z635 77) 93),Z2359,(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨Z919,(R u114 Z2676 114),Z919,Z919⟩,⟨Z1358,(R u62 (R u57 Z3106 57) 62),Z1358,Z1358⟩⟩,⟨⟨Z334,(R u101 Z1938 101),Z3823,Z334⟩,⟨(R u7 Z723 7),Z2415,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z996 u28 28) u148 148),(R u114 (R u86 Z2792 86) 114),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R u26 Z1512 26),(R (R Z3258 u123 123) u125 125),(R u26 Z1512 26),(R u26 Z1512 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3382,(R u1 Z37 1)⟩,⟨(R Z462 u42 42),Z2188,Z3994,(R Z462 u42 42)⟩,⟨Z776,(R (R Z2511 u33 33) u50 50),Z776,Z776⟩,⟨Z1200,Z2875,Z1200,Z1200⟩⟩,⟨⟨Z157,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3550,Z157⟩,⟨Z538,(R u37 Z2281 37),(R (R Z4135 u42 42) u106 106),Z538⟩,⟨Z804,Z2647,Z804,Z804⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2928 57),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u86 Z287 86),(R u37 Z1875 37),Z3668,(R u86 Z287 86)⟩,⟨(R u77 (R Z647 u69 69) 77),Z2382,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z935,(R u114 Z2685 114),Z935,Z935⟩,⟨(R (R Z1388 u89 89) u95 95),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩⟩,⟨⟨(R u7 Z342 7),Z2022,Z3868,(R u7 Z342 7)⟩,⟨(R u71 Z736 71),(R Z2430 u103 103),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1020,Z2808,Z1020,Z1020⟩,⟨Z1558,Z3298,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1656 u94 94) u95 95),Z3390,(R u1 Z44 1)⟩,⟨Z493,(R (R Z2195 u44 44) u171 171),Z4042,Z493⟩,⟨Z782,Z2606,Z782,Z782⟩,⟨(R Z1205 u22 22),(R (R Z2884 u64 64) u184 184),(R Z1205 u22 22),(R Z1205 u22 22)⟩⟩,⟨⟨Z161,Z1818,Z3613,Z161⟩,⟨Z557,(R u101 (R u77 Z2317 77) 101),Z4143,Z557⟩,⟨(R u26 Z866 26),(R u60 Z2655 60),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u57 Z1251 57),(R u60 (R u57 Z3002 57) 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u86 Z292 86),Z1905,Z3746,(R u86 Z292 86)⟩,⟨(R u77 Z679 77),Z2389,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R Z2698 u124 124),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3211,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z370 71),Z2031,Z3948,(R u71 Z370 71)⟩,⟨Z761,(R (R (R Z2456 u44 44) u64 64) u176 176),Z761,Z761⟩,⟨(R (R u86 Z1128 86) u94 94),Z2817,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1563,(R (R Z3311 u124 124) u126 126),Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u114 Z1750 114),Z3469,(R u65 Z65 65)⟩,⟨Z503,(R (R Z2222 u105 105) u123 123),Z4071,Z503⟩,⟨Z794,(R Z2618 u179 179),Z794,Z794⟩,⟨(R u86 Z1221 86),(R u57 Z2919 57),(R u86 Z1221 86),(R u86 Z1221 86)⟩⟩,⟨⟨Z181,(R (R Z1842 u44 44) u164 164),Z3641,Z181⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u62 Z2343 62),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u114 (R u86 Z903 86) 114),(R u60 Z2665 60),(R u114 (R u86 Z903 86) 114),(R u114 (R u86 Z903 86) 114)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z3012 57),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z305 7),(R u37 Z1913 37),Z3773,(R u7 Z305 7)⟩,⟨(R u7 Z710 7),(R Z2404 u39 39),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z982,(R u62 Z2755 62),Z982,Z982⟩,⟨Z1428,(R (R Z3233 u64 64) u191 191),Z1428,Z1428⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z2051,Z3956,(R u77 (R u65 Z418 65) 77)⟩,⟨Z768,(R (R (R Z2461 u44 44) u64 64) u176 176),Z768,Z768⟩,⟨(R u7 Z1146 7),(R Z2832 u39 39),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1579 u29 29),Z3322,(R Z1579 u29 29),(R Z1579 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1620,Z3351,(R u65 Z21 65)⟩,⟨(R u26 Z452 26),(R u57 Z2080 57),Z3987,(R u26 Z452 26)⟩,⟨Z773,Z2487,Z773,Z773⟩,⟨Z1189,Z2862,Z1189,Z1189⟩⟩,⟨⟨Z141,Z1773,Z3500,Z141⟩,⟨Z525,(R (R Z2275 u106 106) u124 124),Z4110,Z525⟩,⟨Z800,(R Z2643 u113 113),Z800,Z800⟩,⟨Z1226,(R u57 Z2925 57),Z1226,Z1226⟩⟩,⟨⟨Z187,Z1867,Z3663,Z187⟩,⟨(R u93 (R u77 Z637 77) 93),Z2370,(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨Z922,(R u114 Z2677 114),Z922,Z922⟩,⟨(R (R Z1363 u28 28) u155 155),(R u62 (R u57 Z3110 57) 62),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1939 101),Z3824,(R u7 Z339 7)⟩,⟨(R u7 Z725 7),Z2418,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1017,(R u114 (R u86 Z2798 86) 114),Z1017,Z1017⟩,⟨(R u62 (R u26 Z1513 26) 62),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1653 u94 94) u95 95),Z3384,(R u1 Z38 1)⟩,⟨Z467,(R (R Z2191 u44 44) u171 171),Z3995,Z467⟩,⟨Z777,(R u114 (R Z2590 u113 113) 114),Z777,Z777⟩,⟨Z1201,(R (R Z2880 u64 64) u184 184),Z1201,Z1201⟩⟩,⟨⟨Z158,Z1799,Z3608,Z158⟩,⟨Z546,(R (R Z2299 u13 13) u173 173),(R (R Z4136 u42 42) u106 106),Z546⟩,⟨(R u1 Z814 1),(R u60 Z2652 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u86 Z289 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3689,(R u86 Z289 86)⟩,⟨Z652,Z2383,Z652,Z652⟩,⟨(R Z938 u3 3),(R u114 Z2686 114),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),Z2023,Z3939,(R u7 Z343 7)⟩,⟨(R u77 (R u71 Z742 71) 77),Z2435,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1022,Z2811,Z1022,Z1022⟩,⟨Z1559,Z3299,Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1657 u95 95),Z3412,(R u1 Z45 1)⟩,⟨Z496,(R Z2218 u105 105),Z4045,Z496⟩,⟨Z787,Z2613,Z787,Z787⟩,⟨(R Z1206 u22 22),(R (R Z2885 u64 64) u184 184),(R Z1206 u22 22),(R Z1206 u22 22)⟩⟩,⟨⟨(R Z163 u3 3),Z1825,Z3632,(R Z163 u3 3)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2329,Z4148,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u26 Z878 26),(R u60 Z2656 60),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u26 Z1305 26),(R u60 (R u57 Z3003 57) 60),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨(R u86 Z293 86),(R u37 Z1907 37),Z3753,(R u86 Z293 86)⟩,⟨(R u77 Z682 77),Z2392,(R u77 Z682 77),(R u77 Z682 77)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u37 Z2703 37),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),Z3226,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z386,(R Z2033 u39 39),(R (R Z3951 u42 42) u106 106),Z386⟩,⟨Z762,(R (R (R Z2458 u44 44) u64 64) u176 176),Z762,Z762⟩,⟨(R u7 Z1135 7),Z2824,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1571,Z3317,Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u114 Z1754 114),Z3470,(R u65 Z68 65)⟩,⟨Z509,Z2254,Z4078,Z509⟩,⟨Z795,(R Z2619 u179 179),Z795,Z795⟩,⟨(R u86 Z1222 86),(R u57 Z2920 57),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨Z182,(R (R Z1843 u44 44) u164 164),Z3644,Z182⟩,⟨Z594,(R u62 Z2345 62),Z594,Z594⟩,⟨(R u114 Z906 114),Z2666,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u57 Z3013 57),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u101 Z1933 101),Z3816,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z713 7),(R Z2408 u39 39),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z992 u28 28) u148 148),(R u62 Z2767 62),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1437,(R (R Z3234 u64 64) u191 191),Z1437,Z1437⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z2054,(R (R Z3971 u42 42) u106 106),(R u77 (R u65 Z424 65) 77)⟩,⟨Z769,Z2469,Z769,Z769⟩,⟨(R u7 Z1148 7),Z2837,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1606,Z3323,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3353,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u26 Z454 26),Z2170,(R (R Z3990 u42 42) u106 106),(R u26 Z454 26)⟩,⟨Z774,(R u57 Z2499 57),Z774,Z774⟩,⟨Z1191,Z2863,Z1191,Z1191⟩⟩,⟨⟨Z155,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3501,Z155⟩,⟨Z529,Z2276,(R (R Z4132 u42 42) u106 106),Z529⟩,⟨Z801,(R (R Z2644 u113 113) u123 123),Z801,Z801⟩,⟨Z1227,(R u57 Z2926 57),Z1227,Z1227⟩⟩,⟨⟨Z284,Z1868,Z3665,Z284⟩,⟨(R u93 (R u77 Z641 77) 93),(R (R Z2376 u106 106) u126 126),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨Z926,Z2679,Z926,Z926⟩,⟨(R (R Z1364 u28 28) u155 155),(R u62 (R u57 Z3111 57) 62),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z340 7),Z1957,Z3854,(R u7 Z340 7)⟩,⟨(R (R Z728 u13 13) u143 143),Z2420,(R (R Z728 u13 13) u143 143),(R (R Z728 u13 13) u143 143)⟩,⟨Z1018,Z2806,Z1018,Z1018⟩,⟨(R u62 Z1516 62),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1654 u94 94) u95 95),Z3385,(R u1 Z39 1)⟩,⟨Z477,(R (R Z2193 u44 44) u171 171),Z4038,Z477⟩,⟨Z778,Z2594,Z778,Z778⟩,⟨Z1202,(R (R Z2881 u64 64) u184 184),Z1202,Z1202⟩⟩,⟨⟨Z159,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3610,Z159⟩,⟨Z547,(R u101 Z2304 101),(R (R Z4139 u42 42) u106 106),Z547⟩,⟨(R u1 Z821 1),Z2653,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u60 (R u57 Z3000 57) 60),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u86 Z290 86),(R u101 Z1891 101),Z3691,(R u86 Z290 86)⟩,⟨Z665,Z2385,Z665,Z665⟩,⟨(R Z943 u3 3),(R u114 Z2689 114),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z2028,Z3940,(R u7 Z344 7)⟩,⟨(R u77 (R u71 Z746 71) 77),Z2444,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u86 (R u85 Z1103 85) 86),Z2813,(R u86 (R u85 Z1103 85) 86),(R u86 (R u85 Z1103 85) 86)⟩,⟨Z1560,Z3300,Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1712,Z3424,(R u65 Z63 65)⟩,⟨Z499,(R (R Z2219 u105 105) u123 123),Z4049,Z499⟩,⟨Z788,(R Z2615 u179 179),Z788,Z788⟩,⟨(R u86 Z1219 86),Z2908,(R u86 Z1219 86),(R u86 Z1219 86)⟩⟩,⟨⟨(R Z164 u3 3),Z1828,Z3633,(R Z164 u3 3)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u62 Z2332 62),Z4161,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R Z887 u22 22) u50 50),Z2657,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u57 Z3010 57),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z295 u69 69),(R u37 Z1908 37),Z3754,(R Z295 u69 69)⟩,⟨(R u77 Z685 77),Z2394,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u37 Z2706 37),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1425,Z3231,Z1425,Z1425⟩⟩,⟨⟨(R u1 Z389 1),(R Z2034 u39 39),Z3952,(R u1 Z389 1)⟩,⟨Z764,(R (R Z2459 u64 64) u176 176),Z764,Z764⟩,⟨(R u7 Z1137 7),(R Z2829 u39 39),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1572,Z3319,Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u114 Z1757 114),Z3475,(R u65 Z69 65)⟩,⟨(R Z515 u3 3),Z2256,(R (R Z4105 u42 42) u106 106),(R Z515 u3 3)⟩,⟨Z796,(R Z2620 u179 179),Z796,Z796⟩,⟨(R u86 Z1223 86),(R u57 Z2922 57),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨Z183,(R (R Z1844 u44 44) u164 164),Z3645,Z183⟩,⟨(R u93 (R u77 Z628 77) 93),(R u62 Z2349 62),(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨(R u114 (R u86 Z909 86) 114),(R u60 Z2667 60),(R u114 (R u86 Z909 86) 114),(R u114 (R u86 Z909 86) 114)⟩,⟨Z1341,(R u57 Z3014 57),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1934 101),Z3820,(R u71 Z320 71)⟩,⟨(R u7 Z714 7),Z2411,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2776 u22 22) u50 50),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z3235 u64 64) u191 191),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩,⟨⟨Z440,Z2056,Z3975,Z440⟩,⟨Z770,Z2471,Z770,Z770⟩,⟨(R u7 Z1149 7),(R (R (R Z2855 u87 87) u103 103) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1608,Z3324,Z1608,Z1608⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2449994 ok2449994)
