import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2287715 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 109963377180726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 103367511432038939215151174) (lf 140754603065534)) (node (node (lf 1302673) (lf 17047347326) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 140202833862871) (lf 3522869)) (node (lf 118209782210711) (lf 105015911309471) (lf 57731273269289) (lf 3457383)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 62129722499121) (lf 17046757502))) (node (node (node (lf 4630683653) (lf 15033909344) (lf 4630683653) (lf 4630683653)) (lf 163830319898658) (lf 48934106603593) (lf 3187075)) (node (lf 9731940489) (lf 3691405347) (lf 12986944728738600452128) (lf 3260743)) (node (lf 84628054252200188107210760) (lf 1153027620231053472) (lf 1925227) (lf 3252619)) (node (lf 106113677861009) (lf 15906513101) (lf 9445818464107210014896) (lf 139648178307096))) (node (node (node (lf 1122439) (lf 1695811) (lf 1122439) (lf 1122439)) (lf 1062946280693858444) (lf 15101272217) (lf 3211535)) (node (lf 1677893651) (lf 105015642742935) (lf 811043) (lf 3227987)) (node (lf 120409073868947) (lf 109964384813188) (lf 132507057873069) (lf 3506559)) (node (lf 303139) (lf 62128917192781) (lf 8523800679) (lf 11544100904))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 6510321741) (lf 3375401)) (node (lf 47830433718291) (lf 12550750362) (lf 108203214782563847118569510) (lf 3318163)) (node (lf 6375612447) (lf 99135754527523827993837576) (lf 140203907735783) (lf 13422362631)) (node (lf 56628540203047) (lf 8855446076609906966672) (lf 1007725) (lf 1523884)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (lf 89464347826474012186542088) (lf 103367511432038389123694614) (lf 17249067249)) (node (node (lf 1433735) (lf 16107044948) (lf 1433735) (lf 1433735)) (lf 106114751766673) (lf 140202699579551) (lf 3473719)) (node (lf 1253401) (lf 140200551833775) (lf 62129453998121) (lf 3211631)) (node (lf 88521357631641) (lf 1925325) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 1572931) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 48934106505241) (lf 3285391)) (node (lf 14026940553) (lf 466981) (lf 141302345490641) (lf 3424585)) (node (lf 119307817394327) (lf 680003) (lf 16040960235) (lf 3375485)) (node (lf 8264866511433774596240) (lf 14832738445) (lf 9445818463007429755056) (lf 1523868))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 6376104027) (lf 3326223)) (node (lf 46730922074117) (lf 12282282134) (lf 7046996005) (lf 3424597)) (node (lf 88521223397517) (lf 98530627489893313900199942) (lf 1957999) (lf 1278087)) (node (lf 303109) (lf 62128917192721) (lf 7986798647) (lf 11274838056))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 123709890863261) (lf 3522857)) (node (lf 47832446984211) (lf 1432179319744348190) (lf 128108608413863) (lf 3490145)) (node (lf 10805829787) (lf 128107132035271) (lf 140203773452463) (lf 1695879)) (node (lf 127004935774371) (lf 6107619411) (lf 69827243663455) (lf 1409103)))) (node (node (node (node (lf 1597587) (lf 1573050) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 122609976533143) (lf 141304358904001)) (node (node (lf 927837191354318982) (lf 131955757547606) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 53332690051153) (lf 3162431)) (node (lf 31338296188951) (lf 9371806279240076607646) (lf 15638257865) (lf 3375473)) (node (lf 123705863954585) (lf 1925339) (lf 132507192107217) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 1695936) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 53332287234073) (lf 3482023)) (node (lf 7674638256168252833928) (lf 1499191) (lf 9445746397716005191888) (lf 3162443)) (node (lf 972865490711134356) (lf 1613893) (lf 1941613) (lf 3473789)) (node (lf 6644097059) (lf 778319) (lf 974899) (lf 1278031))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 14967070875) (lf 3408153)) (node (lf 86321931657363) (lf 31339772715033) (lf 1603338648525766692) (lf 3359063)) (node (lf 720662262378037388) (lf 7896134315035445444742) (lf 69826572574767) (lf 1409159)) (node (lf 94569074278532) (lf 132505178579145) (lf 1908953) (lf 13892911144))) (node (node (node (lf 95117487743109) (lf 14362992726) (lf 95117487743109) (lf 95117487743109)) (lf 1369155862660497424) (lf 53332690034775) (lf 3244337)) (node (lf 100615582834835) (lf 106115691405471) (lf 1071984270166769830) (lf 3391845)) (node (lf 10671579287) (lf 119311039013001) (lf 9372026984762097385646) (lf 14362402902)) (node (lf 127005338427555) (lf 46734814781461) (lf 14093884496544902398014) (lf 15033794656)))) (node (node (node (node (lf 1409359877) (lf 1523791) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 999917878962077846) (lf 17248821441)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 8855301943827497287824) (lf 53332555800657) (lf 3178821)) (node (lf 84626873552489231146975240) (lf 106115624206496) (lf 16175145129) (lf 3482023)) (node (lf 123705863938201) (lf 6241787981) (lf 141303419314353) (lf 117657945423896))) (node (node (node (lf 73735) (lf 15436611686) (lf 73735) (lf 73735)) (lf 1062946280693907620) (lf 14564384969) (lf 3211529)) (node (lf 10403094675) (lf 65425170161703) (lf 9445746397715736690848) (lf 3342667)) (node (lf 1269787) (lf 4899512325) (lf 925805) (lf 3383707)) (node (lf 93469629776035) (lf 1827023) (lf 811091) (lf 15033663584))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 11745452199) (lf 6510321755) (lf 3522841)) (node (lf 85771907383428) (lf 104466155389082) (lf 61029808365639) (lf 3490135)) (node (lf 990879889489035404) (lf 44535120453701) (lf 110620845065368920025317422) (lf 1523847)) (node (lf 30239724216359) (lf 123709085524113) (lf 1007723) (lf 126455112319016))) (node (node (node (lf 253969) (lf 15436734566) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 69825498701855) (lf 3391797)) (node (lf 118209782161559) (lf 140200686117047) (lf 7047274569) (lf 3539301)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 62129856946225) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 12544182333624451366932) (lf 141304358887615) (lf 12483739702))))) (node (node (node (node (node (lf 1106053) (lf 13893025846) (lf 1106053) (lf 1106053)) (lf 89462576903014139050622984) (lf 103367511432038939215151126) (lf 140754602934462)) (node (node (lf 1433745) (lf 14362001492) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 123710025162911) (lf 3359031)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 7584161865) (lf 3506535)) (node (lf 53328528744465) (lf 1695949) (lf 13577312605488510992464) (lf 10470227992))) (node (node (node (lf 9463472261) (lf 15436562534) (lf 9463472261) (lf 9463472261)) (lf 163834346455083) (lf 48934106603545) (lf 3195139)) (node (lf 10805715085) (lf 3691405331) (lf 12986944728738332016672) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 140750441808032) (lf 7449976939) (lf 3449251)) (node (lf 123705863905425) (lf 14832738501) (lf 8892402629997261095088) (lf 11275567144))) (node (node (node (lf 1237127) (lf 1695939) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 14564270233) (lf 3244303)) (node (lf 46730922074131) (lf 104465886920854) (lf 7181492323) (lf 3277139)) (node (lf 981871590655615122) (lf 112163408068740) (lf 132507057627309) (lf 3539327)) (node (lf 2751766533) (lf 62128917192777) (lf 8523800663) (lf 100066832859176))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 6241820749) (lf 3408169)) (node (lf 30238650343447) (lf 1564735) (lf 108203214782563297027211302) (lf 3375457)) (node (lf 4228112407) (lf 99135754527527676485877768) (lf 132507192058031) (lf 13422878792)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 1007709) (lf 1573036)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 89464347826477860678582280) (lf 122610110881991) (lf 17249067233)) (node (node (lf 1433759) (lf 17046683732) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 8265145767599913156766) (lf 3506487)) (node (lf 18143619768341) (lf 140200551833759) (lf 16175145191) (lf 3285391)) (node (lf 106113677910173) (lf 1794255) (lf 13577312604388730732592) (lf 12483493912))) (node (node (node (lf 10000375941) (lf 1597632) (lf 10000375941) (lf 10000375941)) (lf 1053937981860438178) (lf 53332287332425) (lf 3326211)) (node (lf 11879587985) (lf 466965) (lf 141302345474265) (lf 3457353)) (node (lf 119307280507017) (lf 811075) (lf 15906726059) (lf 3391869)) (node (lf 8265006124671624773776) (lf 8707854109071898083468) (lf 1007735) (lf 1573020))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 104576584825608357357961242) (lf 3178773)) (node (lf 5704458261) (lf 104465886920854) (lf 7315431461) (lf 3473749)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 69826572574827) (lf 11274616839)) (node (lf 95119098552483) (lf 101553310987325458780586000) (lf 7986667575) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 688207) (lf 110512261243017) (lf 110512261243017)) (lf 62125695639569) (lf 123160135155916) (lf 3195179)) (node (lf 47832447049751) (lf 1432213954964602910) (lf 130857454854342) (lf 3514795)) (node (lf 10805829783) (lf 114912455614601) (lf 9372026984762366017742) (lf 688135)) (node (lf 100617059377319) (lf 5839151123) (lf 69826438225983) (lf 1695916)))) (node (node (node (node (lf 1597603) (lf 1523779) (lf 1597603) (lf 1597603)) (lf 128104984289447) (lf 122060287959238) (lf 141304358772929)) (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 53332690051105) (lf 3277119)) (node (lf 31338296188949) (lf 141300197744817) (lf 15638257833) (lf 3408241)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 132507192074417) (lf 10201194520))) (node (node (node (lf 13221798021) (lf 1572948) (lf 13221798021) (lf 13221798021)) (lf 130304007577765) (lf 123709622509769) (lf 3514795)) (node (lf 1204243) (lf 34638441930791) (lf 8302034753247350751392) (lf 3195211)) (node (lf 972861642219094152) (lf 46734412161093) (lf 7584194667) (lf 3506557)) (node (lf 87650737709102135901454371) (lf 909391) (lf 1007715) (lf 1695900))) (node (node (node (lf 40134926082057) (lf 16107044931) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 122060556427418) (lf 3424537)) (node (lf 86321931657349) (lf 3825541145) (lf 1603340847549022244) (lf 3408215)) (node (lf 990879889489084564) (lf 8486430125394151096454) (lf 69826438324327) (lf 12214255623)) (node (lf 1368103) (lf 132506252353741) (lf 17248887001) (lf 11274977320))) (node (node (node (lf 95118293082253) (lf 15033172047) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914795094032) (lf 69825498701915) (lf 3309873)) (node (lf 118207768879251) (lf 140200686117051) (lf 130857387475110) (lf 3424613)) (node (lf 12819095707) (lf 128107132035209) (lf 9372022478413690945710) (lf 15033171975)) (node (lf 127005875298467) (lf 48933972254741) (lf 14093884496544365527102) (lf 15436447846)))) (node (node (node (node (lf 2483101701) (lf 1695930) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 122060220711062) (lf 141303419248833)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 450611) (lf 53332555735073) (lf 3195205)) (node (lf 84628054144109948558278664) (lf 140750441922736) (lf 132506789159081) (lf 3539313)) (node (lf 106113677893777) (lf 7315529805) (lf 132506789224625) (lf 123155503644696))) (node (node (node (lf 188423) (lf 16107700336) (lf 188423) (lf 188423)) (lf 8707655931444491223180) (lf 119311441666201) (lf 3227913)) (node (lf 10403111059) (lf 93696104730989123407855654) (lf 9445746396616225063072) (lf 3178833)) (node (lf 102815008792731) (lf 5704884293) (lf 7584194637) (lf 3408255)) (node (lf 1351717) (lf 1958095) (lf 811059) (lf 15436316774))) (node (node (node (lf 92918464454789) (lf 13422420040) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 6241869909) (lf 3178785)) (node (lf 85772108734596) (lf 12752216234) (lf 108203214782563847118798918) (lf 3539287)) (node (lf 1302559) (lf 40136939708425) (lf 110621361578709332567638062) (lf 1572871)) (node (lf 56628003282983) (lf 132505178546321) (lf 1007707) (lf 131952670539816))) (node (node (node (lf 385055) (lf 16107044943) (lf 385055) (lf 385055)) (lf 132503030849709) (lf 123710025195735) (lf 3424565)) (node (lf 100615985488019) (lf 140200686117039) (lf 7047274537) (lf 3359079)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 62129856913489) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 12544200348022960848916) (lf 141304358756543) (lf 12886392886))))) (node (node (node (node (node (lf 1204357) (lf 12214501430) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582308) (lf 103367511405016791359471638) (lf 1153061708313116862)) (node (node (lf 1695889) (lf 15033172052) (lf 1695889) (lf 1695889)) (lf 97318390276241) (lf 140202833862815) (lf 3408183)) (node (lf 7895918115861830975622) (lf 140200551866543) (lf 7584161833) (lf 3539303)) (node (lf 1297054836638023696) (lf 1679555) (lf 13577312605488510992432) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 16107651184) (lf 10000343173) (lf 10000343173)) (lf 102816082665643) (lf 53332287348809) (lf 3227907)) (node (lf 10805715081) (lf 466995) (lf 12986944727638820388896) (lf 3375433)) (node (lf 119307280507029) (lf 565315) (lf 7449960547) (lf 3187075)) (node (lf 123708011454617) (lf 15906480325) (lf 9445818464107209818288) (lf 1409180))) (node (node (node (lf 1368199) (lf 688195) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 1008925627905540248) (lf 3260687)) (node (lf 5704425491) (lf 12752183462) (lf 6644342821) (lf 3375445)) (node (lf 981886983952621714) (lf 1630279) (lf 131957302051020) (lf 10201653272)) (node (lf 335909) (lf 53331750363153) (lf 8523800631) (lf 12483625000))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715651750) (lf 12839366271999406669900) (lf 3424553)) (node (lf 47830836387863) (lf 69823216672815) (lf 131407277777095) (lf 3408225)) (node (lf 6375596055) (lf 99135754527527676485861384) (lf 140203907735727) (lf 1695751)) (node (lf 96218610196643) (lf 6107603027) (lf 208915397443676) (lf 1409091)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 89464347826477860678565896) (lf 122610110881943) (lf 17249067201)) (node (node (lf 1695903) (lf 123159664394326) (lf 1695903) (lf 1695903)) (lf 132503030833297) (lf 9371954918371161129118) (lf 3522871)) (node (lf 13745439023113) (lf 9371810785588751483038) (lf 132506789404873) (lf 3309935)) (node (lf 123705863954589) (lf 1925327) (lf 132507192107241) (lf 12886147096))) (node (node (node (lf 11074117765) (lf 13423345736) (lf 11074117765) (lf 11074117765)) (lf 97318390292645) (lf 53332287332377) (lf 3350935)) (node (lf 14027071633) (lf 303125) (lf 141302345474257) (lf 3490121)) (node (lf 720660063086346376) (lf 1614019) (lf 16040943787) (lf 3416479)) (node (lf 1335331) (lf 663631) (lf 974947) (lf 1597596))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 14967087323) (lf 3211543)) (node (lf 5704425477) (lf 3825655849) (lf 1603340847951921220) (lf 3490133)) (node (lf 86322065875085) (lf 98531217821735768159698950) (lf 69826572574823) (lf 11275395112)) (node (lf 95119098552453) (lf 101553901283135817486237712) (lf 2105577) (lf 109962437656616))) (node (node (node (lf 6198790635083801870468) (lf 1695828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1369121227842846736) (lf 121510666272924) (lf 3178801)) (node (lf 84022336846697872777953286) (lf 106115691405495) (lf 130857454854310) (lf 3539297)) (node (lf 12819112095) (lf 119310502125705) (lf 8855513644349823500462) (lf 1106004)) (node (lf 127005338443943) (lf 102157552558725185994768402) (lf 14093884496544902529118) (lf 1409108)))) (node (node (node (node (lf 873787397950718084) (lf 1597626) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402121) (lf 122060287959190) (lf 17248952545)) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (lf 132504104607889) (lf 53332690018385) (lf 3350935)) (node (lf 31337759285257) (lf 141300197744801) (lf 128108608430249) (lf 3441009)) (node (lf 88521223381137) (lf 1679437) (lf 141303419363537) (lf 13892780056))) (node (node (node (lf 7231862348606289805445) (lf 14362869846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 15101272279) (lf 3547567)) (node (lf 1543675923) (lf 34638441930775) (lf 9445746397716005191840) (lf 3244363)) (node (lf 972865490711134344) (lf 5167980613) (lf 7584194667) (lf 3539325)) (node (lf 11208532131) (lf 1712335) (lf 1007699) (lf 1278036))) (node (node (node (lf 79791760533807327459983364) (lf 16107724912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 1810525) (lf 3473689)) (node (lf 85772108734610) (lf 1405154423445192728) (lf 1603340847951675428) (lf 3424599)) (node (lf 990879889489084556) (lf 8486466157489704943750) (lf 61030076833839) (lf 12214919222)) (node (lf 30239321546787) (lf 132505178579089) (lf 17181769944) (lf 117659019165736))) (node (node (node (lf 95118293049477) (lf 15034081376) (lf 95118293049477) (lf 95118293049477)) (lf 1369155862660448272) (lf 69825498701911) (lf 3326257)) (node (lf 100615985504407) (lf 106115691372719) (lf 1908841) (lf 3457381)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 1974385) (lf 15033491552)) (node (lf 127005875364007) (lf 12544200349672429731908) (lf 14093884494345342271550) (lf 16107536496)))) (node (node (node (node (lf 4630585349) (lf 1523796) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 1777753) (lf 1157564758318907584)) (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (lf 417827) (lf 12986944728738600517712) (lf 3211591)) (node (lf 84628054252200188107210772) (lf 140750441922720) (lf 15638012073) (lf 3359091)) (node (lf 123705863938193) (lf 14027432133) (lf 141303419117745) (lf 126454038577176))) (node (node (node (lf 319495) (lf 17047224446) (lf 319495) (lf 319495)) (lf 1062946280693907596) (lf 14564384921) (lf 3326217)) (node (lf 84672462880915) (lf 93696104730989123407855638) (lf 843875) (lf 3244369)) (node (lf 102814874558611) (lf 5704818693) (lf 7584194637) (lf 3441023)) (node (lf 2751766563) (lf 1712209) (lf 679987) (lf 16107405424))) (node (node (node (lf 110510650499205) (lf 13893173320) (lf 110510650499205) (lf 110510650499205)) (lf 16040452267) (lf 53332555767885) (lf 3359011)) (node (lf 1237015) (lf 12752216218) (lf 108203214782563847118798886) (lf 3490139)) (node (lf 2214846487) (lf 44535120437257) (lf 110621361574202983892762670) (lf 1572999)) (node (lf 56628540153895) (lf 132506252353681) (lf 8523833451) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 140202833862875) (lf 3473717)) (node (lf 118208171532435) (lf 140200686117023) (lf 62129454243913) (lf 3408231)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 62129856913457) (lf 16107233392)) (node (lf 1384489) (lf 12544200349672429617172) (lf 140203773386943) (lf 12214362166))))) (node (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 103367511432038939215052822) (lf 140203706269886)) (node (node (lf 1302663) (lf 15435874388) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 140202699612375) (lf 3424567)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 7047028777) (lf 3359083)) (node (lf 1297089471455674384) (lf 1794253) (lf 13577312605488510795824) (lf 11543969816))) (node (node (node (lf 11074084997) (lf 17047175294) (lf 11074084997) (lf 11074084997)) (lf 102815948431523) (lf 53332287348761) (lf 3252619)) (node (lf 11879456905) (lf 417829) (lf 123710025179297) (lf 3408201)) (node (lf 88520954929289) (lf 581699) (lf 109412288176133265261609002) (lf 3219847)) (node (lf 123708011454609) (lf 15906611405) (lf 9445818464106941382832) (lf 12215091254))) (node (node (node (lf 1630343) (lf 1597524) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 1794139) (lf 3293455)) (node (lf 1677893637) (lf 12752183446) (lf 7315726405) (lf 3391829)) (node (lf 88521223397525) (lf 56630687899719) (lf 130307833036972) (lf 1277959)) (node (lf 2751766533) (lf 62127843385361) (lf 7986798679) (lf 12886278184))) (node (node (node (lf 110511187435657) (lf 131954818023496) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 123709890977949) (lf 3457321)) (node (lf 47832447000599) (lf 69823216672799) (lf 131407277777063) (lf 3440993)) (node (lf 6375858207) (lf 119311039013063) (lf 140203773485287) (lf 1105999)) (node (lf 100616656707747) (lf 5704933395) (lf 2089087) (lf 13423181896)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 119311441649815) (lf 141304358904033)) (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 106114751733905) (lf 1843297) (lf 3277113)) (node (lf 31337759301653) (lf 9371810785588483047582) (lf 132506789404841) (lf 3342703)) (node (lf 106113677910169) (lf 1794243) (lf 141303419363565) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 1572943) (lf 11074183301) (lf 11074183301)) (lf 97318390292621) (lf 48933972287513) (lf 3449251)) (node (lf 14027202705) (lf 1387139474911428628) (lf 123709622460577) (lf 3539273)) (node (lf 7969714099905612644488) (lf 1630403) (lf 130857723322538) (lf 3441021)) (node (lf 2617548835) (lf 647239) (lf 974931) (lf 13423050824))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 14832853147) (lf 3375385)) (node (lf 10182981044251920580612) (lf 3825655833) (lf 1603340847951921188) (lf 3539285)) (node (lf 121506840682645) (lf 127008023060679) (lf 62129856897071) (lf 1409031)) (node (lf 92370051022980) (lf 123709085556937) (lf 2105561) (lf 11274936360))) (node (node (node (lf 7379382255801213173892) (lf 14362001487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1369155862660497448) (lf 1826911) (lf 3211569)) (node (lf 87421443301523) (lf 106115691405487) (lf 127558852591782) (lf 3375461)) (node (lf 14966595743) (lf 128106595147913) (lf 9372026984762365821102) (lf 14362001415)) (node (lf 127005875314855) (lf 51132995624981) (lf 14093884496544902529086) (lf 14362706006)))) (node (node (node (node (lf 1089541) (lf 13423296584) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 118761685827734) (lf 17248952513)) (node (node (lf 3288473609) (lf 131956428636256) (lf 3288473609) (lf 3288473609)) (lf 8855234388183685070992) (lf 53332689952801) (lf 3547567)) (node (lf 31338296188937) (lf 141300197630113) (lf 16175145161) (lf 3457393)) (node (lf 106113677893785) (lf 5436448837) (lf 141303419363505) (lf 10201235480))) (node (node (node (lf 1105927) (lf 15033958496) (lf 1105927) (lf 1105927)) (lf 792728653582860428) (lf 123709622509721) (lf 3178761)) (node (lf 10134659219) (lf 34638307581975) (lf 9445746397716005126304) (lf 3260747)) (node (lf 972865490711117960) (lf 5704851525) (lf 893035) (lf 3359103)) (node (lf 11476983971) (lf 1695943) (lf 1007667) (lf 14362574934))) (node (node (node (lf 79791760605864921497911300) (lf 17046683715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 53332555817045) (lf 3490073)) (node (lf 83572884127876) (lf 105015911211163) (lf 1892455) (lf 3473751)) (node (lf 990878240020267148) (lf 1646665) (lf 69826438291503) (lf 1523719)) (node (lf 56627600613411) (lf 132506252353737) (lf 1040507) (lf 123156577386536))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 97318524526761) (lf 53332690001951) (lf 3375413)) (node (lf 118208171548823) (lf 106115691372703) (lf 7584161895) (lf 3506533)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 62129856946257) (lf 15435874311)) (node (lf 6715398561535624495238) (lf 12544200349672429731860) (lf 141304358887647) (lf 17047060606)))) (node (node (node (node (lf 2483200005) (lf 14362820694) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 53332287348821) (lf 3162371)) (node (node (lf 5436219409) (lf 139654083887216) (lf 5436219409) (lf 5436219409)) (lf 417811) (lf 12986944728738600517664) (lf 3227975)) (node (lf 84628054252196339615170568) (lf 1153027620231053472) (lf 1080992019110232232) (lf 3391859)) (node (lf 123708011454621) (lf 14832771277) (lf 9445818464107210014928) (lf 131951596797976))) (node (node (node (lf 581639) (lf 13423370312) (lf 581639) (lf 581639)) (lf 1062944631225090188) (lf 15101272265) (lf 3162383)) (node (lf 1220629) (lf 93696104703966975552176150) (lf 876643) (lf 3342673)) (node (lf 120409073885339) (lf 97926090784102505085681668) (lf 893005) (lf 3473791)) (node (lf 2751766563) (lf 53331750395977) (lf 13651140118577370775602) (lf 17046929534))) (node (node (node (lf 92919001325701) (lf 13422461000) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 6510321749) (lf 3309863)) (node (lf 30238247673875) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3277149)) (node (lf 4228128799) (lf 99135754527527676485877828) (lf 140203907735787) (lf 1105987)) (node (lf 56628540137507) (lf 8265082710607389065360) (lf 8523833435) (lf 12215222326))) (node (node (node (lf 1187975) (lf 17046683727) (lf 1187975) (lf 1187975)) (lf 132503030849705) (lf 123710025195679) (lf 3506485)) (node (lf 118209782145171) (lf 105015911309487) (lf 62129454243881) (lf 3424615)) (node (lf 1318945) (lf 8560262142083443753096) (lf 62129856716849) (lf 17046683655)) (node (lf 26940786663461) (lf 1761367) (lf 140754603065566) (lf 13087719478))))))
set_option maxRecDepth 524288 in
private def p2287715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c3908285138a189431d898d0f1a000402b87fb01be047a103c82d0a7220bc414875b01961e3422189c50f8e071451a872f0e461bcc26784bd10721444276837f03a601241034a358a72179415585db0bb2238c1c080550d6a28ce390863a938b110c28e806b06fd1bc622f86c70de21cac50785e5055a2712518c8330a721d7441883e3083e117c1fa86cd0dd61ccc37b85e5102216cc2eb87ab0fc6133441e85050f8e09dc1428091060f0c1c46e4a2f8ac213aa516c35f080228ae4db86a48dab127c317c62f0da928a644e85c9101d289e44985cb101d289621a84149447230c3944a219186198250fc61d0ba91ae635c838091c70714282820c8cf310b4065845f0246238c33c4a1d897a13ec4dd89e1099d286e14d82be94330f141b1493b85920b1c12f893a942f10541b6841a942b0f8c210833707f2284e4a084cc9423110c28e806b06f5283e22f83f6941b145c21f85d4941716d41fb418780fa18fc392865b030d282607180df117d281e0e28a0585360aba501c1d30591233e19b88ce8cf319e43638937855e16f41fb4667926e199a500c1d3041527fe0f3890493fb039c2e582bc93f70bc416cc13b05b127e61a384de93ef0a2413c8090915b09b4456807c929f196426646f58bca19664a786f48ca71c8c32946358c6a19624fac64100f927ce1a389f1897a136a4f7c2e3064118c6318866693db07bc16246658e4619924f5c1d3068a13ba4f4c0ff0591279e35a838093cb238c36349e389aa27864968662919f12f4266471d897a0f8c2e383f9119e1b1439c871c93bf03e420b49dd892604724edc3370a0613524ecc0490419051605d814493af13442dc83f893a710ac4e949d5866e24924e9c33707f9274617182c4939f10bc0298122939b03e416349cb81960fe2093c127042d272628d85a88dbf079c16246b78c820244121807c8c531b7c1c086290d6d271e03b8240828b05c40a246578dd6195a4e2c5b3099d270e28483c306c5270607c82c8937f17240ee82ba91ab0c6c19182fd11a926f601d803d057d26ee27d81dd040926e60ee8501041126de39c86d0936b0bb416e46938c8a1c2c349464b82de02ac04840cf8002033c30f87250c9526ce07b8414936311ec20949af81ea024213fc27f012126b60f784ee93570a54140809093530f6c04846b18156095c04846218c421ac41c049a781f225524d2c54d08ea17ca4d1c4bd099d26863938622933f14a42b7826304ba0b6a292c5230a4a13324cec17508a212324cdc3e3080517d61b0809906bd17ce2fa85ab0be526662d885b70be1265e039898c92e7065c3f18973102126560cb8199106d264e130825704392646397898f8e461b224c6c983012204ec18082dc930708944c1498b833e186c190498984fa0c6412f821c930f15342c149858d660e024c1c2ff05b525ce0c4895b012209dc1128972860b0c141838090930312043014973827a05244b9497f844e0b824b9c973002925f618082c692870bbc4a1497b88ea17c24bcc16912b70b74170816d12b525de13b809092eb0c0c1634973839608da4b8c2ff012125be0f582ff058525b628e895c92d7065c096496985f60bf40484967843a06d410f496588be1292487c90f0df5258e17682c692c307ac048495f91c20fe24aec4430ba9256e12d809092b30a1c10f495786160b1a350c70b0d4125561a7841692a7231426f4951918a13424a7c7190e6125360f382c892970694220813492930be43004947802a2516196832f06f5250e178809092831bd438c86ca927f07ac17a82ca927b095449dc16d012124e613e81eb043924de318867c926b0ed41db837c926707b4048493184fa0242497c713125b1cb4378492b843e08740da81d092530bcc16e492786fa0dec1ce83428c5f18bc373492587c60fe2491c4bd0f392486221813492032404363491f923e0a0c143883a923f1f8c14887f48cd71c9c3354847908e005248ec76d10da024248dc7230de5205640a8759002924663e386170fb5245e148821c922b17b4489c7370dc524464608660921f1ce4388490d823a242e34187390c9d242603e83810c821c9c359490782f2180a482c2c5059205dc08246e98dd61ba2481c72b12031cb437248ff918e1c4a47ec5850bda23ee39b87108dff1c8c37f468d8c6a1a3239bc7390e6d23e637f87230e7923de0b880bb020523d62a6858491e711d424f48f188de17b2477c73d0d0f1c8c34348ed880623ae39e88e98e461b52473c17308a51a0631a868091cb047c33c88e38e5a1942470c6330cfd22ce17c88b291bf1c742df463780fa015c31f87250c6d237609d82dc91b7172426e85bb057d236603982408c931a8c316c07d0c5a192246bc073016123560cd809091a7064c0d3809091670bf414888b301212346301882d05e6205a459c0651165233e1f185be919b10f443048cb8cf61cba319c6330d99232602480b0918f1cb439548c58dde230e39c86fa91831ce434148bf800201f431187270c81189e00086270c4922f633e88bb8e321bd245cc72d0d8d22de00088b58702189439086b488db0e4423648b3843a087c0da81fa8cf718bc33d48b187ba0a4c2d348af8e5a19e2456c63f0e4a19b2455c2d7047906360ce818d012122a640b88a7903a229619b83f49147172c0738427080922860f0854f09b9) (q (ReplayFast.packedGroup 6 0x188c0004a8f80b6085a49ec0ab12792a3607f82c691bf16ec15748d78e72237a13dc28d04f60242384c22705b51ace03388d687030e042ac86b30e4e1c22545c26301212a2616b8236950f17b4542c46f08252a0e08082c695030b140f588d294ff113430143a9874e0ea411e4a7d81f210624ecc0bf055a276409b42c3808601141614a7b84520b6a531c1c50f0918fe31f8a6294e329c411c4a7985060c8a32dca5907e918fe17988dd13550d6624e83590801061603e81850c7e1c9432d4a77810602041884a75877a15242c44a7387720ed425c412f81ba0124097470b84d209ac175c2eb0d271a4c03e46458e161912538c5310bc929be1d3846a94db0a6c4df4a6b889e0b72534c821104e11d440f48d787b6235a533c07302a1292617184d30f02250c413497392e629221a1c32d068529964b9834306fd298e179831e8a1b14342b085a694c325a40488279063d297e1a7841294bb034407781308ccf0abc333820494b716d42f24a598b720fc42684a5781e6105252ac3e307ed294e1dd83b709e1258616382c501ea2582528c0f90261293e1a28a36949b28f41624a4b83d60b12524c5a70b520e9c2948392948f037420148f18a9223c2521c0d3026d28f617b82f5012128de1988374946b011402384f0946312042094973865a0cbc1ba48b592d2121430248a3851e24c2395c0f5058d1bee184830b01211bce07c813488db0e2423646f187760ed42d346d18b5a133a366c28f01211b261f184048d8f0e4423546b78786162a35ac1ed0ad213b2341c0dd08de1052320c1cb044e08da31dc1cb03d2089c0dc456383da158c27646258526187e034821c87d30fa423884008af71cbc2f244d38bae17c2183c073032a05620ebc837146e20ec51881d7060d081e392861f0001075e1e1882d07920f041de8539146e1d74418882f10521d6c41983e308be075c2e685cf040e1bc439686d309a61bac3668a0f07ea15ec05f80cb018a033419887c70f1a1eac1ba837f038a0d1403386250bca1cbc39186f3099e16b425f84c10802000423888b48c4b16ac2ed85d9080210141c0847701ba1acc098872703121ada269c45f07fe1d74418882b0e661bdc2f285b3099e13340e282a906621f1c1ba89c506aa28f43c642079066117c1f18539146e13dc28288390f8e25cc2bd86c50d9a1ce437587330dee179440882a90b66134c103833106ea0d1436885ab080915ee22f8a0f07ea032c19889c50f19081e41983e3146e1d7441882a905561eac3f18a0f0d9a1bac37b84d306620dfc4e280690f1a263452141d79066117c1f183c3105a0f241e083bd0a7228dc41788290eb6081c2bd85e5102216dc2d585b30bae176c2ec883d07021ad435987210e4e1a7c312863b0c82075c50786c50d8e1b3439c872d0dd61a0c36886fb0dca1c4c37b86c908de11dc301807d05c60c0c3fd872b09ee14141a587c7114625b43c6472b899e1614154824505751b261f1849f0802266c1a5815d09ee137403e82450b09075e1f1882d0a7220bc414875b0196031406682ad05561e3402a800112da1f1c28286f10e5a1b4c331820d041209a40eb807d069611dc200457b88be0f8c29c882f10521d6c394872b0e5e1ce439687230da21c4c36486f3141e0fd406580c5019a0cc43c6844312da1f1c28281c50b0a133c13485ad097a130441c80010a22188c1ba8727068a1904200847700f9081e419845f07c60f0c41683c907820ef429c8a370a9215ec2bf8a350de21cb436982070d9a1bac39986f70bca20442d585b30bae266c26784cd107a071419886010f8e2714181878d1487039c3fd4207906614e4378872d0cc6117c50783f5019a0cc41034a37883e20ca183c833106e117c1f1883b0a7228c4417875b146e187418386f10e5a1b94389849d094a160c2c584770492026c03e863f0e4a196c3368a43141e1b3437587330dee17942d9826d148b07142674a4381960612183ca370b9e173429c83ff09ee140c2828839105a1f1c4b983070f1a0b3c3fd8a4183de13b42fc82c4860f1d74418806b043a07bc0f687ab060e204251fc17f09490c1e1838091032a04d409b80b7020d25ce3ae8831105628f43c6806b043e259c3d587e3039a00540688137032a25ca51ec45f07c6032c50786c70d9a1cb437586510e6619fc2f285b7055e06ec10c821f03de01243fd80e7023d28de22f83e30a7228dc27a84f70a06141441c882d0f8e28f44b6878d0196283c36286c70d9a1ce439686eb0d061b94399849d0bca11bc23a88110b6e20f430182e3060627f43fd4a3d8baa25743c682cf0ff628ee0f7821d06da13ba51bc45f07c614e4378872d0dca1c4c24e85830a9228d623784750bfe20f2518c837107620cc51883310a721d74418833d066e0f8c20f845f067620b451a84f509ee141426488390f8e28dc3c68443138a284403583bd015e0d1451d8a0f017e04dc3d5818901221ac412984ec94771b1436386cd0e721cb437586d10dca1ccc25285e502fe16ac09a8a3981ba101251bc45f0eba20c40658a0f0d9a1bac399867f0bca20442db87ab0fc60abc14282cf131a1fea51ac82d08be14e4133875d106220bc414875b0de21cb432886630e26162c2c283bd079215241038a0f0d9a1bac39986f70bca20442d985db0bb21eac3f184cf070207040e282a90d6a) (ReplayFast.packedGroup 6 0x29864b48b2914c12d0e14488d8908f01cc4234b4182ba059424f4b3f897e133259ec9e70982189a339c1f309d909c603e867304e12cee0c080e302412ce62a585ee8c530c6454189f688cb18a42324b3785f20b1a59ac463166714f42f24b31875a0ec424e4b2f86520c941fa49bd937a1d4a551c3ad0766160a0dfc4c1037d29d615d8aa30579298653a8a60962b01dc1d5453b8a662c5429d869a965b1524549473990da1ce2501c0dd14052cae0e984dc896f162c25b85f09653099c18f4b2785c61802592c2e705ca27d20dfc1bf099d0e6622b849e872f0e641cb83fc899709a41268251040a132c2c24b2384d216242c5824f09960812590c3ad0762128a58fc3c108ba127258ec3e508920fda58dc15f02c217c258cc3b3076217b258bc3290656235a58ac53309aa0cec34d4b1388f22822577c0cb038a2bba588c1f9161f003c0824b0d85c617ba585c5110ba92c261718318960f15342e085ec8a6714cc25f84ce960b0f9422b83f69607152c299858491fb13fc2a688fc960308140e984ec95ff022c040829895fb23ec2c24afb8092048a39cc0090e712be6237840295ef134437c86f70d0218cc15785bd13952bd6191831d05ee27da579c511097a208a578c40f05912ade4188ab695df10bc4eb4aa780122a9a01cc03b0072047a56fcadf082d2bb61a28aeb8a9213aa574c65d0cf91aee25e84fb099d18861e686210d752b9e49686a695cb0cdc36588bb09a12b8e40180130012004438b4ae1925a133a497c92f0b092b7e080848d08252b7612f81f895b713ac27782610add2b6606280cd116d2b5e2f688eb08012b5619b84d0896f11bc1de84b695a70f141df8ac292f7170c4bd4ad18b8215342f74acf8c561a7c1a54acd8b92077427d8ac893bb039c1f1842d0cee19fc4db86570c662772565c1dd159312f426f4ac783a608224eec72113ba0fda4ebc507066e275a555c00915552b1628884ec88f711ec1574ac388e611e44844ac1809a060c0914abf80a614241064abd8096082255dc3e707ed2ae621c882c956f004c00880090e0d2ad61a7851109d52ac65588122956717140ec8551057623bc2f7455980fa1c342ac4ab18c8e1952557c3c112112ab61a783769557004c00888149553014c4e14aa78026004436e473980261ce2551c1d915450a5e0578296954b1b1437183fd094a0cc41de837e954707544cf4a09875e19241a649a18a5215ba4c2c7cf0f9222fa4a2c1710176041a459c073046d183e1ee860f0b5121662b3852e90ab12ec2fd84b290a30bb418c872b13ed21361418318909329ec00848478512210e1ec80b088f722bc3424141828211ec229483f827e26d2415c29d053e189a3ffc13b06020b7a3e5c30305b509e613c828905b11eb629c87da85b3250c16c80908f1f07143d1476985360af23a4c29b05751ce600887008e5b189c29f89e6839f08f411b8541002600240e74727906208a40048831044e08a400887068e4b0bec459463f8c2218fa391c08712891c862e589a0802b1df400a471f8eea1c7a38cc7450e311c5e3aa87168e0f1d7438347018eda211a375c7710e011b863bc86ea8dbb1d2437046d98f021b72361c74d0db11a563b186c2865f011c197458f84c6163a1aac3b706a90d461db835086a70edc1a943938ed21a521a6c3af06990d2e1d7834a86930ebc1a4434d864e0d321a5c32706950d2619383488027004c1c9400980120e4a008c0110725005642a80148e3f213400a47198f1e005238bc7ff00291c1e41580148e03212400a46eb90a20052370c7ad00291b7642c80148db31f2c00a46c3907e005234ac84300290e3e1c78014865f0cbc00a4385870a0052196c32d0029000634a80008ceb1a5433a463d8d2a18f203ec6e100f90fb639083ec8d3f1c8434f469b8e4e2612311c7270c451a5e393869a8d231c9434846698d2e19a2354c7230d5116fe39685be88971bac22546c18dd61b62356c6eb0d591aae38c87168cbb1c6438046478e321aaa293c7390a4d06ce39c81b28b7f1c7c2df45278e0e149a225c6dd08950fb636083ec8c871b0c1f641b38cba06ca03ec64700f918ae321807c800318ac000458f8bf214a42c7856e86b310941ac49d9855627624b9c6f112e5267e01d8a0887030ecc1c049798776267a4a2c08d12f1249e4a289268c6f00e431b49a188462682450c5c9114129760c48a5c8c4b146c3124aa188722552076c03b01d9078e01e81e287db0ca41f6455b8766156a1e6c3ad079915661d985588abb0ecc2ae433f864a0cfa02bc03900ad015601c8054869b00fc1a6434b807e0d2a1a4c03f06910f2e1d683ca8ac7143c2b14a9f8606181a506c61514191ac61dd86b08c970ee4325406d808201b2037c04100dd0f7e1da83de87c30ed41f0410580860412083c043020d040e021810283f301140fc456d877615b20fbc04503ed07ee02281fa891b0ee42464341865a0d022b5c3bb0ad515be1dd856e8ae30eec2b8448b8772122a1aac32f06a90d4619783508ae70eec2b94353865e0d4a4cec3b9133923de02188f694eb25a430984850c0a29d425b4a9d85f218441904a9b8a9a2a6625e84dc952f0be43098320952b120425a4a93869e13aa4d0c3e301ce100a322c64500f9193600089a10c992a462f7858504d217b42c2816704d61a4e34982e88c47))) (q (ReplayFast.packedGroup 6 0xf8c2ea84f50a722e0c3e281c515e61bdc356863306e6205c19b836513960fe4024878b017e04da1b9c3e90976206c3ac83d9169108561f183e90baa206c3ac8ae5104a14e45c187c5038a2bcc37786f7136e18cc45483f70a2202fc06588230f521e2c2e38197042a04dc06e837316d2266a5c1c51d0a26205c5bbcb8310452b9627a8a0d0a32142c5724af989ea117c57c88250a32142c28b8ae58f8a208c40b8b7f038a12f45724af990220fa440d87590a722be436588bb15e607143d489310f892be622f83e3179a22a457c878a87d32ecc2e785cd103a204430686170c322094410853908be2f54394872f0e62230c4c786ab07d22ddc1f1881e96ef2084412882714a20ff44e98331102e2b7c41189f109ee261c1a283bd06e9294605f80cb0f521e2c0cb8a5087d3207440886191042117c30b88250a722f54397891b131e173c5d983f51152283c19883e90f8a1cbc4c7845f07ee032c3c5806b138a0ef45bb4bd78a0a071410242218442149a5eac5e50bae2f4e4138bd18c1a20425e7c5510a9624225e6c3e30196283a5e5c3c309fa261a5e4c51309e117e62fc826306192d465a88364978b14e419b8503168a04545a649658a720f0c46789650dd21bda076c0b501d90d66374835907e9240e2f28903093918be317840093e313dc2e0854d13e12a6e27b8a9a9787071426a49f38b8615344f945fb81f20b1c2fd84149767204430b8825178614e45d94bc38c32208440b842b10392ece408860d104e175c30c88210c2e20945e2878b083a2be440e845f083e179440f8729139a2b7c39b82e315a2208a57cc8110a22208c5e18af917652f16408861917892f1e28e8817085e20725e2c821134f10b440e43e98a7214140df845f0eae204c40c80cb019a0714062878b099e13544ed85330c46189c2d685b3097a0cec40b869d13ce1794411844306961ca44db83e9134e207a4eec2d113b92be615885c70a7212f428e87c509ea1d5c40c88111786037452286ef123626dc39b8715178a209c17c860d103a0f8c20f8af90c052f162a685d715212f0e26b857510361d6410ac5d1058e0b2451e81a1026a0854033851e86df0dbc0d0813496972d2c17c860d03162f064fb831a977f0f0c251490d921a1da25cec68b0d0e1b0439e8b9c8ccb19943298123055a0832476c2c505920b8c06e88ed0be52ef61aa843906a52eee20784ee977324041fa4bb18bba2ec25dbc3e308012ed61af84db11861a925d9c0f9103d2ec62ef8908975f0cdc40e4bad88ea2b0c504833506bd2eae1338216975316e426d4ba78bbe17b25d2c82309ea0d144f84aaf87922aba5d1c0e71743109c4fe85bd08052e7e2d4859f04ae15ca35dc1c50d752e7620185b512f52e6e1a284069733115c22e8ad8972313e425e8b90972f11bc2ff4b95878614242c44b93925a2912487c90f09b52e4636986d7125a191c32e84d106c2080426f4b8f89b61c0c37f86c10e7a100406dc5b516b9035606a800501b524c65c68b49147a062c498831a971b066c147832292170afc485811e97170f8c1fb8401171322e436949dd819627745034b878c661a2a5c1c4f9097a0f8c2108b83066e11542668b8592820fd25c1c421068e171c1f184bd066e285426686ef0dee26dc356840508020d7c1b0846f077a043425884410f152bce27a89db099e2bcc40b4b818196257a4f2c9e502392dfe1f18817084222a25bec4ff03ba153415f8b6309b92dee4778ad096c32d842ff4b79826a04cc0ca80d896ef117c3978733131e1ba450784a5017e05fc09b4b7584be09843004b73866e141c4e9894109a92dc60e482ae96df04f416e4b5593fa2d54390427f852609fa540ca8106412db621a8412946310d45184b6b866e12f421785c7068e285449286c50d96230c32384db0aee0d7a57bc92f0999257e16981c515ee16ec2dc895f055d2da623784b88d3f0d2434f89e695ef071457b464989ba136c0ed864896cf195c374811d0d06127a324c64906912d961eb837e96c7197434449af947a0b1416381f5135d039607280e1117d0a8615082a30c451a5e2b2848111a612e231cc33f0d2e18e236ac42d0daa1c82589c3c3085e014c29c8b13066e16cc2668ae706c923ee2f688fb0b052c9e2888823097a14e427a81ff104e291437788bb1182230c39885e50b6e2c9c5a587f8964f0b442e481dd09ba152459382ba83ff175c27a8511104614e425e85e50e521cbc39888c312361aac0ff84ce945712d425d846f077a1004515836296c3152426d4b5f85160c7a5aec5c308ea17b2576c5c3136e1cdc2008aed0bd90cce21583fd160a0ccc4844b5b89de13ac13081f696b30fe44f2811e96af18541eb843f09752a56305843515292d56360868a922b245424e4b5387c6108c22f85e50e5e263c06583f6924b108c4924b45885a117c5a285e496a3191c3654a618c26298252ac42314a92d3e21683c90306259256fc34f09d613bc56f8261072215ba589c42d0a72141402983371699042e22f83e30b8611d450784030216127a4e1c3c30a12179439787310e661aa435586e91386162c2c1849d04d209ac2a68b12969b117c1e185e506ca1aa439741ff8a9a17042c281ff09b92d2e17c860d06392d2651e831c968f10b450744b7863a0c8c1718267096d2d16397898f07f92ca6431834f1119) (q (ReplayFast.packedGroup 6 0x79416881fd02121d6428b8ba5103e0d540738b57057e2084342842711722f3440e4ba5964e1fe414d81dd0b920794168881d097a032c50386771182230c15f84df174303741a2841696572cac40b4b93964e0a6c3fc45bd8b92039c2148347172610142de85b9057e2d8c26f4b938b921b6c36b868d0cba0afc2dd84de96ff142c5174b77885a117c24f4a79887e29e25abc43f0c2a0f5c1ba837d005201b405280a716ae12e4226897294d3175c2f38b270ff2079407385cb07fe2084534897b0e861d0434686c117412d362de8404922717c4489849e965714040f2881d085e257a57ecafd0bdd2bde39d892d09992bce29c8af694f3182c2ea4a498186032431149d985420afa3c5c481086a106225bcad10a9a2bf20f2c811096e1f143c581e5102e110c59387f90eae20644ec88270c1a175440e85170a22209441182cd0536071429c85c903ba2bcc50e86ef11821d2415f81630e15276625b87c503ca205c59387f90b8a276427a85170a222094411853903ba153425e84dd17261bf24eccb270ff217142eb85e70f1612dc3e281e5102e110c40d8757102620644ae86170c322094410881d0a0a071429c82cd0536117c2f287a90e521cd439781970e6e1a04334891b055e135429980bf13b20cec09b826704d609a40338319158629224c4c73716b912de0f288170f1625b45e985e70f16079440b806b0a3a110c59387a910221f840cb884d026a26240bb831083cb1e2c25b81e50f89229e2668ae706bd07960f28bd114f10f1628c86170ba9079641383c50bae20440f2898f0e5e229c2f28a790c32208422f881c914f229c2ea85598a321562453c6170ab314e441241e5903a2c9c3fc8827078a17142eb87a9032e079422a845f1042186425d85d5096a0ef427a8519170611bc412853911f507960f2842b0ab107960f285599042186453c41e5904e175c3d48197078a229c1f1881f066e206c3ac89d3017e04c409b80f701e60124032805f0122205413e81e50ab213d428c88250a722d322acc21903961f821e2c357165610f440f881d07c61104410845f104e2dfc20e8b270ff217142eb875710321b144c789b70e6e1cbc373899b0802134c2f685e516ee2d041a382e50aee148c1e285589707144c28c88230a9a20925bfc43d088229a25bbc821083a10f4534881d08be1272595c43d0882207c4108b2b103929e63d488110fc2065c53c4a618dfa294645c83f4915317240ee89b906b6137a25bc78b096e207c21e88a910361d643d488110fc2065c18e832313ee03dc0bd841491531e2c4548821103a117c0e288110c1a185c41388250bae14e437a89da94570b8c0bf831891532da425b881f087a175440e84f5038a0cdc45486f909aa134429c84bd104a142c41148a9964e1fe416685d509ea1a043348a070f5220440cc85e38646099c4ec44b786ae2c9c3fc881b0eb2172c51588230a0e2ddc5288b690baa207428583e30842209429c82cd038a276c37786f90dee246c39b86810c661c5450388a90bc61ea405f87e108aa0c1c408819914c212dc4134b698c322042528ca2b10462ddc40e8821084a0f8c52888250a162da42ea4b7786ae1d641ff8351083a1104410881d07c6117c5bf8a510d8a209439b850b09d628bc2a488270bae2d725b4c617102128ae408881d17060d1c2808b270ff207742e583ff07c610845bb88210c3206945b48455145612d43d48049026e252c0688179020d2da61a38b270ff2172c1ab8b6896ef0d1c2808b270ff207742e5835716ed2e0e1a38501164e1fe40ee85cb06ae1104410881d16ef117c5b4462f8c5e1272238c47708e224225b4c4bd16fe137c32e86ca96c303741644b4988de2d82273c2f91292139c1624b2b88be2dfa593c1ff1039268e29c81c513452be62c98948931705ac16343e98336062c51e8bc083ff262c41281ff083a206c3ac853907d2205c21c8443087e207c3c58821179a117c4c7872f0bca1ea42eb88110fc22d2c41343e99316209429c81ff083a0cdc1f4843d086a1e2c41080cb14a216d45a243e99316209428183570a7207fc20e83e90eb2207c1a883e314a22084220878b12be1f145bb8ae58a2626b2528c3370a060d5c29c845f11521b2c4c788bb0e5e1334522c5b30bc9262e1f4881b0eb21ea440887e105162bd418d819b1479257e19b8b808b370be41b9c603081a0b1a10ac5c7080507fe1f485d509ea206c3ac881103fe207c5288215104e0be44a486030912260416382c504c2208407c841109ce024422f878b10460dcc21688250b3614741098817064205fc4b2459b904a13d43e2851f12be2c9c19880a5015a0dda10ac81107d2175440d87590bae08542858513104a1f1429c81c515e6246c39785e50f52117c3f08821033e2bd210ac1ff103e0fa42ea84f5104612f41b988250a7208543778a45119e1f1428e881686e70fa42ea84f50a321f1428b8759102e0d4c19b89df0f1610bc5c042158e6e230c41185c10bae15342f68ba5150907fe40883e90baa13d410a8423083e10843c58821102e069428b85110a3a209441187c50a7212f42e381c5099e1bbc461837308aa166c0ff88268b370be44a482c50a922caa10ac81107d2175440d875915f2208410a84550f52067c25d8ae5104a166c1ee8a3d13152b9610a845507d21ea40cf84bb077a) (ReplayFast.packedGroup 6 0x2a9a4d3cbb9093924ce2da85ec91bf0d1c2e1842508ea2e3c2d985b915ad232e12d825f037122d659582be9033282c2f248138c220be418d429f838a0a7c06082ae8fc30fe42dc84cc8eb30f0c24e4757897e2cf2358c28f04fa28f4048869981ea0b2a19fc8df09a1081e1038699067d15a62b482fb0c0119c607a81348cab091c252849f013e059c31546538492091426e464b8382189a2acc19b0ab1164e14389c68ab3062c04845358a1a0fac4d444a3812e02642c5446585f20c7418d898b0d610fae2b085ff02f618020f2c099012a128a08cc9bf03ba16ec26e407b852a26ac2c988b480472c9c3fc81e5059e01ec2e6807b08ca175c011804903ca2c9c3fc88110c32185c41088250a7204640dd829b103a117c06585e511960aba08cc3eb0f8a204408c821e80f7008c02483eb0f8a206c3ac881100f6208c28987a90fc22e341418323043a062c499407b87d61f1440880230092206c3ac87a90fc22e34141807b06360c8c224817f03162084048825f043a13d428c851d104a205c4b2881c88cb0fac3e2881b0eb2209c408860d00f2156418d402380462042188c33b1689008e1f587c50046046614187e080f30a3c13e860d12d20c7432586028047207408c882100f601e40f2881b0eb21d5c409881908be0c443068617104e20942eb8023063205fc06581230f521944329818b0336231c37380910bca2cd45bb8b4f048614d45614023964e1fe430688270b8a0fac3e281e50212206c3ac82e3062a29a4232881f14ee1954048817b02e605dc33881d30046087c0dd88bd8536032c23d8748804707940848a1700de009401181510f5119c610e8219004e285c03746558c1a209c17184650bae185c412826304be14e42768823096f13dc25b431182320fac3e2807910361d6418d832302da0c442acc969171a1ea2188c2e307d61f140f28109164e209c1888a690106097c40f84650baa086410e84390997009c0374465964e1fe42e285d707d61f1427a85190ab22e0c57e8824823311243d4407b87d61f140f2841d00f620845e3870a80f7269c0f2407983ca099c40e88110f521124410842d103a099c40887a90892208422f81e501962c9c3fc84650c1a185c41388250bae171403c86c50d9e263c39b86350e5e048c2f2817f0af201ea03cc26710221ea42248821103a01e408c4465903a099c1f587c510221ea4224882108be1f840f280cb10361d6418d8323171a05fc0c58969024619e404888270ca206ec12d85d7118e29c2224c619033e0c8a08cc1e501960fac3e287571026206422f8bcd168e2c141fe89d3103e16bc2da833b102e10e428e85d50c1a185c41388250a72179439487330e6e1ba45b38b4f02fe2f3c03dcb0d063101e640e8b270ff20794133844910420604071807900f60fac3ab88130196117c33c842d023207240e0865104da22e433883f707ce189a224c449103e11940bf88110c320c8a232c435164e1fe40f280e307d61f145b485d5103a13d428985590a3a032c41188170232233c45d865488932c9c3fc829b164e1fe40f280e30892193c2658465024205845aa881c88cb11940f2470b8c321752265cb270ff20794071815f02421196211881c88932c9c3fc81e5118226dc4fe81670e4220721f5c3eb03ca2bbc45e882313d6144440b842900a6142c4128b270ff2039c2e58b9305a21d5c40c8449078e119431a868d170e132a232c6f9117a208c4f5850b104a14e427a846517851abe17d88d288cb22f441189eb0a222ebc40b444987d622f441189eb0a16209429c84f50a22205c0f28aef0852014c59387f901ce172c5c982d110262064591826b0e162e1c35786db0df21cd41b28337066a071426785330b6616e42f28403089211925c3c0e70c6a1a34090815f13f92c8e45e882313d6142c412853909ea144440b81e500a62c9c3fc82d10b16239638d866911c51c2e1f588bd104627ac28588250a7213d4288881703ca2bbc2148053164e1fe407385cb17260b443ab881310321c2c318864711761aac1b281bf06722c8c4fa862301822394503470b85a21a2432a84cb857e04840ec818687d722f441189eb0a16209429c81e515de144440b842900a613d459387f901ce172c5c982d10eae204c40c83c3170e132c0c083eb0d121cc44fe82bf03b227d417585d708ea23ec2f2854b08b2118434d43eb83ca20643ab8b270ff22e4c57789eb09ea22f4411850b104a144440b85390996060416880e700a610a41e18b87102618c432388bb0d560d940df858b06722c8c4fa862307d61c2c32780c1023d1c2e07385cb05a223044db89fd080611d438544cb85a2039c029842907862e1c090864f0caa194c46086310c8e1aac37389fd06ca160c5df84cb0bd611dc1754b87830609ac090858b0d56195245fc1d903aa22fa595c201023d27ae59387f903ca2bbc07385cb172622f441182d1103a108c0658a070cee23044db82bf13d61b22577c8bd1046079459387f905a207f4084881f103a032c503867f0cfa18cc45d8aef102e144421c834f12aa2d6c209800f020705e408148bd83ca2c9c3fc82d10b92077459588bd083a10fc21c8821103a207c073829b179a2e1c15f48bd89f622f440e4ba58bae179245ecba5104a2c9c3fc81e505a2032c50388bd13452e9659387f905362cac0ee85c909ae)))) (q (q (ReplayFast.packedGroup 6 0x15fc3ce85c717e12fd617d8bf38aca18022bfc16f00d215fc3124bf185f2180c163846f148d2cb616a87a1165a1e743c687950e8a099c28e860d0d6a2fbe0b78bb9971a1e0a596c02905aa1e843cb81bb0a3a1e3430685d5083a10fc21c879b0f320cb41f189578dee18cc15542d585aa1e5a196c53906e10b5619689570a3a0cb401482d50f12175c2e281bb0f1a18643cd845f0f0e07340e587190a721794394872f0e6e246c1b8879d177225ec2f78b2d0f312ee6171802316de1e0a5d7c5c5164a27d4350c4790be10dc625e84f7099d0b563cb832d0a3a2ebc1b882d50f361a3e385878c85ab1e7c29c851d065a1e5c5d785d70562179c1ab81fd091e117c2f2872905aa230c34786a11772075c5f787989773123c3cf87970bce14741ab8bb9083e2fbe56f834913e21e725d7c41d087e10e43cd879908be075c4abc3710f3d0cb6133851d0baa107421f84390f2e1e6c3cc83e308ea117c2eb81d70f3e03f619682a501f9248e10e857f92ce07ea24ac5c308ea26dc39b899b056a25ea196c6e30e5212742f283bd0a6216a2155c2ab141d03f62e18aed1246235a014c2670a3a2da410c849500520cb43cf80fd0baa10fc21c87970f361e642bf85818f2a01145ba895683af175c23a81d68aff1e842bcc5d708ea117c0ebc1d716ba15fc2bc890283af1cec3a088c70dd217942c0849c81fb173c01480fd065a1e7c24a82670a3a08640e9878d0f32147430686190f421e6c2eb8475175e1e5c29c83e308be075a5f6c7290bc92ebe3cc87a10b8614745d740fd80520cb43cf851d04ce087c031821903a62da421c879701fa1e743c6860d0c321e843cd8beb88be2f0629c85d717812f6e2e08a9a81fb1e540f781e903da03f438c432d8052125428e8267043e08645b4832d06e3185c3c6432d941a1e6c28e85d508720dc43cb87990f2a01142d3826107c6117c196895782de1e32196c5a90a622f4c3d085d708ea075e2f28aed0e5100a624a851d04ce087c031821916d2075c01485d5087e10e41b8832d008a0b3c4ab86f10b4e2fac1308bdd101220140b78989101d255e43e8beb10190cb64ab8bc703de2f4c41d402980c6011428e85cf17b600a41968bc681f703ec0484be78c1a185c44f49898bae2d4c29885a3179a15244c486c497b7011430b887d059e20340f381eb17b600525c3c8370c2e225a511c5c30bae11d422f897b12261cec08988b914a91c5e41986171111075e28e81d704ce2da410c821f00c601145e38831065b079c0f580910e0e2e1c180802283af075c24a851d04ce087c031821916d20cb42ea843f0872288c1678be917d62f9c38b4beb808a07ac51e809113160c825f4c87510da2f94438432d8c321474133821f04322da41968a2383a6079c0f48a2297bb0b3c4034a23859e175c40288091016117c2e0854d0a722e3c51185e4865b18642ba8063008a14745ee832f0e021c7c196838517ca0f84375843906e92f7630c8bdd17cf2f8c2eb81d3059e2014404845f17ca201c21c80fd03da14e44058bc18bca17045e040fd808a07ec04880fd12a92f962eb8bcd16a61b142bc898897c70b3c4014bdd8c3201140e981eb03de2f6c43a887917ba2f861638bdf85da008a5eec5c101ba03fc06d887097b728f45ed41d78aea125428e8267043e018c0248219008a2da40eb8bdd110220f4167880f03ce07ac51e8bdb0db12f7628e8267043e018c10c8b690c1a255e4188bc703d6011404881e712ae03ec3834bdb970e02420ebc0450a3a175421f843903ae2dd45ec816f14ed2f661dd83b90bfd05be0488969064205bc30141d79102222c44c889301960b3c5e681d7101e1b3c51e82c70c6a0c8406e817f02352f56167880c97a716a42d3826117a314a42b94bc797261fea5e0c54d0e52230c5c740db88ea15345c787030dfe1b0439e80db08051256133851d0432087c5b48494975f17543c687a10f321e7438586170f361e7c2a685d716ba23e45c7c4bd09ee137224ac51d171e2e0c20e85d517722ebc5c9860d0e16185c16787970f421e6c3cf85c50bae117c29c85e5092a1e741a7895502f2104a5dcc41d17661c2c419878d084620d25d9cbb3177222142138882977310b4211888c97671e5c3cd841f0f312ebe28e8045171e2e0c20e85d5005202440f68b930c1a1c2c30b82cf0f2e1e843ce879b0f3e17142eb853908be12542f24b93859e1e325c7c41d00c6011428e81e7171e07ac048802987060ed41db802906e92e3e5c78b930e0e1e3407d842d08460b1c41b883502f628925c9c08d083a1c2c51e8a83058e03ec375841f0e3d2e3e04688330e0228f45c3c0fb058d2e0e20e87890ff61c2c404842d10090fee28e806b043d0ca6194832507f52da628e8b3d80d2087a59ac17102092cae2e0849495b70d3c4aa8adb082603dc1c8848c892b1cc435587290e6e13dc2a68987092a17b2594c131004a04d2593c7c716470b4c3c64b0d8f8e12a616687fa805300a41a1405d869e2554549841309de2b6c02183bb04c2120c254838901220df41ba805d06852bbe1ec837e95af2ca43cd8885154f1f5c4afc42f0a0e257a53bc1d7106929c63db8783179a1ed2534c219014e086a4f5c1ef058a2c9c17687aa86db011c164840f06da241410d821d000a003c14281d0935307bc28984ec86db0db41a847b38f66) (q (ReplayFast.packedGroup 6 0x2cd225bc8350223170c08888328237046c2f3851d096e1a3c506843f0e161754418883900ba07bc57285f909da0b14164804705fe15bc0bb890507120244002834300d22bba2fcc1ef09da0b1416481770bf11a3e3ba8875112a27ac41b86910045046e07e851d17e2046c5e344b7805212dc347469185da0b1c16281eb0cda0a3c048817113691a3e24a883710ea1dd45c389310f7112de28e843f0baa09d424ac5c10a9a14e427b82e90b0a0b8c38882c51186074c5c740fd8a3a03f43cd843f0d1d03f601484b70f4203f424a85d70f2e1e7c247851d0d221e740f789ad09da0d3c2a487991766170c23a83e311d91a463cb84f70a9a19d629c845f0b0a23fc2f2449581fa1e7c25b87a1005214743c485c50f2e117c2eb85390bca1ca43988737092a1aac21c85810f3a13dc47a4581869e2a4c478841281fb1e5c25b87a10a3a175c22f878d0522185c2ea841d08721e6423a83e301f912563cc84b70f42123c3cb8bb30bae125225bc4b70aef18343c644b7896e1e7c3cb87950e8a14742ea841d08721e641f189570aee01e43c645778a3a14e42bb879d06e206ec10c8b690b0115de28e87950e8a1ad42bb878917de2e4a2bbc51d14761752149c29304fe1bec2bb45798df602442bbc907058d12de3a287950f1a147430485d508722fd4148816f0a6a01a41ed8b6906aa0de42d4803301f50ba62eb8539096d0b5620f845f08ea175c39786e70e7a179424e857716b90aae2e18110842b147408d411188ea044208dc43f0e1504461f1811b0226044416a8a0e8237109c22f849f0dc61b944db88b91336043c52a40fb874a0d0a06dc3e30b8e11d406d854d03a623b2014c579042a0aac01481bb04ce046c17488311066032c07d883d0c1620dc216845f00460c0c16281ef10720dae29c832d0dee246c319872f103103ee2ba851d14e2179c30e843f00460dac41c81ef00ba13b410e82c9058a2414131806901f50dae53885c10a9a0cb437788c30f561f8c5c7898d03a6187a174c267023618641b582e917be099c33a851d14e20b140e9820f03d61a443368935083a10e45f4469197d61ed233ac51d14e221d45ef82c503d61ee4336c55906310ba6133836b0c32147453886750cda21d417488948ceb1474538886d05d2221a336c42d17ca008c17682c5058e06d40f7888f01fe1b840e687f286d71864306851d14e2222c440889906d60ba444e436b88be10b406581bb06d614e4196865910310dae0dd86cb11760cb206dc54d0b862e3c06d86ff01ba1cf416382e313490ba60f7821d00d2293208dc11b054b2f9c41e86091075046e13a8267054a046c13942a58a3a29c40f7821d14a601a41528a4d10750a9628e81ef043a1c5c13a8b87085a2b941a7836b131209ba13ac6150c3220ea139c89b0c2e20e208dc717170e117c21685d701960ac428e835703fa170408d817f0302026c13983b108e60ba4362898f0e5e179429b853f054a09d458b867485d3170422f842d0bae032c59783fd0676240413a866f0cda1a6c34885530bde091c17449018e76231c2f285370cea09d2139c5c108be175c1338901165e2c141fe833b04e61cec3a088c70dd21794598849d0a6e1882139c5c1163217b4124855304e619d633a86b89203175c362898f0e6e1cbc37385ed09a6179424e854905c614c41de85a3063220ea271c42d08ea2f3416acb891335046e38b8b87085a046c1378475179a24045bb426f906a185c448411b8e2e2e1c22f842d0196147421c826f0e861cdc31a8aa50092083c5b0811a84df10e425e85c10e2e2e1c22f842d0bae032c28e826714e207f458c826f0bda17bc23782e308260b141a281d3041e138c4618aa484df12f42e08b8708be10b42eb80cb0a9209242a982d516ee1b8c37282a511ae2c5c45c88c704de0f9440c866f0a7e1a6a16ac439170e117c21685d70bce032c133835708de11cc23c8415082603741db8bdd0bca14c429f826f05aa19bc30b88530d350b5630e88110b461f8c16a87aa97bb1cd43978635131e046c1fe8097067a18da2bec2cf0fbd15e61558215178e1834543861717aa18645f8857d083a10e45fc857917b92a1e167880e8afb0aac10a8bc70c2e2f5430c8bf10c1a00a40dd8bf908be10b416780cb101e175c5f288070a721794394872f0e6e263c48d8b47065a16bc2dc880b099e0d3c2be8a8684cb0c6413285589447231c2f2457f8e0e185c00a42158a3a099c53882ab0baa107421f84390afe0854511802297f30b3c4024bf1859e2022511cbc714462e3418d886d1285288e5c6831b05c60bcc4a1888110e2288c43a4a718082011410e42158a3a175421c843f083a0aac133802317ee20d441b8a771066117c5e683e30d8a263c4db86e7042a20f423a8989077a127210ac303058a0b1c30181ef01ba11bc10a8838948f07bc5de457f8a3a175421f82670afe27ac5238a71106d291e2ea843904ce291c0118bf7106a0f8c4194a7197ee008a523c5d5083a29c43dd87b70d8a171c4db87ab17e2008c3df82ed08ea291c1634bf785da0c6a2bfc7a7059e0aae155878c85ab0f6c4c642ab8afe22e416a87a10f2e147430685d5083a10fc21c879b0f320f8c1554b2d85f20b1419081eb0ab115fe16a87a10f2e1e543a282670a3a1b4c596879f0c12175420e84390f320f8c3c68bf50a6a) (ReplayFast.packedGroup 6 0x20e40f7852b0b2e1f8c10c81cd03960b2407f857e8aef13e425e8ad48a5707bc27644cb85261e3219cc4f9097a27e2087c293021e2f1a186c5b51225045619a8339116d043e08a85190baa1074149823b0052045c418890704fe0c3420681d30f1a20e441a883d105a20cc19b84f9097a17041a3810f09bd103616481770589043e37e870311721b04492810f0d910c361a9827f02022a0c0bd841a822f2b940f78047022d045628c85d5052600a45388115178e2b940f7811795e20d4208ac519047600a408b83bd0229045e2d485770b4d045628c85d5022a10d420e8293047600a408b85490b4214c441a882d107220cc19b834709f212f44534117906a20f4416883910660cdc2e1834709f212f45da41158a32175420e829300520c342d483bd0f1a044e4168837107220cc19b845f09f2044c25286e50dce22e435489d3022a0d92089c337022e044c526430d805214642ea823b099611145388353052615dc2d383a107be020c04080a9043a0c3402d8547072214ac246840d05820b6c011430d92ce087410f892b04620c34163857381fe1c1a186c30d05820b844ce841a8997132c2d085a707420f7c0418590899715dc2d485730106098426545738ae60e241ef85918152248a2bbc5290b2215cc5e980830997264c2658218881f175c2f642938a32185c2ea841d052208ec0148293081e10d42bb8a8717f22fc42eb845f059e032c40089d3066e15e64c78b450dce14c42d483bd147e0c8a2bbc5190c2e0a4453886f11772008c4a1831a895f16842d383a1015a0f7a207c02904760a4c28c829114e2185c37885d5088a103c2b188d3094f185c191440f8522103c10c821d004e01bc04188b107ba15cc29485a8881f0a445e984af07ba0c8412f81fb000e01bc4b342938a320a4453886170de21754149843515020d4451e8ae5094e0f745e982c8852714641488a710c2e1bc42ea84450526103420784a702022b9419082c517a607ac0568090894f0a4453886f105ea28f4160821d09de02a42d48bd10b4d10361648a4708350a4e28c829114e2185c37885d5081a102c16382c915ca28f45e980ad064508ee3b6823b107615dc11d84a7005214642ea8831178e20b44838837083a25c447a8579052620cc41c845f066e13e425e860f0a6216842d485490152087c10e81bb03a6134437786f7118618cc26e85af07e9183e2bb823b0052241c28c85d512e220e425e882d09f220cc19b84a7106e117c20e84cd0dee246c319872f14b60fd211dc577047614641488a7117b2255a11dc577094e1db449a802917aa225c3be887d10ce0be421888f5058e0b144a48603111205e40f7856d066e024444d852d0a52262414784f9097a134419081bb014608ec3fa44a78c1e1db449a857715de2f543be887d05f223d41628a81094e084c2ea4aef8a320a4453886af97b21aba307c76d0aee00a44188bc7105a241c41d85190baa25c421a88f5052620cc41c88350af2183c27c84bd0b8e0d1c45885310a92233c552c8c509b52a4e167880094cb0c8c18d82fb0ab129365a889d2936b1b0437b46cd8a922e5a253c2f90c060ee425384850d9a2a5a3b6c577126a00a43b68763105a0b3c51d88008edb15dc49a89b50eda20cc5fc8a3b88ca25224dac337126a10bc29c89890552276a4c4c93501960b3c2bb8bd90dee18cc49283fd08aa117c4c489b506360c8c17c82fb17e21d5446949b585061d4403c49898aee2f6441b8bc7120e20d43d588f5031a2a52272c4e50bfd25c6517856106a225be20585fe92af146403c881317ea0c8c0b780ad014a169c10e89670ac207ea357c07906361abc19149358aee1e343ca874500f20c6c5dc8968921f243c2c1457d8c0217fc0bd848a8aef15dc2e6857c920f002c001800d0e0d24060218045059123d60f58309058915f6305860d0bce00a45e38837148220cc41c882d054a10b429c84f7178a233c2da895682370864013821c80b70a1402d80fd839a087a014c11b0052147407e890114f223d441b85d505f210e42be4901907a085444c48f594f2183441b40fd823603f4014851d11ea175415289010c1a29044198839019610b41b5c45f06d523d608d802911ea240641e87811102008c47fc6910f7d23d621c811b11e31dd401188ed858e02ec16e457d8a3a15f4301477585f20c0c408457d97b20b0c16282c70c022dd40f7817901220d54082848b00d200141c38391068615b41ed8378896f14e42f2411b805203f45e38be3150e183408d807f01060a3c16788d50f4d046e07e8029150e14745e3860d17c6046c53889690635046e141857c8053175c07e851d023600a45e382cf170612dc40384390baa2fe430b80cb08be2f5429c85e50e521cbc39b898f168e16bc2c0880b06d70aa41b544b797f20aae21382aa805303f408d84b7005220cc3ba875d102220cc2168831091e179c155861d106a23b413f47758a3a29c4418848f0bce10b401182ab0c3a20d421c877500c6087c10e803303d60dfc1ed809111db0c04541477594e220c43ba80ff02021c1c4b381e700d225c4162477592de105416383010122123403483db070e2992014c023096e185c01482ed058a0114347849510fa1a443de468f85da0b140f7804510f21a443dd44b7823603f428e85d5083a10e425b802305da0b1c4da80bb8176))) (q (q (ReplayFast.packedGroup 6 0x150c0e74b6784aa2d9a5b4cb6909f6141444d4b698fb613dc3ec4aab85362aac4df4b6784f20c3a55fc5050a0e219a4f1c53909a90b6641d878d105a1f1c59385070a72278c55f41f1836a06dc0f888b305b12d8621e844311a52d5e41e860b106d2d460288a1892ff04fc4bf40c381862aea59ac26b04d2291a571c2f305b524be17782de8ff31534497414f9006053c0cd875515c6250c3fc4ae395c61fe2597c5a707421682571c14f0eaa200c2ac818b13561f7c11282df027e0524571823c829f1f7c59787f90fbe0a2c0a787551006250c0398155115604fc571c5430a822b8a597c61716bd2c8622f8804962f01d41204adf8be209442f6470d80fa1c321efc323063a0a544b4414f8fbe2b7c1ef8617029e0a2c5af87f90eaa200c4a1807302a222ac22783a715c52b7e1ef861715bd2c4e402895f10012bee22085d495bf1d5440187f90fbe0a2c5af854104522b7c4a143df8c2e0f7a363c3890d8d0f7e3aa88030ab2062c4d5819f1012065c3c4814b02fe1154402842d01960f7c29888190ca21b9425283bd15f62c4c2d34afb8196145c28c88010f86132c4e748199172231c40c43df833e1d544018559031626ac0a5819b15f62c4c2d285a10a2e0f7a589c26304ba0b7c3fc4afb8eaa200c2ac818b13560e7c2d2826306352be645c8936894f0a44191414f8fbe0a2c0a784a695e3089411b4aef827e0b72574c48114ad2b7e039823c95a715d438b4117822e1752564c481086e12d2561c999137d22a616681c5097a0a6c2e481dd057e1a14344892d0c62197445484d0955f0d3c5ad4a9389f62a4a555c68d0df12a4e25e85c903ba281c57484de82af04fc0ab4a91888222f253ac13f08a511b6041846c81b7107c06d469787761a5a219c50316250a4e193829286672c64548405d88660172194c329066511b6023846c916b0b4445a496585a229d20b7cbd902dd199616986648cab2c8432a44fd89fa2592454c501115116662cc8af88d2f186c34b410b883e042a495c5c7125504561928114951f0ec45694a8187662f3a52dc3ad155d2436167890c88e30ec423848bf807a22fa529c5cb174504662e48118949b17145be40e58076039247ec5c111f9291e1d88ac288f70b3c23d452b8b8e14aa149c3b10525268e27f89a2840f0c94103407b8b3201ea4f9c4fd16d526163a589849277240449d429f85a60a7a2a9c00d0aa5262e27b89f286170c2c4c545938a86164a51fc42d179928de28b8b56940f0b345034847834e211a2dec2d10b790d461428350919f13e44674a098c222fd24ffc109178d27e601f8a088e47020439149e584ea2e1a4e8c81b1555270e0238bbc86ab011c1aa4353808e0d4a4c9c15902a601d409e86d88d3f2204004869e908701cc4214989836e07e223dc29b019611ec15f49578212249c024806d16b202a451b493983fe226249ac22505b524ae210834707c612f427c833709a21bbc37b89b70d5a18cc202836107f2249606e8049017e04ca491c1d30ae5244e15289078a32175247fc22905c122f628c86150ba916f60ee85010b791a7e440801300221b620ffc69f02fe20f40ff880f05361e0444080cb021200a428e845f00461fdc141832306320a94171894300d20a3c10e81bb03a60abc45e867b0a7216ac2bd469f907a07fc407829b085a032c08480290a3a117c3fb82830d3e224c21c85d5054a2d9c29c87330cfe206415786cf037618d457d821e8d3f10b40658bcd01ce27920ffc1ff0f02220447f883c88db15b41a983d9097212c40ce846c8c1f01c40028033004e08b411882dd01620eac0a581428a5726dc4618ba908090a3e1478b3c86d70bb41624351839a2a3a149c47508e61a7a0a2c36b05a6051414942a98a060f0c21885d70a721794481872f0e621ccc23c86a90d561ba42c184a50a9615440c18bac85270a4c3e9414586d605141498832828b183c48382a9081a0b24162890106d60d5c24785750bce042417a89130a2627ac52984ef0ab20244147811b06a227ac28982f505da27a4295856f07120e44235814501ae054a489c293110d0aa61b584fd07860aa2483c60f03de0dac14983c3110e13f4154406f927207ac13e806f004e0862154c539130e1c4c1548905925a0cb246fc9011209234e023835080df020c0378938916328f454180908e0707ac17f82c48dbf175c1e189c308ea240a05dc0bb058d0dae307836b0dbe123c2ba85e705a61c0c3ec85110fa60aac3ea876d88722b7a381c54d0b821c0c4618737171e074c2eb89d115a11c0e37782a906591b7e16987cc86d7183c08480290bae217c21680cb08be14e41b585e510ca1ca4397851303de1cdc4c7852b058a0fdc2a482e30b5e17ba307c109099600a4549829317f1164618d831d04fa1562265c2cf05a61f0a149c4310bae2f120f4c4fd0a9a237a088c1e909d9043e1498bc70996043c30a8293047600a40898837106a20f44168431022115ce27c8ac88aa7003c4ff4113852620cc149823b107a1464149811305c61b7c4188907058e15cc17182c5150607ac048805b0fc5044e1498029105a043c30a8293106e132c22f81130e7622e406589d2822714642c885490a560ecc26585d7021e0a4c014860f0b82155c2a985f10c2a10bc414875b15a6044a307c293107116462eb810f052617bc2e085190aea) (ReplayFast.packedGroup 6 0x246c397883105161ecc22488750bca163e22f886c8ae30b34536456b910218245ec444b90fa1f4422582870a321bc430b88308a5f0e2c1c683b907060eec2eb89d1153e2202290c0b5057d112e1c683830a8d0fbe2f3830e8757106443842e98546037c15f42d98a1613aa159cb8d1286164214cc40d0e060242132c43f086a234a11fc139004106b60b1811c819f1fe41b84021801a089c4658021019e1ffc0f88be9035907c613d8543047906b64658227019e1ffc4bb87cb00420e24006856b047e06b40dd8237038a07c211fc2ed04c906b641c8bc51075033e0108389001a001c11388cb001e06b413c8ae30c8208f411b83a90a62150c1d081bb0ad609941718943033602c40ac80bf01ae019c11f80cf101908fe11f8b69059a281c33b867d118222ec53684d5110e0cdc4324265844e232c0068279046e06d4132423f96d21f743e987d90f861f6c2eb85c1097a15341b8829b0dde1be448d88c30e6e235c340872f09ba17bc2f282b307de28120d6c021001a089c46581ad0e120a6449e82d9039625dc11f813b17dd0b660d687c6853319043e341f184ce09ec17441ad835a07c438441ad835a008411388cb053208f20f8c1ad0042089c46581f1047e0a662a1883a83e3099c17181ad037612a45be8298835b2fa42548bbc804300344bf82271196004c38482e105c604ec010823f047a14bc0dd826704f209ec12a81ad03e215c43e584a9177a0a6644d88c9101907c6010822705c204ec0e78858835b089c00682e10276232c010823d04f225dc3e340219196089c00682e1027625dc38482e3053200843e3827915c607c411b87dd0fb206ec4824021853214140e282990e120b8c1138021027220e45e287cb09522ee2010c299001a25fc00985311196089c38482e30a4206b413c8ae303e20bb44a18021059a033e4058905101d00860cd809300420dc45e684d510ee202c443884f0eee22742dd85ad0b660cf419d833710ca2f4434286630e261cec4b2864d0be21e7459a80cf1129008637c86810dde0b64405889d1766175c01042d98e6e23045368ba9101d0a66006897f0026150429888cb044e0b8409d89770e120b8c41d87db04f207c4176823716d2226c40681bb097a133c1668aaa837314140e3833d13c504e616c81c516fa0b640f88227119620ec0dc8267027208da0dcc00712fe089c46581f105b22df441d85050a72073c3fd829b106618ec5868139046e08fc0dc80fb03a6094c5eb86670532198c05f80ab014e02bc496815913b60e9c235882d05ff10fc288837e827306d409c42d983e218ec3e3423386862eb20e7c227039e07cc0dc823303e218ec16c87c6839f089c0f8863b12fe232c0e7863b044e07cc11e82ff0f8d04e60f883aa819f019c4214021819e0a6c1668505017e056422a8237037608f429885e517a21cbc34287130e76246c55189e3179a0c9401085ad17d6259415e87a1016a17c40b288be819f0a6c1668505017e054409c815908aa08dc0dd823d0a6204242f28bd10e5e1ccc342871312362a8c4f18bcd064a00842d685b917d626f415e80b5019e000445f833b02ca112c35c41f18da2003411388cb04f208f40f883230632163c2e684ec8da300342ac82ef0e1119ce065845f085a179439a872f0d02263c49b43ab92fe0b6411983ab0a2213b42778529069e004c1d08709044e00344bf80130752072c46581cf04c615bc53b818d087e21521d5c8cb0376072c006897f044e0b6411981cf05fe14c41d582db060a1b4433981bb032a056405f8979152a20b4419883708be2dca4bcc8d309e613bc2e885cd0bfa12d453b46d1875211ac009860b0a5217fc279848111a50eae3398833107a1fec41685d713b61be448d86810e5e281c2f280bf08aa117c4ca815885ff089c3e5836b075619cc4e082c511a60bfc4d084f28ce72f7441943ab8a2225e427642d9801a089c465823d04f22df41d582270f9606ec11e883b04ce072c3688be30ce613cc28888d3138220cc416833705b11b463e585050a7229ec29782e30a9220f42c285d70e262bf449686d08757072c11388cb047a003413c8b7d15fe21641d5883a90b3089c465823d001a25fc009870910b22d9a1d5cb7d035a089c0dd800d119608f413c839515b2141429c81cb05b624f412a829910661fec05380af179e278c4ed8331105a0eac556846914ed2f3e29c86f912361a043978bce95b3141429c85b30bb6176426786f90d0220cc3ad882f10521fec56c8a0697df0e9c0aa4beb8b7616b415d4be985c61c22542c8c30e6e27c4583834515092f964708a068d071a0c2f84be384ae15ba5eec78d17a7257c4164aad88722ab2464c9bb122229b2326c23d046e14c40dd858b041a0ef446440ed8c9a03b25e8c8af118e2f3e50385e5017e11540ac48cb91961c224bbc00d0c820a144bb4bcd847a08dc29881bb099d2f1e0e287da978b20f4482c5d715a2241439d4bbd90722ee63fd8aab13452ece503880a85d31f6c3ee82e90fb12eb61bf83770a220d525d4c5d715a12df611382db05c205cc465800d12fe09ec5be81ce9747227c5cbc5d712f52e1e3fd8b83853627f2465c227001a25fc03b80730026250c18282e102e6263418788cb04c608d42974b7d844e00340e588b305c2232c0b9809096d720dc41d882d107a07a441c41cf847a)) (q (ReplayFast.packedGroup 6 0x99c3da83230636066c0c582f51239206e0e285ad0a72133c37c80230cd22b1c1b54803819610643fcc2d30fd716b42d881c50a0a0abc33e88bb0fa314e4267476d8a221db23cac2d303fa170c2e085e7021216bc2d88839106a20cc06581c512be0abc416867f092a1e52303c46714e910662e185c10c0e20e441a88331076032c16981fd021216bc2d881c512be0abc416867f08321e563198b47106d181e2e185c10c0e09cc44788871136257c43284390d17145c2ea46078b8a170c16981fd0bce04242d785b10c0e1a2c448888901962f1c4af82af10ce19fc24a8633168e225a345c0850b86185c28585d512021a2c36f84350f2a07d445882950f67021448087650f6a1564191479597760b223b2c1c505a616bc2d880cb12be0abc431867f0c662d1a36fc86112be220a345c2d30b5e16c421c8a0d1106223406581c5168e193647082ae8c0f0b4c0fe8109100e2034402850b01962c4c21c834f083225545ad880901ba001c21689568b4b257c43243b98772219a2c7c17f023914be28284ce89c7257c44244958832112e28884350baa144402e4419869e28da1ddc9e109a10ee64af8888876f0cdc4e543938a32226a17fc47517390b660cb884c82170f8c06d4085810a20c417f810b10ea21f4438821510ba0e4c16c886d0a72262c1dac8c5119d0bfe17f8830821721b42eb82d9072615341db887116ba1d0437486c10e7622e40f4885d010a0ed41f1841f08be042c1fa8795066227121dbc3b70772104c43685d707260b6421c885d075714e43264393810a0edc1dd838d10f10bfe17f8880871b144c2754085810a1f421c5c34708010e0e21e841885ff0e341c5838313a20ee41dd82f30c0d07ce0ee8a9a83af065c18c408590620bfc43c81d70896144442e82d90a72071404285d309ea07cc43a880305360b342d2860d110217141c983ab12220afc02480530d0a1e544578197026e02fc50343ab85fe21e41db83bb12f10e4e2eb82d907860edc1dc80dd083221c423a84250b1e240a17fc1d71006021416c88310c1a22042eb82ff16f615c217fc2ff0e22198441882d9010a075c40182cd0c1a22042a685d703ba172427f81f310ea0a6c420876505ca0b9c1c982bf149a1a1c261873d160e11cc52d89870b1214f459a439385c60214418860d110207cc43a81d710060b341db83b901ba0e4c3ca84e301ce0eaa1c9c1f310ea075c40182cd0b4a0b640cb831904ce082c5ca80491242217217fc2d9010a20c430688810a9a175c0eb880303ba17240f9887505360b341db83b911821cdc15f8b5d01ba21c420c843d09c61e520f9c1f30109075e0eb82ff12a5075e43883930b1e075a1c9c3930109075e04281d7072721d40f9c6191061075e0f987950726220423a8427092a0b4c16c83bb0a0a071429781d70bca240c47e8735078621e4334885d0a222c0224ac53905b10e4e1dc83bb072507ce04285cf07720eec0f9888107272a7c01141f38b4a021416c87651062008c3f58619032e0bb44b1836b10ea0c6407882670a72125443c81f30726034c03a813702b20124030845510ba109436f45a587160e341c187b285ff0edc1dc843d14f9036e19b853907ea02364c885e4810b0b6441888cb010a0b4c166879510061fe4345887510e221b406d8475083e0f8c40d408590620e2c1c68383010a0b8c04687950f66065c18e408d91960bfc04684e310ea10fc2d244e390061714482805310ba10e4438886d01ce138a482c8030b8a0a6c16c8575076e0eec48280e712ee21e42258511157e0714488897983a613ca4bbc0e7053610740ee886d0196242a482c87108721692046c08d120a21c2046c2ff0212021417181fd07fe0232047c4c1036502361db808f011a0eec2e882c7058a13ac58842ff810a0b8c46583b7077225dc2098871058e21b42e180dd09c60bfc43a49779196200c14d83b70772104c438897710f2112c28885a492230afc488820892ef039c16c84bd149906de0db81f6810b021434589538f2a24161db83b910da104c21c895f10b91a2e1db83b9087a104a042c8cb05b221c4042887508ea1a2c3ca8905100621b420f83e301b6206e42e83c31035036e43682d912ba144406d8878920b232c16c890510ba257428888790ae223bc4d2490588ea0b641e1842510da0f8c40dc33708be269a345c871010a21d421388cb08ea170c418868b100624143a086c1103621c44b180dd133621b2482cb9710e11a2e23a829b16aa21b2042c87110620e2c1c683b507720e0c3fc8795010a0bfc40189fd01ce1a2c32b890510ba10fc25c819f0f65241641887f90f2a10a4029811f019621b217fc83110360e2c1c6838305da1ecc0cf831c810b1e540fe808f011a02141da83830536008c401836b05da0b1c4368105000a003c03681f90686257c17f885c91972f6444045a58b4a21723fcc4410ff12326573836090fb0edc1dc8b6c8b4b257c43642d990fa0eec1da82d91062185c2d2828b0fd5216619b83e308ea0d1c5c8840080ab0154519862a90ab073458b484388ea25ec515849e8fff0bb418e47f9834a29ca16cc38d07060b642a3456b859a2872225c3b7077613aa16cc44b10fa0edc1dd856b05b221e22b5c5310ad51bc60e282cd04111b4625e834712a6233a326c45f0dea233a2b5c56b0bae0e2c1c683830d76) (ReplayFast.packedGroup 6 0xee64bc8a2e85eb26441dc8abf13560bd42714367892a151c30680050baa142c2888991077226ac27383670821151e002806f135a02ec21c8b0a892b001408d84950726142c2b08a2f12de1752272ca310902139224ac11b0c120e4a225c45f0f690d9e2b483ff09ae042401182f305ba260430188f702ea11bc20b804715ae112c132c95f0fd902ee4cb8868800b01bc08480050176099411d83671079099605d82d3000a01bc08484cb164e11943ee40bb800a01bc05d827b06ce144c2ea80a104ca125435743678f02289c47189ea84f70424478811b80de20f205dc005124209ec4de80bb0fb6046c4d780a081770014490827b137a2484084802305e60b7405d855281431194050427b8a16158451783eb0baa17fc4698367087e122c286859f070e0e442a38a3504f526f608488f112410e4e1c987c6935f144453c492180de16c444987dd1116265c0e280cb10d21fac157889f0cfe28343198a3f1131154e20889210b961fac065888287270e4c41d40a180460284179855291bf008c3d583030aa70b74301813f0276122a002c06f021217342a982d3100608ec0024803964e18343ee45538b9a01bc08489bd135e00163c088930b96203c2a981ef15ca13b416288df081a234c1318005100602424dec109135a26be30688f191e2165a4d6c06f0fba222c06587eb05490e4e1c9883293570e4c42f49a796ea07e2462c83b10660eac41c43e98f0220f444e87f70b921efc40783e91189269644e888b1343233c4a083b685eb123c02983b90eca14e42d685b1106621ac42281c5099e1be434086350cd20bd4157829f041a082440280c704d62cec45f49978fba257c445446592922404232499182361f6a4adc96912b624f2354c98d16ad07fe03785af0b56222c0ff86a910d1262e4c5889c931b186430688989317171c449497f8b9221924bcc04712e125de44a85c9101106d60da81f692d3221c2e3888292c320142e48886876f10bc1db495b92be254a498c5c90f852416482893092af20d42e3883892a721942e388609287226c2e38890927b1f642e387d4927722542e3888c920b172448249319016172c4474921901a172c4484919901a172444d49118fde171c3f949058b8e201a159c1c50f81040e0818412810b02141594299810a0a6211fc085047d0086042802083e302140f84139810a04e20e7c085039d228e04288a291fb021453243df810a0f7a336c0850cd91ac604286b08b2302142c84691810a1a42458c0851161238e042893091ab021459643e9810a0fa203cc08500f114d6042853480f7021403d48cb810a2d2a2acc0850ab123160428af4910302144d7427f810a09fa314c0850c5100260428008802302140084849810a212243ec08513ed09e60428278802702140094851810a214243cc085147921d6042893c8df7021437d4305810a0c12438c08512d118fe042863e90db02144b0427b810a09ea42ec0851275210604289aa906302144cb481b810a23523e8c08512b51f16042898c8f5b02144a14725810a1c92048c08501210636042818c8ddb16bc2d586a988be036a332c7fb0b9220e232bc7a70b921eea2cbc7fb0b9620d2259c1770829112e042843100a614244fb8091063e024c0bf8bbf0dda1b9c31a86a90cca2cec554826984d227e220cc1c50fa110463e1880d100a0e4e06587ea86db01dc11b83a9022700bc0ac40a18f4e172c3db406f8b8a044c03785c3100e20140658435014109ce45d84cc822710642e081130fb202142e088390f76008c48086908227021403781090226144c0f789ad09da2404162840d06da2a2a089c0850832170c3ea87c70f461f143e0836b05da24040fa85590c5101be20c85c50b8201bc40587c30a26044c38587fa822717140378805019602862d785ab1012117c5a3898f0e5e1fec3d385e5029e14e4406406f883217042d785ad00de1f644438113117a226c29c8273042a1c2c43284f5085e0282139c5c11071044e2e0841900de1f64089839304e61752089c5c100de225444380cb0b5e16ac057c45f0a7202360468b4680df01bc08980af0a261c2c45e883a8227021408485c30832206c2f380af15ca26a428981ef0baa240416282c9081a098c06e809114d2044c30e831586d6008a089c1bb03de0d3c28989a9021216c40898597043a012456980cb055e19fc32b811f085a10bc43140af883201bc3ed850b12321752037c0850212170c20c881b0bce16bc2d5857500de112c08d8ae51352144c0f789eb0e16045c48082c5059217e413184110532063405784b308aa20b4419842f01b502be05480af0439046e2ba85af0b5a1f4c3e6842f0a061eb4050c3b7066e284a037c0850aea04242e184191036179c41889a90a2607bc4f5876d0baa240450f82c513d21034451806f062a28f410e811b0ade028406b86c702b120c62ba84190b5e16ac3e987d70196117c5a387ad0119206e04287d515ca144c0f78553008e234c46f8ac5058a103400282630122200e534806903a20a1410e47f98a2614443e64795862a0b1a24ac04509dd10662e08419092a221c06587f8892b1e5420c857505a607f42e185c50bce04244018883100a20c4442849510be2afc029881a90631e542e28803100a170c44184190aea0b4c2f3848f0eda217c029850910350bd6169866911c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd629c86f500dd1ece07c89628ccb22642e1888c8b2f1834002846d0b3e008c1b580451102068442887f70b861fba205c5ff081613aa184c4870bfd0666079813280bb0c2402e866482731e242e4879c80bb04e418481990bce0014289878d0b2e10f42ea88330c122d5c152805d0f65195e29c86568af704c409b80f700ca024220cc7890b961e620fbc97f100104e618486650af620b40cc83090bce106441d82a50ac2142c27687ab0fc6008c5ba813903ed106620c8597087a179c3d587e3004604e4401883716ae26542408ae909722b242ff8707073e119c2b3800890071bb441946b394d629d22bdc3090cca066418484190b2e179c2d5834f16fe182c3e3883b16ae141429c806f1066246c22f857a8c1714442fdc43d0ba9104614681950d650c260cc83090c1617ec20c843d082213a42ea45fb8c16106421e85fa8c17255c20c85130c1625b408b460b8a262902184c1990612182c20c86b5886a120434bc0f90829182e4ab81990612182c00285af0b5a1ad441d878d0f8e20d422089af106620b455f8337084201bc29c86970dee28540d18633017e0fd437dc13708aa02a425d46b58a161ad44698a2e8d6b142c53c430983321ad44ab841908220c241a94411887a277a184c0f9087a270448082c706121bec20881f88c0b0b8c2a4846f0c091ad60cc80050b5e16ac35a878d106e10f407c883308be200c2858511107620b421580da9007179c2ea8955054a1ece41686ed88561bb23bac43d039d1ad635a81990b9a237a3b2c88907d2219a35ac199000a1e3453b860909cf15842ea895d09cd1abe357841f08562182357c883084a217a02cc0d300b204da34bc9010df60b1416381f501ea02422d8c0670b611a4603380908b63065409b4199833216c232bc503129d1656289843d0baa0d3c0358ab50b2a0df2312c5af066e10ac1fa45f7945217042e2880a8b6320f42e287fa8b3f289c2e285c3100d166e3d085c50f11154e02f8b29026621d4017821689d3144c28e8352881b07bc2898ae5143e158c02388d3081a189404843e98b5a141c56a41cf938213a44ef419987d21064220883d0b82170c41c883501f2008c3d587e3039e06640988b290a8f034438344cb8c2a142c2ea446d8f42170c3cc43e987d2106441e85c10b8620e441a843d01f227042ea84e9082d1066002878c84bf03e420b804706a62704163841504be05ec0fc80910823003c003806716f10fa630e8575000a20f401187ab0fc6170c480878d04de10f407c897d10621f1420a8195133a123422681548727262c2e085c3111d09ee3d085c10f3908ae348804506d507fe0248360802704fc009411b85121f12009c0110012004c38f40bb879a1272057c01100260024370406f8b5a1062002c06f021216bc00280bb015e043c11d8029113e21a429c89a4815f042403780bb05a602bc26587dd1006119205dc0af000a02ec30681ff04f60d4c08d8a3107d2241208dc0af03fe02ec306800502360e4c2cd822b0cae008c04480848727046c002827b06a602bc0ff841708260bd40bc88a307250fa647a822a872707fc05780bb0c1a08ac17d831a84f702bc0ff80bb0c1a147410a85d50872046a0ffc0bb000a07fc1a98547146207fc2a380af01761834002839304f6166c4b08765075724c43ec4393910a1d943eb427b83fe151c17a800506a6105c05d80af021216bc2d8827b01962d1c367868100460abc494878f0566232c47b427b815e183400287d312c20be42ea82c50a3e16645ba87b283ff02bc05d860d03fe10e421f80a083ff02bc05d860d000a07fc13d82f51302120443884130bfe0f6434b846c84f700144b4893d141a032c3f5894283ff02bc05d860d02360bd40ff88850fae032c3f5868b112d07fe05780bb0c1a00142d785b103fe032c5a386cf0d02008c15782f315c61e3c15986010a5a08942ac863f0ad907fe3068a3b12c1046e05780bb0c1a028205dc0af000a01bc2d7888b0176046c43489a50a722f9c1f4411b842a24e205dc06f000a222c065898b0fba26b405d87eb08721a2c44f40af80de04240578411164d02be00280af0b9e046c33289570eea0dca057c005015e0d4c08d81ff1462255a0ffc0af0726001403785ab106620e441b882d0756244c46240af8726147413d843902360ee413d843902360bd400280af0c1628c44c0848103fd02be2d785ab106620dc41d80cb015d023622f808c8727001408d839306a6151c51883930f8e1d944194547800a256a1c9c27b08720e4c28b811b077318242ea42f58086011c20b41ff944a17fc0bb826308da0242002c00505ea0ee428981ff0baa10e403785470ac60a445388971094e15643df4547800a0bd41dc851303fe175421c8435083a01bc24a86b50457008c1798ae306361804296828300f2003411544959116227c44c86ed10d107fe17a83b900de2f9c306898d111610b40ff4411847620f21dcc2f50a26001403784110b9e10e424a83b91079139e51a8970892b10440028439086a1074419883b105a1bb441b441185ea144c03785d5082215d4152441185ea144c2ea800500ba046c3058833107620b441b842f0dd901761a78ab5082617dc02e861c85eb0014037810905ea0b4c2658b2710061f7427383678b36175217ac005092a151c3068367083a174421a843905ea) (q (ReplayFast.packedGroup 6 0x29b427d84bd0d0a1a24457892d0cba281c2d78a590b7d166e215859a88af115c5404011827a23fc008459d94da1534343873d0be5166e282827b066e0f0c353871306ca16241af80510aa215344fc457383ba2a622a9cb4107f1151e493803306f501be0e3806e8a1b026425240bd81a202f21dfc1dd0671095e3408a0682731b144c786e70e6e23042f88139133217cc24e87590bba177c15d83bf04ad11b641b8443087a1074084882f0eb620cc41a882d07c611d42eb845f04c2125437288b911490fe624f846d09390e060698546817b03cc05e436188ea117c1308b9684e71b2c2d9827280df0cf4268403580ea05640a88035089e01ba137c3370fcd095e0ec83808273230439b8ac28043008441e40ed89220d7a05ac8c30e6e13742d98b068043008412b82b1027220e4414875b106603b4024806b06a620b44ef80b5106903b609c826f06aa143409c826f106a20cc41c8573105a24ac0dd840d0fc502d61a384f902120f8c210833712560d840e081c90d4a1a9c4db88b90d9210041fc8165016a03b2206c51912b104e64808139081914364b6851d1422287c493837d006616741fd426f81f2277c09a84e906a6217420a8081015602b4246821f138a0e1c019834284bf146412f413983de03e44ef89e9027225342a9832e84bf09fc10e41f7808204ca010c8370eba1f1c12b88330042097c4168511143e008c3d581f70fc5097e0e2845f0bae1d6c41781090a0e10ac13786e50e76125423784750d2e20d2010c83308be175c3ad882f04ae042412f883508ea107c01187ab0fc6008428680dd133626dc47486e30e7a12522b9c35316d6277c41a4419827610621ccc4730731095e41e8837088610f42cd8257083a189406e804301ea04ac41c8835105a2dac4198475068e146413f899b043a1b5c0e9865d0ae51896221843d04ae107441c8835105a20cc1a383a30dae19742fbc923059117a60f488888bc707a400a45c381a6034438f45af8b6617a426e45ab897a0cdc5c284d08b37095c20e882f10521d6c41e87c7106e20e421e8443106a20b4419847507c60d1c280840104f61b4a2cbc337172114361648add058d139616d82c5097f09644c4449595be127c24e8b1b08db02740c24419831205421f4c0410d210eae005813d14ce02421d1c475176d0dbe1d78ace86d300ec01f86c90edd0d6603a870084f70cdc49688b9038a134413789d7097e13045cc426f866e24b445c865b13a5095e21e883d106e2d84221841d106a20cc416847507c6175c22f82570a160984575840e84c30f8c39d874111721b041ac4257905a20cc06d883a8467034406986ea842703440698700817b04f405e40a18142180a0fbc4110f8904e60f782ca82370f6c28640a18912024203dc1ef0d620872037c3a308d501760d0818f0121001602e800504de01bc050811b0272110457d81a500f624142408a3109720da41a9407b8882069457d82f90d6a2a5c48082c712920b14109807b04ae03d428f856d03f202441ec8389000e019c119413980ba09bc08d800500de028409c843d120a24ec4b482f9087a110c4a98905058e010c09480f50dda0c8442089428273046c002806f0142175409c896112ee117c13081f70dda189448c86cb0a3222ec1d581c507d1098627a85ab12da145c1d586f5123104e617c8901058e2524162860301f203d4130848b01220e440d0856d0b320c8208dc00500de04e423280a184f60e4c2fb843d01f2175448082c713be21e41b7835280df01bc08d80a1087a1754272811b014210f42ea85110a16144c20c846d092a1f6c5e388970eca117c37d449580de046c050843d0baa106423686ed039e065c3dc446d823601bc0e781970f691066288850b09ea16ac42f886310ce1fe422f86f48143046c03780a1034a073a205c3bd06c9073e18e82f300450286050806e823701bc002811b039e17442b482f500461e0c17985590639073e3cb85af0b56175420e84350872102c3cd87910ac2117c06d879e823700140378465083101be002846d00de10d421e84390f36166c3cb879108be1bb4312879f0d96142c45d81170f0a298c1f4406f88da1754289850b05ea046c0e7806f101a171444f406f8baa13d424a880f0fba0b3403787eb0df219a43df81970bc5125617a85d509ea16ac2e288030f8614e4404806f034a246c39785e508aa12d419187df090621f208dc0050b36008c3c3878302362fda236c0050b5a167c23685970882110c5b0866515ca12544808881010206842e1886911161f7419b845f038a141c26886fb928218922e1c5c31122210419144958aea12522cbc00508da167c2ea84f50a16144448088810b2e227c2e188908b2f1254002846d034216bc2d685ab0b2e170c434888b0a72108450a80db017e1bea2cbc59f0ffe207a24ac6650d5e12542e1880b110509be02e80050c1a09bc13d83930bee10f407c8417008e0d4c163879510f2019c09a426f800a017430686170c32165c137843d0eda1e7a137c41d08da199422184950b86220c137880b8dda21822cbc05d000a185c2cb880b17ce1e7c2e288751019202e2cb80050c1a185c30c85cd0eda21d456d8831111e17144058868911f2004376880490eb1ecc011476d8b361e6c3cb876d0dda1e42418c8090b8a2262405c6ed1115200e2d58b210f86) (ReplayFast.packedGroup 6 0x12f457b432988c614fc2f240b387c627543628347136e28e405941178a3218545068116864f10844ea42a7864a0cac266418d831a0552121c46708d20042101c0611485079628d827f167a024207fc34306ed02f603281368167230c2fb40a9864e0cac26d409987c610841c5406d91d62662025c927068601b405483748003005c3c6882f10521d6c41b883301960ca43d587e30046012c0dd82a701660b8c05e883b038a07040e487c7123e164c000853104722bbc393400188be175c2168b450bca2064262833b0e521cbc32886e511ae263c04c836507ca0f9c0c18623000227d435c82510496149a05ec0170f1a20dc419804b0bae032c2ba81c50f8e14e45a98b45106a0cdc416851d0872287a059c2a703761eac01187e3047e032c3ad8829105e02f441d81c50f8e247c2c981c1039203fc2988537047209043938075088e1c1c059872c81ff117c2eb842d0eb620a44178b53168a179440c8835098a0cec19b87290e5e1944372873b105a235c4c780990bde17c421c83e507ce060c0c0846f08260004311834f0d7227d42aa8838817b032c29c845f0bae10b42f288190e5e1b9439d898f03c9012e00b883706521e34216845f0f56008c3f1823f0bae032c3ae875b105220bc33980350d0a1b9439d804b0f8e080c41d891f0a320d8417183650a6e14fc1c680bd04860b9412887fb16ba20d41638a8301fe024402d8706871b032c216845f006a1b940c1850d0cf102f64848693017a2c121b0c5190a62175c3ad88290bde17c42a485230b460ef425281830a7e291c2ab824f10721d244d487fa8407005c3c688370652175c29c86728097005c3c680cb106e10b4194845f006a1cec37286630ca2175c339875b105220bc56083610a720d944af85370a7e02ec123824d15be080c10284730096131c4f383fd1056193205dc62d148e1afc05d436588f2057c5bb4361819610b422f80350ca22b0439d85d70ce61d6c41485ef0be225ec2a48523106a257c29f882d148e155c55a883886bb14f4540434b849a137204cc42d07fa12940918099072e0d741e680570c7a1afa194c78d028a2c9c087883a83cb10b4582875b105220bc1fb85b50be217bc23c85510a96079452d882d094a060c19441e587ee29542da88350be22b4421c846f14be20e20f1c1e5024106ae41583ed11ad06663e2828d11b102f636786811409022e19d83fc806b22bc57c4017802e20f2010c6c90d3a0d2a00bc83710661d7401087fb002e0d8401a841f085620d4416896d00d6147430e85950fc6103414381cd039608744a381fb01e604cc041808b026a03440d54035802e00843fd83610536117c2eb875d021200d43d587e3004608fc05e896d00d6147430e840d082207342a3894706aa29742b18090817b20d41f184750eb620bc41688d304c22d7424a854906c900d600b80210ff60d843d58035105a25b4035851d0c3a1f8c143840d12ce07340cc8706806b1eac00b80210ff60d843f18035004602f411f8706806b017c06981cd006a10340bf883b03c613f441c43618536117c2eb875b105e042420e843d08862d8441a882d08ea0f8c1b08261081e2b7c173854907f20d9637189b711ae0e8c26c838d10710666068819883c7144c50f41af835e078a066c0cd067a09c447083fc84e303345b8426987660ec42f9415d84ee2bc200bc017106d050e29c85050bca19645e1413991821cdc341876882330b6c0a182e0802f057441d883308be175c01087fb02320b94173875b105e042414d8017106a11d420f83e307f21b8c4db873711ae0e8c20784d91072142c576401780421fec41985d7161a1eac08c88110f8e117c3f1823f02ba20ec17282e70eb620a4417846d021202f43838017038a04e441c850b155e20b42158507066e09ec13486630d4e11bc1388413068a0d7c5a88a8f117e14dc0628b7284e30814104805104e109a6215827b0dca0fe209cc29b03ba13ec09c86850dfa0afc5d08aca827313ec25e81c5053622bc49681390b7d05760108119106604243fd87c70bae117c17282e70eb620a4417815d08e617ac0e285050a7219d42f2826b0e5e2c9448d853a82bb117c2eb875b105e071428285390bca1cd439787330d02246c3748a0709aa0fcc1fc413994b2281a05ac54d01690466419846d08be046441d8139106a11d420f83e3172e0d8439d8741105a22e436086e90a2e199209cc83308da008422f85d70f8e1fec3ad8829105e042414d8b0d027211bc239815d038a09a4457892d118e281c2f280c5019a14fc3ab85bf14b2104c283834f105909a6342876901ba10520aec625107104e622f875b105e134c3a187410d1a1ba43b48a6d0e92037441c81d9154220b42158552823320cc22f85d7004215d430e8119106a196c5cb41198f8e1fec3ad8829105e12a408c88390c1620b4134815d0271046608c859c82bb0f0c284842b04f60cdc34286a70dca1cec1b287690eb22c7c2f9805102ba115a134c3c30a1210ac23a847904f60cdc2cd86a706be09ac13445af83760dc2186ca81176217ba0b9c0c5157504e619b842b02720c341fa414382e6050a08cc5af023216dc4df41198a9a13fc56885af11f20462332c49d07ea0e8c1de8a4e8cb71cec25bc8c7096d09ee215827a8b5f1a1c39e86890cba077427f85af15a118960e2829b03ba))) (q (q (ReplayFast.packedGroup 6 0x1d6c4178829088220cc41b83e3066e165c13d844708021a9c07640098f8e20ec28b895d0abe002213fc7c71076142c2ea8833061e10fc4ae80010f1a0c2413f430f8a161d74416897112be13143c6428d897a20cc19b87c70a0e00144af81c50f1a1344152843d0df21fec58681dd05190c2611d8b26860b06ec48f821e833320ec28b843903310a3614d86810d1a19a450282bf124a082213fc83b12be20b428b800884470f445cf4157881616a2004c009105a06640ab8835087a05d20abc82d0332055c22081758f1a257c41941578332088c1ff844480130664004827510761d74221843f087220cc000878d106e20d401187ab0fc605d451f8081051a01cc1ed81170916055c2fe85a68447129c004827510761d7401187ab0fc605d40ca8307044601cc235813f02a105d6182856b0c0605d416e419984ea17520c6c29b000a0cdc21780cb0eb620bc1f1832701ce2d6436286cf009e230431a8b83057e04740af824d030d049600284bd09f62a9435d402b8dce13f2004c275107600ac41685170baa20ec015882d0012110c21f843910661e3441a80d70abe000405b812508de063436289b70e421fec4ba8810831b20cc51f8836824b00044198837147e045e13a86c51182204430182e306062e1a015c0bf0056045c092883304ea20ec41b83570eba174422f80050abe00044e9843d12e21b1441a88391186155c1a384bd09f22d22092c2751076045c2ea85190a161f1c41c8833161a2c8c0e2818d125620d208bc02b017e045c4198337033220d419386cf0d961a0445d827f024a1f1c28381c5067d0496002827510761464092881084ff20cc1ab827510761e34222895f120e1f1a0ccc117031b20ec13a82a50056002406b8001016e25d401141178ff600ac41b8357001202fc13a883b0eba045c28c818d10720d4c0cc8309106a17ec41980d701aa02dc05c841b0912121c13f829b08be274c36786cb0d0222ec15788cf00461f8c0dd853105c2271c393430989f212f414d802b106e02fc2128833066e28542f0871c8487039c4db84d90a5618142034199805600020c6c02b000220ec13a802b017e045c28c83570eba15840c688d306120664244827f0b422cbc55b85410fc5066641d856104ea17fa0c6cb7f107505ee28c84e7002d045e3fd827510761f1c0a08a07107219dc28588c10002158427681d30c020b8c1c5402b817e20ec0158a9108821f1c08b87fb161a050426588388283281c33e88bb0c62141c0e284bd152626e41ad84d0822f1104206883280570d5c004834110661e3405f883b01ae03544af80b90f8e008c3f1824307a600440a085a315de29d4170883502f611bc1128557061e045c41c4009907600940188199106e0fdc416802b005e1d743f180230f56034c3c6883312be1f1c0d8859302ba1504004813f03190fde21f83f6881b09d441d88bd0f8e07144af878d15f60a942858835125620e21fbc51716c9066641987e3004a00bc41d819907ee1e3420685190a2e2f4c3e3440d907609d4206878d0ff61f1c2ea89dd12be2ae441a43f781a61eaa0ccc83b005e00142478025000e09d420688110332005c09283f70a16269a0ccc0d503320006000883c83331d7418184510331049600b85d5024a25d2152c43d0baa142c28b84c684eb20ec13a82a50c1200020d8c91f10a9032622f85c50bae11d41f1806d01ce1b5439082e705ca060c36d86d313ea1a3445c8b47019206c2307c94f0bc9182e2ec85370bc9097616d825d0c010a1e10d821d050e0742303c2ef126917de57788488be708a413c823c8b1b1564112892e8abf043c59344518c1218042c6855f0c061d7416e845102ea2adc2b582230fc50636233818c8bd716ec29745bf918623042a684ff03ba236a287c50f145d07de02181f68b5b068c02e8016805b00bc01681508ab70ecc386855a82af29fc0ab45ab8392192a2d1c47d0c0d167646e80908b37291426745958bca16cc29745898a920c322b9c3bd0b0515ae048830517e5158e1ed89c888bb2a9c431408b88ba022a26cc5cb09b114b6034837889bb26fc5b18acc87ef0c0c162425d8a5a09742b643d587ca0fda111c3d5051a13720d6c3b10445057e0af81ac8aaf0c9c150cb89013106c652482a1036216fa2aac27f0a3216a2111c3af176e21ba0d8c5ad03620afa047c223011d154e2eb8b188a7b08fc37045278016000c38c450d85760af40f081df133d13f621388f280db039c213847500d90d863f9823f00221b8217fc4f706c101b617f89fd00da294a26cc0e7118226dc26c4001800a000226fc1d317b513762a185a889b32d344fe43d387a6150c58a44c786a6277a262c441094f001400b403f807e00f426f42d7827a0b5c06b802f116512565b786e088f70e1c23d444789f216aa1fcc5c7088d0c362e483f881772cc405d426984d20c3209cc005027111ee040860e84f7141c13d4261884a0982067c4f7019d11b6161862888af0b9455940b58b8202d2195c32b0ead0a664808298888f13e43684411847e264a1fec00512190fe627d8572877f172c1df43ed838a15aa0f9c5c103e50f7e28088a8879b001423d43a38c220f7a04cc5c701310dbe01f836e8673171c19c439b8c2e129a1cbc0050ed10e2e002874884b3186457d41b784b206da1b2c5850b120e6c1e5436195a2) (ReplayFast.packedGroup 6 0x22402380450f0215bc0f484a6870715bc1c184a797921de220dc17b0e9a106c24ac047008a144c277441b801a000c005841b0c1a02241c482230ada112440a441b89120e1c04380470086123420d4489891210d417a448982f61d34111877d0ee202e43b38037001a000c0058701067e107421f84410ec6149c1e9c2cf0196006c193433f801a002c00187010082010c3ae894b042a1c2c29387630a2602bc06589f282f71d741e9833f0e8a0f3c21e817a879f01040018043001607de09a81f7032e03620bdc0430082252c1c3808709160034001800b02f60bcc40a433f8112021c03f891d04461df428284190ec601042448771067e108c21f83cf175a0cc45c0433f817210643b184890ee20034001800b067d122621c82f488930bcc30044198112021c03f83d592be24721e9c2230efa0e240448047008a15bc1e984f30ef10f4e1e8878087071e0404380470082003400180430016252c38f848d03d20e0c3b843d181720d6e0ee8bdb0dfa24b44d1433f93ba1c7a111c089010e01fc48e8047008a088c3bc850b09dd088e0058575001a000c1ad857f0eba135c1118763067e02fc06583d10e890cfe19f874d028202e2111c3890a2e088a1e8c7810eba0cfc3a680b90016003400185c50082010c4a581f70e3e107421e88590ee10d6e02382870e9a2dfc057875d06b61d8c1e880b9008200340018043001609fc0a043d1801a000c005875d06b61d8c143874d0a4e0d864af870086b7182428b83d10b520a2c3a84287808a010400680030a320a1a19fc519008a010448b431f808e010c3c5430988b60f520f1c18303c50c1e0638b7084ff02fc09681970db908f651686cd176903564af874c817324043aa40af907202bc06a88950ef20f4c3f987bb10460c2420c887d089102be11e80af0fb220e43bc87bb010a208a057c23d0f3a035444a87791072221c3dd88230fe6067c18480b908d2119c0578361045209e418f82370f5a009c42385a48173056405c8174847b035444a86191071035611e80d506b5035e03580f901ae24fc02e423d84fe1e7406ac83907a603543dd819710461fcc1848151089e123c20c823f027a1b84537877910fa0c2406a848f047a09042358225004e0e7c058809084ff20e441187bb060e221c306889d01aa115419f889b10ee213c3bb827e890f0bb416d4451879209ac2c544258e661bdc2ca43818c66282a183c0d50ef220e43dd88230fe60fdc0a5858c81ab0c1c06a877910721eec41187f3061205d40ac8169033621f43d6831a860f0cfc44d830706b61e7443b884f0eee20e4306889d0f76208c443845f04ff0e0413f4309847e1de4184440d88ea26dc39b8403172e037417182c6860f20e406a8306880f0dac17684bf05b50c1e3bc87bb10461fcc0cb830702a61eb409d887d06310eee0e6815c829b18ac0a6890882530174094893e829b16ac29940d788761bca06ac3d3107203541dd877910461fcc05c817500e601d43d68b6f01ad02e606a8147017204ec0a680d710fa00bc544831e828f051c2c643f786460c7414487ac87770eec1e9c8230fe61eec06880d30a790eee443833f113621dc42787770f3a20e4306889d08be09fc443879d107218341ad882301aa0e063f9889d0bae20e419f889b0ef214e433981bb038a1f6428e828f06810d6e3ce833f11360514169889d04761f6219fc8390c2e0cfa1a0c7ad0c0e167219fc82310721de43dd8281861e066c2ac87ad05010c3e18e8323052a1eb2050c8710141075e17681d6861301cc03a87ad09290c162ac858d044a052411e41ab800a06aa161c5db08b21792146c02701610a06140831a84ff0aa4432427586460c7417b88a28057263c015417b8c1a180a0bac58d02a9055e463892d000a173c220815710be05d429c8a4504c505d6444817502f5055e49688b90a26234c27780450b9e110420e83f50b720f8c43087b702ae143c44882638a72140c2664157800a005c042802281c3008c3f1823f070208fc0ac815300ea04f438340958a06002203ec005082626c4243801680430384010401b81ce032c14d80050d8a1b3c46089b70d0218d45c182bf0d920abc08f811d02be093445a801b012a18dc03e83470cbe055a100c0f3082d07fe191831b03421eb20edc2c30c2e1754163812901ea210419041af887a105a0ccc34709b9063628b895c82830b340a041758e2e22244b682910a322a44538831b0646017413184ae82af08040d741178a9e076c270410f84d6082a076c0f912e9002613a8008816712f419b8507077626e2004c83b0eba002428c85d5083a02cc0cc843d086a20b4419878d106e032c19b845f0002274c4b886cb1072191c45d84f9097a233c2688531060a247c0248156816720ec00485190baa107441a80ed105a234c00281170f1a043c57288331072032c0594117800a03b4416883b001214642ea841d088205ec419883710720f8c1a3845f066e13e41fa84470d960c1432381fe821f20d43fd80ed105a20ec00485190baa04244ff8833088a123c0c640ed9076002428c85d5083a28344ae878d021e20cc41b8005000228fc3628117136e11bc4cd8721102203744ba87fa8013002413f88390f8e20ec41680ed051a071441a883312be24ac3c640ed905a20ec13f88390f8e0a3441a8175068e0714002841d0a02)) (q (ReplayFast.packedGroup 6 0xaea268c3130d320e12245c0f5009511ee39b8439150a10642854253868e171c36489b5119d05ae0278a1881570bb45fb831d04a605ac055804a880f101c4124097941e279202ac1dd059a0a6c00282bf0ae2058c4dd86f1048e025c02a443383ba12f4166829b000a032c1e68a051526199c07380e30cee19f41a488c30c621a8c32986f1009a18b20c7c3f703fe063c11d4119801e089c11f8118880f1ef411f87f484eb021c02587230631000e001827481af000c06b4129800604a20a3c003028d0fde00183f68683000c1a0428180060a02187c003061d028600180a0860b000c1824175800605d21eac0030b590f4600185f2879f000c2c641ff800607fa1d1c0030aa9079600181e484bf000c12f405d800601721c7c0030af501ee001807a83e3000c0f84085800602121c2c00311450dde00188fc86c3000c1d14343800619b218fc0030b210bd600184f0850f000c458416f800605ba13fc00311c509e600188d480f3000c03c4273800613aa121c0030ab108f600184d08477000c43e41f780060e3a0e8c00304f106be0018384829f000c428410b800621e2081c00310e103fe001863e81ab000c43640b980062102048c0031035022600187d0810f000c3d6407f8006122a025c0030121011e29c8888808b000c1cf83a700ea04ec0a5887d06da0904455822508f60242021c7fb0f4e053c406404188f22c6c24f40378a360f6c296400d8206105a005c45f0a060cdc29c82730b6a16e430740038016000c006804b0e3e00dc14380410086147434a80450e321c1c023823b05ea1baa023c5d10085011600680030016012c38f8037050e010c28e86950786010425e84f501721724044808700fe07dc20e843d0ba61bac48e81e9068e0cdc1f1823d0db1010e01b81d10eb9010601b8047008a12241bc40378006003400586c30112021c03f891d048600dc34a875d008e00340018043001618342bf86d900821c6406a81af0dd503562eb800d0006002c025871f08be10ac0854041801a000c005804b0e3e10cc2bf403780fe0224043891d001a000c005804b0e3e02e43af8767006e1c1c30686170db2010421c84430dd61c6416880c880830354025807f07c2011c020800301fd090e3ae800d0006002c12187190d860034001800b00fe0224043891d063e1a541e7843d0dd602e4020800d0006010c005827f17ca0c9a18fc0d50006110c1a1831e84870034005800306c21bac03f8089010e2474361804b01aa011c020834312be1a5421c8243124d0d86006800b000601fc0448087123a012c38f80b913ba1b0a18fc04b01aa01fc02380410baa090e1bb851707c1012e006800b0006012c220871900fe0224043891d087e1a5421a86eb07c6107405c8767006e0b3c00d83b68097012c121828680970224043807f00820034001804300161b0c3ae894b0e32012c00a8a0d07aa1a52025c00d0016000c02180410eba252c38c86c300960d8434a404b8eba010c020894b0006003400586c301aa011c18f86d907a21064025431f801a002c001804300821d744a587190d8602e4044808700fe011c18f86eb01ce071448e8927079a077420c4287850e1df20abc4d7080d02be0ab80ae84bb135c12e4111822202ba295c9ed015d139626b84e48a4f135c488411b823602ba1c9c4d70725147e3ba80ae80f701ec05745158ff202ba289cab5015d12fe26b84be8a232b14057450f8c7602ba285c581015d13f62fc80ae89e715a405744f192e202ba277c9eb015d13b626b89c289d714d405744e795ca02ba1f5c3eb015d13865bf80ae89bb2bb405744d996b602ba268c881015d132e58080ae898f2a8405744af92aa02ba0fac1f5015d07b60f680ae869f0d3c05744a78ace02ba0f7c1ef015d125626b851e8917135c39244898a2602ba20dc515015d106628880ae83f3135c0fc41fb89ae07ea1e9c4f3015d0e9627880ae870713b4057437989de02ba1aac4eb015d0d4e2b080ae867f135c1aa422389ae0d4a0bdc50b015d0356006800300160354143874d04461c1a06ac17b0ec6035405c8767006e0034001800b067e107422084350a4e1c041e98770867f0034001800b0efa1c1c06a82230e9a090e17a833f0ee1088e06a800d008601044a5852702f610643b1417b81aa05ec1d083a5008e010421f837681ab05ec1d083a50172011c020800d0006002c38f822301aa1d8c1bb837908721474380877113ba1d3206ac089010e01fc06a891c8477140c1e18431021202e40068003001616f40f483470e9a1b6411d860d0485035611183830efa0a1c06a438384460034001800b0e3e05ec19b85030a6209cc2da80cb1689088e006800300161c7c3a282230e9a1c0420d843d0ee20e0c3b183e309121df4283817b0a6209ce19b842b08be036c13983f4891305ec2a1875088371d140fbc00300161d74020804303ed0e0e0bd83a1074a011c020844306ed088e0bd83a1074a27143b182870efa0e241c38089008e01143ae83830eba0a1c1c48387011218341e78495087a15b42be417b8eba05ec3a682230ec614740e8c04500820874141821b001a000c0e8422389120e1c043841b09161dc40bd874d001a000c005871f04460e2404484a70c1a12542b685fe848714e424a80af0172172c022804104861bbc388832d03762eac2c544a78efa) (ReplayFast.packedGroup 6 0x19c08589cc80ab18e402b400180020152167c001059d0536000814c81930004064401b8002006a256c0010c4112ae00088b685570004155432b80020caa0c2c0010309123e00088ac822b000408a42a980020aa2246c001175d121600088be85d7000417540e580020392241c0010c911206000896488ff0004592447d800214ea235c0010d3511a600086b888cf0004316445d80021912227c00113e9111600089e68877000431544338002267a164c0010c6d047e0398086813719a431a804d023e048c06e809b14020b22009c365034e004a167c4fb08650aae2e4850c81930aac064401b859e006a212c539084909ee000827a80db172c036416b886205aa08bc4ff022d080621d820088830b3c5c1443f8c2e06321eac08307a910de247861c8353123c0d44435891e11aa1f0c48f08890f7624783e087b3123c24640138972004a1ebc4b500250eee2588012877312ec00941a38346004a0d3c1a7002506460c880128327064c00943b388ce004a0d2c1a500250ec621b8012875f12b400943ad87ba004a1b2c3d900250d8e1eb8012862f120c0094305890a004a12cc47f002508de23e8012846b1204009423188d2004a0cec19d002508b630d8012841712ac00941d18882004a0d6c6190025067e3098012830f10d40094125833e004a07fc0ff1412090a057c34f06f1003620c84390019014e21f80128003000443d882f0c2e014a00bc17b0c1213845b085d4800300043e78005105e14e4282801710fe1834029c7b10046153c3f4401787620ecc1d685d711f500060008489000a005c3c980530baa107443580cb015e004c21f843510b621bc0d68b89064d02be41780cb0baa00041d883b3000a117c116885b0016274c43d86c505ea1cdc207887e80a7082c009886b085a082c009845f105e2cc430686e310fe1cdc2a94017800221ac2448005002e25b42ea85fb10b610742208337035a004c369845f015d005e43580050416004c22f805310fe005c2eb85530c2e1cec25b887a80a71834417400187660ebc1d68005097a000443d853909ee243a000c053024a1f3c0028a910a32061c00082310771061e54880130a32185c0c685fb10b61abc0e8886a824b049442d8501000a21ac25e8187038a0cdc4a8423187620ebc1d6841d087a1104435886f0026117c1f1862e824b014c0928231002609644174231824a014c1d883b3000a123c118887f002e103c39d895d125a185c4d1887a8463014c092882f042b18344ae4053905e08540098793075e0eb400282310f9e08d442d84310a02014c1b186a51186061a11ac793042a08c43e78013046e04961d983af0a2e21ec29c81248463004c00282350462216c11bc86b045b0ec41d983af075a0014216845f01962e2c43784390baa18341164231846221aa11ac3b3075e0eb427a851910f614e425e890e8463004c218800503a108b643f85d7122908563c9800510d620bc11687cf042a216c21781d0845b0ecc1d7895f024a216c29c8a0d10f5082e30c882e83a30ecc1d783ad097a13e419b8bb4830f12f427c83af0766136a0b2c54d0dde246c39b87150665044e0af86a0802720dc3dc88210fe2004c0898b430681044e0c38820816b074411b402d8316090c11d8af08027208405a88990fe20bcc3848b6f0e3e150c44b888507761f5c439877303761414009823102261f2c4ca824310121e6c27184330c1a13ca009c7f1005e05f403a830502b200b40228012816b20843f8883704161ee42a78165016a06f60be8305063105f611681d0816b20844428543112e20dc3f887b90a9e08fc10585d70bce113c1dd87d702fa099c11d853503a20c5c09d84550d8e08bc0a88be30b861e6c05a845d0a7214140e284190bca1cd433484ca816b1ee43f88821047e22142a18897106e153c18b81d1045e08ec09d81510b861e6c05f815b04ce05942eb844f07761f5c439884b0ee613fc25f836b10120a6c22b81dd0cce070c0de80b484171ee44108837030f1fc42a7816515de29bc29a8607068505963f8831302c9044e3f88821047e08c411a82df027a04fc38f8a6f022505f63f88241138e14f205ac187009a082c33085bf016a0374237817c830f153427f862d030e267c35f85bf0c9e1c444e783648a9f0fdc0c5824304760bbc18d4543906e1ee42ba89e50502208229ec7f1047e01d4039871f010e17da009c7f102a20f44009435d8c220d72006c34f09b2003c006444f87761f5c169879b089e26543dc444f87761f5c41b82cd10120b4c3cd87f1029e2082142c60d05f20c8213bc28504ee012a093c05d03d6049c49f43bb8f721fc441b828310420eec191816506310eee3f8823f04860f3c09e814907761c7a1b0c1f9058902f60d080bc86bb0d8418d81a1020509ce05c827285af106c28542bd834208f20b2c7b9010e066c03982d702ca0544455844f14dd059616b84550f7208fc1798899010e024c176880905c6170c3cd88850d8e279430b816516860e9c2a24165859e0a6c05f85d70b8a212c3b981bb005e0abc38f86770cfe19ec05b88c10e6e18cc39782bd13fa134c2f785e502ca2234237835d082a107458e42d78f72021c039823f033605640ba85c305ad14d60e8823b045e04ec0ba452d8502008a100c34f0401146e032813489e3021c16e44eb8206180a26bc1d31612)))) (q (q (ReplayFast.packedGroup 6 0x1f8c0ff802281fb14e435d891b0e5e17943f185d708ca1fda07ac7ed0f0e005c3fa80f501fa1f7c0e8845f087a1fbc1f1841d088609bc1fa86c50fce2d8400282b3088e138420687f681fb1e1c07a8443087a1fbc3f681d108be2d8420e87f5002e1f0407e83e30fce09bc53083be81fb1fb43f783e308be05ec270826f0fee0fd42eb847509ba1b1207ac7f50fda1e1c00b87c1056603d40bd85d481eb1e1c07a87df0baa0b3428b87e702820f7c49280b281eb0a943f785d5031a05ec49587e6802f03f400b87f70b9a03d200bc01701fa12f428e85190fea13d42a687e3029206940d687ed04de14e42eb8af305fe099c4f741498fea1f9c095c00b0fd903f607e80170fc61fb409587f708be05243fa843f0c2e1f9c13785fb08561fbc1f1847505420fd20a4c45f0bae002c29c8bc10fce17940e9806b0e5e086c48d85ae8257183407a4017891203f43f680170fce25b400281290fee08543f1412988be175c3f186170fea14e42f2872908f61fbc085c3e3083e11d426e40178fda122407e845f00161fd400b87f70fc6185c00185d50bf6167c5b087ef06aa11d42a48261081d03f60e885d501f306b43f140f592da1f9c3f680f50912005c2ea87f50016074207ac7ed12da1f9c11180f50fde13cc2fd800b0a321fd207ac00512da1f9c27c84bd0fda09bc2f3874f068e10841f180f50fea14642ea81d108be0fd436286cb131e26dc461864711761b9c202833909b617d45a0824f0a4a156a07ac4f9097a002c29c81d1142a0ab449540f18c2e1f8a06ccbdf0631035e17b810b070a187a06ac67f0cfa18cc45d87e0806300c409b409784261ed2019c03700660792032c09701f2000c0028811139a25d43818301009601941ea84c50269025e001883480f717f4468402f80be03f2001c02f0006025c03d80d50d2a072c3f340d5805e000c0788963102d01ee04b81cd005e000c3f3402f812e01ec03580d70a3a110c19f85468007000c07c893f03ce01740a4400397c203d400181290256035403d8385050a0e4c0e8841d01ba025c0dd802f037a0d1c36489b50aed03561c2861704be0b04190402f97c203d41c287b703ae207a001c1c30006068406a400380060f1404b8137005e2f8407a838501e201ec14280d904220c5206cc967036a0362001c1ad0005079e04b820f00ca042c16541bd8bd2222a0dac501046603442f14149887a04d2093c4431199025e04b80030292049a04bc60d004a06b403d81bd03e2079c0f5820b00ba085c11285c70bae06d405f8717083e0f8c04b840d0d8906d60de81f103a6079c0f5820b00ba085c112847500f615d40f48b070e7e19740da806b07f619c41c2422584661eda10bc0f90a360a1a105c05d017a122c09841f189a2085c0e1c06501ab042c06a41bd8386042c18980650379070e16380f502560e140dec5d3043d06d64338bdb10d101ee03d8065047901ee244807a83470e54103419183460644025417d86ca012a0bac1d301ba043a0a9c09d030a127a0a5c23f02a5052613e805c813b027424f414783a60adc5cd83a4813b027424e409385c6021c26985ef0576024c291824f148d047e20c8214816b1aa40e885d4804b1fdc41380250f7d01be0e180c7140901160d684b4804f182c0df85e50b661334037833b0955009611f802507120e44114801113f61b6403a80b5005e009c022811f028e1e8421a820a828f222c11f802507120e4400886d9045201d405a81cd0fba0f440dd8529090e203c3bf895f10d20b3c28886070369047e0a583ce808b08fc01283890722004436c822900ea02d40e687dd07a2150444f802f0822222c0cb8125057e1e82012c0450a6a047c0a380250d3e04fc0ba807309e1009611f807702aa04f409d86d9005e0db40128241044a0e84058804a823f011411f8411032e0f3c0928169048605243d0813d027e089401686d90d3e07c40e6889f0fba0afc4454045808a0f3c0be83a70d3e11340de86b3023e05420dec17d074e1a7c41f83b3008a0f3c4458455047e02fc28087a1085a2a1c41f880f0536001442b8387019a185c1cd8b5f0fba0b8c04381c5012600d4342848082fb01141e7888b047e05f45a180870a1a0b7c11781510a021e840de8aef0d3d06f65a180870a1a0a0c3ee828b113e0afc118417d808a0f3c4458455047e06ec0be81bd05c6021c17882ed00e6203c0a880bf005e1b6406880b70f422a1c50286770cfe230431984411126105434f8231073e0f640588a170a75105622a83b3089a105421c853b93a621a2022c13f0d3e08fc09e80450db1143611f824100ea2dbc36c4381885a117c06586730b6e193450542bf85a610b422f80cb038a14e421283810ce5071e0e38abc821f001450d404d809a043a097c29b0de204bc15f42878216292c143436386c625ca280c0d301a21b621cec37d073a0dea279c2350973061c20943bb8a9a2c1c2c1823988de0ef41dd420582be0baa0b6c20514420ce2051c2410472028c0b684b8870f0e1c1c8854489c7064c0d3804a841704b409b820b07620c7417681068997063c3f644bf8f6a185c140881c83f32c3c0fc44bb8b322a7225cc25b00950dfe221841906fd12de0d2831c896b0fdc18d81a7010d12c6029818711a5054e109815286b302ac4b14153847e054c0ac813d06b1015e07c81a5026a) (q (ReplayFast.packedGroup 6 0x12fc0bc817d01fe04043b087cd038a0b3a080c95f020105f621c817c82f318240bd81a10ba903fe07f8782820b182450481f082031e8c07fc0ff004503ee004804301f6009417c80b91292003c2b281db00ba12ea05ccb37020202e4409400f831a0be4469894909c215940078b37020a05e4301400f801e0d820c6c2f9031a05f4163860306e606840bc82c5141207e207dc0090086009401bc9070522000c17c81a1153a28241b9827909da0c2c0d483e1006702042b18037006603ea11dc7bd0476008a00ac0150fb500ae0158a54847b11ec441411b8c12145c1ed811b0b12169a00bc05302f900460088016805f00bc00b414b8296005a022c045002d028e05180168477153c00b418f831e005a08cc119002d08e613b8016845f143c00b422d8682005a115c3f7002d08a6303801682bb057400b42278756005a112c23f002d086e3848016842f0d4400b405b80b6005a109c46d002d08463938016841f213400b420b8476005a104c3a9002d053e0a7801683d3190400b41cd94f6005a0d8c983002d01ce039801680e301c400b4139845e005a03ac075002d04c61138016817b0a0c00b407780ee005a042c241002d01e60e68016805b0a2400b4015907600b400a87bc805b1ef401681ad026100b6011808f01961dec042807917ce117c2eb822b101a2f5400d81f71122005c48f81b100ea07340168138802b023c03c879f0046021400b891f047e0b6400a808701a600bc2e980bc80f301e4098c0850045024e0cb80d1087a03cc0984079923e005c03c889f0bae06b422f800510a61dec011813d079e0c6406c808705e20bbc40683ab053602fc068879f085a2f5400d8891027217942988b4303760ca401a86850e76024a09cc29b06320b8c00287290e6a230409c86810ba60abc0dd81e88363175c2f285310362005a103c2f3063507fe1278251071501963fd80650f8d07ee2ee8b38804b009441e4107928a041c04084f083ef101c00a41f38f06039c3db40b7826a02dc09b41f180ba0c820dec4bd119e06f437741eb8b1609242c1419f87c600140cf899a822f13fc2a683c307920f0423a84790906130c5238293022d00464ca802301c208fc1d9823100221c1a0cfca510da5007e313801e8027067c11b801282eb10e41a78419095e05d41bc41e989ae08620f3c96703f5075e3c6878300f21e842eb800508be075c3cf8539001617943c887290e661cdc37480170506079423d879883cb107c42141d78c2e14b20d7c1af03ee10d20e5c4611665027656f809d089d071e22f85e483871714173847f090a276206dc3370bae14e406d85e50b72195a0dec5c7068e26dc4618b49013106d622f8a4482f305e459b41a58a721ada0d0c60902f628241f5827305e9064e1458016809b0adc02681c7086502b62eb872f0e2a1cf42f285830bda115411c403186fa249c1bd80ad0061009e2f285db004d004e00984ea830b0bcc12e417d8c2e1a2a03cc60d00f20dda0b1c473174d0456128834a811f12fc444401991822f5c08a801904d6023a0a4c4e307ae0ee4182817c811f230414d810f0716058c227843b0cd6188c2d5808e8257013c219401f8bb2176c22240198032007c104411585461482049c5d701262dba04fc585013e160a081c0e7021d03f6116831d0636064c05c40d783de106c06b40f9866616142c18247013f027c24740f58a56137c16240f18a7203d2064c1d3153207ba02bc4730bbe0e6456f809d0082061200bc7e30fda005c3f380c901e21fd40058056802f032430687f70bae03e43ef8017000a03c43fa80570e9e1fb422f801b0fde14e423d8bec81f3032407887f500ae005c3f687e308be18343fb814500461e94115836b0f82175c29c8a2303a60bb437e866317b62f5c0fa8267068503d614f8505125a03d429784d5037e081c2dd8306803710b400d40c98fc603243fa852d0f49006e00d8a3e81931fb406487c100ae0afc00b40c981f21f9c3f1851d0baa10e43f687ef0f4a015c00b87e50e9e09fc18f8b8d0fbe040c06487f681f304ac02b40f58a721424457892d118e0a7c0df8bc30a660b0c08a40578fc606b400b874f01f2175402b87e70a3a10643e087ed05660b3c3ef802306b20daa02bc0570fc606b407c85d501ea1f0429c848909d2005c3f680cb1342233c4f985b50dde1fbc2798a850fed03e60c387ef0fda0f8c02987e7083a015c00b874f0a7203e43e080fd0fbe04a600d83b681fb061c3f787ed07c6014c3f384b1002e268427340f980a61f9c07ac265002d015e3fa80570f821f8c3d281250735015e3fa801701ea145c02b40f58fc606b400b85d500a6015e3f6895f0fcd005e02b80f90fda015c22f87e30c1a1fdc2eb80f10fea14e42f2872f1236002c3f38787002e1f042e680050d7604a202bc7ed0f0e005c3e080f50aea03f40e885050a721f8c0d280570baa10641378bc312361cbc0a487f70bae179422a8323063a0ee412a8296829306940e7405781ea14e43c380170f82141407e81d10aea1d3c0d285d5092a05243ef80570a4e268c377891b0e6e1c540d087f70bae153419941a185f212da0a4c149039e1fda0a4c1dd0a7214142eb81f31782230c37f84550e221cf41dd40fd81ea1fb43c3800b0fce110c07e84190ba903f63c380f50fda117c29c80170f8203f43ef83ed04ce) (ReplayFast.packedGroup 6 0x1cbc48d898f0e521cdc4db800b08be001402b80ab012613d420c8515054e1d8443086af037206fc23a81730082188c04e40ab800a042420e812706d2010423a80a595be054a049c025008e017c2eb800b0a72071c39480570126042c4308023001a089411682330b61024e0238025105a20d420c810a80af10f4012805f0a72011c2eb81c70e521cdc005800f00ae024c21b85d4812710f42eb80050a1600340cb80930046089411680590d29015e29c85d7038e1ccc374872f12361cd434087290e6e002c22f80050212106428a8761105a07140a181b90a5e0cec01187b31002281c06283f300ae0caa02fc05f035a063c011405f804a011c2eb81d10f56265400880e101a6080c22a8137105a017c19b81430f8d028e4ca800c80bb003c11d4047804a017441981d1083a175c007844310be222421e888308ea0f0c0238903001a065c22a814b1039017602e8832813f059c04f405d80ba06b40c7881c8143003c444405d80ba2074265883280bb009400784370046028438b8003100a07f4002876b001e175c02380a30e521cc446187370d560294055848910be0f0c28185830a920d541c1811111a607b402e8097071d02ae001806b05ae220c5ae85490a2207b402e80b7020e04d2052c54d09ee12f458388a108f2027a050c025001e10dc38b80230fa60284052804701450296397891b134502863e98005108a1dac00785d7008e071428280a30e521cbc05089b70e6e246c42f84cf083216e423d888308ea2e5c5ae82e30a9214441aa83450812037416381b705b5028e2eb85e5001a11540cb814a81430f0c28281c5000a1ca439787310e661cdc48d86ab0dd214cc5e181a5066a099c59a84d305c60c640bf819708961282048c20b01b101160c184a3024500de007801480670494006402d83fe16141228247071500ae1648120803300b418c4013838a0a6c46084c103aa0e2c0d9824b003100363d5800d0c1a119402287a300261e0c16987ab001a183400787bd0a721e3c3d3802b0f5228741338206805700343d5860d002600ac3d787a70832175401b8052805701143d180a10f05004e3d5800d0c1a00ca006c7ab008a1e8c006802b0562004a015c00d00561eac3d38033035a024420c803681231eac006800f0f7a00cc0d680910f5d00360158783001a003c3de80450f461efc16987a90bae14e43d5878f06d6258c05581ad0ce61ed2015c00f0f7a1efc3d580450f460d6c01587a88143257c3da400d8f6a1e0c05087af0f7e01143d1800f0f7a0afc00787bd0f06032c00287a70f5601143d181ad00a600340f9878f079a1414503853903a619ec288854901590286022895f0f45023e2d5843a808b1eac3d4808f017a0112047c08f0f5e003c3de809180161ed2047c51d011e13bc3d380378f6a117c00787bd0a72001404887bf0bae00dc2f240918e8e183410a85d50f0610e400d87b6811f003c28e87bd0f521ed422f808f0f7e18340c2408f978202f411481d30c3e09d203fc471176e100c5a0836e80f70af40a740138f5200943d3836b029e004c0fa805c806f1ca423d810b0f6d00ce0c787a88027004c3de81fd06b600ae0ab87a6802f0b4c0e280f0801f01ec2ba8009097e00ac0198017001e15d40048617066e117c2eb80cb13a62d140c986cb0a6222ec2bb81bb0646028c18d402b8066005c00784310bae15d4004861702f6023c065845f066e274c0c98578802f15d4004861701fa008c04381a7061d003e2ba80090c2e004c007803702fa005c047802b0efe1e84449801b01f500ae2ba8009006e023c00b845f02fa185c03d80cb00460a043db802b02fe0c3a03dc5750012185c009802305021e0a01bc5750012185c29687ae802f15d400b80088067003c01240138aea004c30b80088027008c0c785750011003e2ba800903262824304800f09c6073a007c07f0026003c3e68609141205bc28c80a106a600dc04880a5039d004e00780a106a62824304843f002612fc0be816f067e00cc3a5818d0f0a1f5400d87c2801f003c50480130c12145c05083530bce15d40b783db0b5214c435d86ef1186046c07d40138a2e1824029814900260d8a007c1fd01420d4c2a4807f01662184007880103ba0c34382807b0d1a1e44168810280f7028403f860900f60412007c60905f2041400740b380fe03fc05c880081431824224802280ff0d5c05088d300fe071428384e1016604a425f8099100e0be40d08104813315dc37b86ad0dde26dc19b8347125610841f1809903a20d7c2488446825304a405980a100fe07f4304800f0f1102ce1ab80a111a601fc270860902da02cc36f879881671824050807f06ae234c270816d028202fc1ef80dd059a071425f80b3009225ac3db416d83ba0b3414d8507038a06640b682e304ce0c6a094c0a100fe15d44af808e81430d5c0bc82230c1204a450480a1052a03fc30485e70aea03ec27941298c120a4428c8179141202841b38091014a0e6a048c1e7043901fe1ab860901220a44483851902f228240b784bf025206a403f81048353020427c83570c120f843cc83ad037a14c41d141298c122824483810907c2138c1cd40918c1204a43e1800f02521f0c17c8091034316640ed41298faa04a43c28193012104a62ba874b011e040621483e302510246304810505f602443d140ff86ba))) (q (q (ReplayFast.packedGroup 6 0x4400f878d0886003c08285d48023007c3c6801b0f8e002401086a90bae14e4051801100de11541d785e502861cbc1988337123620b435d806106fd008600f878d03a2028c010801100c2034c09b40018eb61fec254829b04e20002010c01b0042007c3c681d1001e12542ea4021803e1e3400d87c70012141429c81c5014607442ea8419105a0cdc4ed86f70d5a18cc010851f106a0f8c210832707ea02fc22a81370772012420540218ff612a42828539038a028c002882d13b61bbc37c891b11821a04334872f140e02fc037812f08aa04f409d81d3156e2e9407f802507a60294469401f801214e400d87c712be20b416980cb038a001400482bf00a6008441a801f055e19dc33e88bb0d7614bc20c85b30baa11ec354401f80361f1c0e28009000a16dc2dd829b0a5e20443fd86ef08f6007a010c01b0f8e002415f82d312be032c0e28505000a20a43ad842317020cf419d8021140e0abc3fd85bb053a20ac29786bd0dde1be448d89b70c6a026c38a83cb03d6039421d811d02c2266a010c42312be032c0e28505000a19dc33f867d136e18cc45d83090d7614bc23e80210655007e35480a501ee040a00dc01b105a0024005801b105a0cdc014801f0062061c11184bd012a001400485cd0292153429c8263123602b2018c187097a00242ea86a904c6175c54286ee803f00a400f829b003620b404a8337000a0024414875b0912002c29c81870baa1aa4018878d1726032c21780d501b62044502827108c6116c0dd81c1008208e408a831709660b72020c21f043201240e9890b01ba037c20b84ab068a232459f4031801601e40088239005d00a600f801b105a0024414875b106a234c08084210f1a002c29c8029091202d41bc80db03da11540c8806e80531084033834701da0fe402e80e901d607841e3808e803f006c41681fd00121fec00f878d00ca0ffc469853909ce03b450183f8803f006c41680090196007c41a88d313e6139a00fc01b105a002400f803105c60cdc29c85d705fe07bc011829913d208bc0144031803e006c41680090a7214ac1da80f4803f006c41680090016007a014c2170e0d007e0c380a50d521754274841280371474023804100361fec00f8023029603dc381821b106a2a34541804b00b61c1a00fc7fb0a3a07f44b6806500620ffc19f84fd01ee14aa00dc01b088601ac014823900c605dc00f802280c708e409481348053006c0208031088601ac28e8967005e087438380b70052051c099402981de03cc19f81ed023e012a00fc23905ba05c40b4813480370a6c0048539008e117c02088290eb61e3401480cb085a006c40c80cd106a1a1437e86510dca2d3c031801f072e0374263401f8196117c29c842d10321b945a787130ca21a141c081c105360334002815f05d6091c128802d049a161c26482e90782007c5a2406389ee12f415588a1040901060238009000a003c414875b08be14e42eb81050bca25b439487350e5e1cc4399878d0052230439b8681131e246c35586e9019610b449b8041160a2d3c5a2808b018613240a68a81005a03e42f7404780c61fec408804705ba1c0c1808239009604fc034836500e602c2031c2b10046011c16e82e104b6018c1088077027a02240a040638276114c04083ef0165011e08a8107022e08e408c870700c601d4023804b027e0d94058414b8f1a00243ad83ff003628fc3fd898f05aa03dc4764149814a12e20a3c0d301a21c1a018c06b001e110c4b6851d073a0df4354803107b9022609f8088801b0544006414182aa003209fc19d001904f6118800c82770ecc006412983120032092c18b001901ce039800c80eb01d400640d381a60032090c19b0019047e0ca800c8237065c00640d181a2003203bc0770019045e09f800c822b04ec0064107827a0032082c5e7086d00962ff80248207180c01240ff894e009207ec2fd004903ee17d802481ef0c0c01240f18c1a0092026c2b5009900060e28000802f0afc00b40e18b82045a04cc2b9028d019e27c8098802300443d5403180ce00c2037c0e10f550156169806e803b007402a40ed8842094a00cc11f0031031607680188173003c3bd40b3846e0092055c00f10a500ee01d803d021e1d4a052c235004902760ac800c812714143cf40839106039c402408184b2239a03cc3b1062e26ca02ec4bd09f20cdc4534027801e1e7a009c1c500b2281c062845f0a0a14e400282c30c16009c25586ef0df219a400940598a7219f433d88bb0e5e06d429740578012002c4164015802a1f4c00587cc808f01e40ae4019804a011c02b805d0032003c41d800d032e0164025820b06320bbc0114059801e279422f85d7000a1dec42980150212056c02c841d088610f4433889104f611d4372873b01490166007883b001a279422f819714ba016406e80f7112211d420f819f03ee0cdc101886680b3003c41d8197165207da00cc00f00ae20ec006819700320b8c02c805700ba2794023800f0ef6214c00a8443087a219c448827b0e762e8a02cc0570102020c007883b001a065c02c81f701a2089c011405d80ae003c02e883a80bf091c2c24057808e0094002805f0bae14e40e387290e5e1cc4461873712361aac02b84bd09ee15344d1803f160e2b444c3858508f204541e4848e80af009402f8539008e175c0e387330dd2) (ReplayFast.packedGroup 6 0x14e40a18791038e010419887290e5e1c4c48d89a30832042c3cc84390a260d3c2a4857306e900ae0008015023600ac16680310ffa00b2018c001005f053c011402d802a071400d80010026117c2eb80430ea6002c29c85051002010400c86fd0e261cec4c380e1160d00ae000811b002a0714007801308be008c014814f010e003405f80d301a200440fb401d8026006c2eb853f062100560018013800206b401180330455004600d85d70a72179439a872f0d02246c2f582ae8013004c1054007803612ac31181fb160609ac23f40038036000c2eb8007006e1f243a587d30f0a14e40e3842d028a032c00287290e6a1cc41c08b45011a1cdc31a86ab03920704264833b07ca0f9c0898045095626140fd82471605001e0018001006e00b4003880500120044347881c8023140c0028539003615345e58711103a230c064836a801300b442f8015005a217c00285390036175c27b854d0012220c5ae873f0cba03241b5881c801313dc28e83ff007e06ec1478286800f00dc00d8003000200b43cb8145108a1dac29c80bd0bae004428183c300121224154845908c2007406380c1065600ac2a584450b56133c3778007035500ae29c85830e260ab4570401d8ed6006c42282a908c211642188503003a0ffc01585510a9611a4235869d069a00bc23f84670302038c1fe402f8862013c0c18ab102d500ae21883c30a060a6c00285390036175c47d858309261c4438d87370d0218d42f78307140a047409182e5038204aa004c4310786140c14d80050a72006c2eb84bd0a9a2f2c00488fb0e221c6c38985e5058611e446188d70c6a24b424988a1065a0ab401d4011856200dc00d8003000200b43cb8145017a175c42f851d002200c40178083110600740368475000e031c17182e705ca193c371831903c605fc015402f800a10e4017401d8562006c041888300da001c171864f003900c600285d7083a109c441802f82ea23bc16b401190be00dc00d8145108a1dac00285390bae12f427b854d00120044388873716ba08f2016c0050a72006c2eb81d7038e10b40a280cb0e521cd4397873107022d1404687370c6a246c35584c9064a0cec1f283e70072044c0228a81029a017c2f7401f885a117c2eb838d006a1944372873b022602ea00ac1ef01ae0b12001c01b000204242eb8003006e1f243a587d30aea14e422f81c7002a1ca439787310e6600b400c8737131e246c35586e9130e15345958ad1160e0cb42c2849702e616ac32a4003800202f401b8003091200bc018881d0236083c05e822f010e1c04068801e806314e400d85d708be002c0e387290e661cdc37480bd091200bc00c80050036046c10781e505c6049c43085f10bde11bc2a4841314ae04441974003806e000405e800302362074107808700e6007c0f48096800713dc25e85390002000c05e801b0bae117c00581c717821cbc01e891b001200c4196403f897a006c2a68371019e1bbc48d88c30e6e1c544f880a9007e194c0b1898706920f041e48046805b141427b802c808f1a74351846b08ce177423c8b068077048c08e804f01ce037c22e86428037006c00040258a72141416981c50e221c6c38988c10d02010401d8461002d006e00d8025024a082c078831a803703f410580f100350106463892d0b35006e18d83230242006a018c1bb07f62002016c0190f090096078831c801b01cc00f800d014e04dc096843d1289007e039809d001a045c08384350412007c012402982360c64105811505be04c409c800d0282034c06881ae804b04c40d74013822a004a010c1210095007e03883a7073e0a34042401d8b1e0c6200dc0fd01f6012a009c14102720b7a000c0011065004629c85e503960b0c27b84bd0b060f2424c849b0022193c377832d099a0ab400e8122802313dc2c284bd000a2304461802d171e09b40ef866f0cd6088423540098a9a1ca439888c30e6e1aac4508b07013e2b42003c737136e00140738475084e001c20185491265001e4db88c101ce11d40368099021d000600d87c70012001c4d18007003e00c41ab801100361f1c00485050dde1be448d88c10d0219a439780010a72071c0128022800f00c4003801f0f1a110c008801b0f8e0714004802308be10943198013028616d41fa841f106a0d3c100807d02321c1a009c031003e1e3401180210022106400d87c700120cc4014804900261fec0d880f70e560fa2009c33b067a071422f84250dd21b0402c853906ae141400288290eb60b34503801307e20fcc39487350e5e1cc4460866912361aac01686f1041a14cc0e9826b015e01fc41a403180ae0042003c3570022007c00d87c7038a0024282845f0a720164011800713461bbc37c891b118219a439780010bca00962eb80f709c9001e004801b0f8e0714008845f084a18cc00f878d00c2001c20c80250b6a00a419883f5083e20d41a780c509b100a6004801b0f8e071429c80250b6614bc48d87150bb216d401084190022117c21286c1003e1e342218505000a1d6c1bf837b077a0d141a785830b1607ac41a855d04d6107c200870f08ee119a012c4190012006c3e381c50022117c21286c10a72007c3c684430a0a0014414875b038e050c397873106620cec48d86ab06fe0dec2978533077a0d141a785b90b1607ac41a826b08e2107c20040218832)) (q (ReplayFast.packedGroup 4 0x1600a80130036175c0018005001600243b580a1055214e42828145028607142f280070046004439782ed0182031c48d8a6b039a06fc0d187388013000c22a800780460bb41b581f5000e049400480d8800f00840484003800a002c009801b0ed6201405080030b8a0b442eb8539038a141414d802508ae1144006845908c2003c00b8055140e0a7c34286630e76001c24081c303aa0434378400f8026006c33b867d0e6e22ec246853308d5003600d82d10bae0a6c22b8505038a14e42e280110bca010406080c70e5e1a14331891b0902070c0df804c800b003c002811b005d0016002800b100a002c009801b01420d6c0014005800a002c3cb807b0045001600a800b0ed6002c4028005001a003e0058796801b002c00780a1059a14e400e801b059a0a6c2eb84570236004c0e28023003211cc23c802905c6021c00680bf0022281c23086770e6e09a200ec505002609ac228805111c9006608d8013003600a4171808709a600343a180bf04ad003e005801910bd002e00d80130bae117c00a800f000200140e2800b085a0afc06582d312be0e341c08023006a02ac05c801d0a6e1a14372873b003e2b7c23a8473112211ac25684a502fe009c02182ed0425009e23f81d90715002e00a81c5001e004c22f801b0bae00ac01380930016) (ReplayFast.packedGroup 1 0x2002c42280030562005400284fb003617042eb800b0ed6028429c81651345))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287715 : (runProg 6 (evenMask 217) (s2287715,get4 s2287715 0) p2287715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h30 h50 h58 h62 h64 h90 h92 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287715 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4038,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,Z2191,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z320 71),Z4131,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1217,Z2414,Z3570⟩,⟨Z538,Z1591,Z2657,Z3789⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),Z2875,Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4058 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2225,Z3318⟩,⟨(R u71 Z361 71),(R u57 Z1250 57),(R Z2459 u64 64),Z3647⟩,⟨Z571,(R Z1657 u92 92),Z2700,Z3854⟩,⟨Z801,(R u101 Z1934 101),Z2907,Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1128 u94 94),(R u124 Z2268 124),Z3384⟩,⟨(R u26 Z443 26),Z1384,(R u57 (R u50 Z2497 50) 57),Z3701⟩,⟨Z644,(R (R Z1762 u106 106) u114 114),Z2783,Z3885⟩,⟨(R u50 (R u26 Z873 26) 50),Z2025,(R u57 Z3010 57),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,(R u71 Z1174 71),(R u62 Z2343 62),Z3508⟩,⟨Z497,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2619,Z3756⟩,⟨(R u7 Z714 7),Z1842,Z2837,Z3915⟩,⟨Z935,Z2061,(R u62 (R u30 Z3167 30) 62),(R (R Z4001 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,Z994,Z2196,(R u124 Z3295 124)⟩,⟨⟨(R u71 Z328 71),(R Z4136 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1222,Z2427,Z3577⟩,⟨Z546,Z1597,Z2666,Z3820⟩,⟨Z785,(R u101 Z1892 101),(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4065 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,Z2232,Z3324⟩,⟨(R u71 Z367 71),(R u30 (R u26 Z1299 26) 30),Z2469,Z3654⟩,⟨Z579,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3873⟩,⟨Z806,(R u101 Z1940 101),Z2911,(R (R Z3964 u14 14) u29 29)⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u7 Z1139 7),(R u37 Z2278 37),Z3390⟩,⟨Z455,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2557 50),Z3710⟩,⟨Z680,Z1787,Z2806,(R Z3898 u14 14)⟩,⟨(R u50 (R u26 Z884 26) 50),Z2031,(R u57 Z3014 57),Z3985⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,Z1189,Z2370,Z3515⟩,⟨Z509,(R (R Z1574 u29 29) u32 32),Z2630,Z3762⟩,⟨(R u71 Z733 71),Z1850,Z2850,Z3920⟩,⟨Z947,(R u57 Z2076 57),Z3225,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4050 u29 29) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z2214,Z3299⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4143,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1226,Z2437,Z3606⟩,⟨Z552,Z1605,(R u124 Z2681 124),Z3826⟩,⟨Z791,(R u101 Z1901 101),Z2888,Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4069 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,Z2241,Z3335⟩,⟨Z386,Z1341,Z2482,Z3661⟩,⟨(R Z595 u92 92),Z1712,Z2753,Z3877⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,(R u7 Z1149 7),(R u101 Z2317 101),Z3433⟩,⟨Z467,Z1402,(R (R u50 Z2565 50) u58 58),Z3716⟩,⟨(R Z699 u94 94),Z1813,Z2815,(R Z3902 u22 22)⟩,⟨(R (R Z915 u90 90) u114 114),Z2049,(R u124 (R u122 Z3092 122) 124),Z3989⟩⟩,⟨⟨⟨Z285,Z4117,Z285,Z285⟩,(R (R Z1206 u22 22) u32 32),Z2383,Z3547⟩,⟨Z522,Z1582,(R Z2645 u123 123),Z3776⟩,⟨(R u71 Z742 71),Z1862,Z2857,Z3924⟩,⟨Z956,Z2126,(R Z3234 u64 64),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4054 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1018 u92 92),(R Z2221 u123 123),(R u124 Z3309 124)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1233,Z2446,Z3632⟩,⟨Z567,(R (R Z1653 u92 92) u94 94),(R u124 Z2691 124),Z3830⟩,⟨Z797,(R u37 Z1907 37),Z2903,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4074 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1124 u94 94),(R u124 Z2257 124),Z3352⟩,⟨(R u65 Z418 65),Z1359,Z2486,Z3670⟩,⟨Z599,(R u50 Z1728 50),(R u62 (R u50 Z2764 50) 62),Z3881⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,(R u71 Z1167 71),(R u62 Z2332 62),Z3439⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1494 u89 89) u94 94),Z2606,Z3722⟩,⟨(R Z704 u94 94),Z1819,Z2829,(R Z3908 u29 29)⟩,⟨Z922,Z2055,(R u62 (R u57 Z3110 57) 62),Z3994⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4123,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1210,Z2392,Z3564⟩,⟨Z529,Z1586,(R u50 Z2650 50),Z3783⟩,⟨(R u71 Z749 71),Z1867,Z2863,Z3930⟩,⟨Z966,(R Z2141 u58 58),Z3246,(R Z4034 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z991,Z2193,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4132 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1219,Z2415,Z3572⟩,⟨Z540,Z1592,(R u50 Z2659 50),Z3791⟩,⟨Z776,(R u101 Z1889 101),(R Z2880 u64 64),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2227,Z3319⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),(R Z2460 u64 64),Z3651⟩,⟨Z572,(R (R Z1658 u92 92) u94 94),(R u37 Z2703 37),Z3861⟩,⟨Z802,(R u101 Z1936 101),Z2908,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,(R u124 Z2269 124),Z3385⟩,⟨Z444,(R (R Z1388 u89 89) u92 92),(R u57 Z2499 57),Z3703⟩,⟨(R Z647 u69 69),(R (R Z1763 u106 106) u114 114),Z2795,Z3886⟩,⟨(R u26 Z878 26),Z2028,(R u57 Z3011 57),Z3982⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u71 Z1175 71),(R u62 Z2346 62),Z3509⟩,⟨Z499,Z1553,Z2620,Z3758⟩,⟨(R u7 Z722 7),Z1843,Z2839,Z3916⟩,⟨Z940,(R u57 Z2067 57),(R u62 (R u30 Z3168 30) 62),(R (R Z4002 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z2201,(R u124 Z3296 124)⟩,⟨⟨(R u71 Z330 71),(R Z4139 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1223,Z2430,Z3578⟩,⟨Z547,Z1598,(R u124 Z2678 124),Z3823⟩,⟨Z787,(R u101 Z1895 101),(R Z2885 u64 64),(R Z3944 u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4066 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1072 u69 69),Z2234,Z3327⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1300 26) 30),Z2473,Z3656⟩,⟨Z581,(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3874⟩,⟨Z808,Z1957,(R u57 Z2919 57),(R (R Z3965 u14 14) u32 32)⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,(R u7 Z1143 7),Z2299,Z3412⟩,⟨(R u26 Z456 26),(R (R Z1392 u92 92) u123 123),(R u50 Z2560 50),Z3712⟩,⟨Z682,Z1788,Z2808,Z3899⟩,⟨Z891,Z2033,(R u57 Z3015 57),Z3986⟩⟩,⟨⟨⟨Z187,(R Z4114 u106 106),Z187,Z187⟩,Z1201,(R (R Z2376 u106 106) u126 126),Z3519⟩,⟨Z512,(R (R Z1577 u29 29) u32 32),(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨(R u71 Z736 71),Z1851,Z2853,(R Z3921 u106 106)⟩,⟨Z948,(R u57 Z2080 57),Z3231,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4051 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,(R (R Z2217 u105 105) u123 123),Z3300⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,Z1227,Z2439,Z3610⟩,⟨Z558,Z1641,(R u124 Z2682 124),Z3827⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),Z2892,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4070 u32 32) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1115,Z2254,Z3337⟩,⟨Z387,Z1346,Z2483,Z3663⟩,⟨(R Z596 u92 92),Z1723,(R u50 Z2754 50),Z3878⟩,⟨Z833,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z161,Z4095,Z161,Z161⟩,(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),Z3434⟩,⟨Z477,(R u26 Z1408 26),(R (R u50 Z2566 50) u58 58),Z3718⟩,⟨(R Z701 u94 94),Z1814,Z2817,Z3905⟩,⟨Z917,Z2051,(R u124 Z3095 124),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R Z1207 u32 32),Z2385,Z3550⟩,⟨Z523,Z1583,(R (R Z2646 u113 113) u123 123),Z3778⟩,⟨(R u71 Z745 71),Z1863,Z2858,Z3925⟩,⟨Z958,Z2132,(R Z3235 u64 64),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4055 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1020 u92 92),(R (R Z2222 u105 105) u123 123),Z3310⟩,⟨⟨(R u7 Z342 7),Z4158,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2450,Z3633⟩,⟨Z568,(R (R Z1654 u92 92) u94 94),Z2692,Z3832⟩,⟨Z798,(R u37 Z1908 37),Z2904,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4075 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1125,Z2258,Z3353⟩,⟨(R u65 Z424 65),Z1363,Z2487,Z3689⟩,⟨Z628,(R u50 Z1729 50),(R u50 Z2765 50),Z3882⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z179,Z4103,Z179,Z179⟩,(R u71 Z1169 71),(R u62 Z2335 62),Z3469⟩,⟨(R (R Z492 u90 90) u106 106),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2615,Z3724⟩,⟨Z705,Z1822,Z2830,(R Z3909 u32 32)⟩,⟨Z924,Z2056,(R u62 (R u57 Z3111 57) 62),Z3995⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4124,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1212,Z2409,Z3566⟩,⟨Z531,Z1588,(R u50 Z2651 50),Z3784⟩,⟨(R u71 Z751 71),Z1868,Z2865,Z3931⟩,⟨Z969,(R Z2142 u58 58),Z3247,(R Z4035 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4041 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,Z2194,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z322 71),(R Z4133 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1220,Z2418,Z3574⟩,⟨Z541,Z1594,(R u50 Z2660 50),Z3792⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 Z1890 101),(R Z2881 u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4061 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1051,Z2228,Z3321⟩,⟨(R u71 Z365 71),(R u30 (R u26 Z1289 26) 30),(R Z2461 u64 64),Z3652⟩,⟨Z576,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3866⟩,⟨Z803,(R u101 Z1937 101),Z2909,(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4085 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),(R Z2271 u106 106),Z3386⟩,⟨(R u26 Z450 26),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2551 50),Z3707⟩,⟨(R Z651 u69 69),Z1765,(R (R Z2800 u114 114) u126 126),Z3896⟩,⟨(R u50 (R u26 Z879 26) 50),Z2029,(R u57 Z3012 57),(R Z3983 u29 29)⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,Z1177,(R Z2351 u14 14),Z3510⟩,⟨Z500,Z1571,Z2626,Z3759⟩,⟨(R u7 Z723 7),Z1844,Z2841,Z3918⟩,⟨Z944,(R u57 Z2070 57),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z996,Z2203,(R u124 Z3297 124)⟩,⟨⟨(R u71 Z331 71),Z4140,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1224,Z2432,Z3579⟩,⟨Z548,Z1603,Z2679,Z3824⟩,⟨Z788,(R u101 Z1896 101),Z2886,(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4067 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1103,Z2236,Z3328⟩,⟨(R u71 Z369 71),(R u30 (R u26 Z1305 26) 30),Z2475,Z3658⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3875⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,(R u7 Z1146 7),(R u101 Z2304 101),Z3424⟩,⟨(R u26 Z460 26),(R u26 Z1396 26),(R (R u50 Z2562 50) u58 58),Z3713⟩,⟨Z683,Z1791,Z2811,Z3900⟩,⟨Z902,Z2034,(R u124 (R u122 Z3089 122) 124),Z3987⟩⟩,⟨⟨⟨Z188,(R Z4115 u106 106),Z188,Z188⟩,(R (R Z1203 u22 22) u32 32),(R (R Z2380 u106 106) u126 126),Z3545⟩,⟨Z514,Z1580,(R (R Z2642 u113 113) u123 123),Z3764⟩,⟨(R u71 Z739 71),Z1853,Z2855,(R Z3922 u106 106)⟩,⟨Z950,Z2086,(R Z3232 u64 64),(R (R Z4008 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4052 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1006,(R (R Z2219 u105 105) u123 123),(R u124 Z3307 124)⟩,⟨⟨(R u7 Z339 7),Z4148,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1228,Z2440,Z3613⟩,⟨Z560,Z1642,Z2683,Z3828⟩,⟨Z795,Z1905,Z2893,Z3950⟩⟩,⟨⟨⟨Z87,(R Z4071 u32 32),Z87,Z87⟩,Z1121,(R u124 Z2255 124),Z3339⟩,⟨(R u1 Z389 1),Z1347,Z2484,Z3665⟩,⟨(R Z597 u92 92),(R u50 Z1724 50),(R u62 Z2755 62),Z3879⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z163,Z4096,Z163,Z163⟩,(R u71 Z1163 71),Z2329,Z3436⟩,⟨(R (R Z489 u90 90) u106 106),(R (R Z1419 u32 32) u60 60),(R (R u50 Z2567 50) u58 58),Z3719⟩,⟨(R Z702 u94 94),Z1817,Z2819,Z3906⟩,⟨Z919,Z2053,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3991⟩⟩,⟨⟨⟨Z290,Z4119,Z290,Z290⟩,(R (R Z1208 u22 22) u32 32),Z2388,Z3551⟩,⟨Z525,Z1584,Z2647,Z3780⟩,⟨(R u71 Z746 71),Z1865,Z2859,Z3926⟩,⟨Z961,(R Z2138 u58 58),(R Z3236 u64 64),(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4056 u29 29) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1021 u92 92),Z2223,(R Z3314 u126 126)⟩,⟨⟨(R u7 Z343 7),Z4161,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2456 u64 64),Z3644⟩,⟨Z569,(R (R Z1655 u92 92) u94 94),(R u124 Z2693 124),Z3833⟩,⟨Z799,(R u101 Z1932 101),Z2905,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4078 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1126 u94 94),(R u124 Z2259 124),Z3359⟩,⟨(R (R Z436 u89 89) u105 105),Z1364,(R u57 (R u50 Z2490 50) 57),Z3691⟩,⟨Z631,(R u50 Z1732 50),(R u62 Z2767 62),Z3883⟩,⟨(R u26 Z866 26),Z2011,(R u57 Z2928 57),(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z180,Z4104,Z180,Z180⟩,(R u71 Z1171 71),Z2340,Z3477⟩,⟨Z493,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2616,Z3739⟩,⟨(R u7 Z710 7),Z1831,Z2832,(R Z3910 u32 32)⟩,⟨Z926,Z2057,(R u57 Z3116 57),Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,Z2411,Z3568⟩,⟨Z532,Z1589,Z2653,Z3786⟩,⟨Z754,Z1869,Z2866,Z3932⟩,⟨Z970,(R Z2143 u58 58),Z3257,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,Z2195,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z327 71),(R Z4135 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1221,Z2420,Z3575⟩,⟨Z545,Z1595,(R u50 Z2663 50),Z3801⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 Z1891 101),(R Z2883 u64 64),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u29 29),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1054,Z2230,Z3322⟩,⟨(R u71 Z366 71),(R u30 (R u26 Z1293 26) 30),Z2468,Z3653⟩,⟨Z577,(R u37 (R u1 Z1672 1) 37),Z2722,Z3868⟩,⟨Z804,(R u101 Z1939 101),Z2910,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4086 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),Z2276,Z3388⟩,⟨(R u26 Z454 26),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2553 50),Z3708⟩,⟨Z679,Z1773,(R (R Z2804 u114 114) u126 126),(R Z3897 u14 14)⟩,⟨(R u50 Z880 50),Z2030,(R u57 Z3013 57),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z185,Z4110,Z185,Z185⟩,Z1182,Z2359,Z3512⟩,⟨Z503,Z1572,Z2627,Z3760⟩,⟨(R u7 Z725 7),Z1849,Z2843,Z3919⟩,⟨Z945,(R u57 Z2074 57),Z3211,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z2205,Z3298⟩,⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1225,Z2435,Z3585⟩,⟨Z549,Z1604,Z2680,Z3825⟩,⟨Z790,(R u101 Z1898 101),Z2887,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4068 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1105,Z2238,Z3333⟩,⟨(R u71 Z370 71),(R (R u26 Z1312 26) u58 58),Z2479,Z3660⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),Z3876⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u7 Z1148 7),(R u101 Z2311 101),Z3432⟩,⟨(R Z462 u14 14),(R u26 Z1397 26),(R (R u50 Z2563 50) u58 58),Z3715⟩,⟨Z691,Z1799,Z2813,(R Z3901 u22 22)⟩,⟨(R (R Z914 u90 90) u114 114),Z2048,(R u124 (R u122 Z3090 122) 124),Z3988⟩⟩,⟨⟨⟨Z189,Z4116,Z189,Z189⟩,(R (R Z1204 u22 22) u32 32),Z2382,Z3546⟩,⟨Z520,Z1581,(R (R Z2644 u113 113) u123 123),Z3775⟩,⟨(R u71 Z740 71),Z1854,Z2856,Z3923⟩,⟨Z952,Z2124,(R Z3233 u64 64),(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4053 u29 29),Z35,Z35⟩,(R Z1017 u92 92),(R (R Z2220 u105 105) u123 123),(R u124 Z3308 124)⟩,⟨⟨(R u7 Z340 7),Z4149,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1231,Z2444,Z3620⟩,⟨Z563,Z1652,(R u124 Z2690 124),Z3829⟩,⟨Z796,(R u37 Z1906 37),Z2894,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z4072 u32 32),Z88,Z88⟩,(R Z1123 u94 94),Z2256,Z3351⟩,⟨(R u65 Z415 65),Z1358,Z2485,Z3666⟩,⟨(R Z598 u92 92),(R u50 Z1726 50),(R u62 (R u50 Z2758 50) 62),Z3880⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z164,Z4101,Z164,Z164⟩,(R u71 Z1165 71),Z2330,Z3437⟩,⟨(R (R Z490 u90 90) u106 106),Z1487,Z2594,Z3721⟩,⟨(R Z703 u94 94),Z1818,Z2824,(R Z3907 u29 29)⟩,⟨Z921,Z2054,(R u62 (R u57 Z3106 57) 62),Z3992⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,Z1209,Z2389,Z3563⟩,⟨Z526,Z1585,(R u50 Z2648 50),Z3782⟩,⟨(R u71 Z748 71),Z1866,Z2862,Z3929⟩,⟨Z964,(R Z2140 u58 58),Z3245,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4057 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1022 u92 92),Z2224,Z3317⟩,⟨⟨(R u7 Z344 7),Z4164,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2458 u64 64),Z3645⟩,⟨Z570,(R Z1656 u94 94),(R Z2696 u114 114),Z3835⟩,⟨Z800,(R u101 Z1933 101),Z2906,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1127 u94 94),(R u124 Z2266 124),Z3382⟩,⟨Z440,Z1365,(R u57 (R u50 Z2493 50) 57),Z3696⟩,⟨Z635,Z1734,(R u62 (R u50 Z2770 50) 62),Z3884⟩,⟨(R u50 Z868 50),Z2022,(R (R u57 Z2929 57) u58 58),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z181,(R Z4105 u106 106),Z181,Z181⟩,(R u71 Z1172 71),(R u62 Z2341 62),Z3505⟩,⟨Z496,(R (R Z1497 u94 94) u125 125),Z2618,Z3746⟩,⟨(R u7 Z713 7),Z1839,Z2834,Z3913⟩,⟨Z932,Z2059,(R u57 Z3117 57),(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4130,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1215,Z2412,Z3569⟩,⟨Z535,Z1590,Z2654,Z3787⟩,⟨Z758,Z1870,Z2869,Z3937⟩,⟨Z971,Z2170,(R (R Z3258 u123 123) u125 125),Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287715 ok2287715)
