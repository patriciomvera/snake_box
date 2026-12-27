import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506545) (lf 286739) (lf 286739)) (lf 10920940888539839889416) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 53332287332377) (lf 17249018103)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 4362510381) (lf 53332287299617) (lf 3522835)) (node (node (lf 106113677910173) (lf 16107044943) (lf 106113677910173) (lf 106113677910173)) (lf 98531217785703672605851654) (lf 57731273269289) (lf 3424585))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (lf 1053937981860438178) (lf 8855446076609906966672) (lf 1080995317645164718)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 136904298930329) (lf 7986864191)) (node (node (lf 10404369013426501156891) (lf 125356808634426) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341791) (lf 7181492323) (lf 3522845)) (node (node (lf 29139809902627) (lf 131955757547606) (lf 29139809902627) (lf 29139809902627)) (lf 8560226109437932765320) (lf 136904835899593) (lf 3490133))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 1433647) (lf 48933972254741) (lf 9445818464107210014896)) (node (node (lf 15944596496389) (lf 13892911144) (lf 15944596496389) (lf 15944596496389)) (lf 12819161239) (lf 15101288605) (lf 141303956119745)) (node (node (lf 720662262378037388) (lf 16644571200) (lf 720662262378037388) (lf 720662262378037388)) (lf 581699) (lf 13134568226422340206660) (lf 3244331)) (node (node (lf 125906229436579) (lf 138554572243056) (lf 125906229436579) (lf 125906229436579)) (lf 1925315) (lf 15772442795) (lf 3473761))) (node (node (node (lf 7379454317793297612932) (lf 2031751) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 103367511405016791359471638) (lf 2023651)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (lf 1116998272785121432) (lf 53332690034775) (lf 3514795)) (node (node (lf 14966579351) (lf 116561655005256) (lf 14966579351) (lf 14966579351)) (lf 97926681079912863791333380) (lf 108203214782563297027211302) (lf 3277119)) (node (lf 15503532199) (lf 1941709) (lf 110016824868412175078228012) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 62128917192721) (lf 62129856929839)) (node (node (lf 5435957257) (lf 16644243480) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 119311441764553) (lf 1153058410315186392)) (node (node (lf 18143619751945) (lf 131953475846196) (lf 18143619751945) (lf 18143619751945)) (lf 8389140525) (lf 12986944728738332016672) (lf 3227927)) (node (node (lf 123705863938193) (lf 16912449615) (lf 123705863938193) (lf 123705863938193)) (lf 8486430125394151096454) (lf 62129453998121) (lf 3162443))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 90673421184014633310388236) (lf 5704933395) (lf 62129856946225)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 9150593986187843240088) (lf 1720442135784570942)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405471) (lf 15369789603) (lf 3178789)) (node (node (lf 24741763391493) (lf 126458870415456) (lf 24741763391493) (lf 24741763391493)) (lf 647245) (lf 8855486620552901755048) (lf 3424599))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 1531270608053633044) (lf 9445818463007429755056)) (node (node (lf 46730922074117) (lf 125355600674856) (lf 46730922074117) (lf 46730922074117)) (lf 1482905) (lf 16980386005) (lf 1157561459784024256)) (node (node (lf 6375612447) (lf 14227767363) (lf 6375612447) (lf 6375612447)) (lf 1630403) (lf 13134568226422339960868) (lf 3178801)) (node (lf 125906229502117) (lf 5436448837) (lf 68727060930667) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 126455380754476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104466155454634) (lf 53332690001951) (lf 3211529)) (node (node (lf 53328528793625) (lf 126457259802696) (lf 53328528793625) (lf 53328528793625)) (lf 117111478853765) (lf 9076870068535266394310) (lf 3440961)) (node (lf 8486285992611741450374) (lf 663631) (lf 139104127639781) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 10994736881380318609451) (lf 132505178579145) (lf 7449960551)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 136904298930391) (lf 1007723)) (node (node (lf 10330573011789929414664) (lf 12482797626) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8389042205) (lf 141302345490641) (lf 3424537)) (node (node (lf 87650737709102135901454371) (lf 125358553464916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 99135754527527676485877828) (lf 128108608659657) (lf 3342667))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 14698586323) (lf 13577312605488510992432)) (node (node (lf 14161207443) (lf 94569274638376) (lf 14161207443) (lf 14161207443)) (lf 3557072917) (lf 12765696389844703002650) (lf 141304224751857)) (node (node (lf 981871590655615122) (lf 12885549120) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592305) (lf 8634112179769926238370) (lf 3309863)) (node (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 12175328519692063703106) (lf 1925227) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 14227767303) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 14295916741) (lf 974899)) (node (node (lf 83418980840616371454885892) (lf 138549740404776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 2040001) (lf 16980385949) (lf 3227907)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 1044961022799544484) (lf 3391797)) (node (lf 8412526037914533249156) (lf 5167947789) (lf 62129722662957) (lf 3506533))) (node (node (node (lf 9961593105864873607174) (lf 105563317338136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 1777753) (lf 974935)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 855786745484361882) (lf 105784551419033653416149022) (lf 3195149)) (node (node (lf 53328528777241) (lf 14227767375) (lf 53328528777241) (lf 53328528777241)) (lf 125908377182341) (lf 9076870068535266164902) (lf 3547567)) (node (lf 57727112241189) (lf 1712335) (lf 132507057823949) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 123709085524113) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 11289668610479358230546) (lf 136904298930389) (lf 208915598884972)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362592315) (lf 1859683) (lf 3195163)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 119310502125765) (lf 136904835915977) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 11275395112) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693907620) (lf 14698569875) (lf 141303419363565)) (node (node (lf 15944596496403) (lf 11274838056) (lf 15944596496403) (lf 15944596496403)) (lf 1466519) (lf 14967070931) (lf 141304224686273)) (node (node (lf 88521223397517) (lf 123158187999296) (lf 88521223397517) (lf 88521223397517)) (lf 17248559295) (lf 55531981545509) (lf 3457321)) (node (node (lf 88255274414894044026257412) (lf 131956831289446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1925325) (lf 16040960235) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 15033491552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 1761367) (lf 811091)) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (lf 12953493657) (lf 16980222109) (lf 3326211)) (node (node (lf 10671579287) (lf 2031811) (lf 10671579287) (lf 10671579287)) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 56628003282983) (lf 15906513101) (lf 68726792429613) (lf 3424615))) (node (node (node (lf 1302663) (lf 10201194520) (lf 1302663) (lf 1302663)) (lf 91882494649641645491191824) (lf 53332287348809) (lf 2040055)) (node (node (lf 14429659287) (lf 109963242962996) (lf 14429659287) (lf 14429659287)) (lf 8389140539) (lf 1843297) (lf 3244303)) (node (node (lf 53328528744465) (lf 15034081376) (lf 53328528744465) (lf 53328528744465)) (lf 8412670172895966150788) (lf 57731273498697) (lf 3211591)) (node (lf 57727112224777) (lf 1712209) (lf 132507057627309) (lf 3408241))))) (node (node (node (node (node (lf 548883) (lf 3539313) (lf 548883) (lf 548883)) (lf 10920940892388331929608) (lf 62128917192777) (lf 1957999)) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (lf 97318390276241) (lf 48933972287513) (lf 17249018089)) (node (node (lf 18143619768341) (lf 123157382692916) (lf 18143619768341) (lf 18143619768341)) (lf 4362510365) (lf 1585320401457315920) (lf 3227925)) (node (node (lf 123705863954589) (lf 16107823216) (lf 123705863954589) (lf 123705863954589)) (lf 98531217821735768159698950) (lf 62129454227529) (lf 3457353))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 1053944579064422562) (lf 1728595) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (lf 1532083) (lf 136903761928345) (lf 7986733119)) (node (node (lf 10404369013426366930962) (lf 126456320278586) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11732417495893935505438) (lf 6913024035) (lf 3359007)) (node (node (lf 55528088969251) (lf 16644751446) (lf 55528088969251) (lf 55528088969251)) (lf 8560262138234951729288) (lf 136904835899561) (lf 3539285))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 1531272257522516036) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 1107989973884518550) (lf 16980336853) (lf 141303419248833)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 680003) (lf 13134568226422340206628) (lf 3309867)) (node (node (lf 95119098552453) (lf 16913465468) (lf 95119098552453) (lf 95119098552453)) (lf 1925339) (lf 1071986469458690218) (lf 3490145))) (node (node (node (lf 9887797112474236461060) (lf 16912449543) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416622121) (lf 103367511432038939215052822) (lf 2023635)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 6510338139) (lf 3522821)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 125907840344261) (lf 128108608643271) (lf 3350935)) (node (lf 11745419427) (lf 1679501) (lf 132507057873125) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 101553310987325458780586000) (lf 7584211047)) (node (node (lf 3288604689) (lf 138548666662936) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 136903762043093) (lf 1024123)) (node (node (lf 48930482233353) (lf 16644472884) (lf 48930482233353) (lf 48930482233353)) (lf 8389140509) (lf 1585320401054597152) (lf 3277079)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 8486466157489704943750) (lf 13282160193960349040712) (lf 3195211))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 6107619411) (lf 62129856716849)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 9150593986187843141784) (lf 1720442135784439870)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 12819325103) (lf 15772475619) (lf 3195173)) (node (node (lf 55528357437477) (lf 131956428636256) (lf 55528357437477) (lf 55528357437477)) (lf 630851) (lf 9150634525732254580904) (lf 3490135))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1531272257522401300) (lf 1007735)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 2039989) (lf 15101239453) (lf 3162371)) (node (node (lf 2080595991) (lf 14228676692) (lf 2080595991) (lf 2080595991)) (lf 1728707) (lf 130307766132901) (lf 3309873)) (node (lf 125905692565637) (lf 7315529805) (lf 68726792478821) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672361) (lf 9076770979996205891734) (lf 135255098540210)) (node (node (lf 7822230220957885309074) (lf 131952938975276) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 104466155454618) (lf 6510338079) (lf 3227913)) (node (node (lf 53330676293663) (lf 131954818023496) (lf 53330676293663) (lf 53330676293663)) (lf 125907571875973) (lf 9076870068535266394278) (lf 3473729)) (node (lf 1384489) (lf 647239) (lf 130307900350637) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 114912724066449) (lf 61030076833839)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 3959857203) (lf 136903762043081) (lf 1007707)) (node (node (lf 10330573015638421454856) (lf 13087752250) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11658900736126495326236) (lf 17248821465) (lf 3473689)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 99135754527523827993837576) (lf 136905372803303) (lf 3178833))) (node (node (node (lf 11074183301) (lf 10469212167) (lf 11074183301) (lf 11074183301)) (lf 130303739125901) (lf 14295916691) (lf 13577312605488510795824)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 1827035) (lf 141304224751841)) (node (node (lf 1286173) (lf 13893107776) (lf 1286173) (lf 1286173)) (lf 4362592289) (lf 1876069) (lf 3375401)) (node (node (lf 55528894341157) (lf 131956697071716) (lf 55528894341157) (lf 55528894341157)) (lf 1695949) (lf 7449976939) (lf 3473755))) (node (node (node (lf 40134926016521) (lf 14228185172) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 14564368581) (lf 1007715)) (node (node (lf 86321931657363) (lf 98967589650476) (lf 86321931657363) (lf 86321931657363)) (lf 1384601) (lf 16980287693) (lf 3252619)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 1062975421309026468) (lf 3424565)) (node (lf 1368103) (lf 7315496973) (lf 68727060930637) (lf 3539301))) (node (node (node (lf 1302673) (lf 10201096216) (lf 1302673) (lf 1302673)) (lf 62125695639569) (lf 53332287348821) (lf 7986798679)) (node (node (lf 47830433718291) (lf 105565196386356) (lf 47830433718291) (lf 47830433718291)) (lf 4362559541) (lf 123710025195735) (lf 3326221)) (node (node (lf 35736342732817) (lf 14228774996) (lf 35736342732817) (lf 35736342732817)) (lf 8412670172896167502018) (lf 9076870067985174806694) (lf 3178821)) (node (lf 26940786663433) (lf 1695943) (lf 132507057823917) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 132505178546321) (lf 132507192090855)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 1482931) (lf 136903762026697) (lf 17249050861)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 4362592303) (lf 6913040483) (lf 3244315)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 128107132035271) (lf 136904835915945) (lf 3391829))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 1062946280693907596) (lf 8043744303020015894674) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 13087604776) (lf 29138736029715) (lf 29138736029715)) (lf 1564839) (lf 14967070875) (lf 141304224555201)) (node (node (lf 10805813403) (lf 125357211287616) (lf 10805813403) (lf 10805813403)) (lf 17248559265) (lf 59930430971973) (lf 3506473)) (node (node (lf 95119098552483) (lf 16644882534) (lf 95119098552483) (lf 95119098552483)) (lf 1794255) (lf 15906726059) (lf 3375457))) (node (node (node (lf 110510650499205) (lf 16107044871) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 52232641372183) (lf 811059)) (node (node (lf 86321931657349) (lf 109962706092076) (lf 86321931657349) (lf 86321931657349)) (lf 16711688373) (lf 1135030266031145164) (lf 3350935)) (node (node (lf 12819095707) (lf 16912449603) (lf 12819095707) (lf 12819095707)) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3244349)) (node (lf 10847144907794593103878) (lf 1679557) (lf 59930162339885) (lf 3457383))) (node (node (node (lf 1433759) (lf 13892780056) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 53332287348761) (lf 16577781975)) (node (node (lf 14429642899) (lf 12080242740) (lf 14429642899) (lf 14429642899)) (lf 3959857197) (lf 53332690018385) (lf 3260687)) (node (node (lf 53330676293657) (lf 15301640271) (lf 53330676293657) (lf 53330676293657)) (lf 1630279) (lf 57731273498665) (lf 3227975)) (node (lf 57727649128457) (lf 53331750395977) (lf 139104127590605) (lf 3441009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 53331750363153) (lf 62129856929895)) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 53332287234073) (lf 17249018073)) (node (node (lf 13745439023113) (lf 125356405981236) (lf 13745439023113) (lf 13745439023113)) (lf 8389140533) (lf 1585320401457315872) (lf 3162391)) (node (node (lf 88521223381137) (lf 2031695) (lf 88521223381137) (lf 88521223381137)) (lf 127008023060679) (lf 62129454227497) (lf 3490121))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 5839167571) (lf 1974385)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 1466531) (lf 9150593986187843240136) (lf 7449862207)) (node (node (lf 10404369013426501148690) (lf 131953878499386) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953575611) (lf 15504023779) (lf 3178785)) (node (node (lf 55528894275619) (lf 138552827412566) (lf 55528894275619) (lf 55528894275619)) (lf 8560262142083443769480) (lf 136905372803273) (lf 3359063))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 1531272257522515988) (lf 9445818464107209818288)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 1581237) (lf 14698586269) (lf 1157563659344150720)) (node (node (lf 2214846487) (lf 1695811) (lf 2214846487) (lf 2214846487)) (lf 811075) (lf 13134550210374361710628) (lf 3391789)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 1941613) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 16912539772) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 117110136283269) (lf 123156845821996) (lf 117110136283269) (lf 117110136283269)) (lf 105015911211163) (lf 53332690034719) (lf 3547567)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 112713432342661) (lf 135805726957799) (lf 3375425)) (node (lf 15503515811) (lf 15906480269) (lf 139104396091627) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 25841543503907) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 5436088337) (lf 92369446043676) (lf 5436088337) (lf 5436088337)) (lf 132504104607913) (lf 119311441764505) (lf 8389615707)) (node (node (lf 10330320810210796666888) (lf 138550545711156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557138461) (lf 15101321425) (lf 3375385)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 1646665) (lf 132506789404901) (lf 3244363))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 130304007577771) (lf 5839151123) (lf 62129722499121)) (node (node (lf 14161191059) (lf 16644276252) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 9150593986187708924056) (lf 1720442135247568958)) (node (node (lf 120409073901723) (lf 13087801408) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 15504007331) (lf 3211559)) (node (node (lf 29139809902597) (lf 16644833376) (lf 29139809902597) (lf 29139809902597)) (lf 745549) (lf 9150666052579047833768) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 1695751) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14564368595) (lf 974947)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 1581225) (lf 16980385997) (lf 3187075)) (node (node (lf 4228112407) (lf 14362001475) (lf 4228112407) (lf 4228112407)) (lf 1859779) (lf 1062977070778040516) (lf 3277107)) (node (lf 125906229436549) (lf 5436448781) (lf 68727060930661) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 9076798002144061472918) (lf 2023543)) (node (node (lf 7822230218758660702340) (lf 16644407340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104466155389082) (lf 6376087639) (lf 3326217)) (node (node (lf 18143888220177) (lf 16644636744) (lf 18143888220177) (lf 18143888220177)) (lf 125908377247941) (lf 8781695141208057757862) (lf 3506497)) (node (lf 26940786663461) (lf 778319) (lf 139104127639725) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 132506252353741) (lf 7449960495)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 3557187619) (lf 119311441666201) (lf 1007675)) (node (node (lf 10330573015638421438472) (lf 109963645616186) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11658900732827557789724) (lf 17248821457) (lf 3490073)) (node (node (lf 11476967587) (lf 131955623329876) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3211601))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 130304007577765) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517749035156) (lf 1794259) (lf 141304224751809)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 4362477601) (lf 59930162520133) (lf 3408169)) (node (node (lf 55528894275589) (lf 16644866148) (lf 55528894275589) (lf 55528894275589)) (lf 1679555) (lf 7449960547) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 14564368533) (lf 1007699)) (node (node (lf 99516339626131) (lf 102266124582956) (lf 99516339626131) (lf 99516339626131)) (lf 2039977) (lf 14295867549) (lf 3260675)) (node (node (lf 10805829787) (lf 16107724912) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 1062977070777794724) (lf 3473717)) (node (lf 25841275035683) (lf 14027432133) (lf 68727060930605) (lf 3359079))) (node (node (node (lf 1433745) (lf 13087473688) (lf 1433745) (lf 1433745)) (lf 62126769446929) (lf 48934106603593) (lf 16712130791)) (node (node (lf 47830836387863) (lf 12080144436) (lf 47830836387863) (lf 47830836387863)) (lf 4362559533) (lf 123710025162911) (lf 3162383)) (node (node (lf 53330676293661) (lf 14362992726) (lf 53330676293661) (lf 53330676293661)) (lf 7822338331541218279556) (lf 1908841) (lf 3227973)) (node (lf 57727649128487) (lf 1827023) (lf 139104396091597) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (lf 129205167055019) (lf 132506252353681) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 10469629980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550840499) (lf 136903762026649) (lf 17181941996)) (node (node (lf 50029859676187) (lf 117660227125306) (lf 50029859676187) (lf 50029859676187)) (lf 4362592287) (lf 7181475939) (lf 3277083)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560262142083443769540) (lf 136905372803301) (lf 3424597))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 1062944631225090188) (lf 1744981) (lf 141303419314353)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 1564823) (lf 14698569883) (lf 141303956250849)) (node (node (lf 10537361557) (lf 126456722931776) (lf 10537361557) (lf 10537361557)) (lf 1153027620231053472) (lf 59930430971941) (lf 3522857)) (node (node (lf 99517413499043) (lf 138553901154406) (lf 99517413499043) (lf 99517413499043)) (lf 1925327) (lf 16040943843) (lf 3408225))) (node (node (node (lf 6198790635083801870468) (lf 16107233392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 117108525703317) (lf 11543371820) (lf 117108525703317) (lf 117108525703317)) (lf 16711590041) (lf 1008926177527169180) (lf 3449251)) (node (node (lf 14966579355) (lf 16913031292) (lf 14966579355) (lf 14966579355)) (lf 55531042021381) (lf 108203214755541699262988326) (lf 3277117)) (node (lf 96218610196643) (lf 15906480325) (lf 110016382146554406048989228) (lf 3506535))) (node (node (node (lf 1695903) (lf 116558433779736) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 48934106505241) (lf 2023655)) (node (node (lf 14429708439) (lf 13893009460) (lf 14429708439) (lf 14429708439)) (lf 3959857181) (lf 53332690018337) (lf 3293455)) (node (node (lf 53330676293649) (lf 15302516836) (lf 53330676293649) (lf 53330676293649)) (lf 56630687899719) (lf 62129454243913) (lf 3342663)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 139104127590573) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 11879653543) (lf 62127843385361) (lf 7584211051)) (node (node (lf 3288473609) (lf 131951596797976) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 123709622509781) (lf 16712016089)) (node (node (lf 48930482233367) (lf 126455917625396) (lf 48930482233367) (lf 48930482233367)) (lf 4362444829) (lf 1585320401457250336) (lf 3211543)) (node (node (lf 106113677893777) (lf 2031823) (lf 106113677893777) (lf 106113677893777)) (lf 7896134315035445444742) (lf 57731139051561) (lf 3539273))) (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288703013) (lf 6107603027) (lf 62129856946257)) (node (node (lf 82814444134824463330082835) (lf 125354795368476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466515) (lf 8265118743802991411352) (lf 1720442135784570974)) (node (node (lf 102815008792731) (lf 16644522042) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405487) (lf 15772459235) (lf 3522851)) (node (node (lf 29140078370853) (lf 125359358771296) (lf 29140078370853) (lf 29140078370853)) (lf 8560262142083443753096) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 12544182333624451366932) (lf 9445818464106941382832)) (node (node (lf 29138736029701) (lf 123156577386536) (lf 29138736029701) (lf 29138736029701)) (lf 1482921) (lf 16980336797) (lf 1157563658807279808)) (node (node (lf 4228128799) (lf 1695939) (lf 4228128799) (lf 4228128799)) (lf 1614019) (lf 13134568224772871192612) (lf 3440941)) (node (lf 99517413499013) (lf 1679437) (lf 62129722712165) (lf 3539297))) (node (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446959) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 125355869110316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 102816351084699) (lf 6510338135) (lf 3178761)) (node (node (lf 35736342749209) (lf 125357748158536) (lf 35736342749209) (lf 35736342749209)) (lf 125908377215173) (lf 131407277777063) (lf 3408193)) (node (lf 15503581351) (lf 1695823) (lf 132507057873069) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 123709085556937) (lf 7584210991)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 123709622509769) (lf 8389615675)) (node (node (lf 10330573015638421454868) (lf 105565599039546) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8389042221) (lf 17248821471) (lf 3408153)) (node (node (lf 2617548835) (lf 123159530176596) (lf 2617548835) (lf 2617548835)) (lf 44535120437257) (lf 136904835916005) (lf 3293515))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 95119232770189) (lf 14430150867) (lf 13577312605488510992464)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 3557187621) (lf 1794139) (lf 1720439936224313406)) (node (node (lf 120409073868947) (lf 109964048269376) (lf 120409073868947) (lf 120409073868947)) (lf 1581121) (lf 15772442787) (lf 3227943)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 876621) (lf 9150666052578913616040) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 7449600047) (lf 119311307530437) (lf 974931)) (node (node (lf 46732801122309) (lf 16644374568) (lf 46732801122309) (lf 46732801122309)) (lf 1581209) (lf 15101173917) (lf 3195139)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 1062977070778040484) (lf 3375413)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 62129722662989) (lf 3457381))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 9076798001593970114710) (lf 974951)) (node (node (lf 7822230220957885309060) (lf 138550008840236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 102816283967642) (lf 6376054815) (lf 3178765)) (node (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 125907840311429) (lf 9076843046387410583718) (lf 3522881)) (node (lf 22542605918217) (lf 909391) (lf 139104396091621) (lf 3244399)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 132506252353737) (lf 7449927727)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 3557187603) (lf 136903762043033) (lf 2072701)) (node (node (lf 14563877013) (lf 12482895930) (lf 14563877013) (lf 14563877013)) (lf 1564735) (lf 9445746397715736690848) (lf 3522841)) (node (node (lf 15235063971) (lf 16644735060) (lf 15235063971) (lf 15235063971)) (lf 99135754527527676485861384) (lf 132506789404841) (lf 3342673))) (node (node (node (lf 13221798021) (lf 11274616839) (lf 13221798021) (lf 13221798021)) (lf 792728653582860428) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 1466535) (lf 1794203) (lf 141304224686305)) (node (node (lf 10477894764999764770828) (lf 117660629778496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1441187619047604256) (lf 59930162520101) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1794253) (lf 109412288176133265261609002) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 15033171975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 972894631594852500) (lf 1007667)) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (lf 2039961) (lf 16980287645) (lf 3293443)) (node (node (lf 12819112095) (lf 2031683) (lf 12819112095) (lf 12819112095)) (lf 46734143692805) (lf 1892455) (lf 3506485)) (node (lf 56627600613411) (lf 1712333) (lf 68726792429645) (lf 3408231))) (node (node (node (lf 1695889) (lf 109961363914776) (lf 1695889) (lf 1695889)) (lf 91882494582086001678942224) (lf 48934106603545) (lf 16712130775)) (node (node (lf 10256777031044682629126) (lf 13087703092) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362559517) (lf 1008928926708908190) (lf 3211535)) (node (node (lf 35736342700049) (lf 15033172047) (lf 35736342700049) (lf 35736342700049)) (lf 8412634141899923931268) (lf 62129454243941) (lf 3162439)) (node (lf 26940786647049) (lf 1958095) (lf 139104396091565) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 8855446076609906966728) (lf 1080995317913600174)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 136904298930377) (lf 8255299679)) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341807) (lf 6778806307) (lf 3391773)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 7969930299079227113608) (lf 132506789388489) (lf 3473749))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 46734814781461) (lf 9445818464107210014928)) (node (node (lf 46732801122323) (lf 11274936360) (lf 46732801122323) (lf 46732801122323)) (lf 1368215) (lf 16980386011) (lf 141303956250817)) (node (node (lf 10537312397) (lf 131954281152576) (lf 10537312397) (lf 10537312397)) (lf 565315) (lf 59930162274341) (lf 3195179)) (node (node (lf 125905692565667) (lf 16644964464) (lf 125905692565667) (lf 125905692565667)) (lf 1794243) (lf 16040943787) (lf 3440993))) (node (node (node (lf 7379382255801213173892) (lf 2031623) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 103367511432038939215151126) (lf 13651140118577370775602)) (node (node (lf 99516339626117) (lf 13892943916) (lf 99516339626117) (lf 99516339626117)) (lf 16711688345) (lf 1826911) (lf 3482023)) (node (node (lf 12819095703) (lf 13893173320) (lf 12819095703) (lf 12819095703)) (lf 97926090784102505085681668) (lf 108203214782563847118569510) (lf 3326269)) (node (lf 127004935774371) (lf 13758931085) (lf 110016824881924623630434348) (lf 3539303))) (node (node (node (lf 927837191354318982) (lf 117657945423896) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 53332287332425) (lf 2023639)) (node (node (lf 7895918115861830975622) (lf 116560312827956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8389091381) (lf 53332689952801) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 15436734566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3408201)) (node (lf 10920940892388331929636) (lf 62128917192781) (lf 130307497500845) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18212cc25915d92a0609e8a8089770fd425d4a758cf60e142b446fb8df601c251ac00514ea1c1a3b0c6a90c620994353863102a209cc191c76106451b3e3678004812f025c51a4b378a52067259ac5431667196c15948059046201213fc28b04fe01fa598c21705d12cbe1a784428f170ec430c878b10221fb2596c6650ad52cae17282369653137c2324b2787c20f8c11d4b2581f2119a591c2a31643086c1744b1f90d206bc4414b1d835e26ca58dc34f163317cc2aa44ef89de13b45094b178d521a6430185c50c891c9621f844288db01c437a880f0e49119e233866308d91cae408872a962b19ec1c2846c96271b343b947618ec201c237dc7f10df52c4634c819f0b8a08fa525c4b7161e05040358a4a961f12dc1754b07923e139c48e4afd95fa2c1a1bcc34706f127f641189fc961b0e14232473985661ce40ff4b0b80d6070c11e443f8cb210fc2a24b09884a1112583c6470c920f842dc83c4960b12d4581c4b308c92c061ed83d707392bfe1a7839c95fb0d1c1a4839c95f70fdc1f8864695f319342a14461884a118257bc4030c6d2bd6292856895e703c426f846895e3109454a4aef8a4a149c3114aed8b7e0882575c1bb042e08da574c2170339138621584e108b92b9e40c86988f531a2c35546cb901e1b2c002477590161dd2375c80b0dd51b7628286dd0f512b96235846d086a13da571c49108d12b864ea87328f231e441d84adf853a0ad256ec1af0b0a08124f2c481019604543a8c9e50ea12b6e0fe81d305852b66202839495af1efc2854ad58caa11123cdc05508060e5a3a8c7510f362b4e159865d088928ce26f846e8e7328cc39c4ad183a6080a567c37d0ab92b36143827d00fd1d263a48070959705c428547cf8d32082610487ce8e231c4440687bf159312145594a97890a2a5a38bc80d0e211b9637287168def1bdc0384ac78a361562562c5990d111b7e36f8738958701c43c9880f0de91cde40687369583072415a4abf87be154a55ec58d0a9d2aee0628a969573283428549d3840a0cdc4e98736956f100c0bd8397066e2ad64e987809567100c285478d8f1a0ec2512ca25153d2ac608a8aaf8e721ffc3894aad93ca1e6a555c54915531f2c39a4aa786aa160c2a44aa5890205ec0874aa3819a2a7a550c5450cb2111a54fc47f06aa112a54bc171152d2a761a7844a953716843444a9989062a5e02a8114952b032c2234a9386c61532146c28d0c9106a60d48204952301b411f47158f8a1c52547c36b0aa12a364e987109517086c11e4a898b12100c1ca4a878a4a19ec1c285910add2a1633a859914dd1e9641187a495070a8c19282ea950302a453fc4b702611d8637d87f10ec129f629283670b22154253dc61b0a5615a2279c4f3086a11923c4c5270a991b363668789076129e630584e70d5929de28d854294eb20443674a7384ea102431b4a718b72187c12f825905d129be1c28a3d14db19942b74087810e021419b44bb82ba12ec27b46af884a117a356c6af0c961ab2535c6510cae1aaa534c90b035e26d23cec80d0f39299e52c807f14cb049c19682ea94b3085452c47478e8e08a2531c3670a992986305862e94bf0e1423749138252244a52ec5290a9d296e3c583b094b30cac1744a49842e0bba194c3270651055e27386aa82ab055417582ef02ae292252bc27b00fd29562d2868894a70c0417988d4942b27fc40947d5942a1f52528c9e3088d293e182888a949b0c0418288ee94970aac15480189493095c03f4a478c16156a522c5250a99290e0de82b4948307242fe854e8e3f205c38f4a3f8b8a190a51ec3850cf611aa51dc6750cee0e2a104c7ff103507760dd827b03ba082251cc34706920e8a194c32900fd28de3e787ff0f3d28d6128815700fd28ce36f875494630fc41f983a48e431b9439047cb902e1f2a517c5f70d3928b61d283a307aa0de236ec6dd0f7d28ae212844694530e141d24a27870a15ba38cc8110e311d1640b8744944b142c505ca0b0f35288e5118281050a24fa511c8d7051a23aa510c5fd0d39287e4e487668e7f204439f494b9296006250ec85312e601fa489c43301691f3640687cc8947244c4228018892b128c24a89a2943719d42c786888e0b203c3824a198d4e285e4ff87ba942b208c3fb4a1380e20ec437b88110f1528461a78456941f16743444a0d8eda1f0e3e287c2902b2054505c8170f792826217846a940f27643fc4a058c621a9c4f5c9ff0fed20864f588208fb320343ec4a0382ea1412500c7c913ff208c41049fd8faa156a4fdc60b0c6127e6273850493ef137c35349f5904e27ce40687a893e310c433549ef8b8a1a724f6c17b066d27ae41187648eb31b943ac49e9885e11924f3c75113cb205c38749e38dc21d5a402c8050cbd27860cf854e8dcf01c402c86f5101e1b9a071c0e30569277e034823e8dff1df436dc0710db61bfa4eec06900fd1e862ce87a093b717cc0e4854e8f4317cc2a746e18dc21e82111c23f0476065411149d9902e20524ebc4390cd5275641187d493a720343b446d3800a01c436788110ded1b4600286d30da127463ff87ce8edf1b943b749cf902e1e6a4e6c0b70569272e00283b10da2202c3c647538dba1d4a4e4c8170ea11d2637a880f0e910626172823a830706240c1807e938f065411083c1878200624e2c4e10a09) (q (ReplayFast.packedGroup 6 0x2eee33889a29773150c0ff851903a615aa03dc07b00e60a3a5dbc9eb0c612ed63c880f50db52ece16889349763246c17988fe8ec700343b14b1396260d7a5d7c5450fa61f443ac86e10566197454a4bad83a62eae07882c297530b444974b4392662d0a3d9c00d0f652e9e01e803b02212e960d38b50970f2e1c2354ba38cde2e7a5d0c76513fe1ab25cfc77b101e0dfc15985590e4e1d525cec31b063a1b5a558cab115b92e6628d857b0a8529c60628b9914e12e6e2a287cb0efd2e6638789cf153d2e5e2fd85e9168d2e562e78636968f23f45a34b938356150a5c8c17b02de229257dc27102f62bec19b4b398cee2ce25c7c2cb12112e3616588f097171f0c2824b89884a1204552845f15db1e943864801880618d45768800970f03f427b8464970b1f0c4004b83890203142224b818d2a055a5bfc5250b1e153a5bec69516c12bee3b687c315f52dee15f846a96f3163c2928493070a2a1c2b48047057e079c0f28a3d0c3e10dc1e085b916ef0dac2a64b758596240a5b9c5690ade097430f4b7183fe08140e9804b0ade0e8c28c834f0a8927d635389f508b92dbe1aa854496db17145b5c6030c612da6165886c96cf1f2c3fc89fa96cb181c3c74b638a4a1c8c3a686370c6a1714301854d0ad20d3c1bd839082af19c40ab4b618cde182c3544b5f8dae1dec1c04b5d8f021fea5adc1d304012d662498a9a894700342514b578b3215aa4aac00d12a92d5627184eb14252d4e028817902292d4602a858904092d3e33d85750b1215a41c2896c969b26ac43a89a89697237c47585f50f5f00343d74b49885211125a3c017002a00343db4b45892624ba5a1c017002a00343e24b41927a124c577c3850b322bba59fc73d0f0d2cf606f80d50fb52cee248868896731664590c4930d112ade02a82710b122ada57ec3ff14252bb63e18aec95f705ec57647af802a005c3d74aef8ad219942324aed89022aca4e6c19f1399253e0b88481129e29c252dc385073d128e00b80150945257602a8a888f67005c00a87b292b301542428a888ec7005c3b14955802e00543ed49538d6a1acc49c494f8806252e38b8ad6928f18dc496c7370ff523de1f586ff070523662cc88a8917717142a148999132223c17a889287bb163c29285510a9e0f7402e489985ee0c1c46a48758cea1ac442ec5930d1121560d5820490a701a411b484b92a225dc42b86d2907b0aac590801490730aac09482ea906b106404e483188ce11a433d83889047149c335481785560aa41df4233846608c401c481182562a0a407c295052e1b42096c12d1505202640482ea901b049c19682ec84fb09f4143832900fe049c176480b85520bba2b8c88d035e229a2b6c56d0cc215c2404c12f077d201e4b98217043600343b1c0150ff91ca610a82170ec601fa0dbc6cb0da21ca43c685d7036d1ffe11d82370bce17cc00b800d03a10556499821b001a24cc10b821b002a1f1203cc07902a9006642e80188fd321643f447e590ca1f923f1c8310fc51f6e43087da8f8b21243e247b790821eda3fec85312951ed642a87b48f6720d43d947b190721ec23d7c83d0f5d0f1642783c4869301241a447f184be2bb21bac3f306e90e2e1f9838a870f0fcc1c3438987e60e223b1c84f0ec50e0e1f5838287030fac1c0437f87d60dfa1c1c34107050e061a0838086ff0d041bf43c590960f1200bc0170789003600683c4802b00541e2401992aa00623f4c95300311f964ae80188fc721d400c47db92b200623e2c92d00311ede47b80188f6b253c00c47b3913200623d8c8bb00311ebe46c80188ec7251c00c43bf877e00621a4c34900310d2e1a58018876b0ed400c4347868e00621a6c34d00311b663b186d88ebf1d8c3af46f38ec61bca376c7630dd90ec63db83b080e31edc03840058f6e001236ac7f10da91eae40587e28e5f202c397470990161c22381c80b0e051dee405877a8f1f204452d46cf90221b3a3bbc8110fd11bc640886f08dc7203c3714771901e1dda0c8c7710321029e3b880a6804f1dc4013473d8ee21cf23c0c80d0f011c0640b87008deb205c37a46f98f8a1be23c2c7c50f551e0e3e287848e9b1ffc3fe47278ffe1f6a391c7ff0f0516de41185b68dfb208c37e41539046054a32fc8090cbd1c06403865e8b6f1f942db44b18f6612c237ec7af09611be63da84b08deb1ec425843b18f1e0ec214cc74d05310646393819082a71c8c0a940a78e02029a038c6fd00e11b8e37a80708daf1be403840278dc6009a002c6d700091b5636a80048db31b640024aed8b7218e430f4a4b877e292a55dcafb15f9299e1518a668f170fbc3c54a7188fe2aea51cc3f714e1055603e8154945b28e451646e780761b9a537c67b14dd2b8e33b8ae2950b124c5424a8b8bda2a2a52cc2a314b1290e14f8a4283b700fc0ed440d87d210321b0c33f06c118661f7861889e30fb4278435f867e0d7a02cc03b00b1015e01d8056870701041c1438180820e021bfc04106fd102e1f4840a81ef00f407b4a3b87ee2bba1bac349147501761a383748087010c02e405f8086017a210c3f10841107e1f8841e81ff011407f41e9808e07a227bc3f509ed10ee1a5843a86e70d1c1b94377868e0dda30fc3f70c3d18861fb86208a630d34298438b86920e2a1c3c349070d188e1fb862287130d241c440618086) (ReplayFast.packedGroup 6 0x334e0bd86710ea627cc231845d0cba3344028804d020a1b4c0d082b2993b32ac33886b1124a0b444878899123e210c4888917084227cc22e86550d5620b43b7833702ea32d264ac899123e11ec64e40759956247444c8b070d021a1434186b105a2243c16b807488431da43df8827066e1ab40ab816b0c1e181c3498afd0a0501d6492807507ab09c464f4075923e21bc23d817b19460b5416588b511e20c0c449807500963344111c7bf0a0901d6492891f074a0e8c1fc83d50a1210843e08075013601a43a686350c6e180c3058c950b8a248c11f82230ad200dc29381d099a31cdc38b811505620812505ca0b0a09333e29283b90bd232ce5bf8c4599661532133c31b0c1e099c62286ac999b282c2214ccb8ce2332c50983810d22181c4fa4cc58d223312665c77d0ef61b6c5ce860f0d593326212845c998f0c6c1338336998b1a4c5094cc389ce2d5447b8353072131ae138840909fe31ac37f4cc18a5619aa65fc6930d4d2bf62048afc997b19642a34cbb93aa1562655c2cb195623c265cc6490c7e094c3114cb78b4a2c8251dc6490c7e094c51d4cb589ae224a5ccc1af173132ce01b805c99630df42ac4cab85a2243c1818a5311261a742f68caa941b283419b4821866e208453c4caf8806162431a4ca9880632a2656c5d10c612b1633a849b158932ae48c8601094532a623f850a944b273c22247dd8ab21f743ec8785104e117432a8c5281df121420180c502e22892075c0eb001203ba653cca712412c8633b8b20994f067c0d38b7f0bfa2352251c4c7094532961358b5091330b4444c4ca391aa32861808b8c913332844878919099a134425f84a30bda2262650c6b30d392ebe0658bae993f0b5445a4c9d85ae21ba64dc3710066155264cc485192f05ec13880550806162408a87130e2e1d343b487bf0c6a0cdc3528508992b180c3058c251245324e22f8aed021d324624f8688991f05c40874c8d8bde1a72645c7850fb92abe1028aaf02252ade2428ab699131c8c3e04c8784e22d42642c1bf03960f02641c0f109be20c2640c30505f223c263fc74d0ed531f616582f3121931ee48782cb184531e633b848b13d131de3bc837e946f0d542c38a9f146e1522639c25518e529460638a51022a1c3c4e489cf0566009454a4a51803a007c5284c7590721f94598c2a9166131ce0cc822098e31af434485930b4a0e22637cc550a1131b616a88d098d70cdc393876a975f06bc5d7865b0cb2294652882b298d30dfc3bd878c98cf068c6074baf835e2eba37fc55b0ab2076437f4c658566318e3ab8af38e2a1f0c0878af30a091bfe37f837e98c3105c1d340c1809a030408a442b885610b44e54c5f843e067262ec2a5054e0d1a369c0f501e61b4a62dc3670aa2199422b4c598d16182c33786a718af27ac3174c558e2e1efa19ec2890679314e33884e70d4d314623f844b179a0d445094c4f8bb22e4a59dc6771675313655681109897072458c4c498a52276a623c0c502de2a62622c9eb0c69286650c8502820711dc34c8813103220743d2879d0f86040a621c0fb086e28f2515c4771455310606a82b4986f120461b8698987f1c8c3cf429f85420a7c3ed4c3d88ee2c2212ec3850ad215bc5c3825d0786187a081c4250ce2139c222845f0206141261dc8f90b32241a61cc481088930de40c879d089530d64b28385133530ce29289da986305140a7850484f3090c13c4c2f849a091c0ff4c2d828a0442615c2470f1526864b589a1150e26e2614c6590ab9182613286088a3f1e3428f86d0984f20cc44b8a12984b19f429681e50ad5308e17c82ff11e509e6038874b04f117762ee83b10fd5185630a86a89843174c34c4c1f87d20fb42814be797ce0d8260eca99022a112c02683609803147c6004a9d8b8a2a742a94c1b8a4a16442a74ba7974e2f1c5094a5f8cf6297a0d4c04d035130660bb86d6975b2eb40894c178a520d3260ac5290aa5304e02681b10409063e102818f040530460ed82028c1318243184bad975a080a5eecbcf17ba173c3c74c0f8b9e171c29f87910db210a405e844695872b0c2054c0d9316005c00680150fc91d8e4b9876298172d0c2fa893e82db01440b68114980f17dc3008c06981317bc2fd8c079306005c006801500312fc62fb8bf0980b23ac2f788e6980709ac13888d69803068c2a14bff833e2d425b2c63716ca102437b4bfd8d9e1b4437b86090f192fee01e803b02252fe6206850a97ef0a6c15a4bf587d20fbc31a4bf38792112a5f8c5fd13652fbe1a5834d0cd52fb6132824b049e07fc29f863097d7099431a8637049a14fc0ff4be987d20fb42844be7809a00941024be587fe140a5e3c343067e111a0a4c69502922f1c08746fd884e138c37e4be3884a10a451aca3501ed2f1e34a814f178d11b637b8b490d9d05260a381490d5505fe236817e97c30fbc1f686a697bf1a542758bc696cb18dc31883ff16c90c7e34a831f0c1e1aa25eecbcf0a920d6c3c74bd791822f5a5edc8290e4e15625ecc2cb11652f5e0068017002a1ec25eac2cb12192bde2c48af697a7182c33786a697a3142431586ac979f171c28e8542979b109c222433986720b0a5e5c63509fe1ab25e4c6070b8e18c25e3c3210d552f1612681da97870b144a04bc18f861cea5dfc3630b221532502c57f0c1628125dec2f71159))) (q (ReplayFast.packedGroup 6 0x12e60338009005608ac175809d027604c212bc163097213da097c12f0556004c00483c31012095c1774d27854e1f6a692c5fd047d315e62b86ac98d3139c2718c689987160c20184850d16173434c88151032206c40e84eb0f021d343e1862f0a16181c3078179198532ce292856916e60ee42dc8cb2870f01241c349239246110a691c4e70fb134860d985d119f1347e2be860b0fb911be21b80fb08dd3476202817d0a152b3e2bc851b159d346e1a983591395346627381570caa117268bc68b0d4d345626a84c50019344e22b83db06ed33b60e288d68fab1f5431840af815e33b2688c5cd140f18c450386989a1f19bc18d86170d5124860ba892099471a2c2e68ca29a1b11cc273868b10321efc41386990a06189c6294d0b8c0615b2684c9990d622652683c2a5054e1f12682cd050d7e1ad44e04d05927e1ac44a14d038d7a1b0449f4d01926a1ad44cc4cff8f8a1afc00c425784ae088267ec5cd19f133ee27586aa99f3146c2bb854292432484282462b8d16139c67c8c530c5618a440a4cf9904a20ac4ec87c30d3218b42814b8d971a1e6267bc9390d7e26aa67ac51b0aee156a679ccf319ea263c23d898c99eb120423b899a99e721f4440847310fd33c61a1833f089133be0bd8abe99db056407f404f818e013c08a4ceb805a0de2674c2a50691339e61a8881131e231c4d38b078906161c58341d18012004c0e84ce586220c0c4a14ce386aa160c31a87f91543273c3e58aa0913f0a7417547b3913e1eca4fac2a30cea14942c7856f16e615a40f285b90b7e19ac5bf854d05e202cc01b834a8fbb0df4338847909ce1f74329865913e933864c385e90bf6255266fc9870bea17944aa4abf80aa121408a425b84ae096c0ce43e587ca2afa66ec015001a039a66dcad50d3133660d7829701760aca66bc4470cb21502599c4e30a09147e20185028a3b147428f4135826a142a365cb330a890d7e365877306bd33562a28543079e0d7a397c72f0dad334e2c68a4499a306bc2a44c338b1a30ca655c1871955332e30d852b14e932d630d852b0ad5249e03a8926850b0a1454847718ee21e4a655c18100fd30a6614845c994f100c3734ca38aee30fa650c6111425327e0cf8550957705ec28bc4810a09024624f86bd082e0e741d2802d00860244049851709662aea64ec17b02ae044c64bc6e5105932563558a170a09324625984f69917172c0d189ca976f2edc3544c6b817a03243674b5d8c6e2d741cb4c3f96c2182c5db4b9f8e9a18c25c6c9ff18a529863458699140e29825bdc7270f3d2dc624d8a5494ef17340d78a76960f0d545d74af18b0a06bc0ff420f8c0e083c2db4ac786360c745094a538c1e181c5094a418b96284a512c1710a0924962258923987e0e5a490ca250f79247e0cf8c86923b014c203891b16ba18d248dc57d06fa0e5240ac699102a140a48bc5770cde182c563491589f21b1a03ac07512520b4446a890e9223169464848d58596320244cc2a50cfa079416148439916118a3ecc4030a1101d644c82d1121e32ac358892500ea247c16a82cb05ae22d4478886f090a325c06580c3196a246a340ccd10f7d01d664f8075122a32ac34086b1124a15fc2c2892312421f645bc852505a2243c65586b1124a226448f891d160e210c3ce8cab0d060b444878899123e328446a85fd14820b5c2a688f110de0d3c1b3847b15e2246a421c8431222245c3df88270d5a314c18e831b0d221a4c57e82d710de05ec23d85088fb332ac358892500ea15fc49185851242149448a86810d060b444878899123e180c2b4837b070a24745838671194617f42a6834f06ce246c239842508ba1e9c251c9cf088501d65c68075122a32ac34086850d061ac449282d1121e327c13887d90ff60c0c44984a312460e145bc8a530c0615a42b6866516f5294e31a83f9074a0e7401684d712330f6c1bc44a385a2243c65586b1124a245403a8c9f04e2226448f8c6b05ae21bc3ec8a531942209c3fd831b063a11644218911122e182c33786350c6210241ff8c950dc61b5c3ef87e70eb21cf464e84a303fe08140eb804d0da202ec5cf44a38b8a0b444878303112632ac34186971232067c0d789210bc215542d883db09451f66655891500ea327c168890f18d61f3439b8b71124619bc35889250c161f643a98899123e0b5c437817b063a09c422c8843122e294c1818893193a1bfc0288cd10902135c48d4c9d99561a0c28c865b0a3624842fe854f0a9a067c1b382b30196246a64ac66f0c1610241ff86ff0ca614845aa86a698d70b444878cab0d62249448a8075193e09c422c8899123e210c48b82d710de27b43b287670ed21dac4ff87cb0e6e1d345b889230c1619bc5b086ad0c6a194c2758c6a96e30b444878cab0d62249413886810d0a1a0c1c28ca716f22dc44904be589fe18d2422cb610ca615621eac62b15fa1a44354407599561ac449282d1121e0f54422891500ea0e2c2ab837b195624743388899160e1ac449282d1121e247c4218911122e325464e891b084a11743d687a70f4a27cc39e89cf0f76209c2108be5063a0c6c16a82cb05ae329c45a88f110de08140658051179a332a64ec91d11322c1c03a8c9506f60b44487891f1086244448b8c9d06360b5416582d7116a23c4437817b19a6088a653c2cb11e20b5445a81af194d) (q (ReplayFast.packedGroup 6 0x26bc6bf89c09373315c410c9ab127e26e4443817b1041315e6c2893918ae24f26c2c2710c6e0c143fb890313fe36026bfc9bd18af139c3058c5698b3231c46288d1119a232c2738c589adf23244668ca311950e6e1cd856b0715359e24d825100fe024c04d845114ef0e9c1cf8599071527766b186650552085c17485a985760672103c217055206ec57582070339017e265805e85bf06fc2a5823c8233359c45940dd940229da02fc4d71ae60aa46b882170022002c524805f01ba12744ee866505d20bbc0ee806105a6025c11d82370a96064c08c425b921209c44594119893a096c2d4868905be1b1a04bc15b012e094403f8093057a0462030c2a9042e0ba4177815b03ba00440058a4904fe01843ff405f80be2cc2620c8c704e226aa02fc4d7042e00440ee805f04c2094413e8d6f02b601fc141827f188208f40cf81bf1afe24e449f8871125e250c49d88b70b9a160c5a88403128d35fe0ee8217188208f40cb805f002235bc0ad827f04fa09846be84d71ae60aa46b8800b149235fa6c1c86d121223e45a888b29aff19ac18b86c71afe107c3b2876b13fe1d3426a844d002e1a242e185750c0635946c18635080636044b74d839b022702620c05f0022002c5248235057631041f080169b031a2c0ab4d7f9af626ba6bec42f1ac5107e20f83369aef18946b08583119135be10b880a8a9717ac6b7441f82f6293c436405f83ba35cc1548d71042e00440058a4900be018411d82370ffe152c0c981970b52096e3358a390ae610bc1c341dd802201a45334061842e00440058a49055206ec575885300da005c297880b04b6107a02fc2170022002c03081bb10a6017c0ee880b083f056c03f4061862e135c6b982a91ae2085c008800b149201844068325065601fc034885304761ffc0c981970d8e1a2424583870ade355420f83d9013a05946b28d77135e25bc4e08d1f137935966b289a4883f085c034841f101604ec04e4d779aee35e44108d7b860a240a6bcc305120d20866ae8271104135de49c893f125e347c49e4d758c0217b400b4d738cc6358a3ffc23b0bf21ffa6b8c1bd01c535be2ff80169aab231c45e88c51aaa232a6b1c0110016292415484d5002e14bc6b14d6d92122d844834d6b916635a645b8d67860a23426b2c901060a24da689cd131aca26c42bf89b29acb15ec2c289b89a27232446685771195277610b8011001629241548b311a2606fc294825b1aca0db400b85eb101608f40ad89dc9acb14a40df855309aa17ac00b4d13842e002c689813d1015358e33c866a9ac335842c2858912cd35864d9858712d5357e182886c9abb0c144844d5b860a2412555c93f10e224bc4a1893b116e161c2e68aab16a10da61b480e108ad356618289ae9aaf0f8434e4ad980a62b626aacd1f1199292609588171491354e0658444969302f45a44d5184e609945aa46278c4e183c285850302f22d526a7c69309c61a9c31385029a9b1cb40ed4327864e0bb26a5c21f10153526035823e9a8f1aac12786a69a8b05e4028811299b7273c4ec8cda9a87273c5694d4182560baa69fc5bb05d134f62f2869c8d5f109461e86af0886041429f853b040934ee37d870b01ed34565bc89908be306b40d086d08bc717c42f18c0c95d30e0402b86ed0ef92aa655489af16460a8c4c582eb18ea04ac267800c955327044e182cb121a032c64c4a5595522a9a42ec2a90a5a06ec57448559a2a344a286c58710a9039e5ea8a550b3a26dc2c985a711a216941c4896f10ba19dc07c888b160e266421789e901ce143469cc4b3170d039e16882d7128629542d388d10b3a164c2d2838912de15d442e80f10cee03ec15c89b711162c1c4cc89e9085e01540d782ad137a146c3358d3b1a721b7c4e882051732151413085c5069e191422b85bd096614c4606800b09aa039a69dc9e9085e030c45784b309962e1a69cc8290eaa1c4c26f8055021a0acc1998a6a94ab19dc344485d8cee295433b896f10ba28244cc86890b3a169c4db88d119ee2f524e6c7a30fa6111c4e6854490bb19dc42e83889a3717e42f38c0c9a33086c2f3861b0b8533de5838cb385ae222a1eac3e907a931a633a8cb2923b09cc48e4c5f868231a25f1c34317c50dd61ba8c5e825f003c0974c418a5e3102678c3f307ee15b2210c4e708411d865f0876088db2f1c2364c5199e2314212ec67f04b920062c4880097fb0fbc5fe4b798cfa2de248ec58912392fae2c28bea97db16145f64c7b867e346a638c6711a31294e1f78a5295fb0fa457e46d3807a1b4a502c66f140913be1f684ee96ab0fb45aa4c6987da31a253bc57f14ed0d7e19f835e88570d0c2154be3807a2f8a613c89d184d2e1e33f8b86850b17e414240918b4a024262fc04918e12af62928abc92231af448848d591aa31ea620c2a918bd0a861508c408dfb1a4c37e4bbf8a4a2efa63ec2f918f923de02088f69697301c5a5407980e601e2237c67f08dd334e6818cf6999716546654c098bde334a603c5ed180d30162f48c0897e32fc46024b598cee2d623d7c8df0f5d25564c3895486eb01241ba438b80920e2a1c4c049071120d603488349a6f15fc13881fe9a6b1ac45174a11816e2842699c21b05dd34c61b384569a5f17b434e4d2d951a043a1acc359036a1512695c8f91a3e2402694c769066d20264cb842f1345) (ReplayFast.packedGroup 6 0x64c55588208327085c4068011051e09fc0058a4903ba0b7c154852d03ca06740de867d03be241448488b30376242a0c6c217101a0044147827f055214b40f2819d037a19f40ef800b1492077416f818d0326241448481bb1165064e0c6821700220a3c154852d03ca067411a800b1492077416f867d1556077c03089b901262baa0c6c217101a0044147827f055214b40f2819d046a098402f800b1492077416f81bd033e2aac0ef80610b5e309404d818d136a064c42e89b8831b2414484868b03190a3e15482170a5a07940ce81bd1556077c030805f0022002c52481dd05be08ec3ff828f09f616bc51c8c2489f72be416b84fb060a24d227dc1df042e0aa429681e5033a067c0de823b15f226e433e8aeb0b7213ea147c0110016292410b82a90a5a07940ce81bd03be07743ff823b0cfa0a3c1c28a390ae50a3e154852d0cfa017c008800b1492004c1474af9842e08ec154852d03ca06740de819f0cfa077c48289090b7222ca575c30512752aae1928b3094ab19d45ab49fb904a1aa24eec0cb09021a6440f88190eb21e7456941bb83ba017c030819f032e06f40dd80110016292410b8093046a1ffc2dcc5c5042e203416885b913f60b5c18289dd126927ee47988ff11f22a9c3e9873d190e259e16b886c8b73004c2cc856b0ade16e41c2861f04be226416b80fe8127017c008800b1492085c0ee81bd032e067c030823b04c209f404981930b9a16144b388ff0d1627ec18b818d0b3215ac2b78603070a2edc500c671120127ee1308557037606f40cf8b2301360b5c6128599187629546c14967842e067c0cb81bd05be08ec0c9826103761a5c42e809b184a166416b8305126a24bc1aa8aaa90bb16142e68b230b860c5c30186310d161fe45db87cb15f1064e4848305127d063647f85cd11f21f3c5534093842e0044406827e80c3077410b8011001629240498a0100c1024e008800b1492024c6ba89c305a2085c008800b1492024c6ba81dd031a2bac11b81bd032e064c4e1805f1332171416f8b27002e16e4468890d1286270413889b704a626f433c856b0b3233dc4b742538b0a2d9c5cc418d80160044524821703ba0b7c0498d75138617141548235031a234441a812705dd063613089b713822f542c28217055206bc0c681ff10ba074c3e6819d0ff614b44fd89bc831b06bc39a87cb1732150c4de851903ca0672049c21703ba08ec04989c1031a26f41298967163b0c5c5984a5b93aa27fc48b8bd306f62ca24b3c0110016292410b81dd047a065c58e823b04c206f413e89431386259c3b28a5a963b170c00b4a5b899e26bc16b841e92cf077410b823d0022002c52482df136e06ec468866f0c16256c431819713aa27fc67a8b610d5a07643488a670b86020400b83c716aa133c4d7425384a618820c6c1dd042e08f404989c30022002c524805f032e064c15480130cea06341bcc5990ade0e14147c43b0cd5063604981dd042e08f40dd88d1037a2434008800b14920b7c4db805f133225bc67b89c28137094c30f4093842e00440ee823b04fa08f40dd81bd032e017c0058a4905be0aa400982e904a20a3c049809b12ce06344a088f3116e24ec49a84d906f2005c33c85c30cd6188421d82d714b627764388b07125d259e10b81dd0476004413e823d03760aa41748251051e026c04981bd032e017c0058a4905be004c4df89dd132a242446684d906f2005c33c85c30cd6188421d82d714b613ee4438b0712d5063610b801103ba08ec13e823d03760aa41748251051e026c049831704c206f40cb8193033e017c0058a4905be063400984d109b20de400b85b10b86180c34e86c90c4219e433584230876116416b8a5b09f6220c4b38991134e2bec46444fb89f621a445e88b31186231c23f84030196338a27dc4fb10da23e447f890306aa2ada27dcb1d09f621f443b847f195e0d5425187f894b7124c52d44fb8b0a27b43b287670ed21dac4ff89c9139e1cdc3a686ad19b208146098bf50c6218d4271803b0b9e13ec6a9894913952c764c78ce7110215bc583859912c929de065888894af1da43fd8bcb066d28066ba8d1a93bb00440058a49042e077416f89b71366301c030c061037a08f242ec1ff0a86074c28c819c80bf017c26b89c3055235c4598805f12160c14192894083bf077c42e49b9860a22da41ac01115d60a0c52b4821860a25021ecc8cd163a2422103c9b5137e17344e1413b862e270c6b58d13137e26ec06ec68b16c230fc41282710f9633f449d405f8552085c0088d731afa017c6b1866505d20bbc0ee815b13ba064c6b3823b040e04ec06e439b860a24f2103c599158a1fc42b540dd8022002c52482a91ae2135c6be8d63042e0ba403081dd05be199410389dd033e0c5c26580dd118e231446488d1119a232c6c08a0119f9037602f8011001629241548d7109ae35f46b1821705d20184177815b03ba0b7c332820713ba067c6b3823b0736132c02585c5064a3594689831705ae03744d7890d138226dc4de8a7914022e6206ec82101ba09c410287370ed2107c6bd40dd927223cc49d893d01ba36021cdc05f0936358c154821705d2077422880111afa0bbc0ad8d67047617144ee81931ae61994103800b14920c5c6b8806109ae29dc1fc83d9002e16e41cd83a30ae615d45338835064a0b5c6b28c591372)))) (q (q (ReplayFast.packedGroup 6 0x30ac30c86f50fda052c38c811e8d7f225c4a484d712b51a06357862b0d02265a357c999115e13542628c0c8d0318ac68488e1145e2652315c4d70986134c3d9442b8856270a2fccbe90dca2fec33886d70dc601c437b87090f261d0c07b811300aa07cc5fc82118c9a19441d583af0d9e0646108819089f7193466a442b8196030c1d9899687ef10dc27d43f58cca0e1424483f39a7227a21f8ca9505660d3c64f43e7860a0c0c1ddc9c30767135c456423384660cda147c01f0dcd09f6201857d14c1077e57e850883bb0df422e407780ee09f4460407780ee261a03ec72f03b501de16588fd00fa1bac147807707ce21ec1f983f518f225cc24084f900fa0b2c47e80cb0766077c31283bb065e3264363895f0926119c5c380f108462a9438789cf03b901de03b897485bf19545e9423d82f609c42c480550d021f6203bc2cb11fa01f437582d703d6077c1f9807707e20fdc4be82df085625fc35f8d1f04790fde16b887b09ce11ec2fc82cb11fa19e40ef83f70b0a06bc357898b0d1618ac34c8815140a207c40c840312fe1cf43e6895f0b322ee2357c2cb11fa06bc0ef858505ae21ec273847b0bf219e403e83f70d6a24cc138817b04a614144bf87c70f7a1cf43e58683177117e616b887b076601f40ef85f912fa17344c586b30d6a25e4499847b04e205ec33884e70a0a1eec3e387bd0f4a1cf44e786af09ae25ca2fcc2d703d6077c1f9807707e20b7c4bf86bf0bf225e468f842b047b08f44af45f9859623f42fc807c8d7f0b2c47e807d0d7e1bae4bc85f98d661b042fc46bf88e20b5c43d82cb11fa01f40ef8d1f09ce257c24d8973084a354c3ce87bf1a1a14144c5817b0d6a24ca215c1df05be16844bf8d1f12bd0f9e1f983f5092e2c921dec5f10f190ece16588fd07660eec1de87b307ce0c444c543e787660eec1de87b3059623f403e86b5060624ca128c42509ce248203ec07d04a10dce31b8b850fb108f61ce8a3106d6010a03ec28f03be01f4305857f04e20c144c5823d13de18c211ec07d060a262c3fc87cb047a0c0446f423d8d3a17142fe8b9912f908ce63f863480fb0c144bf898b047a0c5c18c831b063a249c15181df05be25f42c28271128a213c42683e7077601f403b83bd07660c0418182eb05d21a7446f87b3023604a454087290b8a135c268897312f208cc39987370dfa1fec5b2423385be25f40ef827107662b74578804b03a608cc678859906e508f64c5897f07760ef41d9823d12f20c0c26887b285bf163c16f43598b9e1e4211ec98b0cf2077c13883bb077a0ecc1fb83010606237c3d984d70d3a25cc2e285fd12fa16140d7823d0e6e1f345dc8aa70b32257a11ec1df04e21da44f6823c83bf261c0ef823d85ae21ea0efc98704a208f449989871306077c35883051315077e35f897d130e077c4c1884d07ce0fc41fb863f0c8a15d42d385930b4a0984460897f12be146c02a86eb12ea19cc1be847d059623f40d782050e661cd439d87a513aa27243e587830aba156466c8b990a8a0d641ca81d70b660f2c2158c7b09da1172375c983130e16944af85a711821afc4be83f307ea31e44b98b0704a11afe4c3825103be260c1f883f7130e167431f86bf0d6217e64c58305126516e6042816b00ae1bac36b45a983922b7a27dc12910720af405a43a7838635221bcc02f047d0b06160857285bf0fcc1fb867515e909f616a898683bf0eec1de81df1696261c13e828f85a224ca13ec30104a30b2c47e41df9316077c499823d85a2261a0efc98705960c1447e41dd89ae354c4b9413b8b3229d206ec05f0017004410b81dd0276203406e8b1d001506760a6810e83272d9c67c40dd84fe17e411d400b83ba085c406883500c200440058a4905be344c12880dd037a08dc11e82cb04c217144df868b187e26ea06ec19301ba171411d8261033a24ec49e8ca3127d06766ae85cd1ab5064e0cf83d9046e09840ce81df074d037668986971ad603740c98d5c81bb24f406e893e84a3085c008827d164e04ea0cec26104fe35ba09dc0110016292410b81dd002e2cc4297880b024e04ec11d85c304fe094402f86208277077410b880b024e20d409d819d155622da0cec2a9042e00440058a49002e14bc14781bd033a0aec598428f83ba085c008800b149204ec14784fb05be0e9c1bc44fb8022002c524821703ba0b7c2c28aab12750e9e0cf823704fa24ec0d788f286f30a3c09d85c50022002c5248b31062e018410b81dd05be2aac02f80dd12790a3e09d80110016292400b85e716620c9449f413b8022002c52480170bce04ec4df80110016292400b85e70276018411ac2cb1ab904ee008800b1492005c2f381dd042e202c093883516620b7c030813b00be0cbc34b8235037a35aa11ac317042e08dc1308d6e82770184008800b1492005c2f385c503ba085c4058127106a2cc418b82df04e2017c689813b0596064c0efc1bb060a328c48241bb936206bc4834193865e03746bc413b80be0cbc008800b1492005c2f385c503ba085c4058127106a2cc4030869705be04ec10b852f055206f42d4413b94d204ea0c6c76f13d9024e24f8599074d017e0ef852d00be00440058a490552004c0f2867d031a024c1bc88ce8127064c10b8011001629240ee82df155601845758061042e0aa429681e5033a19f414782350126) (q (ReplayFast.packedGroup 6 0x354c3d187590566067c53485250bfa154c2a78c1b069e15d44b680550806248a403c9970902032c05d89410c9e194419288071646205647681a710170acc3ab86e11aa5201e05d8941064a265c04d89c305460ba4065866f137619c4156864f0ca2201c4568b830f461d6437282b3152e06bc534896d085631cc115822d1835201e40884d912a9026e0658671134619bc4dd80bb12820ab4327864b0ca20bfc188830f124e22b44768325054620445918955100e0984144809b137e133c4d68c3910161e8c3ce80550eb220644b682b30d3229a42e28bbe9017032c156864f0ca219b42408c390f461d64372873d0566044453480f10a4a0b0c5a78ad0900f0c94591881112aa01b4065864f0c96194440389ad18721e8c3ce875910322c441594807864a2c8c40885bd899e25521ddc385091e332c27983bb07b6255205dc305017514462cc8b3b09eb124462185110b3213d2288c07709220e1427985990ada2a142b785bd008a14b41a6800d06ca103c1ce44f580ee0e14621804703ca0adc0f382bf17de2c5427a851100fe016c1d247ef8b262cea3f6c38501211cbe1c28a87057627d220bc2f3124d0eee2ca8417073902ee05d8671077617e439789ad0e731344394472f88e202ec338866f0c9e194439c89a91336122c249898f12ca032c6a98b070f460c044d3875911ca1494397473989221344340c303114517e64e189af092226921ddc6710cde0eec2fc8865138626944de80e7138209c418188af0996133c2608999181a14ac39c89b71436163c287874312de015434080f106022b8c47784370bd632142a74743950e0afc58a47398196194433681af0b0a2c1c39c896f03a6166451340e78d7a039a2fcc4c909a219bc2fc8729860622b22fcc66d0d661a242fc830311b2226a2fcc0550e5221d450d85f904e226cc39fcb0713291ca618188a88bf319b434485750c9a286c2fc82050e6a0c0c3e5869d1176229a2fcc1eb060615c21ddc0bb03d619c433781010c9e194433689a9135a26bc43a8b4d077617e418188a509ae263c58380cb0906354c3d183010e52269c3ac88e50cca1cbe2c782b30bfa2782394c99b170e01246738a1b0a4a163c34d866b0a9e2914375c03718b91a0632780cb090631346a945f9898e151e18188a4877707ac05d8c41135a19c44cd866f135219b44b28c350b322de44d381af0b0a0eec5818b86877719443368665085e15bc4c781d301961ce205dc0770ce219bc33684f9017611c42428481060a08441dd8993131a25842cc838518860c0c17983011142249c47082a300c21ff40038a6700e6016c57283a3074a0af401a836501320ba4525880687770c1405d8481090a11c427c86710cde0c0c1f983bb085e269426b88a287e70f0c26186ae87770fcc26b89a5137a0eec4b743f39152228c44d83bb870a2e1a108c9bb134620244cb896d070a0fca0facbf111de17cc4e0419182f6193c6a987a30f3a1dbc3df8210817702ec0bd864f060606440658d530f461e743b786e50f7e045428281f70bf1064618280bb035e07ac338866f03ea0e0c31282b11932064409184d7114622a42b88b79113507d605d81a7035e19bc179892707061a040fa84fa817719c433783bb0196030c1798927060a0c0405d83830d020f0c27d854709ae228c45488ab0d7f122c43a45479a122384603869c89f726f447789c1075314ac68c416397e2135c34e86b11155054e1e184bb09ee058c15182ea8177189418283bb0186032c338866f0752321c05d83830322048c26b889b114622a45bc88a68247264c2a3898c8177321c1dd80bb0186032c0bd81530246193456e858515e200ec02883050d7e13ec4f687670eda1f2c3e18545179e142c28283c906be07545aa44fb8d4614143de87c10f961d3427d8bf50eea2e722fcc6a3066d151e68a8960885726ec4d1896d150e26d21d4c17b02a6048c39d8737075109761fa825c877705ec0a981230ca20acc3ab875307531f0c3b48211866e1a8c2824191934a26f44b78b79136d054e328804d018e04540a5c9e70565048e137827104c609a40bd86710cde19340a5830506060bcc198812309be13ac0a983fb07960f2410880cb01760e0c0c885470fa61f443e185f887070eec4cb42118ce219bc327864d0ca20acc3ab87550e2a1b844e8810f088a151c07881911376268c40486ea832306440facbf10d3a342435881f389ae22aa0c8c9a5137a26644b7838518f1054e0bd826904c609c4137814b060a0c0c1798331024613ac328815305661d5c3e1850a82a70ea433880bb0a161f1c3728bfb0dae01c437b87090e8603dc10881f30225048e1d783ad075219c433786510a0a1eec3e387bd0f7e27fc3ac86e50f961e0435682b317f6186406580bb0fde1fb43fa87750ef61c6439f86db0706048c108815303a607cc0fa80f1085606441fd8394832319c433784fb03222fc434e86b1134226ca0c8c9a5137a2a144b7414b84de09c4131826902f61944182830305e60cc40a582b30eae1c543e18bfb19de064408746eb94be25b20c8cc3117d21b8c3c98bf8829719bc3268651019602ec34085b10d7e1bac28287bb0f8e27fc37286ad17f6052c30c81f30fde1fb4368873f03211bae27184eb16aa309c43184d710a1052e337864f0c962fec0898b550a0a1eec3de89ff0d5a) (ReplayFast.packedGroup 6 0x1bae25d84688d7f293440589428ca317fc24344f5860a23444cc8aa912dd121e0e5836f86de15521f8cce5115e0c1444a42b99aae1a7426884bf0f6617b4447427985fa249a108c077164620f40068bee8297135c315821b111d02ee0658aa4813702ec0a589c30136233c1668820829702ec04d88cf059a250439c814a83c31344456414b817619bc4dd809b119e078433682cd12820c0c456814b137e165c65a819189b2131c4aa414b817626b40a5809b119e0b344a089850321052e05d89970176026c46782cd07ce25020a2c4c309a6255205dc145013619c40a584910175052e16a814b013609e20a5c2d50136231c0a588cd0d620b4445b83010d3a17dc458414b8136051433888c50916230c1f8809b117e06420a2c09b0cde052c0a2809b0571051604d814505aa0b4445b848709a20842243c09b05aa09e20a2c09b028a0b5445f88c3118e06441f8c2d1116d0646240864f1aa61e743df87a30dca1dbc065809b0ca205ec6638aa50322294408a850b186209d46534145813619bc0a5809b028a0ae616a88cd10ea09e61688d68828b19bc04d814b01360b540a282d1099622dc108c3031119051616a866d0cde026c33880bb028a1894108842f013619bc33688bf117220dc4638cc311a2135c26184d3111a2f5c295866b05460bf445a4211885e084434482d505a21b1c46484c30d3614945c38b7f148a19ac02486ea84bb0bcc45a42118b36163c464414582960514108868905aa13d445e4211828a0b541fa88bc82970b5446541458b36166445e40bb85aa231204dc671013609744d18145090e12244d680bb12d905160a5825d042226fc338809b134619bc4dd866d04f225b405d89ad0996213205dc14b04220ae412e89b5055a29a405d894110be261404d8485028a030c17f830f115a249c47684c509aa0c94591895484f3332c2ca838513d22c042598954828b161c02a864d0ca20acc3ab87550e2a1b7c4e88b53022204541028201189e051413c4211857209744da82ad14d21934325858507e2052e15682b904ba29a433889a3013610f433786510cda084435f8487135a0e0c061814b152d1afe336866f0ce2026c12e821113860ae41568a69087a20244d186510706132406189ad056612140b88c628423270c21e89a312da1224264821084bb026c05d825d0d7e0b44337893d127e2354188830f112a235c26284d507522d0a1fac3f5070a201a35fc0bb05720974168864d0c9624ec0d7858507e317343e7854284bb026c05d86710cde217412e82d1126e250c35f893e84bb02ec04d825d05a2250c264893884bb0b4433686710176026c337885d0c4a097424282b90ca224dc49d8943085e122c0d784d7112a030c0b88c6484bb2ea412e8ac509f21acc1f8485d85a224f212ecba90b320b4449b892f085e122c12e42b990ba249c17f885d124e0ae404d843d05fa0e0a42ec66f057226ec2928671013610f4404866d109f0a8c335484d862222b215cc09b017619c4337866d05a224f449b85250b1e122c4038385017619bc168893d013619c449b848b1436163c21785250cda0ae4312866b054a0a9c15b8cff0ad60dc431c854c90170c3c46b42b985a202ec337893d013619c449b842f0a4a19b4405884d05722b8a426c48b0a1e286a40ac1d30eaa1b7c100480b81760b4449f892f0cda026c337893d0ce224dc292858f0916201c024837b085e24e4201848512ba1e043df82b91062137c28142b9857219aa403ca09057e15ba288c0470add0fc64d785111349026e403880b013602ec338866f0c9e1944336893d126e24d406583f1127606bc58382b3125e1d5c28886e1127212046a943f1926a032c42389310c4a19b4292858f07e224e459d851112a624bc634894300aa120c2c4837b062220543ab87550e2a1e0c36f8a9902220e4c1ca8145069e101c0bf855104ca2ffa40ac0770ca20c4444a82b3061e067c46b8b7f07ba17ac2ff84c100190fc62c78525126a032c312864f0ca212045bc892f18d201541bd8a890f0e1dfc3ac89cf07e1202e04d80bb0ce219bc403893d126e24d449f880b0922124c49c892f160e24ec40a8d05191a250a40ac0cb0c9e194440a480b819624fc327865110ea250c405893b1436334c40acc390f460c3c3ac88d7056617cc0cf8b7e9017032c0f581010c9e19440d78b07056624bc3ab87ed0dc230e449c480785a2026a39fc9e305650eee4d9873f12d5026e3278651132e032c1dd89ad0902026c40a43e58c9a213a04dc807132e026c4e1866f13760ab4405819f14d214942fe8553183608fc01883e500b9202e4cb83bb135a1204065864f0ca2202a41ac5850a850eee04d89c30176250435d83bb106a23b21ddc09b1386032c33889a30cde26ec32786510cda069c15987570eaa21ec37089d104d60eec4df89b510ba3024241834f1529201e4cb809b1386032c05d89410ca2098440389ad109a23b40d382b310f7069c04d89c30ce2268c33789bb0c9e19b43ab87550dc21b7c4e883bb136a21742418b51152a26fc1a78c0890bb26d44d189bb12da10ac1c2848f0b2207942798c430fb633841b58a44877719343368b0712da0eec4df884f8ba216145c9484d8d7620d626684bf1a5e2552403c9970136270c065866f137602ec4a082ad0c9e19442408807124e0bec4768289137e))) (q (q (ReplayFast.packedGroup 6 0x151201cc06b028200e425b8a4a958307340e087da94cf10dc533429f84c209a44768ac10be6072411f806b053d0b4e3bf839280bf0b4c02f4b4f88e6265a588c9d513fe156c3298bd285bf0b7c22f4ad78d3a34fc0c848e99622241a0c2c18511d1017e16b805e959f2b842af48db8a4e170a460c4731405210e567847906fa210a454c8a91156347c44d42538dc220aa0c2c8e311b6347c475405f80be25020a6c4c31181034e0a6845e80bf0b2402f4097897a10ea02fc90b091a242c12989bb022e22b404b80db01a6017a08bc3031215025e04b8ad7124d025e4858117030a0a8c4308301032223b4591821b0bda01ac177809703112d3630186ac965302043e7425784ae0baa592c62b1141094e129894083330a8c0cc42538592155c467890b060a094c4e1411785a6045a588cd2b12111a0634089008f5327fc3d287a912de26941be8c7095530a9c55449fb8d52343c3088b548d3f194c34f855a822f0b2408b82d712811c0629086110e0227ea08bc11705ae242a08bc11716212c762f9827f047d2c4616b848c822f045c16b88ce93cf34d4455425384a626ea08bc11713ce0b5c4dd49e785ae094e43789bf0d9209c44f389b513de094a22ec3330a090d0e1a08343129a139c22e419983320952231c03d0082118a0ccc2c303320ba2581cb0311a62c26183889096070c04181888e84ab0b0c174825503d12c0635486ad0d16139c4d24af9819a2c2257ac4e719910fae1f58b5e8f6b001c3da4aeb8dae2e74131833695d30f6c2524ae5835e1c92566ca4d121a0c24469472586aa1f2c4e78725153d0fde15183f693e705ac2824729990224a4486425d84ba22ca252cc090bde017401b8abc822f0b2416982d7022d10862c78c68822f242c4a08729022e242c4a083051386135c4858941159a105c252838d1346265c21289ad1282233c18289c309ce218442f8957130a155c2388101030a006c4378301137e1b24476819104e2279c3e78b23136a020418b84210e6e27cc56e8ae908b90616555886100ee1f3c3ed818500d22b8e0948140959b125c4858941159a123256bc94115a30bcc48541e78cfa079c19582c280bf017c3ed4acd892e242c4a08729092e242c56888ed159a242a568c49706022502566c941032214ac2f6869d0d92346420b405f80be2aae18088ec80bf0c0c179805f11592aa621b80fb016a12ec23746eb854e10dc07d86eb01692a9e26284d5168d2a16327834f005a110c1d288098f3a0fe456b48018a5a2022350c17b013622cc484825b15f61a844004a6f81b203945f74a0181362802533c1290169221600680171109298601a85528ae714b42b9407d807e01f2108c3c50421294615389a0949f0bfc4934a4b87b6136a02fc05f124d29261b880f98396154a04dc09b1492222416780f894930b4407c4a318cde26f2513c671134928260c888ac930f17fc2f58954916b338460d4885802a1f8a403c64f0c96206c3cf88070d3120260f2856e900f110c2e289868b5f193c1aa847f088503e604d80f905aa0b4c44440f9900e250407c873909191256326888481f3201c4a080f9091b0c144e143e78632249a07cc807128222d443789ad0ce2268c33789bb119e026c44482ad0c9a26fc13889e7136a29a42c280f908e21254246896d0b5e265c20183550a8a1f4c3e887cd0e7a1e0c3fd8af1072232bc0e9837b1a1503e64df89e7136a16141568a69135a026c4448671134603e433789bb10c2193433683e706060c041798997115a23b449387cf00e620241bd838512da100c50449e78602288447648b5900e250443786c8910b161c5b7486f90c20c0c18082f3115a23b449385f70f9e0a2c034823b04360642403c885100e1acc4374807900e221604d82d710fd201e403886f813619b416b887106060c04179886710d621bc03b82a31aae1a7426385ed116921fe527887090ef19bc338899e900f026c326866d05ae1a143418869110221c43378671110a21fc181830505e6279c433888b10de0af415d86b1065a0cac4048a6f110e0dec43b85890806201c4418b1f09ae21f4504c47f06aa2e6c1c848078d621a0c3428525100e15ac667861e900f10bc29288071412262c3354a0986e21a6c52249e790e20c0c182830105e6219c445886b10de0a8c1758061164620e409587e309b20032494c2ad1252308c182890e925324a44a1489393ce0c0c179889292530bcc4944a05801e001c0088865060a1f124f4c935060a26624f3c90f05fa22524f0c5e90aa526e621e862b0d5d268621b866a93170a9c6744987869e29124c1c015001a005c3f4497f8bfe2efa4bec19f040125e600681ce92eb1034281497386e20db41e28015002e0d1a4afcd57098625524a9c73103b50a961528d26928b24fc2f28c0a92671a5c47ec30307050126022804908d5237e4db8b071331236626387629183134c5a148bb85a224e245ac015078a00345f7487b8cca11442a940dd8b8a17546768b7e80ef01dc06e400b80ee002a02fc07700bd215603b88548a9701dc2a547ff80ee1ffa04bc077012d018603b8060909b01dc66e483d80ee32aa006c0770019005603b8014904301dc41e480b80ee2b3200bc077002d09fe03b827e901301dc57247cf80ee299a194c077065101fe03b807e830701dc0c1439b873626f21b7c5ff06dd) (ReplayFast.packedGroup 6 0x1aac465860f0c0e14945aa835b119102fe24080cb04e206b40d089ed0ed21db438b87c3017e2a92067c30116960c04067817d85aa22c20b5ccc7066e318c2758bd082cb12040658caa819f05ec24080cb04e227b43b387690eda27244e787170f862a9408a804d15a6068424080bf93e62f8c222405789d6294a029c2e10d2e017c181830105e6219c435807500c21364029831710721f8c1518b231a820032029c2e100be0c0c433830110d60bcc03a816500a60b5458f405380a6017c1818867060221ac17082f300ea05944418d35110e1a5c030882f10e621e405f816b02fa0cd426c84c716162fe443487e30b0a006c02b847f09fa14042dc8803105a075431b4057866a05f40b5882f10e632ac3de87f9104a015c22e8c5914a62f9205fc05300be0c0c433830110d60b84179807502ca220c69a8887105e21cc43c83d518ae09c42c28b35066e173c2e387650ece27fc4e487cb17360acc271865b052a0a5c3c88a4b0db1014e02f830310ce0c0443582e105e601d40b288831a6a221c417887310f2033c58588690b0a02fc0b5817d00a611fc22084fd0b721f4c416854903ab173c62c40bf80be0c0c433830110d60bcc03a8165110634d44438b0b10d2161413880bf019e20bc439887907aa0cdc22087650ece27fc3e58b9b0a92151427185cf0a39059634b806115ca13642638bf90fc5014e19a817d02d6059434b830310ce0c044358061105e21cc43c80b7019e02fc26384d9161622145fc88690b621f8c572806b110605042c2811b03aa1eec3e08bcb0dfa1d3427f8b9500a507562c2882f10e621e402b80530d26138c22e84270df220aa029ca130f22014c36c882d03aa1cf45784057982e0ffc2e7863718e21fea029c58518b2294c3c7879109ce295c37486d900a61cdc02b818e999b294c3544cc98f8e142a1eac05f060221ac17980751a6a0f544434c5785aa21a259ac2710b0a0cdc3b389c90f962cd21eac82f10e6315c65587670f7a20946638337166627cc1ea850a995727246a14c578d2e0c0c433830110d60184417887310f2033c26c84c716162fe443487e318ae001c5944c5784e20cdc3b287670ed21db44ff89cf0e6e1f0c22e89f30a162acc1ff8a530d52195434884430f1e1e34374877500ae2b741b042e185c2123254fc1a108d9007600e80cb1aa6112c2858be3071e02240d086e68ea7021c08a474b8e1a1c5c4ff87690f7e315a170c2f3124e21841818301115a23b4170819f0f9e01a4545819085c30c0c456830111da32ac4da805f111226b44cb8481019605ec42f8957130a1d4c3cc87a30f3a27fc3b787590dca1efc22e82b3154a04544f9850b0a0a195c14b808909ce0b8407b8709173a1d2c35447538902032c0bd885f130a354c61e844b153e2b4c211865513460d744b6874f0eae1d4c4ff87150f861da4552811513e6142c28280f10112137c52f89bb1a1e32d43734b0b8d2e018426c84c717f222143f185ed04362c2a170c05f055a07ac1704cbd8d26138c3554cb58902032c0bd89f30a0a2bac2738709196a1e8c5a48ad301ee1d5c38a80ba996b1d643728cd901ee02ea655c69705e6249c0308ae509b2131c5fc87da994f00f442880bb105d117634984e308ba1aaa60bc35b079221f40bd850a8ef316842aa854f06d6305a1c0c4610ef20e02422c60b13aa27fc42249e18a4e2782454c8a91145327e03b87c498ff2064638c7cd0f3a32f422149f389d627ca3a5c3370a16091c3a549e393c6112a047c17d066e023c28543ed87de0fb43564c4d8e9a18d23c2c7cb0a8908262e685850d3208246684479905620a43c2872708f130a633b845706ce0e2463c846b02c2324223cc4790b020df4614451f89ce11e428f4b0390460aac3e247f585d231341774175912205d458183368f172bf430c878b0fea100436d4c69898e0c3444a4b7396e617a45bf4c6586d61552588c60b1621318e5298cc50d51316635686ab0d26294a62bcbd1066d313e64a85050caa3332626c15b02612e16138847f195e2e145594c398c1609c427384eb066e08cc3b2840308120ffc4ea89ff0dfe194c4fd4ba184e2182c5d08336984f1ac45074c258a6614940fa854f0a9a072c0df834693af0aac4eb4b639aae1a7426385e50ec526ce48388f90b1e2d8a473c9b31a6a239a00ccbb911d601dc572801880a711fc0294b638b122d8a605c90710ea2422603c6b109b21a7426385e5168d2d2e47586b10d3a131c2f28b4a97ff131c5fcc2ab025234cc00a4bf182560032572c4c709b201ac0e58a8b00190e46179807480a71614572835508061dfc3fc83970c6a0e44029860f0c1623da2dcc58504e21dbc2dc83370a02099a5cdc7cb13921aac535865317360aca2dcc2710ede1cf419b85b915b92f2e3dd87c70f7a27fc3b787cb0d561ab419b86930c1e05f45ee816b0ded2ee63588c8c8107142c04181368e97023c03883d50e9609da460c4e711812ea617c8309124e23b456f80771751290e5218ba9838e1f6a516ca2d006e0e8a525c1b114952e6e220854484af2c5451e84bb0cd2095a5c3c0890a152dbe35586ad0caa185c282816b16dd28361388a0d0fb105ce1378173066d2c0e5818d3504b50dde018837694cf0aac5334b6f82fa331428183c908852d9e4dd858112d92d7e69a88e496af0a743354a4b86ba)) (q (ReplayFast.packedGroup 6 0x407b439990c6256c407801b18e90e46182886313121b5c0bd82f300ea27044ad848101960cb4195807f072226f427d8593073226dc46f896f07d6106c1ec82b30e9e1d5c3d2871515ea04544d2804b092628a21ecc0cb0cba203c026835d022a2ab454a43999382164c15186790be630942928a450cd610e41ed8c0c87230c1443189890dae0bcc03a895b0902032c2ab8391136e15ec5d7835b06ba331440782b30e9e27fc4fd86aa872301a42408305019616742f9823b0436188c321841b12de1d4467740c7800624a40018d59018e000c1708317063a0c6c19a8a050c4a1b1c1f886bf06620b54182898912b605ec24080cb0c4a0ab408c84f5072206840d781ad136e2d644d284e717121b4c2048c6f16a50e46182898910c6256c0bd848101960e444db85851562013402886f70dae203c15987570eaa1b844e88bcd17b90e4615186790c4a2d642d08a9b134a139c5c480f10586074c1c889bd0a4a27d41cc8a450aa208c417443918afe34dc5888732866b017c43f40c7800635641708003055a017c31286c710fe031c108c2d50231031e182898912b605ec24080cb055a09c457d841f12de1d943b3876913fe27244e78717154a04545a9804d15a606840d789b716b22694580860f0da5000e17086970006031c684899516c6048a063c003018e048e18188a0818f0b8419a80c7062e0c640be8074818f0b841c882e10006084419a80030546299452c8a1d00d2020417084d9131e017c43e83d9090a33cc23d80c70246067c54588d8824709c44c7805f10fa27b43b389c90eca27fc312817b1292214417082b30cae29ac5b086a909c613ac0918a530b9e2cd21ecc271131e27b43b4871702f625c44a4885107b2139c4c680c7021e326407889610926095c4c983598afe30e2063c271131e27b43b5874d0ed21cdc3b387cb0eca27fc05b82b1018e321c1ac43d997161db21acc9610cf201dc4b8894909261bac3fe8ae5132216145788bc903a60d045b086a91326180c2cc83850ad90d0632986930a8a150c2e78b12866b000c00e421185aa230a00ec30111c100665748c088007000c1708019003a26aa029cd5704ed00761808b5e8033000c1708019062e0c6403a8303060222940be88e48033017c001888105c20c0c18082f3114a239403a80190ece1cd4412801d09b201dc31288590421007645284d900ee032c42c885712a21f3c040805302ce131c4c18bf9066a0f040cf81cb0036070c4d388c70b0a2ebc1ad801d0eae1b842228bcd0caa333200ec2b319b2195c14a86a90c1e212a00cc2e10006017c44089c9139e006400e433580ee21644c18bf9151601ac1e040bf8bda086c11c40198906259423b84710602239418188a505e601d426c80770c4a032c42c87cf017e0064416876f0e7a084616a88c718820cdc08584c715ba260c5fc89a702d72b941e040bf80ee016c5ff87e8803321643e7806909b202fc00c82b2817f259432b865d16c211244d4834f186a16641d1401d85c2000c02f801d1101014e312833705aa310200ec30111ca0c0c452885905e601d43e7806909b2032c6558019833e2a2c26389828007006418b82e105e601d41818301000600744f3888e803b0a8c0be82eb11d604ac35884d91a7a1eba001c01906620c0c18d831d062e0b84029817b05e601d424080cb00be00743d3870f0e6a1ef46538aa516662fa4078816b173a1c2400180bf042219e415182c305aa074c446819919322bc444d88a70bfa2efc13bcb0f09b9000e1a0800315ea03da108c317090205ec599831b063a05f405f416b8812142a067c6db019e2d945e48358819f160c2c286e6817f120433c82a305860ba463985b115fa142a00ec01906020c0c18d831d05c2014c0bd8481019605ac00e840912961204067401d913a20cc4e78481019632ac05f801c82d7006418b82e105e601d40b5817d107505ae170805305e601d400c831702d610240be89cf019619e415182e902f61204222850b08461f1c33586e50b822a946398baa82d70bcc03a831706360c740b5817d89b201dc33c82a316460bac095821082d7273c24080cb11ba32ac0be80bf8902032c0d68a9e80330b84029817b06060c0400c888f1a6a22ac05f882d0ede0cdc138801c817f05ec4478d351156225c44e8833090202fc3b387bd066e2ccc13a816a817f223c69a80be819f2d4c00e40bf8902032c4e789c911562b4c05f801d85aa223200cc2e100a600740bd84810196006419a87670e1e1d4a00cc0cf06020cd400c41d58e9209da00cc2f300ea006469a82ad03aa1ef43b382f300ea00644738d351302216c65a8d3505aa233219ac2f300ea0c0406780191a6a120406582ad1956075616a83d882cb0d6c225401989b22ffc00c401d85c2014c0bd82f300ea033c24080cb00be0cd422081d5105a2094415876f0dca273c3e18cc7154a04540b2817b09022fa44f9801c888301dc0bd808104ea1f3c19b800f000e1da416a871716a61ec20eac3ed02f6120406581d50682000c5e387990f461e743d2876f0dca1efc57a8cc7066e2a945e884eb1a7507561f6817b090207543b387bd166605ae0b583d587fe142a0eac9c9139e075219acca70e2e1da419b827105aa20da0eac48101960bcc03a82a30cf22b4c05f82d50902032c222844b084619543358b610d52) (ReplayFast.packedGroup 6 0x9040f4893b160e172c2eb8211048a092c6a381fd03fe138c026853b0f1a112c407873e84231b6c5aa879712e907a643880cb090232ac412873503d20842120c4eb028e145a0f4c31703d6212412082450496093c6a381fd18a6137c151867900aa24dc4978b5909261d0c0f482c301f61de40e58cfe842321c4065848119561c3c5a9884712620c8a0b5c9430d1624e4423892b00be21c431285c90ba6173436386271276345c6298d51126e2d445ac892e804f032c2408cab0e1e2d4c41289410d1627741878847125624c435486ab02ae180c2d984df09c613ac49b867702d6009c58385d7125e2d54249861715de24f2013c5b3019632ac39a85dd079e0f4c22587a30eb20acc14a8297004e203c36786d70fc2091c6178617049a162c02a81fc804f0134013416b8ba6294a001c0010d2e0cd4108800300be000449c82e102d6050c44981af1276067c0d388d70bfa2dfc49e857f10e224d424080cb06262784293834f0a9e112c2d0879f125e1c8c3cd416b862e21c40b58143112a067c49a8849127206bc0d3894f1276235c49785fd0b421de42aa82ab06c609da0b5c3171072050c42481af034e24ec46b831300ee05aa190c6011685084600083210d2e08444a043218002000c02f8941028624d443880cb1272120465587bd0e1e2504312831703d62d4c1c8893b064222544498171152e043c282892f01e2139c49b867716f206621c8c0cb090232ac3878b53104a1fe43de8735108e24ac4988585160e2ebc497835d06b62fb41c887a30f3e1d644e882b3179e196c40788351a9e1e321c8c9410902032c423892b12622f345698445187a1d5c3aa8423126e274433b849317ba2bcc0b486f6864324d44388941019632ac412870f062e211c4988391121e0a4c17d831f06420acc46b86d70eae17f438486e108962d2461e834f01ee044402a892f062616843c4439190e2032c655873510720e643d1875905660a44174817d0626300c5a8892f109217a41c8821d0ef200dc4e34399907221c4225834f06260e4642485e913c2149c642854d180616845a8892e80071a5c0008003066b0b84108cd0504a90166240844b0a1604540448bf3071e103402c86ed0f2d000e1708001000624d402f88711272050c0cf86970902032c4238931035e069c49d88d70bfa2dfc49e860b03da112c108834f05c62784449831389b2131c5a141ed8c1615fc3cc87a30f3e27544ff86e50e9a29e45b086ad16a6194c34f84eb0dfe07b46574211834e12040658847125611145a48c3d084619542f889370d521d6c415821106250b86000894084ab24fc69a869d11ae31a44a242118cee1c540b88a97168a2bca001c0011282000c0a1c2d5116d02ee2408bcd108e24ac4988445187a195449b86ab0d5219dc275860f0c0e02ec57e892f0a1605e46284079916e0b544a040038002017c4388939126a250434b84810196000c49f8d05177224ec583892f0b4a2c8449b84e700f2031e15987570dc230f203cca6b19562092001c00100be21c449c8935128212040658679000609ac03c82b30e9e1d5c3aa89ff0dc21b7c5a880bb125d015e35480570d5502ee2228c3d0846195449b86ab16c2124c26f8b0d127901e6000893504d6017c4388939128219e424080cb1956195c39a882516a229ac354815716c224bc26f8603168224da001c62500be21c449c89410902032c423892b0006243c34a829305661d3c3ab89ff0e2a1e0c3708bdf063e2df45c086a916a62f3452988f7127a24dc4ae844b125e0d6c5bc893a8007250433c8481019624c4151800305661d3c3ab89ff0e2a1b845a98bcd088a112c21186550cd61aa43558b610c1e181c275893d174e14941ad893a80070a8c4a0867911ae1204065884900f21f3c44a8171000632ac387816c80f30b8c46b86971092211c4958081000605c444a831309b201dc3ad84c7101e2fe400d8bee8007211c4958297052a195c24080cb1956325438787bd104a138c27581150a161aa402683ff17f9000600189e9000600046ac406f8be61f3c14589de80030b8400180c7066a281415683f10d7e00041988211062e0bcc03a830516460a8c4e0806f033e06bc4db859d18ea0bac1b78bf080df0bcc03a8b29060a19e418b82f300ea01dc4c4886301962e743d583990566287c0f582a301960acc3ab87550e2a1f0c36f80bb19de03c416181d303fe32d415180f10b16155c12a400180060fc417080c7066a1afc50282ad00be08441808305138205ec24080cb055a00040378263083e1d9c3b489cf0e2e02ec677811512de01342d28cab033e06840d78be3136e2c6c54a400185e601d418289c10002050c275827f00f2067c0d789b703ea277c3e7407982f61204065807905662e2c3ab40798902195c64a4001855a032c240839105e601d403b830513822624431895b0dae00040cf81af0be226dc0fa809f0b3a2c642a787e5006a00b40188667007201e458e4001855a032c240839100010f660268114872309bc5a98a8d083d000624080cb000232ac3b34001860a218c4c486d712b605ec24080cb055a107c1308391000226dc1ec82b30eae1f0c65a400185e601d418289c10b3a00044de883918490006182886313121b5c384895b02f61204065839905661d3c3ab89ff0e2a1b843e180bb022a2dbc02684e708da))))) (q (q (q (ReplayFast.packedGroup 6 0x194c2b04159890205ec28583f9011e27cc5018b33066e23b42fb862510be255c4c2824502b2083616388ce82b3098442f8957130a098c5388cc502b226d20dbc38f0489018e01381b70d9226144ab885f137e07b4476826d026605ec19b848102f61db43e183d516661d9c4e787450eca27fc13689f30a16102463180570caa1a445a4869d088a1e442e280c90de61b64031820d045107b66978190836f06dc16380ba836f233c013817b036e1eec3e387bd13fe1dbc4e787cb066e09a4131826f03da23b41f6802702f6217c3128133090202ec34b800104920ebc12784eb0df601c4120875d0fe626d418a835b0d2a112c22186a9087e15ec30c424f878e21843558695189e249c1a7835b0322131c5fc89b5190a2782124c95707da04cc34b8249192a2d542d8819084931a543488693062a1d7c3c841ed804e05ec0db87c70ede0cdc37287bd090202ec67780b7053e26d42c38724836f009c05d81b70eca27fc3b487170e6e07b44ab817b09022ccc5f4885f0c4a27cc285824904d209bc1208245049626d2124c027036e1da4240817b0a0a139c4d184df0a1627cc05d876513fe1c5c39b81ed12da255c5998be910be189412489b5049609140288d45040a07f407885750af6074c4dd867b070a29b452f424b87920f2c6384249804e06dc3b4848102f6141427389a30a1627cc05d876513fe1c5c39b81ed12ae1d9c4e78b3317d2217c3128533048209241228b5300a2351406480bd03fa074c21581d7146909265f980b705ea2fdc49381c1039a0fdc3ed4245881a1e543c9878f0dc61a4430a424192da167c47689db0a4e06420f6c17b0902017c1c6805519de12b408980b701e22fdc282838d10c2137c27389a308ce20c41c4843709b2290c25288ed136a09a428641b7804e02ec000817b066e09bc131826909022ccc5f4885f0c4a04cc34b89f30a0a142c36b86fb0dc61bdc27383f90ef61d743c983150d2a07b4206837f07560ebc1e483cb036e09043c586a9104e31c44da4241890226d42bd851b0a921f243e889d50dc2157422581d718d506de13085ef12da167c32186030d5220944e781b7089507b634a817b10be0cdc13782630dae1c241fc84e7090201541fd81ed048220b43728115022602f407b424192ae1a54354860307f6015442f826f04c60fe4273826904c212044fd88f711da17dc3218575136a0d5439282d283db05ec19b826f04c217bc0ac817b090220b43728115036f02dc14f415990be1aa430186430b1a255c4fd89ba817700040ac88b305aa02ea0dac2d51165056605d802703d60004481817b0902017c0da80eb112203140db813f03d20c5c18c80750cf20a8c17584bb04a2240424986eb02b216641c2825708ca0afc536415985460bac0cc815914fd07a600080dd120506de06284810d622ee4482825114e2240465b88f8836b017c0008903004e05ec0f580bb180e04fc1c6890904b6037418b831900ea19e4151883905d605f417484bb0256234c0af89050b0a17440c98907187605ac151843b015e330444c81e7044105ae33c8493070a2c544008465057e0964596415f908216845cb877909b206545a387b70b822dda09fc90904b623e46c18bc11951037648481eb04b605ec24088fb11ea20fc4f68afb0eca1d9c3b688f913fe273c3e18b330a1614141fc83ff0812139c1ac80571202241c61d865509260e1457f84428177000448540b580aa23e2026c67f0dd5009e000800300be2da2001c05f1111000602f800110e224c449588471272212449a80cb0006250c1f886bf12520c3c013819f055e013418b80b5127e250405d893b035e06940da88b714460a1406e85c5047208fc0aa806b0256205c17540dd8d16120461b869919b614e41ad881310321c3c3de88050f3a01641208427085205e436786d90dee1e4412782490b6d02ee03b859d0be6153c333852705d620e409587c5090e2d0a05ac00100be21c449c89350006009c02689430c4a1b1c4a08143033e1a2c0658847125624c40d7893b016a17142e485d316fe24f430580bb0f321e7c3ce89ff0e9a34345e989371aa22d64657892e81771204065816a816b1a2c24088471256040c61b869919b624dc40c870f0f7a1fe45ac879d16a609044978bcd080616241a88a530c5d01364a182af033e0fc449486bf00ee0c3c0658847125624c405d893f1282037445b8a23050a013449d81a5036a02d42e285cb047208fc0aa806b095e1f1404f81b6816b1a2c2408847125624c40818c370d32336c49b853906b60d5440988190e1e1ef44128677125e20143ce80590d521aac2498423084e10a40bc816909be119436c86cf070a1e4437b8613127901362d38077109217cc58c854f047208fc4ef804d0cca199c10a806b00fe057c1728347027e02d206ec19f12521afc1f88849035e01bc49d40bb833e1a2c24080cb128202ec2e285c90ba607a42e688b71276168c06e8555127a0d3c5b08253089507a64a0819f0902032c423892b126206bc49d8b7f127a07b40b5cbcd16920ef205dc68b09021a6466d88190f7a20943ce80ba80f3032c2408cab0f7a05e45c389e4809b169c0e2854f050a199c2938d411685009e03c805f10e2032c49c8481128632ac41287bd0e6a1c3c34589dd0b8a25041f889290d7e01dc17f8847125624c45a9802702d6) (q (ReplayFast.packedGroup 6 0x906105805f10da1b1c16a88b30c4a0c6403a82a30cf20c6c18e8317121a1a2c240868504821eec3e387bd0f4a1b9439e89cf13b22d2434c8acd06160cc42e281fb120204162738425187a117c08280f115b507ee03a889100ee0a8c33c817b090223ec47a883f08b207f46a2824703f624120fec0f101ee0b0c38581d30df601440fe42478cf205ec2408841154a044c05b80550dd623e43db81cb0ef1090618d831d02f6120455d84df09ce2404114c2430c4a23ec47a883f10822434566830b112201dc11487b700d609044828b2903a909060e58b1c8417017c12082d50415087e5ac890484171ca4459820b10da243406e86250d160be4240817b192a13ac18588fb11ea20fc3dd87c70f7a27fc3b789d90d52107c34c8603048e098413785c503f619042ce8904841721b448680dd0d1612040bd8c9509ce240418488d30616224403b84eb09be210428583f9043e082c124c22904fd087e436848102f6243428583f90c4a19dc18488d311f623d441f841f011e087c13082630f6e075412189050d0e17cc324424180be1b1c16a8729048222ca05ac0b502250906312890d0d1621b4240817b192a139c48086770612234c185889100ee0be427584df11f623d441f88410d0a1a0c114827f04861edc03582410f8e1ef43b789d9083e1a6413782630b8a07ec11f81cb12090906486868b10da12040bd8c9509d6142c10f83f90481090e21b80fb08d1090634587650ece27fc4ec86a90d32180c51f42298546299210fc86d121a0c24469817b061622440358625090223ec47a883f083e023c130826303aa24142f981cb047d087603b8b3c80af000448582c700ad082e34587650ece27fc4ec8b1680c7285434c40578002007c485805702b2018c4e188ed0632249c4568077167a0c5c41c8ba883f71a2c24086f70e3207543dd87bd139e27645a48699023e175c2e586fd1425075636d87970d162ccc28581d5142610342e5835518fe1a620eac5d704962b9a0e6c68b0b9a161434c8d11103a1a943e18aba836f0b0c33e867f133d015e02f8001003e1b14444805702b30c244e14057919e015c031c30b1385015e02b817b10be120403187650ece1da43b689ff139e276439b87c307da2ccc4ab89c3137e1a2c35486991692142c30185b30b8a0fe41e586450c7e0ec43c885dd04c215d43f98c13185e07fc30c81d70db1018e4568057024a018c4854125938602ee17c892680c727b4131826f02f6217c24080bb104a20ac4ec87c317d22ccc031895711da270c4df8077167a1a644f9850b053e0f2c52089b481770b8c4f6826304de217c1f680630d5613ac37d875d062a255c4df817b10be27b4131826f07da1aac27586fb0e161bdc354815711da02ec03b8b3d053e26d409286ab09d6138c1f68481186e336c51b835b0f7a091428540bb89d6098c137817b090202dc05e8c6b01ee0a7c4da80bb024b16cc2eb8b5481771a6440f88190dca1f3408981fb1801018e34589c280af233c0bd885f090209c44ab89c313da1a2c3b28767192a018c4ff89d909c6308402b401f81760b2c00f40c188c22bb408840a39a5a0cda00fc01f1359009e3b687c302f6120402c802680f72c3c54084dd00f60f8411f408982f62d4c13787171a51007e05d82cb003d018e13a840915720cda02cc4eb13e632543de89cf15a9009e240850b16661d943b3876913fe273c38b848117f60fb408a844b15aa2fcc19f8058803f018c013885f003e0c6c18e8319062e02ec493829b113e0b1c46782690112020405183071159028e174886114ca04ac03f84d9043a2552044c2e90416227c08d8957130a05ec2408307115a20e409584d912aa16c410f813d010e1f6c15a81cd136a02241ad85db0a1631c43df408984960f341e58746810f2d545098cc50a0a109c37a87bc80c7009c0bd885f003e0c6c18e8319062e120405d8985124e23b4591889f023612dc0c884dd115a0f1c6ab80c50d92189416388cf00c6020e043816d0e1e1c5c38f87bf0105021e36d86e30f2e1bbc20680651991018e198806280cb1b9439080c100ca04da031c38d018a01546778a710e2626d436f8c3316ce081200fc063115a0c1c00f4059871e015c122401f80c622b401380c5130a05ec240801f137e0164416882510561dbc37289cf0f860cdc6638115089627cc0478ca904e20a3a02cc01f137e018c4568027018a217c4ab817b090202ec02c87670ed21db44e787170f862b5408a8b3313e6142c1ea86a90112294a02cc17b066e09c4106401f80c622b401380c510be26140bd84810c4a021c416882510561dbc37289cf0f860cdc08a844b13e6142c047801f17e60e3c20680590f26098c37140878c4a018c4568027018a217c4ab898502f6120404387670ed21db44e787170f86112c08a8b3313e6142c0448bf3036d021e31288ed00c622b401380c510be26140bd848101760cdc05187c70f7a1b944e787cb022a112c043834f15aa325435484eb048e075402a81fb024a25b41ad89b50b3e312a092c4e30d52189442f895713f626ec6158c330b6616d42a189b4814722b417b817b066e031442f898509022ccc50188c113e6142c04784df134605641e383fb079a2fcc26e896d0f321e8c25a89d50dca1c84087813701e2028c0928a5f0e361c744dd877b0df6343c1bf82470486) (ReplayFast.packedGroup 6 0x1112053c2710afe05d432a8657075a032c30586f70db61b5c38c87b9024206e415981ad034217c4065860b037a13c45d086ad105a209405389cf020e354a0decc3d0da6029c3d141b98e9e1d5c4ff86e10d5a2b5423b84f082eb182c5b08c3f10520f2c62640cf8602032c305857f04e2001427c81750ca61a4434987cf0d9a1e3c04087930fce033c0ec86f702ce2e84119814f0816120c05140cf8afe033c2ad85e10fa905d6180860b0afe09c400284f916c230fc41688290ede1cf43a683370c6a059c0bb8175035e06b40d082af03721e5437b840b03b2015410141b98eee1b3c2f084290e01040e01289c111a226f4165890d065e218c4ad898905ae222c63e807505460fc45668865087a0c5c18d831d164613d40c983c702062ca466241939a823032081c38d10c6262463e8075065e0fc4065886516520c7418d860b0afe09c400284f9173a1b6c3ba87b90f2e102c31a87f710061fe44ea89ff0e7a273c5e98103084e13b422486ff0a362f9a081cc3d09e10096012804185960462012c235065e0b2c012839b120d009616582d704e21a2c00284f90afe182c63e83090082037c566830510da23d40818b61194630fc4168825105217242e9876f0e7a273c393874d066e18d40b3817702ea064c0c7820303b21bdc509872b18d6109c0dc80250891064e085810903de111432c855a82eb15fc1388d37040a0764082410380ea0c1418588910d1609c42bf80df0c16010400283171646040c2e485d310822ca447a8ac7095e057e2678b46820b014402a8ac282071a2c138857f0c16281a06fcbe113d62fd2020c041007600fc567820281bb13042678bf8805f15fc01740cf99ea2b8457840a5883a1922044c4bf19be1a72041c3fd09dd01ee25e82ee80cb071c0de87da80b3109423a81dc805f06ac2e88192804f070452e401f88722fe2002c32f087a00040018903059626b2001c32f087a0004001890b065e10f40008003036a000c197843d00020014486805f10da007c01780271122301c0f4402783d6120409980c502ea0224013402f90da06d433c831911e20a8c18b848102f60bac17484bb005e09a40d58905177224241838891107204ac0af80de805f0c5c18c88f105460bac08d81eb063a0c6c240817b11f623d441f88d302fa2cc469a88911212096c0628c99005e1eec3e387bd0f821bf437287210e7a273c3a6805716a6045409b844b173a07e406783d10eea2f9a017c0c5193223e433c831d063612040bd88fb11ea20fc59988c107aa142c480840915fa124c5ce86f704861dd437887b700ca006c3d1880308960d842c28bc880070b2c106801f00060b2c0ea819f17ee02dc240808902f6217c0828059004e04544f6870d0e1e1c5c113827113fe273c3df83ed08ba2b54225850b0a0a0cfc5f9824511da26fc4fd8355137630cc4da40038632249c165820d003e001418b831b063a0b2c001885f1386067c14e82b5113e05ec197802f11da0c1c09e88ac805f0a7415a889f0152046c0f5843d044a2cc410e8b0f0fb6137401783c707c2355c03d823f0c4a18f41b78082811f1f0c5f44083816e12044c2811f136a29c40414005865e10f400081f7121607dc197843d000206d40fb8697065e017c21e800110da00145668c810616224447d88f5108220fc00f819f01ba1894047806f1209023e345817b0902325427584e70362068c05286d90daa1b443cb870b01ee023c028805515d61d9c3b689d90f861a6428585d708190016197843d000207dc48581f7065e10f4000805f10da1a5c00f819f05aa22cc566830b0662224400289050cf20c64478848102f621043458697065e01bc48486c701be2d642d089010206109468685c50f3a2cbc2aa40df91f232a42018b850f82182c4d94005863212040bd88fb11ea20fc34581b10346029436a8299000a040c21284e70a6e14143e1865e800b068c0d8868b014a1b445ce86d50e160c7424080050f8e03dc3728d44814b120405e84291692037c3cc879d014a206440285370d31001655d86a5090205ec2858b33034606c418d831d06621a2c36c86d5000a1b443be870b0e622e7407b8d451a3a10040fd870d06fe14740ed81f1197500c6018805c811f068c0d8848102f6044c06f8717017a1da43df86d1011e2baa0fdc4810346037c63586f71a8a0144387871313b21b7c34c853d0405037e24080de83ef007c0cf82cb06160c2417c8927053a047c15a41d5865e017c09fc2cb1111047e476821d11590416240808903ee009c4f640df954a1c3c4e78cdb0a7e112a001c32f0005032601e8d3a803f0cbc21e801e816b1a2c32386490c061714031c0630d51021e03b85a913b6037c06a834c80af03241ec401f803e000402b82cb00be082c12082d510da22cc09f831900ea0a8c33c831b063a0c5c486868b02f6120447d88f5107e1eec3e387bd0f4a1b9439e89cf13b22d2434c8acd06160cc42e28105120207f405a8d451842172437d80870e3a047a082c481020902d603a82a30cf205ec24088fb107e11640fd81fd092602d209fc8b3121a21b40bd8abb09ce24040ea890904b604fc0e6821e83ab2aec273890109be12040bd831900ea0c6c18e8625121a142c1fc867911f623d441f8841159a0c2c114889109261a1c47c8d1d03aa24142f98a3b0c92153c13f822b1019))) (q (q (ReplayFast.packedGroup 6 0x23d4486866f0c9619b42e681cd0666041a09fc3550a822d743e987d10f9a101c3b787830ff60cdc1c9863102ce183c47b40b58596270c05d82cb0c4a02944e1830b115a2eec18488ed023e0fdc0328ade810f04fc05a809b010e0b5c09fc0b5013604fc43641f78cf614944d08ac0816b189405a41f585ee249a039c3b700e5077633e81dc806f11d401b402f84d600ba0f8c485047907be2398af883d3307c108407380e612e20f3c47b1939077624483f4806f15e401b416b8b3205aa0edc66f162107563378844838f19cc23c41c1868a14720dec6731085022635b80888373135c5b140598ce60162073c49101cd06b633f824283430cbc39441938546079a0bbc67d100105d621e83f282bf0e346bb41218bde178a086c3df06ed02d605a80a5020b002c0f08004816b041400580b4821719f44dd41058016222206fc6310c6a0f2c2054045808a03f403f40b58592045a052c00b138600ee182803a812705dc13a833681233504174821b0b7900ee01d800b058e242a01dc00b13860c1400589c3001626fc00588cf0122024c05282710d16002c00284f9130a242c4da82070b0a00ec34589bb130a217c4ab8271062e0c6418d831d124e0ccc14e867d020d027e185809e814f0b2444440938016024c4e180a580160c2c18482f9013f242c4768927023e16a2049c0930016270a049c00b137e155c689800b136a002c46785cd0c161a2c1388a068123002c44480878592242a005c2d5000a002c0308086805b1acc51084d10059021e005800500fb0b2c359807589a22c2400f40638606219a030c6b306060c0415c402d8d3a355c2f484bf0f660c1c3d7401f91a61a746ab85ed097e2d1a005c005003e0b5c0318087003e00b416b888b11a210f44b788df0b3a001403e8459070e19e400585250ad215bc30d82b705760c0c45782f300ea133c0c9400b887a237c2ce8b07055a219400286bd0c4a0cbc1808a4d07e21ca40fa806f0016072c03087e4810f00b45ea407d89f217e407389a4805b0c145ec801f005a0b2c002830b19022b3444885930d7a01f442087cf083a0a2c05a407d862e0c6403a82a3020900b60538101000a007c0168063893e0dd4048402d803e018c016407b9146238c0e4808718920a843da40638b3a001435e82cb10820c2c6408acd112201bc03b85f303961edc030c06106560cb413f80a500fd01861518b231a8232e420a8820805b0e240538005003e19e418582cb120e241447c88910af60c24241805511a6320401b8901092200b201bc355084a0df41c984a30efd00b6279884100ee027c15e832b065a11ac0c1827f00fe10dc1a5841d00d2027401487ff004b0b940a0401f800a10f419780250cea00dc46888651382018c03e82ad005a0c0447780930b1e14941f887290546037c00f8a450aa208c42ff85eb181a01ec335401f80c20d8c1b587e5003e19aa06fc32f055a1ca41f885250b1e19d4210838709ea2cec15d832b0ad6187c3f883b907862dfc5fc8c8481270c04477827110ca26244ad8863000a10f419789b711be16144b782f300ea0fc40858add0096037c049410b835e161406582710e661cd439b89ff13921f2c66c82b30cae196c14a86a914961b443078d2902ce306206fc4190f9d00b603e8063006e27044688025087a0cbc18b831900ea0a8c0168a4d07e22c8c27a897f0325033e0c78c10805b0c6403a82a3062e032c1388865000a10f419789b711be16144b78599093e29341f8833300c22c8c0c9840f0126012c5588477134a310c1c283b5005a0e72049c49f0b320e940498385069e269423b8bae80fb00dc5ea40718b0a120c1aa8c8715421cd2031c037196501065bf8b6d0ad500de11a80370081011e3978047150d00de345802504e200dc1f483ef17c2037c41485750b0a1d344bd83090c66149446e85c50a9e072418288fa806f0c1401b403b976e183c34c858504e2001427c881f1032206c3b7873d0f3a1f343a68337180218dc0b38177007601f41014037804a033c01b82f900ea0c2c33a800500e2163c29282cb159a224403b81090ad6180c03185c516fe072c06e87b680c71a2c031410985460aec082cd41013f2c8c0af407180e2173408140718d1609c42ab800509f20b2c47a883f120a16145db860f0d321614138881f10321dbc3e683371802059c0bb807112a6041201bc0cf004a0c6403a83170616001404f85c50b9a040c2c78b7f148a0b2c01b8841159a22444fa807701ba0d2204fc31900ea0a8c199831d06360c5c18582710212040c2c782cb10822b3444889f500ee2c8c6a08b470bfe2dfc5228bbf090e067c1a788f9070e1edc2418459013e162402a8b5d080e03245574109863201d41518333063a0c6c18b868b04e219d42ab800509f20b2c47a883f020f1a642c2881f1032041437287cd03a6300416181db01e21cb43988c6b00e2014408641058b0a207c40c881b0e7a1e743e6874d1826080c600863700a2041437b835b18d61b3c214844882070b2c482403b8076042c0848bf30209033e18280a78596259a012c00509f20cbc01288d110c6256c4c48865138226f4138857f0c160b2c16b8c7d121a222c03a80cb159a0c0c1f88103019e1f3c04081750ca6195408381d9014e059c19b82330ed60f2c5cf41078ab61f7c3eb876f0e7a273c19b82030216) (ReplayFast.packedGroup 6 0x23fc500800a820710f418081fc80af0794636810303ca25bc031805700aa07ec4d7817b05e60c0c49388af136e25bc2c381af03d621941568207062e0cb419589d300fe0984134827111de27040348175887a05d4357821b0ffd081e197843d0d7e2c8c35741fd89f61aba0dec4e7090a0df43ee81b70c060fe40de41fb8606132c457408f8d162f844bb882b02f6023a0f2c305020507565fd8aed08c500f6273803d03a906d624280550e2e1e046778a110725040e5ea810303ca0b2c0da41f984e2256455a89ec83cb0be4493830b00ae19e40f2848b085e01241658acd1122132c0f6832d057a324441841ed96462a9a0f2c67900c60c2c02b8387020a06c45ba817b09ce11ec165883f11ea23ec47c889103aa241c0f089090b2629ec55341e18b0e1734138840306e5075602a847b09ce05ec338868b0af60df43ee86110c2e06dc1fd8405039a2b1c50980f503cd073636e84e0837b1a14343863f0c8e09fc116880c836f1424644839483630c2c16581a1899622420c6c48b02fb10bc01fcd3918f100f601e803f037905ae242847d133504161658900817b08040eb86d280af0cbc02b809b001627a202bc2d502d6018c082864d0c9e0b2c47f883f11ea23ec482890d11f222cc481805509060d542c3817b0b5e248c3d1879f0f3a0fec37289d10f7e33bc02b84950a822ccc05e8c8a82d7059c35e81050cde0b2c50087ef120d059e07e815d80722e3a082c00b01fb0b2c47f40a7811226fa031c10500c603f4053890b01360cbc44484c900bd04fe246890a8217182c2be8558820b018c08289c282130a4c4934105814e03a207ec063014e242c4cb8039137e03f443789c281fb029c03180e9860a242a031c2d700c5037e24b84a11402017a031c0a710da357c445809b001621f426b8062819f1af450740b58a2227d2053c2cb014d029603282b4813313542628bf8810f19e4085408181ba019201cc0390102105a01cc07112160b54038890b001619bc4838a010c9a20fc47d88f5014a021c312825b116600e4481817b09021a844f68c3b11f21d9c3b4876b0eda124c5bc8385139e1f2c38b87370e9a1f0c04c8904807301c4485807d007102961f3808180e202d404d890b05aa021c05a809b00e200e4040889112161344481817b0cde241c50080a50c4a096c45986a1066e23e43b3849316f21f2c12b8905057a0f940be88d2816b02040828038814b020401c8071010e189418b80a5013619bc500890b1122241c0be82a305d20bac26884bb12060b54350816b11f1029618b808100e20014005890b115a2aac151809081030204038830305aa242a040c0710072045c005809b11660204183801f92061acc00f40a38b82066c298407180e20b2c106409980ae0f54599858517921e3c39680990a82319c2a240998b0a0d3c1d1839d00960fe45f580ce8103021c240864f04e203145c189210f461a8c0c6407184e200e40438625065e0b2c038864f0cde19c45dd89bb010202644d686c915f627b44b68767070a273c3e58b83115a07b447683e5136a10ac0f28b3d098e2aa4051409980721344038808700720b2c5dd866f1376020404c8bbd124d028e56088b481330a6c13886250145020603882cb0cde26ec5dd829b0072021c312843d065e0c5c18c892701d21b2456b805280e30b2c0388927000a020401c407180e20b2c05a8005053609c401c80870c4a0264051c0e903c20cac33e813302de0cdc3b48717188e25b41c2848f188613cc3fa80a30d3a13342878955162a14ac2df82c0814728e42dd89550c0231cc2b98220813300e416580b5000a268c0f0808702de09c419b8767139e031461e4071800a0b2c01c8071124e020617b81e080e30b2c4dd8861016a001401c808701461164052832d065601fc03881e110c20a6c099816f01322e8434e84df099a12fc28981ad12aa04c45608d4b0782278401a82b480e3020401c898512ae217c27c89b503c215fc305808704e205bc03883370eca1dac0ea874d06fe1dc406f40a380720b2c4dd80b5000a268c0f0808708ee15fc138816f018a0cdc0518ba10eca116c0ea40e98cfa0a6c080843d01fa149426881f716ae0ad421b843501d2338453040fd913e07844da898512ae217c33e813300e225b41c2848f188613cc09880fd02ba2c52038c0c50b0a120c1aa8c4700e21c3c0d181b1139e1f2c2238cd7084e303a04bc0b3012d02d618c80b5124d041e006801717dd02d618b8005014b0b2c01c84d1115a133425f830712aa2c8c47640998bfa011e18388ec80731894052809b016a242c0da80b5034202d431280a50136021c486830b112209c40f58a010cde241c485866d020210f418488d30072163c0238525084223e41bd84830d42162402a8903021215ac30180990c6217145bf8a45033e0d3c6c18b3f072502663a68806807302d431280a5013624341858891020e0c244698077140219bc4838841121610f448285cd027e30ec47c8493070a310c3db87cf00b60e9451683a30832026401a8038827f161404382710ce219bc326848300aa04fa083c625014a026c05a82a3010e2434185889103d628043378907121619c418b8107120a163c02388f90d42240c18488d300ee2c8c0848d41036e2d1c07d86510f6d041e18d831d0c4a029418b808704e2026c05a883f11f6)) (q (ReplayFast.packedGroup 6 0x139c33c8053177225aa029c17b04e22e844f689690eca163c2928569008327fc5a6402597720094484853306020c0c0b14025805a023c029802509ae2e42012c2710b12015404789d3066e067c0d387690ed61c5c39b874d022a01040618679054600942fe887b104618aa01ec01f003600f403140b585e623e2049c2f3120501d600088fe80af0bcc029404985e6242201ec03d0596012435880570d621a742f283030c55015e6ab869d0bca130c5a34049807a0b2c264808f09ae0124011c02311f10126024804f80ea2422024ca0102be012446488bf117222cc46288c709ce05ec201874b0fb2099c02787bb0f8e1ef43d289ff0ede1f2c0ab86ad066e024c32986550c52150c22f81a50da5012626b804880a7240448184e702f62832024c05504e2057c5c8833713a61da43b687170f86045415889011a46240a01ec2cb1402002c02b88fe803f0b54031801b0632249c00f803d0596007401fc42f091619dc151866b0a4a132401f401d803a026c33788ff120e00e400c8908807b018c00d8319124e0c5c00f82cb1402007401e86790546135c26480490b3a1ac461385ef1442134c2618453089a15542a68823032e25e2024c387062e02d403a8d550046151c45480c3193100f633c82a30992240c01e8c2709a6130c2268823168d00f61c380b511d10076005832f11fe00043598a210039007e16a801e804b0614472401f8596007c47c809b001600f200fc01f059619dc18b8053091610bc02484c9013e1ac426b8b91066202f41818025111a15c4455848503e201546b08c83155d02f6217848b1166240c0828909112206346b0840319320dec09a81b50f7d027e245842f099219dc34482a3031a19ac2b1838881231ac403ac3031155014e197805301360184000405391fe0a8c01c89090d62301c03a805280af0cbc00084d10245007e18b833106660b2c500800b003e23e401ec9610606135c44d401f9402002c01d832f003e018400084d7065e2804030800106061a04012888f111a139c69a81f11155007e080803b1166241448088d30cf20a8c02a858708fa34d41758909015e0b0c0e982030e761f0c559801e80770c0418388ff09ae2242012c4c91149008e181889a8037006c4e1802305f20c14184809e8047009400d89c30176006c4e188cf0612008c18588ad060a242c08f803787ee2ea2011c01b00c6270c4da8023135a0c24476896d090a05ec4c2895713462eec273803d061600140f089bb115a265c4df83a909aa13144aa402380360494011802580360b1c09f40238036270c074801b13860c2401180250076265a012c30911da218401c830b006e26fc456811f065a0cac1fb827f030601fc0328069004a214a011c01b0046233a01dc8ed05460c2c456808101c500de1518309061623b404888ac8047006c4b689c3136a008c4cb830b099622b2011c2a31776268c4e1886100c600ec583890b06160c24456811f11da008c4dd83a9006e0cb4195827f00fe060c03480811656050201bcd410b79008e02a803680370b5400d802300ae234405e80d10cee0a8c089852502422664217866a8243002c04d8bd4822728c4005899901cf122c01f40bd80c6006c0118057017a034663e8926817b289c0058999135e2694273838712de12140bd80bd137a14942c78675135e0cbc06882a301ce044c52289f10241044e227866a81cf270405a8317141902f64d284e7144e25bc02a848502f6218c4ad898906fa160468f81b70fba27041fc83fb080a180c30886170b3a19e415182cb121a039c3d4870d0e6633bc089804f056202f2073c17b062e2b1c25784e102421eb432186e50e7a09845d640238036008c4cc82cb121a0cbc03dc4cb07e1008e01c800b1382039c513401b85aa057403d805700c6006c01180ba820b23e42428902804719e41518023085e00fc292866a807f10bc1c4803e80470cbc1c380d10046059a068c2a30cf2163c2928a1b0ad21b1c31c861b148a27c44b94023860a008a047c16b03622592011c8770d162dd40bd81b1011e034408282cb09ce055c47a88f9120e20b4415805506fa16040e386e50f06079c1c98ad903b2075c55f80230da506c60b5847b12c5034618d831d16ea05ec43b808f020a139c0ea82cb11ea23e4483805501a1006e0ae807b00ae018c00d80ba82cf0c145ec40d189ce0df42c081cd036e1f741fd84051941006e182801a814314842ac401b8cf2122c1c384710d1606c42c7852502ee15a4301801b16ea05ec1658a011202139c64a401b8546122c238843d0d1606f45ba817b02ce0b2c41f88fb11f222cc480805509ce314c416882b0dca1f0c67781130a1202dc05080f1080a2e7438180d10036244c3db41bd96ea041434584e718a6285c51241b1891606c41658b75108223e447488b31202241c0bd80550b0206f456641b18616059e165889082bb0c140ae40b58a4a163c33c80b4808309c4292858f0cea01542c48c870406067c0e9804082bb06c403d411989be31e203dc32f02ce01ec07ec09b000101ee16a816700ae018c05d80fd001619c4337864f02ba0c2c2ce8b75090205ec18482cb03f601ec47c8119159a224429285f300ee1e8452281cb069e1edc22183f70f4602dc3728a9880f701ec48041fb8596241a0b3c057060a19e40fd80cf02cd07ee24882cb03cb) (ReplayFast.packedGroup 6 0x2016c0030016000433c8061059601f4016803b00c609c44f6876d0f8605ec020804388f627e2020c00b00020b2c26b86808077000400d800b059601d2016c003005a1664000806302020c5c18c892700760d9c53e8071148900ee031800300360004165800b0cf2018408083170632249c26b804105460bac05782c303a62e44174804f0d0200ec4828303114d00ee500843d0076052c2c2847b09ce0754138831b063a0c0c47d88f50086304c10181ff00a2068c5ce86d30da202e42168c928087139c39d87370f861fec021402d8036000c00580010cf2018403182cb02020e2c016805300f600f601e88b280f7344c21e807500f601f6484830303e501ee5008003071a018c13889ed0eca1d9c3b4876b0f4a27fc3e587370e9a0fb403d847b14f2055c1a181bb13621a44609834080f70fb44a6899f120226745b081af18262f241a0407592060c0c26b88a480a7018c08083170632249c15182eb015e0662021cbc9138a077a016c49b0b42010a000c01b0016000c197800109260b2c0168074803b1ac465b400180360b2c000401b80a6002e001832f003a124c00d82cb121a026c0058999085e24a418186bf07e2023c03b8369057a01f43f2401b80060074249801b059601ec217830519020c2c566889100ee0da40f687b7057a01f606b8a6680f7000c2498063065e01d401c800b1aba026c33785a51082240c483817b090232041858acd070a310c44880770f6e2a141d1805b0f9d006e165807d05960c1400d401d80060cbc165801d000201ec48682f3124e0c0c0488557158a1b1c312810281230cbc165807b121a1afc00e89af11a2018c00089a505e6249c1f8830309ce05ec43289bd011e0c5c196832b174201fc4e08069051605d2047cb23137101ee03182cb003a0004500868b060a32041858acd1202240c448847b09ce05ec0f683171929010e1b383a3073a0254021802b0052316a00ec01d05960cbc047807b1219023e00e82cb00fb0c1418581a080e30a8c69f82eb05d202bc0ca82310326088200ec2cb00360c1400e40618d622dc2000c32f140200040f240258b32077200ec999144e002a00dc00300c6040447f8039001624243378a01120e0b543f640038036009421e801d000600fe499890a804b0074001890b0136006c19789970047000400fc039014d000e163801f087a007400d869707060cbc00d801d000600fc00f843d004623b40fa829d0986051426b85ed04361a7417787f50d9202a41d483891551008e34b83070705007e00e803f0036000c4b680630202265c2568039000a26fc326864f0cde26ec14d801f136a17bc0fb8abc803f0a6c4678055135a12140bd858706aa2734372873d153202dc5fb804d033e0194102826911d9000e00e801f124e2b4400f8927003a2eec00d8697004626b40018024803f007c00e896d00c6268c23e8bbb00361a5c01f89ad000605ec2738997028a0e0c28287c70ede011c1818337060e242c13088ed039202fa023c3171646011a01fc01d0036008c39c890a8047007400d8089137e01c401f401f803a008c4d68bbb0006007c48589330035008e00e801f0046242a01fc4c9132d008e00e87390035007e163801d1776006c34b801f087a008c47e890a8047007400d8bbb003e10f434b8023124e009617b8382804700744678023135a006c031817b134625b423e8bbb003e139c01289bf020212ac4da858700aa00fc03088ed0bee05141d484e7136a25b4467858700aa11f443089bb0b560df43ee81b70c060fe43218b23065a09fa030c2690356274a01fc29d003a233c031817b134625b423e84e700aa21840808317113e02bc01f867d11320b0c53781d317ee067c1008b8b0e7500fe00e88cf00c605ec273896d08fa26ec0cc837d0cc606d4111402580c605ec00e88cf12da32640f887d9016e242c3e38bf70e7a247a011c01b003a2eec264801f803a006c4cb8039014e001200ec2d500360094011801d003e230c165803f04b9007e00582cb013622ca00ec023004a007c00d8063003a122c16584c9007e05f4493837b016a19dc613804903f2024a00ec02300360b2c00e402d807201f400540238036008c016832f059622cc04d8001007b0c0c26b888c805b0b2c459809b0059008e012801b0046018401e848b10ea039a01ec2cb00c2008c00d803d00c501d647f809b00e900f601e86b11a6a1a742f2808f0016026c4828903180e29c4448408f837223841838b2480fb026c3378c0a807b23e44b0809b0015008e0318025003e006c0308023124e0b2c024803d016a135c03e4023859600f404f84d7004601f4048890880fb2e4413883370eda1f0c020848503f21f641bd81188083151c481403d9ac200f40208055007209c44c888511292263c4f6817b090a100c55b876b13a6283411983530a7e1d3427584e314e6294a030c01b00a7018403e40418776242201ec961007225aa012c01f0036018c01e8025124e010401282cb04b9010616580411772014a02bc4530f11014e047804900ae02d2020c2cb004a1324500800b1761009601288bd118a19c423e800b1186014c463817b0cf20a8c0208c2709a6130c226882317ad010646288c709ce22f41c388cd1aaa1f642c785250ad201043dd40538ce200b600584c9118500961c382cb003a00b4012896312ca)))) (q (q (ReplayFast.packedGroup 6 0x14e07983808083023c46b403f8ce21e944ff82de807b18340ec855e806f00dc3598052806f00dc2c785a1007900de014862500820b5445b807b0cf200f42928037007e0e1c0cf8b7280f71acc05240418082149c0a6404194c617a40a6403f925e00fc4388055127200a42c48679007a149401b8937070e01042b7873d16b500f649c892f005224f41c48d1f02fa24da01bc48b085e00a43128677006e24ec50d85250b1e05f4363866b13160dc434d854c806f00fc438892f00aa24e42428557005211640c6837b15121e1c3c087590dca1cf43df807b10e201542c48485108e24c44958cd9007a0994139803719860444030894280df17fc2f58b428093069c0ff402980fa00a201acd1f125d00a603d82d5116e0954024803507e200a4343806e80530b5c4388029127e2124053859d0b4a24ec4978b07126a020421887cf00d20222040c85508ae0ee41e1810d0101023e2f6832080df01ec04980a700de24dc248848b01f901be03e8255125201241f88077125e029c49f8849011e128424c8871126a2c1c49d806f039603743e2408f80fa0954494804907e20ab4053893f01be116403b808f094d024e053849b093e03f2014c02900f502463df8042805301f449f8029125e024c04880fc812700a4497893f0cf22442048c67916e100d603e8255125100a601482cb012a0b5c1658029126a21c401a893b11e62c1c0a14029859623cc014807d04aa24a41f8804901ae327a024c07d04aa1afa01ac93f006a24d424c8679019d00d616a82cb11e610f449f859d071a00a416b80ed01d6004c01a83dd0a4a073c2f984cf000900d649f807d0b3a212412a86bf125217cc0248cb9083a1f3a014c93f006600d405080291276024416586bf11e500a603d893f005200d404f8939014624bc05080330d7e0fc406d80e110e224d458388b701260a142f384c10019029e03e80a58cf21a22051c49f0145028616580a081471694630409f8596027c4a180a191e601f412a409f8d2e026449a80e501c20fc44794099859610f427c809581fa23ca048c59d163101f603e8d03127e02446824093844a288c1d340918d62235416588f301fa0fc403b808f81321f1403584c501131354040c849168605542f38249047501f6165893f11e61ac435f403f85ba00fa03dc2cb11e501d630280a080e320f410a832680cb235c6018ba480c71acc07e40618196030c49a84d71129017e35481510d4d014e34e8d57098617a45a1404f8d66017a026cd1f126d012605480ab1a65011e32d8834804709ac01140418f8e147c497403f80be026c479403d835e081201dc1c513c100e669e895e806f30c40644031884628ca016c6990ca620d2013c18f040607643694025878a005408340238b0a06ac0ff401f828e067200ec98711d9006e2df8c7280170f7c0184005988a153a001c005087a002c000800300360d9c00e88ed007e07244f08144803b00040058005060e0eca00dc00b000a10f434b8001070600044da801b022e00044d6806302de04cc00580050536007418382c7119e007c261814503ea23b414d89ad0752054c10d89bb0fea146c2bd80d9086606b422b82b513460d3c0cf80430f0a1ef200fc001001623b4031816f000a261442f8957000611c424489a31776139c17b8927028a115402185b10752011c15a87bb0f8e1ef44dd8c95033e1e944ff876f0e7a1f2c28d857b0caa1a4c3568173185e150c2a2845f079e2ed200ec00b000a000419786c9060e23b469781448037002c2648005800600044cb8039137e006c2cf800b0bde007c45684d1000a026c3378bbb121626ec00e838501aa2aa200fc0030002265c01c89bf0036167c00585ef00c6007c4d680050902193c04d866f1776009448589bb09be00741c2846e803700044cb8039137e002c001801b115a0224002866f177626ec66581908037008c0008997007226fc001806302de031400f89ad000a1204327801b1012111200fc001132e007c005401b8cde2eec00d89ba804711c40008997007226fc005800300c60404011890b004e022400284a90c9e19bc4dd8595070a332c0bb8a09011226b40bd829b060e2e0c01288ed0f46137c2fb876f08de0cdc3ed80a500ca09841bc40238002265c005832f0136008a013c00b08e200044cb8039137e000c0318101011226b400284a90c9e19bc35189bb19962824012c0c51241002e00089c301d2002c00089c3061622b414d802511da038c03282f90132249a012c00102b100760138ac118ca1f6a005c001132e270c0058005017600045dd830512160c24185811f006e22b2005c0011386002c074401b870a310c2ca8177073a0e943ed836519d5002e00089c300020c2c18480bb115a23b414d811f01020ad2000c2d5000200b42178003001619dc24d801b004a007416588b3007a16845ac817d1852134c261869b193600ec5eb403d807a105a00ec001005a10bc33b80030936006c0058063020200742d08b5902fa30a416584d30986135c34d8c9b109a00ee4c58822803b018c00d8003001600b400e8001085e19dc24d803b059601d401e89270d2a012413889ed0eca27fc1798d6c807b10bc151866b09ae0a8c01e85310026066c26187f4807b0a8c1e185c10fea0bbc054804c80770c5c18c8927054619ac05182e8805b0b2c016800b007a) (q (ReplayFast.packedGroup 6 0x8620c7c18f07e107f6001892f1a3e07f2108c301061a08441184213831e08c20f1c1e304262cda11cc26b0baa2bda0bbc177046309b445641f5842e0aa40fa8231047106f62ef81bd0fd509b600182d1112904562428711022909a634589f684cf32f42718d4703a900e61318038810306fc04042638c4a01ca000c2cb000109862c08cb082d31b440b481b6843314bc10c85c28113022461e425d8b422a3a12dcac918aa2afa125c24b0a9d06a651081a884b30cf40d4406d80da06a209fc13f0351095e69281a884ab29240d441f983f206a2129ca2f0351054e0a981a88027004c0d4415982b206a2112cd2f0351001e00381a88207040c0d4406f80de06a2032c22500c900ee01d81a884a334cc0d4401b844a006a127c2250d7d092e2a581a8825f08940974249844a31ca0a3c147035105560aa81a8826b04d40d44247964e06a2122cb230351090e52c81a880d301a40d4406780ce06a2117c22f0351084e10981a88437086c0d44219843206a2120c5eb035101ae03581a8842f085c0d4423f850206a211dc23b035108f62ff81a8847308e40d44237847e06a211ac5f7035108ce2fe81a88387070c0d441cb839606a2118c287035101ce1688072842b08540d441c589ce071210fc2370351022e20486350116141a0eec1f311fd020604081a883b70d9448c41d184d632b20e6c00310e20b4444441bb8be606a2046c57f0c16100c20483ff0f4a27544ff821f01aa076c35686a703b2194c32a869103ba15640dd808d18ed03562bf860b080610241ff84e709d607342908b5518be00f203bc003127501ce001802880db0a240368a9100e6074406a8ae280e70a24548806d00ee1f6c0198073028108b60cb819183222552115c2d9111106fe0df81a88453005c00680150691030623b80c083fb19dc0fe420d80060b444a141ef8356161c13584030419071650581ee823307140d440d38232048c0cd408d89d2034a042c08d0109089e000890a839f148c0e740f981f206a2111c171018a2b2c62a810e84430a240d4413f8cd210d421b82e9166204fc10d86510019087e2718cbe843b0b3c4a0421189ae265c26b8bb2841b17444a38b508417067c54e420785fe1d820ccc087014a19aa0b0c1610331073e0eb8a46812317342c489c90f96276466c8c0119a22f3c04881ce840b032407541a991da0b440d44203814a170a0ffc8cf00060b344a041fd800624da0fdc4e703b5062e0c589be823f10cc08f41f9850e019c11f41f78902032c4ee86570e7e2b5204ac481019606bc2e6802d012a27720fac11705d107ce001893505b6265a0f8c003126907b6168899683cf05ac54d41e582f605d4344405791e6079402b85fd061a235a0f2c8f300ae17a4189889480af015c031869c80af00dc34380570299000600082d111e5078616b887082cf000c4a0402782ce009a0efc167139507760b38cc48383059c0e041d582ce0c8a0e7c16718f507360b386fe82ff059c0bf41c982ce2f720e3c167174d06f60b383b08377059c3c741b982ce1e320dbc1670dad06d653b899683630b1448540638d6a018a0d4c00311ad069605b80a314c500b62e6802c807b15fc01e410b8cde042a0d1c4f90959068627c84a8833b13e426e419b89f2136a0ccc4f909ed01c62608070832f12fc03841958a2a01c20c9c4cf00e106462668070831f132c038418d89a201c20c5c6c300e106262648070830b1adc03841838d8201c20bec49100e105ee24c807082ef062c03841758d6601c20b9c6bb00e105be2fd80e682d7127c0384167930a000c168893082c70134497401f803e33ea0afc6030ec1057623e891a82b30a0c13d807e82af028c3354153817e033c4f8801280e301c44d64151822e0baa024c26b009101c600188ba8027004c10b80770fe9001e00380708297001c62e4147800e321209fc00717dd04ee0038816826b001c4054125800e0d32091c007077d048600383c0823f001c1a54119800e0ed208bc007065101fe003807e8227028c064855080e7001c1eb83e100d6049c4058b27047e062410a82e700e601fa049c0c3191d006600c8092821b155c0cc410782ee024a082c13b0125040e1d4809281fb297c04940f394ea024a075ca45012503a6562809281cf2efc04940e59836024a071cb390125037e543809281bb28f404940db870a024a06cc61d012503462b38092819f14b404940c98b1e024a05fc675012502f62cb80928177166c04940b98b32024a05bc591012502d62ca8092815f15b404940ab8ade024a054c5650125029e2ab8620814b14ac04940a38a4a024a050c557071500462ab8388801f155c2d640078022001c00780a105a22182050c0030f8902160428394813f0c9415182e8805b20743e8802c812b1b8456a4071907a01c410a81390475024e4dd800310b902463468698811f09ac0d4402b80560272044c79d0121013e35a804e8103152c60a407d8d721a72011c5d10b0a09ac438809b108e24ac0408b930f921f4c3e689ff0eb21cf43fd8cd905f6008c0d4807d0cae0a54367872d0ba216140178bc50ec101f62e8858501022e4c3e981a710e21d64112807d0d7d020611289410d7e146c49e85190ba216141358871034e02043aa86df0e9a2d44011892f03a62dac52a40818cb621c40d3807d80c20aca03dc0291281) (ReplayFast.packedGroup 6 0x8409b404d804e0ae40f8404b8052182c3fc87350fae06bc04d851b005215dc01381f11256211c2ac855b06f6075c0ec804d05ae171c2e788710186014c31a8add18262d441fc804b00a224bc24d839f069e15143e989d10eb2336415986d103be062432b865d036e047427284b080a70b5c4388029009a173c2e387bd1256211c31689ef02ea05c46a88506809b0b5c43880c300521fe441281af013615dc4238b990fa61d6417e82b30cae1d8201ec16108d5009e16588f301c6250c18880c7004e24bc04c803d0cc2014c49d81e702d61684294804d0142015c092836b032a0e7202bc04d126e00a416580c701c6250c01e860b0cce0b5c34588f3013621c406582ff121e04a417583170d5220944e78c3c809b009c49780e31286026401e86610d16031c014860b02d6199428c82d5116e15fc16588f30136013407d81ad08d6137c1bd8bdb0d4d013616588f301c6093c013892f00a624ec01e8529024a0dac04c85a1039601c2013c1e109060b5445b8055059623cc06580e3128600f428c80c7013600a4495884719ca009c08a8179080615fc13e860b0d1628642e985c91aa22d5465781d913fa1fda013c2cb1846120c16a88b700aa23cc06580c7071a004401e86650cc2146404d80291256211c305868b004e24dc0be846b08ca03c426f8111192e1a9a013c60b00be120c02a857f06fa042c130891d0182039c1ab8026807b014c49d82cb00ae029c497805312760b5c4388483059623cc0658943020a00f2013cae1004d00f602682d710e20b5445b80a7125e015424182cb11e6032c387811101e22a64412877f0f4e1f5c4a180c7002200a42bf809b1256211c037893706fa057402c8075007a0214041406f82fa119c3058268809b19e44a180c7014e0044497802905aa22dc2bf805312760b2c479847f08060c3c02682d710e2032c02a82ff121e040c03781050e1e1dfc3de8111072e140c078834f09be15343438466820b273c66d820b1955017e082870d13fe017a082c48300aa30b454c40e784ca09cc0ea817f16c2325c54c40a7859623cc053824f01c7014c145893a814f014c49d82cb11e60a2405382cb125223ca053c05312761684063826301ce0aac33c89d700de038c10d866b0b8602cc178825f014d039e16588f301ce014c49d81050b421f140df854f04663392073c053127604142d0815f01ce04ac09d82ef042e1f120afc05312761684155812904a2038c33c89d681c701bc5498b42818f014c49d80c9059623cc05f828919ca24a412780a3087a0a8c071815f00de031c102415f896a213a071c0a3019202fc07180e702560bbc10b87c5020b072c12e40e780de092c07c87c481c7028c4eb812900de094407340c787b6001204bc12904a1018e335809705d5014e0f082cb11e6014c01485cd128610f403189ee80a70b2c47982d5116e2c1c49780cb035e00a421e80531286018c0828b99106a038c32d80c7126d041606587d30fa21d643708ad30902010406ec30d0319014e16a88b700520b2c4798697019606bc2c2892b108e06741ae835b01ba24dc23b805319b20acc17f86570cb60a54407824f106a1d043e487d10f9a1b843fd8bcd03be1824107405388ee2c1c06581af0b0a026c3a787570eaa1e9437089d1179a2e6441a81c900a6070206ec19d069e0b2c16a867911e622dc583892f005202540b580cb035e161406e8b99106a02e406d85190cb60e8c05582b30096205206ec459033a0d7416582d5116e00a447981af012a2c1c49780cb013624ac42387c90fa61f344ea89ff0eb21fec66c82b305fe195c14a86d90efa0dfc06e8585122e19940af8104833b0b2c16a88b70052161447981af019633443e987d10eb21b84159865d089103764ff867902d616140ce868314b61d8406d80dd0c060afc057419d8cf205ac52d80e280e31554038806e82170df45158b7b021504ce099819c826304cc0984141828208c20c6c18d0461064e0c9823080e301c41184181830208c2034c069046101ae0358230827b04f411840e181c208c20c3c18704610ae626b823081af035c11842b789aa08c215ac4d9046104ae0958230824f049c1184139827208c2094c12904610236337808c81ab19bc06a41c588e60712111c4810445054e154815280cb000c03242618ce609820fac1bf03e907462c281d0839f19bc0e7424b837e092a158c4811595078e0df81e280270aa4009419985460662030c00300c109062938240855f000c68042ad84c6337a150c2d103e10a7e2f488da853b25b4131896a853701cc44442998b8a176434e89c28407086c1014103886a213a036c21d1111001e17f830f000e040c4934007936a06bc0f582ff061e0c440fb8927044208c42e2800700da20444aa4297858a089a147ca4f044d039e0738b4285170004144c2ad00ad024e444848101250a1e1138285861e270a10ec003043909fe0018941058a09fa141c00317850a0649f8589125d0906120825484ff0c3c113427b85fe089a13bc4c7046109d6262823081f30dac07c4271818a030c47f4185832e061211cc30d044d064616781cc830b061469e8190843f0bf4113419184c606420e1c92f128608e449f415982b2070c10f426f885e122469841db873a0e940ed8cea84db000c16b821c8083065c020869c809f026c0274219814e))) (q (q (ReplayFast.packedGroup 6 0x16400b8039058a089c04a89bf003e0a5c01c80590af608744448007002d007e3128017043a2224240885f12ae0164345843d000600e404d82ff035e06d45838baf00f207dc655835b06ba14d42e5870f0e6a2094030801f04ce351c61781b909ce2e8c003401780e2017c02382d7002d011e10e80178006010416880510006010400b8177005e22240ff8067064a0b141138a690196011c0398259137d011e34580390b9a1a6440f88190eb21f3402382b280cf249c028807504f5014600b806700a1005e00b807500ef0c44113401780060104017801705a2270c19282450459005e00b807585960a0a038c04504260b14038822680e7060c0c5407186220b44037c189138501ae582803d807a1192030c4810d1601e4655870f0f7a209400f81e880b3000c02c804080a70ad4029402f80060104162823900060104168827f005e0184033c18d041901860178051831a270a017c00300820b14001804105a2089c017843d0422270a017c00300820b140288061005e013e0018064805f013c0808039044e06cc00180410ba2255c42f8997036a120401781ff04d62ebc1ae835b00ce0acc66c80190522196c14a832505d620d408d87c90f9a1bf43fd8bc903bd019e0d985d10eae1d5437086df13a21d345e68049180207440e4824d1a9900be01c804f005e07fa030c00300c20196168804080c300e4027858503fd014613681cc809f000c03d82c5044e0c34113830f009d00864df8021132d013e039800300f6014402789be80bf0a844cb404f8d72013a02dc13905d9016616881fe80af2d2404581690a09014e13b876280a3270c13189c0809f1a7413b82ac809b0b444e14045800601060098940805701a40a0812b0252066c123802b042e034a01cc07705a226d201ac151024e01fa016c12705d500ae03383e107ae00ac11b4027839608f40fc402380b6104c04e4019924e0bec113400d80fa08d400c802301b600341e18087059e0b14013809f025a04bc12480ff05460c941614027802e09da011c087001a0f0c35c869d046a09dc0118249013e0b1400b4023801a006435c8c8d004202d434e80af0c76076c23880ab019e036425984b504ee098c0c282cf039a06840b8846f01fa048c078804500b60b141d08271069e043c38789cf0896265a00bc21f124d003600b800d003202d435c8d3d004e005200bc6b91a7a355c00b400d80321ae405a80231a7a0034013c4110bea0ad43248221058a08e2011c2630fb5006600c80218d7200e200cc01904c607fa00cc02300420064131802703ba09dc01680c50456089a016c1dd030a1ae413189b504a606ac14c8a36804f098c4da8027132d00a60958a8280431ae469e8020804f2c1c0c8402184c600844aa86b903e6098c00c81850c4a17d41eb82b5004626d401388cf05b229c414d4027817a0a32011c62505390086312829d044e098c4cb8263003226d4131895506aa061435c85f5056a2a8c06687a30f3e1d644e8802104420f5c1f18649046e15d40cf86ca80430c3415a4013806a24bc0208013059623cc01180211286009c0f88029031e3394494824f009a115c13a8153056e19a4217811f1686055417782e9126e0904035815b1276056445b81af005a1f0c28f404d80420b2c479892919ca009c0f880e101ae1f1415b8275027a352c5a1403580260b2c4798021004e07c4131803501d1010602082cb11e6008401381f107b62d0c67282748083004c05f802703e20294020837108a2341c3354041804e07c4009834f08a2066449d890f0042250c34782cb11e600a4104814280270b2c4798021004e07c46728929049e004c06b80e1006e1f12009c021059623cc127892919ca010449d8023004e07c4014804d04ea004c15b8b4280270904009811f160501363318d3103fa084a01bc2a9006d010616a80290042250c2e68577059623cc04d8847116e2e643e487cd13fe1fec345860b040d00de10b801302560bba01ac915031d008e0a18001004e07c424e8871093624bc02a80290042250c01b893b0b9a00d4011817b0806122c1c38847035e024439a87f9040218bc0e986030d0e02ba01bc2d5116e013402080370f89013601381f10916126c1c380230192041a020c023004e07c424e8871093624bc0bd80210052098c1b881130596072c47981c3125a019201bc023017e009c0f880a308660a9c3354035804e07c424d82630502050a011c02703e205ec24589370052126c01a4021804e07c40148023006e008424d848b02c5008601182cb11e6009c01081f0806f009c0f882cb11e6008c0bd8021806e008449d4023804e07c405f804103ca050c01182cb11e6009c0f882790571008e145893b059623cc014804d009e008c151802703e20ae4261814d033209141288433065a04c2027c02703e224bc07482cb009e23ca026c041017e0b2c479802703e20134438849d009e1a22026c029059623cc013804d03e1012e061804a80830a2c49d802703e200a405d80b9116e24bc16b8871008207bc0c4404180a205d40204051817224bc05d88b7004e07c416b8871059623cc014804d85720184025c17104b500860a1802703e206bc28d80290aee211c026804b0e3e27243e58279106a34842a289ef0b9e05d426984c316860b5c43880c319b205c4159825b05220a54128835f0236) (ReplayFast.packedGroup 6 0x1e4e18227061e0b3c4df804d001a270c113843d06220bfc4938031064a00a4122800712a900364cb82cf001a000c444822712da07fc0178020801b265c1138285044e270c18880371385000e16882cf0005002634e827700c9000e00180590019000e16280130006005c4d18889044e00244cb40178002000c009801b10be255c4d18889044e07fc4cb89bf169e139c0da8425002e069c6a98cab0f321ef40468502802f000400d89bf0c16109400f89270d2a2e346a940038026116433f81cd044e07fc4cb81b503d6000c00d89bf002e00040b8848112ae217c04683ff0e1a1e643dd802301262d243b98c310e0a03da00bc001044603c400b827880070004240822703fe255c42f801b137e182c2bf8003034e09ac65587d70e6a1ef43fc81cf0092023c31a81d9011a03543cc805680070004006801b0cfe026413b82b51412000c053801d054a04840508218803b19fc528401b801a1ae403f4013801a0cbc009801b137e217c4d18889044e07fc15c81710186010c000857f08f6139c30587bb0f8e27fc0fd803f0dca29e462981d901ea05b434a81d48037010421780a30cfe122426184d300d6000c114866b00d200cc4c5401380820034030804709a6016c2618012801b0b444e182c500ee0b44162800d1386089c1878227002b293c192802a801b0b3c162800d051e270a006c287001a10f41928029048a00744aa8031000d00364cb82c50019004e3308002801b270c1138013061e0032009c30f00820adc13a801d12aa0144054812100be025c527400d808209d403640038cce014401240018002000c1688000801305c40e2400182ce0b14000823900110006000818d002900060b382cf0002265c4448481044e07fc0da8009002a00344df81a7002625b4013801999561cd2009c00900320a8c00d4009802a002402781668013059c1678015001a26fc0ff8001132e22240048013129e25b2004c001132e22242408227036a005404c8009003e04240164009941200044cb8481001a26fc0ff896d001216242018055013601a41a78924805b01ec039807500b6067c1a789e30565005611389c3061e059c11389c3002a0c945274015844e270c18889c3044e0054527802b805209140c98954802b059c167822702ce270c17f8927064a091415181ff002a25b44448055000206d44cb847f010e01ec1888029003a2554055870f0e6a044407882c303a60f6c02d80530aea25f2003c3250546090c541802d006a04a409a802b000e03b200ac9c3044e00540b382ff124e006e192807b010e19ac0398001013e018c07980710036022200ac2a3149d004e03e8073010e000403d8099009e01e4053804b0296020a004c2b504ee026401c8095010e000400482a7002a01740418069016202cc056833906760504068801280bf0a9c04d805280b305cc0cb80670d39013e0b98094809712d40994039800201ec03c83db0009004e11780a48003000416b8167059e00060278001039a07fc0b38013058a00344b68227137e00be34b806f00960ae2000c00113860c3c4e18001010e01ec017801d0072293a017c167010e01ec04882a5005e022c08f866a805f293c03d805300be016404882a5010e00e40178954806f00dc52740138102130c03340038006004a013c1a71949000600081b10089001e01380068157041400340a98482001a053c0f9000d029614f8006814709bc00340a183c6001a01dc03b000d027608c80068137051c00340998466001a04ac1a9000d007600e800681230954003408b837e001a044c13f000d021612b80068107055c0034081834a001a03fcc8d000d01f60b7800680f7028c003407981d6001a03ac0e5000d01ce05b800680e3037c003406d8102001a002c005000d01a64f0800680cf3384003402380463072032cc05000d01862cf800680bf0db4003405b8a9a001a02cc54f000d014e2a9800680a3149c003404d8376001a023c5ef000d01061b38006807310c4427402f800e028c12a81f50406047c054866a804714cc003c045000e07b402282d1005e011401189c300720c9412281448047011416282270622008a01cc045058a089c13c8023808a00e415c8022807300e40264037864a091401b403980720b1411382ff124e00bc192824505a200da01cc00703d900de15b827512a900c60c08187026a045c03f821500b608ea011c697000e00bc4cb82af044a014a003c00300820b440034017864a0432003c0071386000c020802f002e26fc35c8252802f000c0208297002e00e4036802301de25b402c858502e2031404489a30cfe1204080885f12ae06bc65587d70e1e1ef404982b116661414078814f09be035407e80db084600c45c181c90f461c1c3ac8cd901ed00c624087d30fa21b9437087c3021e111428280f10061008e00b806d09020404017843d0006010400389c312ae016401c82c5044e29a40da8b0712da007c493829305661d5c3aa86e113a2008c0b28bcd137e00345048b990b6206f2011c00300820b141138017087a016401c858500da12040808003008200bc04d81af036a2c1c5d78cab12da0d6c387882516a6007c493829302920c7c15987570eaa1b844e88bcd179e071a00fc243006e2a0c1518325005204a40938035048a1f6c09a8069030e008c4aa400780060194022821d1112)) (q (ReplayFast.packedGroup 2 0x10f444481b5000207fc01381a700310006001896d0c4a10f4000894f03fd000600080990006282415a8051000a003c11f809d0076002c0424009844e001c4df86b9012a0c340044007859e00044e1800312da00340038227061e347c4d18625087a00440d1831105fe249c1668325005219fc00780890079) (ReplayFast.packedGroup 1 0x11416282d1044e000400189c301ba013a001c22700020c3c188801480030b3c004800d000625b423f8227000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h30 h58 h60 h63 h64 h91 h92 h110 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3831,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z994 u28 28),Z2026,Z2799⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,Z1219,Z2236,(R u92 Z3085 92)⟩,⟨⟨Z546,Z4026,Z546,Z546⟩,(R u30 Z1511 30),Z2453,Z3410⟩,⟨⟨Z787,Z4124,Z787,Z787⟩,Z1788,Z2657,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1072 u69 69),Z2061,(R Z2857 u127 127)⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1271 121),Z2268,(R u63 Z3229 63)⟩,⟨⟨(R Z623 u5 5),Z4059,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u63 Z1569 63),(R u57 Z2499 57),Z3458⟩,⟨⟨Z866,Z4143,Z866,Z866⟩,Z1867,Z2687,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,Z2132,Z2907⟩,⟨⟨Z451,Z3989,Z451,Z451⟩,(R u91 Z1384 91),(R u110 Z2359 110),Z3309⟩,⟨⟨(R Z699 u94 94),(R Z4076 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3521⟩,⟨⟨Z899,Z4163,Z899,Z899⟩,(R u101 Z1899 101),(R u101 Z2745 101),Z3761⟩⟩,⟨⟨⟨Z191,(R Z3934 u60 60),Z191,Z191⟩,Z1182,Z2194,(R u121 Z2936 121)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R u92 Z1446 92),Z2383,Z3337⟩,⟨⟨(R u71 Z749 71),Z4105,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1735,Z2620,Z3610⟩,⟨(R u91 Z952 91),(R u110 (R u101 Z1939 101) 110),Z2778,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,Z2031,Z2810⟩,⟨⟨(R u7 Z341 7),(R Z3957 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,Z2251,(R Z3099 u122 122)⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,(R u30 Z1515 30),(R Z2460 u64 64),Z3425⟩,⟨⟨Z799,Z4128,Z799,Z799⟩,Z1814,Z2666,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1099,(R u57 Z2074 57),Z2863⟩,⟨⟨(R u65 Z418 65),Z3975,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1279 121),Z2272,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,Z1582,(R u121 Z2523 121),Z3488⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,(R u37 Z1873 37),Z2696,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1143 7),(R (R Z2142 u46 46) u58 58),Z2911⟩,⟨⟨Z455,Z3993,Z455,Z455⟩,(R u92 (R u91 Z1423 91) 92),(R u110 Z2367 110),(R Z3315 u127 127)⟩,⟨⟨(R u7 Z714 7),Z4085,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2567 u58 58),Z3545⟩,⟨Z908,(R u37 Z1906 37),Z2755,Z3775⟩⟩,⟨⟨⟨Z287,Z3940,Z287,Z287⟩,Z1193,Z2219,(R u121 Z2944 121)⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,(R (R Z1495 u94 94) u125 125),Z2389,Z3352⟩,⟨⟨Z765,Z4109,Z765,Z765⟩,Z1753,Z2641,Z3616⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),Z2784,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1047 u5 5),Z2049,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z365 71),Z3962,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2255,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z570 u28 28),Z4051,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u30 Z1519 30),Z2469,Z3434⟩,⟨⟨Z833,Z4134,Z833,Z833⟩,Z1839,Z2676,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1109,(R u121 Z2096 121),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z428 65),Z3980,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u30 Z1305 30),(R Z2299 u46 46),Z3301⟩,⟨⟨(R Z647 u69 69),Z4068,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1608 30),Z2537,Z3505⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R u37 (R Z1888 u5 5) 37),Z2700,Z3735⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,(R u71 Z1163 71),(R u110 Z2148 110),(R u57 Z2922 57)⟩,⟨⟨Z465,Z3997,Z465,Z465⟩,(R u92 (R u91 Z1427 91) 92),(R u110 Z2371 110),Z3321⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1723,(R Z2591 u122 122),Z3564⟩,⟨Z914,(R u37 Z1912 37),Z2766,Z3782⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3945,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1200,Z2223,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z493,Z4018,Z493,Z493⟩,(R Z1499 u125 125),Z2404,Z3373⟩,⟨⟨Z771,Z4114,Z771,Z771⟩,Z1758,Z2645,Z3620⟩,⟨Z974,(R u101 (R u71 Z1988 71) 101),Z2791,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1056,Z2055,Z2829⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1256 u27 27),Z2261,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,(R u63 Z1557 63),Z2488,Z3443⟩,⟨⟨(R u65 Z849 65),Z4138,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1846,Z2681,Z3707⟩⟩,⟨⟨⟨Z87,Z3900,Z87,Z87⟩,(R Z1124 u94 94),(R u121 Z2109 121),Z2887⟩,⟨⟨Z441,Z3985,Z441,Z441⟩,(R u92 (R u91 Z1370 91) 92),(R u101 Z2313 101),Z3305⟩,⟨⟨Z680,Z4072,Z680,Z680⟩,(R u92 Z1639 92),Z2551,Z3512⟩,⟨⟨Z889,Z4158,Z889,Z889⟩,(R u101 Z1892 101),(R u101 Z2729 101),Z3757⟩⟩,⟨⟨⟨Z164,Z3926,Z164,Z164⟩,(R u71 Z1171 71),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z476,Z4004,Z476,Z476⟩,(R u92 Z1432 92),(R u110 Z2375 110),Z3327⟩,⟨⟨(R u71 Z742 71),(R Z4098 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1728,Z2615,Z3570⟩,⟨Z924,(R u101 Z1934 101),Z2771,Z3787⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3949,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1206,Z2228,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z529 91),Z4022,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u30 Z1504 30),Z2435,Z3385⟩,⟨⟨Z776,Z4119,Z776,Z776⟩,Z1763,Z2650,Z3644⟩,⟨Z986,Z2011,Z2795,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3832,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z995 u28 28),Z2028,Z2806⟩,⟨⟨(R u7 Z338 7),Z3954,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1220,Z2238,(R u92 Z3096 92)⟩,⟨⟨Z547,Z4027,Z547,Z547⟩,(R u30 Z1512 30),(R (R Z2456 u46 46) u64 64),Z3415⟩,⟨⟨Z788,Z4125,Z788,Z788⟩,Z1791,Z2659,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1075 u69 69),Z2064,(R Z2858 u127 127)⟩,⟨⟨(R u1 Z398 1),Z3972,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2269,(R u63 Z3230 63)⟩,⟨⟨(R Z624 u5 5),Z4060,(R Z624 u5 5),(R Z624 u5 5)⟩,(R Z1574 u27 27),(R u57 Z2503 57),Z3460⟩,⟨⟨Z868,(R Z4144 u60 60),Z868,Z868⟩,Z1868,Z2688,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R (R Z2138 u46 46) u58 58),Z2908⟩,⟨⟨Z452,Z3990,Z452,Z452⟩,(R u91 Z1393 91),(R u110 Z2361 110),Z3310⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3524⟩,⟨⟨Z902,(R Z4165 u60 60),Z902,Z902⟩,(R u101 Z1901 101),(R Z2748 u125 125),Z3762⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3935,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1187,Z2195,(R u121 Z2937 121)⟩,⟨⟨Z485,Z4009,Z485,Z485⟩,Z1447,(R u63 Z2385 63),Z3338⟩,⟨⟨(R u71 Z751 71),Z4106,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1750,Z2623,Z3613⟩,⟨(R u91 Z954 91),(R u110 (R u101 Z1940 101) 110),Z2780,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z2033,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z342 7),Z3958,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,Z2252,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z564,(R Z4031 u60 60),Z564,Z564⟩,(R u30 Z1516 30),(R (R Z2461 u46 46) u64 64),Z3427⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1817,(R Z2668 u60 60),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,(R u57 Z2076 57),Z2869⟩,⟨⟨(R u65 Z421 65),Z3976,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1280 121),Z2274,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z635,Z4065,Z635,Z635⟩,(R u91 Z1590 91),(R u121 Z2525 121),Z3489⟩,⟨⟨Z877,Z4149,Z877,Z877⟩,(R u37 Z1874 37),Z2697,Z3722⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,(R u7 Z1146 7),(R (R Z2143 u46 46) u58 58),(R u57 Z2919 57)⟩,⟨⟨Z456,Z3994,Z456,Z456⟩,(R u92 (R u91 Z1424 91) 92),(R u110 Z2368 110),Z3317⟩,⟨⟨(R u7 Z716 7),Z4086,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2580,Z3550⟩,⟨Z909,(R u37 Z1908 37),Z2758,Z3776⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,Z1195,Z2220,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z489,Z4013,Z489,Z489⟩,(R (R Z1496 u94 94) u125 125),(R u63 Z2392 63),Z3353⟩,⟨⟨Z768,Z4110,Z768,Z768⟩,Z1754,Z2642,Z3617⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),Z2786,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1050,Z2050,Z2819⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1242 57),Z2257,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4052,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 Z1524 30),(R u110 Z2473 110),Z3436⟩,⟨⟨(R u65 Z840 65),Z4135,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1842,Z2678,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1112,(R u121 Z2100 121),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z431 65),Z3981,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1312 u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),Z3302⟩,⟨⟨Z652,Z4069,Z652,Z652⟩,(R u30 Z1609 30),Z2541,Z3508⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,(R u101 Z1889 101),(R u37 Z2703 37),Z3738⟩⟩,⟨⟨⟨Z160,Z3922,Z160,Z160⟩,(R u71 Z1165 71),(R u110 Z2154 110),(R u57 Z2923 57)⟩,⟨⟨Z467,Z3999,Z467,Z467⟩,(R u92 (R u91 Z1428 91) 92),(R u110 Z2372 110),Z3322⟩,⟨⟨Z728,Z4090,Z728,Z728⟩,Z1724,(R Z2592 u122 122),Z3566⟩,⟨Z917,(R u37 Z1915 37),Z2767,Z3783⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3946,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1201,Z2224,(R u57 Z3013 57)⟩,⟨⟨Z497,Z4019,Z497,Z497⟩,(R u30 Z1501 30),Z2409,Z3380⟩,⟨⟨Z772,Z4115,Z772,Z772⟩,Z1759,Z2646,Z3632⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),Z2792,Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,Z1058,Z2056,Z2833⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u91 Z1265 91) 121),Z2263,(R u110 Z3198 110)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R u63 Z1562 63),(R u57 Z2490 57),Z3445⟩,⟨⟨(R u65 Z856 65),Z4140,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1850,Z2682,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1126 u94 94),Z2112,Z2888⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,(R u92 (R u91 Z1372 91) 92),(R u101 Z2317 101),Z3306⟩,⟨⟨(R u110 Z682 110),Z4073,(R u110 Z682 110),(R u110 Z682 110)⟩,(R u92 Z1651 92),Z2553,Z3514⟩,⟨⟨Z891,(R Z4159 u60 60),Z891,Z891⟩,(R u101 Z1895 101),(R u101 Z2736 101),Z3758⟩⟩,⟨⟨⟨Z180,Z3931,Z180,Z180⟩,(R u71 Z1172 71),Z2188,(R u57 Z2927 57)⟩,⟨⟨Z477,Z4005,Z477,Z477⟩,(R u92 Z1433 92),(R u110 Z2376 110),Z3328⟩,⟨⟨(R u71 Z745 71),Z4099,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1729,Z2616,Z3601⟩,⟨(R Z943 u27 27),(R u110 (R u101 Z1936 101) 110),Z2772,Z3789⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3950,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,Z2230,(R u121 Z3039 121)⟩,⟨⟨(R u91 Z535 91),Z4023,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u30 Z1505 30),Z2440,Z3386⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,Z1765,Z2651,Z3645⟩,⟨Z989,Z2022,Z2796,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u28 28),Z2029,Z2807⟩,⟨⟨(R u7 Z339 7),Z3955,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2241,(R u92 Z3097 92)⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,(R u30 Z1513 30),(R (R Z2458 u46 46) u64 64),Z3422⟩,⟨⟨Z795,(R Z4126 u60 60),Z795,Z795⟩,Z1799,Z2660,Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u57 Z2067 57),Z2859⟩,⟨⟨(R u1 Z401 1),Z3973,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 (R u91 Z1276 91) 121),Z2270,(R u63 Z3231 63)⟩,⟨⟨(R Z625 u5 5),Z4061,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u91 Z1580 91),(R u121 Z2516 121),Z3469⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,Z1869,Z2690,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R (R Z2140 u46 46) u58 58),Z2909⟩,⟨⟨Z453,Z3991,Z453,Z453⟩,(R u92 (R u91 Z1421 91) 92),(R u110 Z2362 110),(R Z3313 u127 127)⟩,⟨⟨(R u7 Z710 7),Z4082,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3528⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2753,Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3936,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,Z2217,(R u121 Z2942 121)⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,Z1487,Z2386,Z3339⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,Z1751,Z2625,Z3614⟩,⟨(R u91 Z958 91),(R u101 Z1941 101),Z2781,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1024,Z2034,Z2813⟩,⟨⟨(R u7 Z343 7),Z3960,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1226,Z2253,(R u57 Z3111 57)⟩,⟨⟨(R Z567 u28 28),Z4032,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1517 30),(R u110 Z2463 110),Z3432⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1818,Z2674,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1106,(R u57 Z2080 57),Z2875⟩,⟨⟨(R u65 Z422 65),(R Z3977 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1288,Z2275,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z641,Z4066,Z641,Z641⟩,(R u91 Z1591 91),(R u121 Z2529 121),Z3500⟩,⟨⟨Z878,(R Z4150 u60 60),Z878,Z878⟩,(R u37 Z1875 37),Z2698,Z3724⟩⟩,⟨⟨⟨Z155,Z3918,Z155,Z155⟩,(R u7 Z1148 7),(R u110 Z2144 110),(R u57 Z2920 57)⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,(R u92 (R u91 Z1425 91) 92),(R u110 Z2369 110),Z3318⟩,⟨⟨(R u7 Z722 7),Z4087,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3559⟩,⟨Z910,(R u37 Z1909 37),Z2764,Z3778⟩⟩,⟨⟨⟨Z293,Z3942,Z293,Z293⟩,Z1197,Z2221,Z2999⟩,⟨⟨Z490,(R Z4014 u60 60),Z490,Z490⟩,(R (R Z1497 u94 94) u125 125),(R u63 Z2394 63),Z3359⟩,⟨⟨Z769,(R Z4111 u60 60),Z769,Z769⟩,Z1755,Z2643,Z3618⟩,⟨Z971,(R u37 (R u7 Z1973 7) 37),Z2788,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2051,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1244 57),Z2258,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z572 u28 28),Z4053,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u30 Z1525 30),(R u110 Z2475 110),Z3437⟩,⟨⟨(R u65 Z843 65),Z4136,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1843,Z2679,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1115,(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z436,Z3983,Z436,Z436⟩,(R (R Z1339 u94 94) u122 122),(R u110 (R u101 Z2307 101) 110),Z3303⟩,⟨⟨(R u30 Z664 30),Z4070,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1620 30),Z2547,Z3509⟩,⟨⟨Z884,(R Z4155 u60 60),Z884,Z884⟩,(R u101 Z1890 101),(R u37 Z2712 37),Z3739⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,(R u71 Z1167 71),(R u110 Z2156 110),(R u57 Z2924 57)⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,(R u92 (R u91 Z1429 91) 92),(R u110 Z2373 110),Z3323⟩,⟨⟨(R u71 Z733 71),Z4096,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1726,(R Z2593 u122 122),Z3568⟩,⟨Z918,(R u101 Z1932 101),Z2768,Z3784⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3947,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1202,Z2225,(R u121 Z3027 121)⟩,⟨⟨Z500,Z4020,Z500,Z500⟩,(R u30 Z1502 30),Z2415,Z3382⟩,⟨⟨Z774,Z4117,Z774,Z774⟩,Z1760,Z2647,Z3635⟩,⟨Z977,(R u101 (R u71 Z1999 71) 101),Z2793,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1064,Z2057,Z2839⟩,⟨⟨Z386,Z3969,Z386,Z386⟩,(R u121 Z1268 121),Z2265,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z603,Z4057,Z603,Z603⟩,(R u63 Z1563 63),(R u57 Z2493 57),Z3446⟩,⟨⟨Z859,Z4141,Z859,Z859⟩,Z1865,Z2684,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u94 94),Z2117,Z2903⟩,⟨⟨Z444,Z3987,Z444,Z444⟩,(R u92 (R u91 Z1373 91) 92),(R u101 Z2320 101),Z3307⟩,⟨⟨(R u110 Z685 110),Z4074,(R u110 Z685 110),(R u110 Z685 110)⟩,(R Z1656 u94 94),Z2554,Z3515⟩,⟨⟨Z895,Z4160,Z895,Z895⟩,(R u101 Z1896 101),(R u101 Z2738 101),Z3759⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R u71 Z1174 71),Z2191,(R u57 Z2928 57)⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,(R u92 Z1436 92),(R u110 Z2377 110),Z3333⟩,⟨⟨(R u71 Z746 71),Z4100,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1732,Z2618,Z3602⟩,⟨Z944,(R u101 Z1937 101),Z2776,Z3791⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3951,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,Z2232,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z538 91),Z4024,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u30 Z1506 30),Z2442,Z3388⟩,⟨⟨Z778,Z4121,Z778,Z778⟩,Z1773,Z2653,Z3651⟩,⟨(R Z991 u28 28),Z2023,Z2797,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1001 92),Z2030,(R u63 Z2808 63)⟩,⟨⟨(R u7 Z340 7),Z3956,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2250,(R u92 Z3098 92)⟩,⟨⟨Z553,Z4029,Z553,Z553⟩,(R u30 Z1514 30),(R (R Z2459 u46 46) u64 64),Z3424⟩,⟨⟨Z798,(R Z4127 u60 60),Z798,Z798⟩,Z1813,Z2663,Z3660⟩⟩,⟨⟨⟨Z61,Z3883,Z61,Z61⟩,(R u30 Z1087 30),(R u57 Z2070 57),Z2862⟩,⟨⟨Z410,Z3974,Z410,Z410⟩,(R u121 (R u91 Z1277 91) 121),Z2271,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z628,(R Z4062 u60 60),Z628,Z628⟩,Z1581,(R u121 Z2519 121),Z3486⟩,⟨⟨Z875,Z4147,Z875,Z875⟩,Z1870,Z2691,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R Z2141 u58 58),Z2910⟩,⟨⟨Z454,Z3992,Z454,Z454⟩,(R u92 (R u91 Z1422 91) 92),(R u110 Z2365 110),(R Z3314 u127 127)⟩,⟨⟨(R u7 Z713 7),Z4084,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2566 u58 58),Z3530⟩,⟨Z907,Z1905,Z2754,Z3764⟩⟩,⟨⟨⟨Z285,Z3939,Z285,Z285⟩,Z1191,Z2218,(R u121 Z2943 121)⟩,⟨⟨Z487,Z4011,Z487,Z487⟩,Z1490,(R u63 Z2388 63),Z3351⟩,⟨⟨Z764,Z4108,Z764,Z764⟩,Z1752,Z2627,Z3615⟩,⟨(R u91 Z961 91),Z1958,Z2783,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1044 u5 5),Z2048,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,Z2254,(R u57 Z3112 57)⟩,⟨⟨(R Z569 u28 28),Z4050,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u30 Z1518 30),(R u110 Z2464 110),Z3433⟩,⟨⟨(R u1 Z814 1),Z4133,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1831,Z2675,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1108,(R u121 Z2093 121),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z424 65),Z3978,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1293 30),Z2276,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z644,Z4067,Z644,Z644⟩,Z1606,(R u121 Z2532 121),Z3501⟩,⟨⟨Z879,Z4151,Z879,Z879⟩,(R u37 Z1876 37),Z2699,Z3733⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,(R u7 Z1149 7),Z2145,(R u57 Z2921 57)⟩,⟨⟨Z460,(R Z3996 u60 60),Z460,Z460⟩,(R u92 (R u91 Z1426 91) 92),(R u110 Z2370 110),Z3319⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1712,(R Z2589 u122 122),Z3563⟩,⟨Z911,(R u37 Z1911 37),Z2765,Z3780⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3944,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,Z2222,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z492,Z4015,Z492,Z492⟩,(R (R Z1498 u94 94) u125 125),(R u63 Z2401 63),Z3372⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,Z1757,Z2644,Z3619⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),Z2790,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,Z2054,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1245 57),Z2259,Z3158⟩,⟨⟨(R u92 Z588 92),Z4054,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1553,Z2486,Z3439⟩,⟨⟨(R u65 Z847 65),(R Z4137 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1844,Z2680,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1123 u94 94),(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u92 (R u91 Z1369 91) 92),(R u110 (R u101 Z2311 101) 110),Z3304⟩,⟨⟨(R Z674 u46 46),Z4071,(R Z674 u46 46),(R Z674 u46 46)⟩,(R (R Z1631 u28 28) u64 64),Z2548,Z3510⟩,⟨⟨Z887,Z4156,Z887,Z887⟩,(R u101 Z1891 101),Z2722,Z3756⟩⟩,⟨⟨⟨Z163,Z3925,Z163,Z163⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z473,Z4002,Z473,Z473⟩,(R u92 (R u91 Z1430 91) 92),(R u110 Z2374 110),Z3325⟩,⟨⟨(R u71 Z739 71),(R Z4097 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1727,Z2594,Z3569⟩,⟨Z921,(R u110 (R u101 Z1933 101) 110),Z2770,Z3786⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3948,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1205,Z2227,(R u121 Z3028 121)⟩,⟨⟨(R Z519 u27 27),Z4021,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 Z1503 30),(R Z2432 u127 127),Z3384⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,Z1761,Z2648,Z3642⟩,⟨Z982,(R u101 (R u71 Z2000 71) 101),Z2794,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,Z2058,(R Z2856 u127 127)⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,(R u121 Z1270 121),Z2266,(R u63 Z3225 63)⟩,⟨⟨(R Z620 u5 5),Z4058,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u63 Z1568 63),(R u57 Z2497 57),Z3452⟩,⟨⟨Z864,Z4142,Z864,Z864⟩,Z1866,Z2685,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),Z2126,Z2906⟩,⟨⟨Z450,Z3988,Z450,Z450⟩,(R u92 (R u91 Z1375 91) 92),(R u110 Z2358 110),Z3308⟩,⟨⟨(R u110 Z696 110),Z4075,(R u110 Z696 110),(R u110 Z696 110)⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3519⟩,⟨⟨Z897,(R Z4162 u60 60),Z897,Z897⟩,(R u101 Z1898 101),(R u101 Z2742 101),Z3760⟩⟩,⟨⟨⟨Z189,(R Z3933 u60 60),Z189,Z189⟩,(R u71 Z1175 71),Z2193,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z483,Z4007,Z483,Z483⟩,(R u92 Z1439 92),Z2382,Z3335⟩,⟨⟨(R u71 Z748 71),Z4104,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1734,Z2619,Z3604⟩,⟨Z947,(R u101 Z1938 101),Z2777,Z3792⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3952,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2234,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z541,Z4025,Z541,Z541⟩,(R u30 Z1507 30),Z2444,Z3390⟩,⟨⟨Z782,Z4123,Z782,Z782⟩,Z1787,Z2654,Z3653⟩,⟨(R Z992 u28 28),Z2025,Z2798,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
