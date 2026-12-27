import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (lf 3020201989) (lf 119310502125705) (lf 62129453998121)) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (lf 96218878664867) (lf 119861130453138) (lf 69826572574767)) (node (lf 118209782161559) (lf 132503030849705) (lf 1810525) (lf 8523800679)) (node (lf 14966595743) (lf 11732417495893667069982) (lf 7181492323) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 25841275035683) (lf 1679437) (lf 7315742819)) (node (node (lf 14027071633) (lf 1638472) (lf 14027071633) (lf 14027071633)) (lf 103915460010125) (lf 119311441748167) (lf 62129856716849)) (node (lf 101715094462613) (lf 3691405331) (lf 105181121531399715726917660) (lf 8523833451)) (node (lf 35736342732817) (lf 35738289045536) (lf 486445941139210276) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 100617059360931) (lf 15906480269) (lf 68727060930661)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 48934106505241) (lf 974931)) (node (lf 1269787) (lf 105015777091751) (lf 69825498701855) (lf 16980598973)) (node (lf 106113677893785) (lf 6778626117) (lf 4353927054535982596134) (lf 3309861))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 92919941079177) (lf 123709085524113) (lf 139104396091621)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 123159866687688) (lf 2023635)) (node (lf 8117414157133615939732) (lf 106115288604825) (lf 53332690051153) (lf 17114718399)) (node (lf 12013838499) (lf 14362935495) (lf 57731273498697) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 2214731785) (lf 138550008840236) (lf 2214731785) (lf 2214731785)) (lf 128654404575394) (lf 50583441129492) (lf 13503584177088541573166)) (node (lf 963857191877664914) (lf 106114751766673) (lf 8389369947) (lf 7986798647)) (node (lf 12819095703) (lf 106115691372703) (lf 15772459235) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 6241755205) (lf 7449960491)) (node (node (lf 1812111379) (lf 1884262) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 9076770979996205891734) (lf 508967238280806448)) (node (lf 119309428007063) (lf 409636) (lf 123709890863261) (lf 16980599019)) (node (lf 53328528744465) (lf 12953575601) (lf 134706081112293) (lf 3326223))) (node (node (node (lf 9740205152083120300036) (lf 139648178307096) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1035923583082487970) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 172051) (lf 139651399532616) (lf 172051) (lf 172051)) (lf 12819226791) (lf 6510288921) (lf 1007667)) (node (lf 120407194837147) (lf 105015642742935) (lf 12913288357382577635358) (lf 139104664527069)) (node (lf 123708011454621) (lf 125907840344261) (lf 131407277777063) (lf 3326247))) (node (node (node (lf 95118293082253) (lf 105564391079976) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 1008921229187940496) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672337) (lf 6376104027) (lf 2056371)) (node (lf 1302559) (lf 139101174472877) (lf 436900847076180048) (lf 17114833121)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 62129454243881) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 216197523944275980) (lf 1761367) (lf 140203773485231)) (node (lf 13745439023113) (lf 132504104607913) (lf 8389402717) (lf 17114783927)) (node (lf 1318945) (lf 140200551833775) (lf 15772442787) (lf 3326211))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469922) (lf 14027432133) (lf 16040943787)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 6510288983) (lf 16175194345)) (node (lf 119307817394313) (lf 294932) (lf 1008927827197264028) (lf 2072701)) (node (lf 87046200935750735069642768) (lf 12953526433) (lf 8707908163813707907236) (lf 3326231))) (node (node (node (lf 110511187370117) (lf 105563585773596) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 62127843385361) (lf 68726792233005)) (node (node (lf 204821) (lf 131955757547606) (lf 204821) (lf 204821)) (lf 1450033) (lf 6510288969) (lf 549504032302579762)) (node (lf 1286173) (lf 9076653869361651925158) (lf 140202833862871) (lf 69827243532351)) (node (lf 8265006124671624773776) (lf 112163609419908) (lf 9076870068535266394278) (lf 3309873))) (node (node (node (lf 112711552966797) (lf 125355600674856) (lf 112711552966797) (lf 112711552966797)) (lf 128104447385737) (lf 712787) (lf 139104127393965)) (node (node (lf 47832447049751) (lf 139654889193596) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446929) (lf 14832853203) (lf 9224480056518695862450)) (node (lf 2080595991) (lf 1564735) (lf 15101321437) (lf 17114603713)) (node (lf 55528088969251) (lf 3837319128084159971396) (lf 7584161893) (lf 3244363)))) (node (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102818) (lf 1794253) (lf 1080992019110461608)) (node (node (lf 14026940557) (lf 131953610063926) (lf 14026940557) (lf 14026940557)) (lf 103915728511147) (lf 4353854988144777773126) (lf 1144046262788374702)) (node (lf 396330512580509704) (lf 450611) (lf 68725987057693) (lf 2056315)) (node (lf 53328528793625) (lf 1581121) (lf 59930162274341) (lf 3227913))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 127004935774371) (lf 15906480325) (lf 68727060930667)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 53332287348809) (lf 16175145137)) (node (lf 7969822190145161576596) (lf 531458844581576742) (lf 53332690034775) (lf 68727664902236)) (node (lf 123705863954589) (lf 5167980613) (lf 1892455) (lf 3277089))) (node (node (node (lf 110512261177481) (lf 125354795368476) (lf 110512261177481) (lf 110512261177481)) (lf 468396903785332744) (lf 12396716473473078755344) (lf 132507057873125)) (node (node (lf 86321931657363) (lf 126458870415456) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 123709622509769) (lf 2007251)) (node (lf 121506840682637) (lf 9076653868811560468630) (lf 140202699579551) (lf 572024230804963390)) (node (lf 6644080675) (lf 179226167279687) (lf 9076870067985174806694) (lf 3326271))) (node (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (lf 8560118005452542083208) (lf 5839151123) (lf 69826572574827)) (node (lf 100615582834835) (lf 97318524526761) (lf 14967070875) (lf 1040503)) (node (lf 6375858207) (lf 69823350956079) (lf 1859683) (lf 16175079617)) (node (lf 24741763391493) (lf 114912455614661) (lf 7047258153) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (lf 6778363941) (lf 128106595147913) (lf 7047028777)) (node (node (lf 11678236816) (lf 123156845821996) (lf 11678236816) (lf 11678236816)) (lf 129204361732267) (lf 5570600981) (lf 69826438324327)) (node (lf 100615985488019) (lf 106114751766697) (lf 6510321755) (lf 8523800663)) (node (lf 10671579287) (lf 11732696719620923834398) (lf 6913024035) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 5436448837) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 9076798002144061571270) (lf 62129722499121)) (node (lf 119307280507029) (lf 12282388643) (lf 139103322218715) (lf 8523833435)) (node (lf 53328528777233) (lf 4362469408) (lf 130307766132963) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298467) (lf 1712209) (lf 62129722662989)) (node (node (lf 1677893651) (lf 125357748158536) (lf 1677893651) (lf 1677893651)) (lf 11745452199) (lf 5973401625) (lf 974899)) (node (lf 1270031589472165906) (lf 105015642841255) (lf 69825364418591) (lf 16980549853)) (node (lf 123705863938201) (lf 5167947781) (lf 4353900032388126785574) (lf 3211559))) (node (node (node (lf 9887797112474236461060) (lf 94569274638376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104447402149) (lf 132505178546321) (lf 132507057823917)) (node (node (lf 17044108140563) (lf 138553766936676) (lf 17044108140563) (lf 17044108140563)) (lf 62125695672361) (lf 123159866687640) (lf 2023603)) (node (lf 8117414157133615939724) (lf 105565532897448) (lf 53332690051105) (lf 17114587327)) (node (lf 15235063971) (lf 15436677319) (lf 57731273498665) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (lf 128654538793122) (lf 48384015106068) (lf 13503584176538450182190)) (node (lf 963870386419851410) (lf 132504104607917) (lf 6241869853) (lf 7986667575)) (node (lf 14966579351) (lf 140200686117047) (lf 15369789603) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 7315497029) (lf 16040960235)) (node (node (lf 3422740499) (lf 1966192) (lf 3422740499) (lf 3422740499)) (lf 8707709974640019669132) (lf 9076798002144061472918) (lf 508967238012370992)) (node (lf 119307280490633) (lf 409620) (lf 139103322218653) (lf 16980599003)) (node (lf 53330676293657) (lf 12953575585) (lf 130307766132933) (lf 3211543))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 1035927981531652258) (lf 53331750395921) (lf 62129722466349)) (node (node (lf 1946361877) (lf 123159664394326) (lf 1946361877) (lf 1946361877)) (lf 16040452263) (lf 729161) (lf 811091)) (node (lf 120407060603027) (lf 135802505322663) (lf 123710025195735) (lf 9335178535360133824700)) (node (lf 106113677861009) (lf 112713432342661) (lf 128108608413863) (lf 3326251))) (node (node (node (lf 112710479126669) (lf 109962437656616) (lf 112710479126669) (lf 112710479126669)) (lf 128104447402121) (lf 1080978823225868432) (lf 139104127590605)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 35737416572945) (lf 8255168603) (lf 1859795)) (node (lf 2214846487) (lf 139101174472861) (lf 436900847076180000) (lf 17114833089)) (node (lf 1351717) (lf 40136939708425) (lf 7047274569) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 5436219409) (lf 117659958689846) (lf 5436219409) (lf 5436219409)) (lf 486415151055323172) (lf 52232775721031) (lf 140203773452463)) (node (lf 48929945346069) (lf 132503030800529) (lf 6510321693) (lf 16577781975)) (node (lf 35736342749213) (lf 140200551833759) (lf 1053968771944571042) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 94568200896536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253730) (lf 14832771277) (lf 9224444023324234498218)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 5973401673) (lf 16175194289)) (node (lf 119309428072601) (lf 1499191) (lf 1135030266232520860) (lf 68727664902236)) (node (lf 87046201075363972919820304) (lf 12953460897) (lf 9003056068993060733092) (lf 3195163))) (node (node (node (lf 110512261111941) (lf 109961632350236) (lf 110512261111941) (lf 110512261111941)) (lf 57727649128485) (lf 62128917192721) (lf 110016382146554406048989228)) (node (node (lf 1946329093) (lf 138552827412566) (lf 1946329093) (lf 1946329093)) (lf 26941189365801) (lf 53332287234073) (lf 2023669)) (node (lf 18143888236565) (lf 9076653869361651925142) (lf 123710025162911) (lf 69826438225983)) (node (lf 1335331) (lf 125358017388676) (lf 8781695141208057757862) (lf 3211583))) (node (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 745555) (lf 9298240007368016167116)) (node (lf 10256632915856673923090) (lf 91880723694654925561987088) (lf 14832853147) (lf 16980549861)) (node (lf 6375596059) (lf 35738356211759) (lf 15101305049) (lf 16980517089)) (node (lf 3020202019) (lf 3837319124235667931144) (lf 62129454227529) (lf 3260747)))) (node (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 1026915284114751620) (lf 1925325) (lf 1080992019110232232)) (node (node (lf 10805715081) (lf 138550679928886) (lf 10805715081) (lf 10805715081)) (lf 95119232770189) (lf 4353854988144777773078) (lf 1144045712696983726)) (node (lf 396334361072549896) (lf 417827) (lf 8389369933) (lf 8523849851)) (node (lf 53330676293663) (lf 35738356162593) (lf 486445941139456068) (lf 3326217))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 13758931085) (lf 62129722712109)) (node (node (lf 12013756563) (lf 138551351017536) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 6510288983) (lf 8892402629997261095088)) (node (lf 7969822186296669536392) (lf 531458844581576726) (lf 69825498701915) (lf 8389492828)) (node (lf 106113677910169) (lf 6778593349) (lf 61029808365639) (lf 3326241))) (node (node (node (lf 110512261243017) (lf 126454307012636) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372936) (lf 114912724066449) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 131956428636256) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 123709622509721) (lf 2007219)) (node (lf 121506572181645) (lf 106115288719529) (lf 1008928926708973726) (lf 572024230268092478)) (node (lf 3615787041520735256611) (lf 179227241021511) (lf 1908841) (lf 3350935))) (node (node (node (lf 148437157003280) (lf 1409068) (lf 148437157003280) (lf 148437157003280)) (lf 8560118009301034123400) (lf 14698602707) (lf 62129856929839)) (node (lf 118207768879251) (lf 106114751783085) (lf 14698569883) (lf 974951)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 6913040483) (lf 139654890127584)) (node (lf 2751766533) (lf 128106595147973) (lf 57731139051561) (lf 3211601))))) (node (node (node (node (node (lf 141839281831940) (lf 3277149) (lf 141839281831940) (lf 141839281831940)) (lf 6778298373) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (lf 129204227498147) (lf 6241689621) (lf 69826438291503)) (node (lf 118209782145171) (lf 97318390276241) (lf 68725987057755) (lf 8523800631)) (node (lf 12819095707) (lf 11732696719070564040734) (lf 13060772241828668530722) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 6241787981) (lf 7449960547)) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (lf 6936768500368374268044) (lf 8191327264458147414166) (lf 508967238281003088)) (node (lf 88520954929289) (lf 12282388627) (lf 123709890977949) (lf 13946306041455445885018)) (node (lf 53330676293661) (lf 12953575613) (lf 128108474425541) (lf 3260687))) (node (node (node (lf 9740061028098951421956) (lf 131951596797976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005875364007) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 1677893651) (lf 131954818023496) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 6510288969) (lf 1007715)) (node (lf 1270064574955225115) (lf 105015642841239) (lf 12913153249393756520478) (lf 16980549821)) (node (lf 106113677893777) (lf 6778560517) (lf 4353927054535982366758) (lf 3227943))) (node (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824393) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 30238247673875) (lf 139653278580836) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605713) (lf 123159866572952) (lf 2056419)) (node (lf 8117414155484147122316) (lf 101717040758936) (lf 53332689952801) (lf 9408965512754617893054)) (node (lf 11476983971) (lf 15436792007) (lf 7584161895) (lf 3211591)))) (node (node (node (node (lf 10872832132) (lf 3342687) (lf 10872832132) (lf 10872832132)) (lf 125905692565667) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 5435957257) (lf 1490998) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 50583038361620) (lf 140203907735783)) (node (lf 1253401) (lf 132503030833297) (lf 68725718605853) (lf 17114783975)) (node (lf 14966841503) (lf 140200686117039) (lf 15772475619) (lf 3285391))) (node (node (node (lf 11074183301) (lf 3277179) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 7315628109) (lf 15906726115)) (node (node (lf 3025491222364862709779) (lf 2064508) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 508966138500743216)) (node (lf 119309428007061) (lf 3355738132) (lf 139103053652125) (lf 17114816747)) (node (lf 53330676293649) (lf 12953559217) (lf 9003074085041039229124) (lf 3227927))) (node (node (node (lf 110510650499205) (lf 100066027552796) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 1677893637) (lf 125358687682646) (lf 1677893637) (lf 1677893637)) (lf 16040583343) (lf 5973286937) (lf 811059)) (node (lf 119857371906203) (lf 135801968320663) (lf 140202833862875) (lf 2089087)) (node (lf 123705863905425) (lf 125907571875973) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 95118293049477) (lf 117659019165736) (lf 95118293049477) (lf 95118293049477)) (lf 97318121808009) (lf 1080987069898653840) (lf 139104127590573)) (node (node (lf 47830836371475) (lf 138554572243056) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446953) (lf 4501428942933745877018) (lf 1859763)) (node (lf 4228128799) (lf 139100905906333) (lf 436900846807679008) (lf 17114734817)) (node (lf 24741763391523) (lf 44535120453641) (lf 7047274537) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 876635) (lf 132506789159081)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 486413501586505740) (lf 47834326425623) (lf 1144046262788374758)) (node (lf 18143619751945) (lf 7084346957107568115856) (lf 68725987057741) (lf 16577781943)) (node (lf 53328528793629) (lf 1144019871287591070) (lf 1876069) (lf 3178761))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 10847144912193109418018) (lf 15906513101) (lf 1941613)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 729175) (lf 16175177937)) (node (lf 6789122479188201341064) (lf 34638307680279) (lf 1135030266232406172) (lf 8389607532)) (node (lf 88521357631641) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 3178785))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 216195324652584968) (lf 12396644407632368042000) (lf 110016824881924623630434348)) (node (node (lf 237589) (lf 139652339056726) (lf 237589) (lf 237589)) (lf 35737416622125) (lf 6510288921) (lf 2056437)) (node (lf 121506572230805) (lf 9076626847213796245654) (lf 140202699612375) (lf 572024230805094494)) (node (lf 2617548835) (lf 1630279) (lf 9076843046387410583718) (lf 3277119))) (node (node (node (lf 253969) (lf 138549740404776) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 679955) (lf 1957999)) (node (lf 10256777031044749778962) (lf 91882494582086001678942224) (lf 14967070931) (lf 16913440996)) (node (lf 4228112407) (lf 35738356211743) (lf 15101272273) (lf 16980517057)) (node (lf 6778298403) (lf 3837319128084159971336) (lf 62129454227497) (lf 3293515)))) (node (node (node (node (lf 2508919334607006007301) (lf 3211631) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1026915284316102788) (lf 1925339) (lf 1925227)) (node (node (lf 11879456905) (lf 139650191573046) (lf 11879456905) (lf 11879456905)) (lf 97318390243469) (lf 4353827965996922093590) (lf 1974385)) (node (lf 396334361072533512) (lf 417811) (lf 8389369885) (lf 8389615723)) (node (lf 35736342732825) (lf 4362584112) (lf 486445941139456036) (lf 3244301))) (node (node (node (lf 22541666230281) (lf 117657945423896) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 15906611405) (lf 68726792478821)) (node (node (lf 14161240211) (lf 139650862661696) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 53332287348761) (lf 1007735)) (node (lf 7969822190145161576584) (lf 531454995955236886) (lf 69825498701911) (lf 16980599021)) (node (lf 123705863954585) (lf 4899512325) (lf 61029808136231) (lf 3178789))) (node (node (node (lf 900803498022609028) (lf 131951865233436) (lf 900803498022609028) (lf 900803498022609028)) (lf 468400752277356552) (lf 123709085556881) (lf 130307900350637)) (node (node (lf 83572884127876) (lf 138553498501216) (lf 83572884127876) (lf 83572884127876)) (lf 62126769446959) (lf 119311441666201) (lf 2056439)) (node (lf 6936696433977169445004) (lf 106115288719513) (lf 1144037465621479582) (lf 572022031244836926)) (node (lf 11208532131) (lf 179227241136199) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 14430134419) (lf 69826572574823)) (node (lf 100615985504407) (lf 132503030849709) (lf 16846119067) (lf 974935)) (node (lf 10805829783) (lf 69823216672815) (lf 7181475939) (lf 139654084690112)) (node (lf 6778331173) (lf 110514274869385) (lf 7584161865) (lf 3244369))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 2214731789) (lf 131952938975276) (lf 2214731789) (lf 2214731789)) (lf 128654538801323) (lf 50583441129540) (lf 13503521126143666995246)) (node (lf 118209782210711) (lf 132503030833321) (lf 53332555816989) (lf 7986798679)) (node (lf 14966579355) (lf 106115691372719) (lf 15504023779) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 7315529805) (lf 8255299691)) (node (node (lf 1543675923) (lf 1867876) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 9076798002144061571222) (lf 508967238281003056)) (node (lf 119307817394327) (lf 3422855189) (lf 139103053766813) (lf 17114833147)) (node (lf 35736342700049) (lf 12953575609) (lf 130307497681093) (lf 3293455))) (node (node (node (lf 9740205143287027277828) (lf 138548666662936) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 819750800968704162) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 1946329107) (lf 138551887888456) (lf 1946329107) (lf 1946329107)) (lf 16040452267) (lf 794713) (lf 1007699)) (node (lf 87421711769747) (lf 100617327796375) (lf 12913288357932669026334) (lf 16980484285)) (node (lf 123705863938193) (lf 11953940561512800755716) (lf 131407277777095) (lf 3309863))) (node (node (node (lf 95117487743109) (lf 1376296) (lf 95117487743109) (lf 95117487743109)) (lf 128104984289447) (lf 1080987069898653896) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446957) (lf 1794139) (lf 2056403)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 53332555735073) (lf 17114833137)) (node (lf 15235080355) (lf 1646665) (lf 62129454243913) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 59926672416805) (lf 50583441014804) (lf 140203773485287)) (node (lf 18143619768341) (lf 106114751733905) (lf 6510321741) (lf 17114783959)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 15504007331) (lf 3293443))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 7315496973) (lf 15906726059)) (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1777753) (lf 16175194349)) (node (lf 101715631349897) (lf 3355738132) (lf 1135030266232520908) (lf 17114816731)) (node (lf 87045020344130017658339344) (lf 12953526449) (lf 9003074085041039229092) (lf 3277079))) (node (node (node (lf 92919001325701) (lf 1277980) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 53331750363153) (lf 68726792429613)) (node (node (lf 1677893637) (lf 126458199326806) (lf 1677893637) (lf 1677893637)) (lf 8781505959783715651750) (lf 729113) (lf 679987)) (node (lf 119857371898002) (lf 7010591510958326464662) (lf 123710025195679) (lf 69827243663423)) (node (lf 123708011454617) (lf 125907840311429) (lf 9076870068535266394310) (lf 3260721))) (node (node (node (lf 112710479093893) (lf 123156577386536) (lf 112710479093893) (lf 112710479093893)) (lf 128105521160357) (lf 1728595) (lf 130307497500845)) (node (node (lf 47832446984211) (lf 139654083887216) (lf 47832446984211) (lf 47832446984211)) (lf 62125695639569) (lf 14967087323) (lf 1728691)) (node (lf 6375612447) (lf 138551150084252) (lf 436899747296051232) (lf 17114734785)) (node (lf 2751766563) (lf 44535120437257) (lf 57731273269289) (lf 3195211)))) (node (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (lf 774711505958748292) (lf 181426532859980) (lf 1080992019110461640)) (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (lf 486415151055273996) (lf 52232641372183) (lf 1080995317913796782)) (node (lf 396334361072549908) (lf 1466419) (lf 53332555702301) (lf 16577650871)) (node (lf 35736342749209) (lf 1144019320927797406) (lf 55531981545509) (lf 3211529))) (node (node (node (lf 22541666164741) (lf 1245208) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 14832738501) (lf 62129722712165)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 5973401625) (lf 16175145169)) (node (lf 7969714099905612644488) (lf 34638307581975) (lf 1826911) (lf 8389607516)) (node (lf 106113677910173) (lf 1613893) (lf 9003074085041038983332) (lf 3211553))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372964) (lf 12396716465226405969936) (lf 110016824868412175078228012)) (node (node (lf 172037) (lf 125359358771296) (lf 172037) (lf 172037)) (lf 62125695688749) (lf 5973286937) (lf 2007267)) (node (lf 121506572230797) (lf 9076653869361651826838) (lf 122610245099679) (lf 572024230805094462)) (node (lf 3422855203) (lf 56630687899719) (lf 9076870068535266164902) (lf 3309887))) (node (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 6107619411) (lf 62129856929895)) (node (lf 10256777044239291965458) (lf 91882494649641645491191824) (lf 16846151899) (lf 2023543)) (node (lf 6375596055) (lf 69823350956087) (lf 8302034753247350751392) (lf 16980385985)) (node (lf 3020234789) (lf 3837319128084159954952) (lf 7047258185) (lf 3342667)))) (node (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 15705260236) (lf 7449976939)) (node (node (lf 11879587985) (lf 1572928) (lf 11879587985) (lf 11879587985)) (lf 130304007577741) (lf 4353854988144777674774) (lf 62129856946257)) (node (lf 84122774184073) (lf 3691405347) (lf 68725718491165) (lf 8389615707)) (node (lf 53328528777241) (lf 4362584096) (lf 468429893160960036) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 14832738445) (lf 68726792478765)) (node (node (lf 7748434236364146507923) (lf 117661166649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 5973401673) (lf 974947)) (node (lf 7969822190145161560200) (lf 105015777091763) (lf 53332690001951) (lf 16980599005)) (node (lf 88521223381137) (lf 55530236715013) (lf 4353927054535982596166) (lf 3227941))) (node (node (node (lf 900812294115631236) (lf 138548935098396) (lf 900812294115631236) (lf 900812294115631236)) (lf 97318121824421) (lf 132506252353737) (lf 139104127639725)) (node (node (lf 85771907383428) (lf 126459138850916) (lf 85771907383428) (lf 85771907383428)) (lf 35737416605737) (lf 123709622395033) (lf 2023651)) (node (lf 8117288054694580748428) (lf 101717107875993) (lf 1843297) (lf 17114718431)) (node (lf 11476967587) (lf 127008023060679) (lf 7047274597) (lf 3195205))) (node (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 1342130966160039970) (lf 14698569875) (lf 62129856897071)) (node (lf 118208171548823) (lf 106114751783081) (lf 9224371956933029675162) (lf 974903)) (node (lf 12819112095) (lf 69823216672799) (lf 6778806307) (lf 3162371)) (node (lf 55528088969221) (lf 114912455614601) (lf 7584161833) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c1ef84090a5e2afe27884ef09452af611f89f1108123ae37c88ea881310dc219840895771bbc2534ab987120e1c0414ab7840607dc4384ab586322232559ca5911192ac60fb8a5892b70c3c4ad4aaf87220e4c0414aad820204f2555c47107ae1272554c05501452a8632788a694d3140455081f304021cdc39d8a950ca203245344aa78e6e1b1c24345b78b6e1b5c2d84aa18a022a82552c47109392a8e11e86930ba12a864d383288a6b269c49945338a6a106429949e780a6279a54fc6c306552a7638d87369537161c53e4a99936e234254bc0d114a52a564d3832a9527016413d4a9188ee14e424c4a8f8e361d62546c069037e059a545c71f0e3a105a544c8290efe00123f0c8270fc12a1e06880d5035d2a1602d827a95070edc2434a81936e15a42b5816b089a114c1e381af0fbe20ac3db4a7f8a221ab4226842313a11e66413879894fb1c3434685ce92d30d6c4b44a7b895212ac23d855c94f30354529ca53065529de28c873694eb1fdc20b4a7383fa17d412e4a71843e0d62537c6350e9529b618c833c94d7113c1fa496186aa0d4c164896088031b4c36c84a7080212b2534c71f0e3a246a533c0d102392996070811694c711c425983bb0915298602d840e94bf16042c1891a94bb14442444a51806a294252dc6c70911296618c832894af03a40728920945b0eec5164a55865a294e367848894a3087c12d4a4f81d61c2c19d4a4d87ae170a525c309121f0bec04142f385e6243c03d4a4985ce0e8a523c7a100f529162bd85be94870b7c1d14a41830e053a51fc071055528f611f8350947711c42444a39887616d251bc6050b5d28d6226856e946704141aa489d8dfe2272518c7f1082d28be0ce839e945b15ec2cd4a2b8dce1b74514c1010951289e2b181168be70eec2f985a0944b13240d5811693fb02d44fe4a2381aa144c50f4a218b3e1b2c2454a1f898a0eec2474a1d82020d4a50dc37106a128661db848e899b133450bc0430239285639388ae942707040b348eb8df623aa508c10106be0d4a507c0c1141b07ac1964a0b8c1216ba504c0d10915281e068832c940b080c1974125824a09ca501c23706a11fce0fc825c8f1b105c3c687f2940301c415649ff8586079414549fd8306053a08cc04309ae04624fdc3cd0b6527e6362859c93ef1aac1f8867507aa176249dc21304f216bc2d98439004a0f420dec1bd127527d6300844d07e927ce080835493e3161c38983df0c0e1752495c709125527be2ce86c50e690876068833084330864004821c93db10f4317841e93d701ec1c287d58f4a20843ea49e98c821cd24f3c21304f1279610a820d0019152e2a589e388f6128a4f0c0fd0105277e0c8839e93bb0c6419d49db86ee1d624ecc5010e6d0c06180808293af1c6c39949d58182247a4e9c3b7129d274639986c70e3e1c742448487139f105c06b89cd878e1fb441487dc8f031e043f68416939704041ef84a8939319f429e875a938f15ec2ce49c590561e0a4e1c2f11383114c35649bf87ca18341f049bd8e361cd2357c6af0ec21a624ddc61f0c4a166a4dcc18709f215724dbc471093526d61f9808d07e126ce06884cd13630cac3aec6cf09151d6e3ae86bd0eb526be36186c90eb126b6362859e935707040e188b4932f0c0c4cb499389be264a4d4c6830ea9269e3648736934b156404149a385fe0ed4164827a934319f4352499f8dca1d2a4cec7ef082d266e388835293330c8c4a04997841209ca4cac511091d264e0e1813693231ec44c7c4170f271e4c3fb4623923a223214bc53d0eb109fe14882970c4609fa4c6c7290e56107a4c5c38d071e020a4c4c27b03ba09f24c3c5110add261611d808293070c1c108827c9303137c0e1813c92ff082c13c497d8cda16ba4bdc6610b5d25e611f827892ef1ebc3f4c8210fd125d61ef8713095125ce38d864f0e6925c62e6876492df08dc191835492db1bfc4b5c319067125a611d895f92be0e1c4b3c6e306ad259611b8323069d258e15f896182fe020a4afc387069d257617f823b04f5256e17f808292b309f413d81dd0435255e38784a692ab0f7c2ea47b390561eca4a9c95306060c1c45c495390fa0c4444349518af6177c2cf494f88e212d4245494d89be073c09e494b80f6105c3d0882b0fdd25261a88355031204224a3c513034a15aa4a2c5870c1217424a1c53d0ad52506192800c927f08a42e045298a52149420f44c3898622fa49ec51d0e6d24ee0e68082927300d408d49378e121704366833c926b1fac3d4c07b0f261ea2499c1f7065124c603480a2925f079412547398c6a1ce2496c5110e6d24ae11483389253034419549038e12240a493c1fd0651249615682a903be0a2a491c1ab073d2486002807b0f0620ac3d04789800a1e243c3491f86320caa48ec3190659246e00284170f0e209c3f84919826a03041954917800a1e4c3c8491581aa0caa489c08f122301ec17a890f8f3e20a43e6490d88e21b42485c72d0e5e107a484c60b047e09ea483c8a1114e24161dd84868f0b1e843d187850f121e0c3d68005044603ca481c2290b821b3419c4901845e19fc2e048ff81e214fc1ba88fd89361b3c19d48fb8a0e14e42b548f791ee23e625d84d1117d23de46584bf1181239e47388df0bca2382473c5f10bbe239a47ac8970be22262479c2e70739) (ReplayFast.packedGroup 6 0x228444f830b115617f4452844d0d5619d435686350ad214dc398853306120bec04181b70606219c4468ad1114e0d9c08687b50fda03fc0c784f3028e14bc4f2841b086e28fc2db828b0c36162c38985b50daa1d9456441598a0204a457888a5111a2b4445387310a66227c1b3898f106e034452a8489091e07ac36383b70e6618d41568a010b6e056429784ef150e0d941da837111ae181457b4a87906e034424783b714aa07ac24486c70e6618d42db8471114611bc27287310c2218241f184a30e1e1dea4c7c12915e21cc444f8501114222944468ad1114e0c6458188670fda124454388ab0ef6113451a874d0ad205bc57c898f06512bee3b286750d492b2e565807a931f032406b81ef000a1cdc55387910e3e1c741dc898e95f3295424481fb03de11d423980050a921e443ed880c950f140457c889e8fdb180c45288a308e22b7451d83b9077a03243f68aed0a7e1dbc4558a350e6e2a2c3f887ef104e20ac3c387b7000a2a1c0f78223008209623f6c56907d212623dac50102522bc44508867114a223456888a70632227c398853302a20dc43c2898b15ee0cec19c88af15d2161c0bb821f0e3614ec3ab8aed0e6619d430f871315f617441ea8605115628d432389f5082e01043f687b5035d2c0e3988ac1063214cc1b3836104220ed41b8878513160ce43bd821f0c2209d257dc5870e261762578c4cb098e230256cc07b035e2b2e3cf87b590521ed2094c89f095604a2540c71b14aa12242478733003607bc23a84730c8e246a4e8c0d11529273607f85530949243e114867d0b8912ae3b88aca894b129437084aa91b31c4c1ef84aa815f0ffc2e9406789be2b042308057014601a403383a7129a04fc05780de825329a444f8afb07ce14040948aff11b221e4443883301a22474244848f0d8e11cc00d87330b3218e432389cd082d236657f850111b21b0437f883501a2122246cc7310a66235c46c8a81036e243c3988533150205640c883e70a022bfc398853306ce20dc455888d114a2b44068898714aa11240f58b0713a12a062808aff07ce2a041688303106e22ac44688a510ce03442ff8a550912123c00d81ef08ea2b4456c8a7e9503235c28087310a660d9c1da83651606184c57848d98e6214cc1b38aff038a0c240348b090e72057405184f3086614ba46bcaff0a021e141b8883711562234452898b01a20c6419c833b115e2954247871b0eae006c0ea87330d3e1a044c381a914ad1e16398853306ce01fc0e2830900d21ce40ae84f30a5e106c21e8924825329a4094887a881300d409b41298e62227c5608afb11ae2364094830305f6102421fc6ff1119102616883e70a022294263843f006a2234455886714e617fc12d8409114e087c1148157114510fe28082d10e6214cc1f38083111a22ac43388a50bfe2b4420488a309ba03fc09b80c102aa1224247818f0d8e29fc29b85590ad222bc34f875488132b4418c8a3b15020ca2094c89f0e622b0457d88d70a660d9c1da83610ef6223437f8129006a10fc280889f15f6223437f874d021a1cc44558867114a17fc56888a70f0a228c587860708112c3e433831915ee22a4114833d04b605d4586c2db05de2b6e1c187d58faa01ea3d2c8210f491e1637f88670bfe2b4445383e708e228ec06b80c91502096410f822911521c342c386070baa1e141ea833709392a0656d873a825304a421fc4c7114904a6398889f15f6235c46c853306ce2b041da83610ef62c3428087391156219c44688a506322b44453812909ba04dc070833d043e08a40abc9f1115104a63988501114a17fc56888a7063214cc39c810d02a2228c2388add14760edc06b80c90252181c4548229067a055c21584230e6615a436284970b85055e5408539092e297c2e141298a66103420983d507ca04a424c870d0b0e14dc587843f02ae242c0c787650d26020a587c53302ba13cc297841b087a0aa449282c3058e1742586c43308d91e16446831910ce2bdc19c833b0e1a161c10f822501e21e142e8807b0cea2c2e22982ef0d55236646b87310a660d9c560830900ae01a405183b508661dec29784f109e613bc0ae812d0242255c579873891af0dc446b873113161dea46bc7310a660d9c560807f0612015c03480a3086614bc279815d01b2036c0068b0b01821cc42998739098e2bcc44a886f063224740f581fd054a235c49581e513e22362585c361041226244cb82a50c1a24ba584c1c500b20d941da4b078c6a0ab2582c0d1106d2c0e57f8501106e2234068891d0912123c0f586c7076e1ccc31a85990b6e229a39cc5010182056c52a848903d61b1c39c82ac960307ac48e489d8df2227257fc4c7099e20fa57ec1fd11092bee2808af98ede2b2257bc88d10ce22a457ac31912552bce26384b511952bc6452888d15a2229a577c6fd0dfe224a576c8a5115e2bae29e88a29263118c4984ae986e22a3c4574ae78a52213a572c4b514f12b8e06a891e95c30c644934adf83d6296256ec471096a121a56dc0c901ae07bc5538ad9800a10ac3c883c70fb61f8a56bc6410e752b56068848e95a3131c18c8ad095a71b1c3994ad18e762a9c2cc8328959f1b2c241859e959b03ec25345b18422161c2d84acb8a022b2654e88ae958f0d4c1a880fd13092b160808138958708ec1a84ac18382073c299440989ba)) (q (ReplayFast.packedGroup 6 0x1e0e0688a9e8e7322942888af88d6b1b7c36985b48d5f223418c801d0ce724a441b45a981d6228a2a7c783000913f6267883689f70a2c1524469809609ca095c51b082d007644f836700ce1cc400e835d076a0dc41c5838707122ae40348a8d02c6036406d814f0832107427e84fb124a00344cc86af02561de433989e50b160a940f2846911d622bc45588a90e3611ae33e875688d31c542e885a90de1063e02a89968257227c00e836706ba0ed455c8069070e019c0b18389151a03640a7841d124a18d41c587310ef61ad4331893115522b9a00ec89f06ce019c00e83b506c204ac3b8888d15a6063a140c22904b1063e18c886708d20ca40f581fd055a280415388a700da11ac0b080d90242003414082850106063c20f446b8f921e84041418f8a9e063a234c069151a1ce415642a98bf217fc470412b913e0d9c00e83b506c2019c0958469114a0aa428884c7111a11ac45387ef0182036406d812d0242297451d800d13ca11bc45182a712ae0a044d247ef82ce0584038806d12161f2404187a1054e27940a5841f0b121a4431947c98292051c20f800d13ca0a1415347a185060a0420f879182960032235c51115a104ae1b3812b0ede229431a8511098e018444686c710ce22ac2ff8ad114ba121c45380c101ae032453f87cf02ce058416d82ef029601b400681d3000a1e443c187db10561fdc3d08a8b00f611244c3816f0ad10aa603e8069151a058c06080d9025a04840a784fb09f2255c57988a51146144451d412b8c6a229428889d7115d02be29b876480c31444399401d913e019c564836713da262c095801d0ef20aa40368071113a0dc4086888d115e219c45583190e360ce419d892b15d21d5c10f822301c222a429b81770cea19e4030891d01ae03243e480050b2a1e443c187db1056204c3d58585121a03d2030c1eb03fa229c2c383a700c2137c4a68607015e15da030c58708d60f442bb85b509b61b4c1f085d8803b157c09589ed131622741b883670e6218d444688af10ce0c6438d8779158222ac03085ff13ae142428d8339067624ac5748757044a088c0bb8679082e1fc43f7882710561e1c40887a1100e01ec2a282ef08e203bc35686d1000a02342c280d7078a07ec00e4ae790ce229c45081fd0bf20eec2d04ac980ce227c4f6898b08d322942888ac8825727b44c5836708d222943bc8ad3025603040b08185072e0b1415381eb04221f2645788ab114e19042f889d7090a1682095c36713da262c1b08469114a1de45698731158201b4038889d06e22b9c041818d030a058406c812b0f92003410f899695cf0b1415381eb0c452b4e31a89bd115d1f264b5888c8257016c095846b0aed1e4e20b87930f912b060b18167055206140588397029e0b1420c841d054a2794339446986ce0d8444e83710e62157c288877b111a22bc18c871b13ae18d419c833b15d21d5c10f80e115da19d4154807115a6030409c84dd08d22b4456086ba95a7131c2888963091e07ac2cc82751583184445342a982c60aa40c282c5072d27b61b3807f00fa01a4546839702c6030406c814f083a24944f68a878ee222924f6c6350a22131c4f649638a22131c52a409f813e258a540c6cd0b3929a608283528eff0014103877f10521ef24b8c97106b128fe2ce86cd065912ae28e84aa93db2b4c52e430d8a222a7217ec30d05fa020a498c057126126ae14281e88f9f19bc32e841e8f73105c34387ef1056207222fc4df08be15da3c2c48512391ce60608b0082531f3c41087b880cf29a443d850100ce04a22b9c4b5099e20f2083c717020e0d4a2b8c4cf147d04a6255884e81bf03e406f406782521e14033889e82ab0404252406780ce0ebc0e4806706160c0c17d8309157222ac0a887710ae615c4041873901fa063c0aa813880cf0d9c0e48067076a1dc43bc835b06ba05444558739906e133c0688501115e219c573861d1501149632387b480cf0d9c2928501157201a40338837099e034452a81eb055a27b41524067957201a41b381c90a4a1cc41ae8067114215cc265873902ba27f409c498180b604044c047858252227c543878506120bec181850101062ae40db869d06ce1cc4581877b15f21c4407e835706a61ba437783231332092403680db026a04e40ae8051030e13843b285cd09591e1644f83670e6204a428089ab0f0a2c0c1da8ac115f12c0e1ae8af993a220da57bca5d0d8e1ccc32386390f692a1e44f8a87159f0c2c4554a878252227c1b38a87135712bc2638af315fe2bc408089ab06ba0ed409e805715712a1e1b387310a021e145438acf0e3622ac43387330c6a2bdc560835d07692bde45287310a0220dc0688a5514ba123c0f581fd08de11c41db8a01114e228c29785b70e2e13bc307860507c613942514acf8e62140457b8ac1159d2bde1da835d159f2b3c3b789d110892b3e4e88848950f0d9c398835b076a064456081c5036e020c4b480e1106e034408b47858f0a2ae251fc0d114a9263e0fe88e091af198c2db47ed88e61b42255c0d5152904a644f84ab02511ed652a848903f607bc299c47508e6246a21fcacf090d04a6534812910f505661ea89f4825310fc398889f02522bc428088a1114a0564185830305f60c244558867010611340b485690a6620dc0688a3b15f21d343bd453382b20b44280812915e2) (q (ReplayFast.packedGroup 6 0x2c3e0f5825c81c72c0c58786430fe9031626780c501c6045a599c6430c6e166453a891708ea031424546718ce2107a595c66b083d2bf63338b32947f1bf44db47d7910e1984442438185c60bb443e40e7906e034407341f186fe0df452340e7906e133c5a2889f0ed622bc37c8775115617fc3bb88a513da2cac07381f105c60b6c43d8b4f07021d2c37988a703fa15c41968b030a1e28d44d743818c6a19b4453836583fa28fa0f8c1f115fa2d42073c837113e133c59589ed06e22d3407382d105b60ed403d83650fae0ccc1c040e7913e2cac57e80e716a31bcc4534b2b86d208740fb887a95fb133c58085ff03fa29cc57e8571065a00dc2878a6f901628c2073c5ff01ce1a0459582b90d4e228412b863503d607f43a588a70dca1ca439585b509930f2420f40e7899e17fc5a686f9160227b403d8a8b0fae18d41c0874b123a0c6438c81ef03f607f407341f1899e1be458089ed0bfe29bc33c868116a215040cc87590ada2ca42648117023a1b14363869f14ea28c407180370916245c3f083c703e21672537c7570d4e1c645374b51951618d43a58b4f8e321ca439587570eb2107c33c842114692d360cc8b4982ea045a5a2c837099e2d140688b47169222ac3b988a5035604742668037169a0de41bd8ad310160cb40f781fd16292d3608e8037168e0e8416c8251065a202c4d78b1b0f1d2d2626780d1168e0bb4494821d073a0c6c18e81fb16912d2e0fe833094e30dc45384b498f122b4a5a3c03d034e04725a2c837115e1da43b388a5115606ac5a1c2ed07452d060d1856e95171ab45458453148d2cfe176839c900b2c644024b3d84ae005412d4b3b8086096259cc5030ad52cde3b4876711b52cd62128423091d2cce33688e096630bb41d04b2f878e253a596c42b091d2cae16d8043089a096c15d86aa96531124287856896331224214848a900b1e34402852090032c643cf86af100220242a28471129e12242148520964f006c592c54f0f852c8e59088bd0ece22e2590c76b163f1dd44774b1d8cda2c46379874a81cf17fc2678b01148e1e3c58a854f0fce010c08c844d07ee0fd423a80e707720f7458886d09637065c0bb8116963311cc2748488962f14f407b44ed88e6140c29d84ec89fb13f407b4b158f3e291c3ee854f08ea12242458429078d2c4e0b6816f0eb106ce56581b2962316043fa4a8b8d5a1a9c2248a8a961f2c0c2d083c10fe9267e4cf85b4961b190c5184b098cfa1c043aa4b07888615b2581c6370afa1672580c4730a0612221d3c355074e0d6257ec6790c6e1a9a57cc3c90c0e16b257bc1f715f92ba60fb833095cf150407b4ad386f20dec3c74ad188ae1e043fc4ac98c561a5a563c0c91583035c48d4aa38776167a54fc5030a1e29d2545c6790fe929fe2c386ad0d5618d433a85ad0b9e0edc533c3d507e10a5e381829688d71c042354a618f1e1f9c1ed4a5d8bf628ee1dd8a20946b14ec2a0894a93db00f40d4811c938f010c300825c938b0bbc12e49a588ea12224cbc6450be51d7e25284a90ebe265a4cec07b10461a1a4cbc6eb0b9d262e224894a930f129c23d841e930714dc1ea84a492bb1bac25144c98992010c300844d099a0fdc242856e929b0b7c1ce49318086134c4fa492f90121512495c443082520b611181ed04b110e649a83dc830716cc2d7843907a1042e386868f0b9d02d60c180b5021520ae16e8639129509a610f833d01c204dc1348138901b1c6c547839f073a1cdc0b784e90a8a023c3d4880c90530c0c1b083b4898720a4261883a905312fc26b883c904f1354268883a90431294253871307c5205e2c486f0901f015c23180a290170c6c18e87888097012c05148038afe1b422ebc73b0e6a143428f871d1461174e2e986df0bad1f6e2688a34896f1c2c25b47d98fb61f623e5c7db0f951eee3ed87ba8f631f6c3d8479b8fb61e6a20bc80b082d01ee405807a800b202c002478b90421e2a3e2c8270f891efe41387be8f5b209c3d647e7904e1f9a2c2c82b0b091fd6415899c8a9f20ac2a747df9056205a3d3c82b10051e8e41587de8f3f20a43cf4725905a1c922c2c80f0b09105e3fa841680f71e9c03d479f8f3e01ea3c7c7a300f500163c780048f171e2c002492585da2c32486c35f158d23fe38588fe8f0f12d451d44b7896e1e1a0c7c361031d242e2678a6692031c2448048eb8e1a2a8a2d8c6090b6122762ef89c6909318444c1481386b62572408c2c3125d1f2622186aa803b00743e447f78cfa1fc62bd85c08fdf22a42f588a08fab296c39b47c98956213a3dac31912511e9638983df0b9d1e1e23880eb09351ce61ef8a608d5f1e9403d44fd800a27143d544fb8a222bda058c51d14f1007600e84fd113e007439c877101621b0c37c8929109102c6357889f06ce019c00e80b1076a0d6c39c87710ef20ccc457871b106e22ac43380d10bfe1e1c27d85258c721494095c12b06560cc43f887a1863a0c6c0fd878889f71d5c35382db09f51e1e068871b0cf21a0433e8787104e1fc4095848f0e6610ac3da412b8a1204aa3c3c0d10f0e1f143d086cf063a0c6c5048005046a00dc00d82588f4320443c3832d03f607bc0fe80050b0a11d436844fb8eaa1a9c0bc82ef01bb1f541c040b186ce0e1c1c48ab900d2058c0b380b101ba053c004802d083a13ea39cc01d0e71) (ReplayFast.packedGroup 6 0x134c08e4c31858a0b240f44a39888228e2616c87903ee2192615ca5b0e652f8610185f117c1308624586cb0b352cce2cc8b3308e6122a5efc80b0651175e22685688a4b15f429240c7818e229428985d686af0d8418782ff1572020c07e83568baf031c45284c714f1037e28c80cb1529031e06f88ad184207d41028bdf0656031c3c485d70c9a18f45188bf18a1a2fc25efc6c9134e202c5ef4c2186620ca406380d30d920c6c4d3878917bf1cd4286851f17bd2dd619486c90e69037e06f8777113d141e283853b0ad12d2e38a8b7494cb19044de4a118c8a21ea06fc0df1152310445285df01aa30ac1f38c2106620cac0f581fd03ea081418b8319063a202c4338c31111a153c1b88797142229e428e88ad14ca20dc0ce811d0746022c0244a6580b60d7c61f8ad30ed222ba508c4b5099e228c41b87171421037e06a80df1696219a06fc0d501be20dc0ce84cf06560c5c18c839f111a0dc411f871514ca0d6206fcc2b00b6183406a81511882229426f832b062e0c64616888d06be08fc38a835517a6037a620c4c70a2629e24bcc35f12f130c6618839c987f06841d182d105e209f430a88aa987b022c4f54c3b86be03f409e417d827e05f409d4c2d863230b4446835f047e09ec04f813e98730acc2b7856b012605e43c74c3781aa0cc261ac7c50f1d30ce1dd84cb136130c637d839f03260684617878f0f12202c60f4c2f856a0ac42e04c2b98562282616c3170632223411f871506be0d42615c4cb01aa0eec4d84c298996122a613c6f70dfa1bfc37c88a3111a22bc26d823f06be04042a88c2586aa1bbc4ab4c238d9a249a610c6cd1229306e0fa82051016306a60fc0c7065530760fa878898370cac063854e9833181460bc587182b1bcc2d646658a5a19943a54c11838a3042605c527181528061838a00982727c44514c11836e020a607c663042216c4156802b805610ec1e84c0d811602343564c0b8a5a107a54dc6051535302604680890ad9301e3fe8498980b07541944c038e3a18fc39a4aa1954221ea600c1f5065120ae178864710552ffe1eb849e97fb201c2a34bf9844a088c49044c18e1203ac26083d717f11d7e1ef875e97f711bc2434bf9867a1b3c24e4b6596ca046a5fbc3770e0a25aa5fac67d11552fce2828bf18e3e1cda5f7c7370e6a10b45f6c505146126b62fd81fd077626b44964beb85d62fa60d683a297cf064409a4be58a7e14e44a54be3948e1e3c2a7880b01860caa5f0ca8106512f7e31e8a3097bb14042444bdb83fa16822fac5f503fa095a5e2c5e917892f5e31c8bd697b30b74415894b17af1c7439a4bd58d0219e44a547a186621e841954bd3804200b413c4bd1889a2f02317c44d0bce2682145c20f00da0ab4152862f05152f3e3b082cd07292f3610f85c497970ee41f84bc993ca21ea5e3c5e7178b19fc3554bc3814e03ca5e0c5e707ae0fd23b1c10114521294377876306a51fde2ee87f6977f1bac36f8a28977b0c8c38a824306b12eee3a586e50b5d2ee6226856c976f15943554bb588d61b142df4bb3894a12a453d86ef031a041a5cccb990b592e963908ba497631fac3f387a915a61a043ad4baf83fa229a5d6c47109312eae4d7833897530de416e83a0961b18dc5864ba78cfa11ac3ad872114692e96391894a9747202c1964ba18d9616fa5cfc58d0de12e7639187549317114c4c54a4f81d612f452786cf09352e6e1ea849e958f140c2878ac6973300c41e84b97878e2e5648b87e29727113430086aa97231b1c5b849c785c6271a5c7c7530ad92cae32d8b2a971b161c2ea497b8c2225ea5c5c3751713066c1cf4b87867a0ce43c58175170b1ebc07a4b838a9e2e063f283d896ff081419643138e0a2dfa180c31306012dfe18c837706752df61ec8b7b8fce28c25bcc5c10b7e089c49a83d896ef1b243ab4b7586ba2ae41a88353048a278218fc31f0642153a5b9c22904b52dc6381853d0ea92dbe165824694fb166c365848692c7142439b485791060d9c42b4253820a11f44ba412b8c4a1b4207bc42f01ee176c2fc86030bda17fc41b88a7114222a445580d112c622bc0958b5706620cac0fd825310162b4c1ce49638b0e29f43b683df114a228c288896315ba14d40f583b711ae21ea5b6c51113a12dae36c85ac959f147454e412b913e0344494821d152a1b240fb873510f604ac00e8639159d2da623a848a96cf05ac0bb856a96c715f42cd44cd823205ac26647fd8d96170a292ca310afe1e2207bc42f106e03dc44f87fd0a4a22ac3bc88a50a2214d443d8b4786160072292c83701a2133c29247fd906e03dc5b1889e81ef03442678331168e24a454a81eb03f607bc0fe86c90d9e0c7418c880b0a22142428d854f1512229c39a8a090ffa28c43d587dd0c6a0edc1e386390b6e010c08c84cd11561164302816b07ea22a41eb80f696cb0cdc12d4b63937a1cec4578511150d2d8616c837907392d7e036816696bb1c542c782430ba12d6e15e894a83ff0f140ff8a20903707bc2a747d18fa20bda20bc653082e206a5acc08f02392d5e17581a707452d5633c875693370e2c4cd4b538a36191c3994b51822209623f9c5870c0e16ba217c0e710cd0a4e01b87f283db07b411182568523069c3c7406385260a442178062969f09740ea825a969b067c08b4b45846a096a073c0e71159)))) (q (q (ReplayFast.packedGroup 6 0x1041fa4d558f0620da4afc35d1a9209144af4d538df222ba692ca150b0e18143798d250646090c37884a10ba92f4e1af823f17a6354a692c5870cc219c43798a15146e00c400689991a49354e4cc83549aa30d7c11f834e9a9f08fc1ab4d4d993e0ee45184d4b847e0d5c13d4d49839606ec04145fb83fa17ea4bec6f3042225f2145c60909ba0f7c02d89f10516103c11c80fb1a05351e39b85091a7535161b982dd0739350e0df80829a831af44964d3f8602242269ec693137d34ee35e8bd716a628c269cc2430ba934de557890c92ff08dc4bf4d358426019401941d180fe0742482c4c51209206e361832b06520064064881a9a67015c0414d3185da2e4a697c897113633fc44c4bd3809e0d7c11f834f06aa31ac5e9809f026924ee304893a9a5b013c010813b013e00b41394a71873a29c412a45fb8d7e0eec2fd859e9a570d6c11f8a330ebe18246428c451026027436d8106937f17644df85d092bb136430683df12ba17524c1c0e1130534a632d85b49a1b1af436183291a1a1cd2635c23f18d62662693cd2711c217dc4624d278bfa17c44614d2588fa1bc2691cd1506b1271e0fb89c69a43180c2fc88c29a3f1b0c19448cf87c2233c54d88d0986b096c15c8c349a3b0db458e4d1b8c0617fc4624d19924e233268bc50102bd34561b8839e9a1b07ac6864d1381c2344610f8af786e20d3a55bc68d0ba1218e55b8af710c5343e2b784e90a91343631a85ae996b18d465a4d0b98720e7a482c6c10a222412279c15d02ce13cc0a74d098c8216721e5c9b9094d013602683cb08b6104a512c0d1144932163048587188a24ec64244f789ee1bc2683c3b107560d4a682c5010e95340e1e6800c9a031f5c444866311d933fe35e89e899fb23343368880884b15ac212856c99f70eec5044cf985e20e8267bc08d0d5533d60d68cf385e20e8a5a0c453168133c610f80e1069d33be48b87ea99db07044144ceb86060072674c3d70931339e0ea89209943191c6504ce58c8e1cea28fc6470a3e1cea0f6c1ed0d5a0974544844d08a61e540234ce381c228fa670c7b1153d007e0ae801f00bd337e29e89b681a7034c1984c35986a08d266ec0c90655336e3638b0899b3327c518424783ca091a66bc0e1093d3356284894a99a707f412e4cd18d8a170250ec7171439333e5698be985ca2fa2666c0d7066130064058c010f11332e0fb825699930ac412c4cc7814e0cf2662c2e51295330e19080e506793306288873a997f035c4054cbd8d9a1afc19c42c185821a6265dc0c90a9d32e61b8839c931f263c4394cb78c82168265ac6bd0e6929ae0208a6a81a7034c4054cb386da19b4395874a966703445bf8b33065932c61d880f6995f153c656c7c3046932ae2fb83bb09963082654c5111529329e3ac82bd0ea9329603d8822994706140a74acd8aa211f45664ca18a2a1cea64fc1fb03de1e22644c79b0fd5320e1ae835295972b2c0d84c7b86321c24114833c96d71bac5b54c6d8be21aaa269c36100aa04d201fc03f09a5303e1838c0e93971c5c4e54bd985e22f625e2c319140d134e2698a6a97431c0c63d48fd8e1623f2527c70b149d279e2628b2892ab1c1c5d040538426014a3afc35b12a90a2e386875e8013002414540e7849a039a49dc9e71275272e26e89ca90270d6c4094a0185b62f12334c66914012eee3798bba92c71c7c4b1499f8de6267a234c30508d128b63718c888bc317845164c618c26318260cc71118d928a638b8a28946f161c51b497b8de625ea276c72309d92be62c38af8947f12d451f4a338e2e28ca57ec717190519c63308c188cbf197c33847d795fa1f5a085c58d021532760f28248993717a41768256993314042434c978af617845514c958da61b7c0c14c93889a0fc2648c3d711910efe1df82050b3d323e0c684f50ab9179e2f383d717432e8424e4c8d8dbe1b4c2d740538c260f340298c5f0b6d321e11f8715171931461878c5098cb19b41564469841e11a24aac60d0e2a08fc1ef89550baa0c3c17f8c8692ab08fc3068c6512a92df629e853b16f9279e30989e698cb1bb436f823f0c1a31925c6c6091719322e1db83f0966707d45994c898dde0d1c2564c878dda041a409c81304760bfc643802304e9321e03f805d1025041e55c81070105321604e805d04f1310e2f3867d1885320e23e81050959320622781ad0add31fe227856c949b17842bd8a4c98fb113c1fb4c7b8a7a0a5c363849883130d540c4835098f300bc1e84c778e361d5263ac0e1154931ce1b6887c890312043784c718c8a080c2ee4109864a0422637c85506ce2202636c23b07220d42635c275004609ea501c32314051ff63fe849c80a7014c1e6840c98d307cc3c44c678c9226f2632c35104f6016455c4bcf847e17441a8835503122f3a631c70106f21a143ab4c6180a6084c13e4c5f886a11b23fcc71b08d5115e3fc845698bb1c140f88a4718b715043ac45dd8af617742ce4c598e021fda62ac325157231540414c578af617742e04c5582060d4a629c05b04f9314602c827c987f06ac61f4c4f8646090c1aa4c4d80be04f2010c139004204f2625c00904913126191800c813b09d404e8278988f1c6c53b4a33864a28ca622c213041600324b3c8e5144623221a7c967069d310e1eb87030a7a16fc362875493b71be44ed4c3f8086) (q (ReplayFast.packedGroup 6 0x21043b789e9108910c61b1823f0a52013437b843102020d7c6a88a3306aa1bbc191854d139617cc45a88bb116e24144584431809a1e0c22c4363809a056435e8875125a21ba145c3f3136a0112026c6ff009a354c145876b111d0a2e02686ff112a1bfc37b8d5315de1e0c41a815910ca042c44884d10dfa1bec35f87670516226444b88f50a95042e26e83df00b6183439c810b082210c420f855513c50a2e3b388990b0e1824379897d10f20b9c145889109a217f42268a7e809b354c3b58d5502b2354c37e86fb0f061bdc2948101009a0e4c129835f047e28cc1aa86ed0dde0c8c4e5854d0bf617cc45a800d116222dc263800f009e0eec5578d3f010a22e422683628be708fc1af8d5307220e4c1b885f3001a013c69f88aa8bf7176c55b8d268be723cc43d808308d200322a6c6db0dda08fc49d899884a70564433404d9aaa14a408081591aa61bf437d87830d7e35443b3886910e621bc02688710be2094c43584d10a9711341df8cf507760d8a129c101177a35440ac8d530dee13744e5825311b21bbc00685370ab20d642638051048a020c46d8947109501360ac8d530ece04046a888730e4e1bf437d87830d861bdc2c386f3098e013443585fd089a0cac06b8cf506520d8c0f583b7090a16d42b486350a6e2bea026c4dd009914a637e88a28993191410185f286c70fc41fb83dd191201120acc1591aa61dc41b186ff099213fe5418894899313241b181591aa61bdc1c5835d09fe0404641834f12be1bbc10f876f1396346c35e86c30656030406a8135126600d412d82d1076a215c496888906ce217a27fc6fd06c6234c6a088ca89931e0c1b18459908e350441f4381805e16ca1b1cd530ed605666a986fd0df61e0c35e86c302b212bc1b183810abe136c26c883b0c061da422c884687030e0445a84c91a8222ea264c38106c605643c1883909ba22c426485fb116d13261c0836302b21e0c41c84dd116212bc30188b50dfa1bec37c86c30b0e1bcc194893310362c8c0f5887d0fca113433683dd191616d21c0c38106c6056425786fd0df61af43618d5509ba132446e88c10c06116619580c90652206c39a8737193e1f943fd842d0a12121469d83dd07e226d422c44c9870232b21fccb43167e33d46988bd703362d6a1c0ca9b0de6161c2ca8d530e4e1cc41b18159095e1b0436183f909ba357c1958329126607ac1c08d010b6a28dc1db8887090e03542808d1d10b90e06361832903de07ec0f5893306561bcc37e86fb0f062d0c59f816d01aa03241c088831182206c33687e50f6e16d41ee81b1076e26d21c0c2ed0de633d427f844d1a620e0426444ff9512153c3ca8a47008e0ae412d44c98b6a0af41db843907e10fe637981590f061b0c194893303d620cc33687f309c90d8e0ac84af1aa61bf437d87830d8622cc41e83630abe137c45f86030bf623346ab88ce86c71bf43618cfd1a3105666a986ff0dfa1b0c37b8d5502b20d8c459888f0aa22b340808957094a1bbc373847b09fe25c40de8393155e053c3b488bb00ce2454195857710a2030404c815e86c705646aa86ff0d8630d41b1868d1aa60fe412681010eda347c64c898e86c71bdc37f8d531aaa30d40ac83f9049a1bf437d86bd0d8614a41b1889b1a3e30b40fd81ef0992224430189150996213419581c30182032409f89170e6e00d43f5848507ba0fca264c3df0992152c3e744c98aa20f7c303854b0946042c2648b6a8a531bdc6a983f90aa204044ab84a50dde1b9c3b6897106e22cfc45544ff8d260e443b243f98dfa1b0c4698d190dfa1af4361891510aa354c37d8d1f03d607dc0fd81ef11020fe4467832b01921e246a343f995de264c2948aef1326181c2c381c30dee32d43f985b70db20f241e6841f0a9a15dc1fc85d504861b543c884fe9327181c347810b0cba2d742db83cd07fa003407c80d9132530d60ac8af18ed2354a0acc15915371b0c493cbaf0651236e06d8d5c8d1b249c44b41598d7a1a3445a8159125a22ea0acccfd0d1a22d46a98d550dfe223c02688b10e4e0564361832b01aa21444998c7282b31bfc44781010df22c8c26386f30c061b0422683810e96140424487db0ad203040c88537026e129401a8158870318d433683810d591a3637f868d112a236c541cd411135236e2638587049a354c37f86c10d861c9c379832b01aa213419481eb185a19b41b68b1d0b6a1404541468d99fa161c6aa8d530d7a1b0c37b8101186a01346b08af11182237464c860311b60cac3468605153634341ea86d912661cdc39a84a71106121431a855905fa356a6b0cc35195b3504456404d82020f7c4e582530c0e27c446c810b08f609141218559001a020c026841e986b04046a98c35166e326637f86fb0d860bb42ff8b43065606440608137006a2cfc40d8b4f04b60ae46564c358de6354c39387310202161c2ca86ff0df61b0436184c7186a0cac06a8329126607ac6808a370b6a217444383b706da326458e4d5f8ece346a61ac2ed0bfe2d0c1958191033606b40608137006a2cfc5a78c349abb06fc09b4cfd8dfa22cc4658cfd1a82234a67ecd530dfa33f43b388d099fb1bcc37e85950dfe1be43618b43033606b459f8329126627ac0f58cfd057a1fcc69888be9ab71aec6acc44307e1355e1958b43167e206c06a816d0fca1edc1ee81b10122) (ReplayFast.packedGroup 6 0x21d237bc7ad01551ace09686b30ded206e604825c8e931fd43d580aa8def14a447888d5125a144454a86c90e3a1c7c56e86f70e751ace26e812d095e1acc47888c9125a144454a86c90e3a1c7c55380c91a9a0ca2359c12d0a511a162898ae4825b04b444f45f396e216ec368412d825a040407088a315da28fa096c12d114912863c887fb16c2206a1fcc25d03030224565412d915e007c1998181025a1b6c37488670a96043425784e10d660f9c441887b11460db42f982c8825b04b42a543cb87ae214a099c4710a7a272414b875b0e421c8c34287490265078e620885482670e8421284a105b20f5c3dc412d8302219c27083e7003e12bc199810d0d6621ec1b6888306e20dec57688a3147e0b24280814b07960d641a9812d0266059c5468161048207740f281e700e2020c0a4865f083e0a9c39481e282971b4c36e83f882671404086812d0266059c0b0806d00e20034052814b083e03cc30e8ce09107228c29e82970eb622a436387210e4619f43428a3f09421d260cd81ad0cc11ace4548aed11461a362798a3e8cc32e943578b190f5e2f0a279c77101561ebc3d68ccf0ee21d6c1cf8685035a1aba250c3a1084a15b41758ad085930dec29e8787147e15ac5e181ad0f5a2b4a151c6610c1e16ba0c0c01f0e2e13741f1818105461b6c37486ef064612b4250854b06da0b241a782490102157429383f885930db40c6855d0a4e2c7434642a38a961c5c0c08355003e0d4c164824903ce077464e84dd07c612841ca8535031a12b436c86e70589060600f84dd07c61c5c096813303021bbc1928323095a12842a589b906da220c0ae41818a9613cc099812d095e007c26e83e30e2e14d425082a303021b5c36c86f3095a14dc4dc816107e614043a482850c6619d43aa86c7120d060638b82a303020d640ee81e503ce0b12151c6e70e520a8a162c6f108f6197c3a582a71816078e3be86b30c6506061298717068221f40c081e3058a0e540c68185095a0fcc37589aa858b0b1415f8c31054e1bac31682a3895a26e41f941e3841a078c15186f10e9611bc280890689e7152c096801f09ba0f8c1298133025a1c5c29a84f30942220e036800c89e721f427983590102092243ec4f3030a057243cc53d147d21be66f88d290af22b443d813192e6229a00fc89f003e213409884e090a314f411f8715052e1d541b8867506a21bb44df484d86be08fc38a805b0c1a25e413d81eb05a20ca41ce8317143504c61af823f0e2a04045198d5106aa04c41b8883f862e0e7c1958191018220e609a804f001920ce0d18c7e803f227c00f88a49037064c1d1839f05d62b4a0c9c19303421e3a3fdcc9f01a51e4618e8c1e8f07035c3c446f7819210ac66c8328803f007c45784af0ee213741f385b90666043437b886d0a7a1b0c51f83db12ee02aa3b8c37b171102ae5e180f301560caa37bc4af09ba0f9c2dc8b610ee20e8c1cf82eb06f61bda3b8c19b035a1bde53088a30d8714f45d646c18a7a0a5c5d08add0ad21c8439183db08462dea35fcc410d7b0c3442f40d381a60ca200fc01f0a97310442744ff963a152c21b84fe8be714041fcc74b0cce1df200fc4af003e14d42948877119223c44d683f88a6b0db445784a190ce10c635e843110f5007e27084af003e21dc46486030be6239425088f107f324b42888aa70e761c7438f853507720fe420b44a18e2a34943be401f8a52128400f46bd83f63332250c6f30d1911062ae84ac803f1384080801f025a036406d800d02631c54627401f8a52007c09984e102021c54098858f0646090c5de837103021bc425085d90cea1d5c36488670bf6249a0c0c00b0e521cac65183f28263007c09984e102021c540988007064a11f40c080bf0296107c296816708761104038874b042e1b942da868d8cca219a098c01f0266138438a88670d1a19c437683171332199419481eb026213fc3be468d80de0032338c5fb0ccb348449386cd1142229c0fe8aa28bf7161c378847b16561d2c3be852d09fd01be3958729083e14b403781668be707f41dd859f087e29742be857f158d10fe1dd843f143d152e338877c803f007c294c30d1159007e2708101003e0c5c37488670efa199449384ff8ce219841e88031146d007e38a836306aa0d4c09a8245072a01f40c2801e86c7049c1b1445981b210f606d800c886307dc16f8b61073a0e8c1bd81ad17be1e3a098c06f079e00cc2da8131087a059a1f9cc0b02c10f2e0998363837e2582129c47d020a02fc4dc8afc837b0c9423e8105079602fa0c0c729173d05662c78d38821729ec252818703020572026c04d0df622a2026c6ff1aa60134129876d11321bfc1298d53009a1a7408587691a5d042e37f82530dee354c5778783106a0564432810b112217f402684db0aa21af436185870c1223ac0de87691136132c1958d0d0db21cdc2518501090a0f546ac857684a701346a986f704a608fc1b1855107e604041af84db18490fce6a9804d0eda1e0c422878307e621042188cff108d10c6578804c87e71e0c37b8253047e01341b18d530aa2257441d85fd02b21af43618b8d07aa1da442384cb0656035c39b84850a120fcc4da8d3b0f3201121b1c04d0dfa1e0c41e8c2704a5013637f8363009a13fa1b1c529009a354c3c186bd06c608fc218838b06b60d3c0808d2b108e))) (q (ReplayFast.packedGroup 6 0x4ce00f81010265003e00785b9003e0ccc08684c70a9607a4040c8670102228a0f4c10112ae026c09d81e780a2266204dc717020204ec09c809b12c107960d2853d09760e8c3b8839f0ada109447d8252837f1c6c29e84bb153a14542828c6318ee1dc4341894b035a0e8c0adc0930ad9048616f81f7148629c40c88408801f227c0078121003e04ce086854b01b60364006832303a6131c0608333061a22b443385ed0102228c38b813306e20dec1bc8359043e07740f2816902b622ac33e8c9b05da1aac5c98c5703f6114c58a415b86da199c15382ab05a2056c12b81fd0d722eec453416995d221ea099c94d10f60db4097875908d614dc45584a70cce1b6423786e717ba1d2a097c6c90e321b1c196848903fa140458e88a6801f227c263800f0666043443380818d8614f451f847102660dec1bc82c90102143c281812f1812198446e894a825f140c28785ed07ae14f412e825b03fa07ec2de87550e422a7c51887b10fc22f0c597408186f60bac37b8ad2801f003c45140338a762ce2007c54b003e003c201801f0b72255c0df80511332090402b812f00661c5c0de810103d216e438b8101006a0c34040801f12ae015c0288359043e092464e81e702d20ff414c82c5114e0b362bd85df0b850b162db85b30f9e155c2004299915a0a1c43183fa850f1bcc2d941698b72255c0808717145228ac25286d908de11ec4dc816907f6218c143887503fa238a143c36d058907a604087170b720dc419f8341031a129c25286eb001a0ffc0f48287050a1a6c4c3807110fa0a642024287862a0a1c31884048483007c2dc8957037e1c5c0de82cc837f00cc00f85b912ae1c5c0de8101026e06440da81bf01060bf4006899904820d6461886eb0b16129c29b855d08320f4c583841285fb064429488670bda290c4b8887b115601b41b682fd0cce0ab2019c01f0b72255c38b81bd020200cc01a8051059a18641ff8999001a07741ac8371031a129c23d81eb061a219c45685ed129a25c412e887b0cbe22ac168820d0d76229c33a8a448c33040438b8a29094a1bbc0068c8f03ba0d62166c05102021c5c00f8a7b1a660ffc4cc800d04820d641b882bf059a10161868867115a17b44a6897110f622ac33386ba806716e44ab8717037a040409b8191036a06fc0418717061a00cc38b80310052104c221856d0ade14dc28084a70dd61b6423d8405043222b40a7836d02c910162d6843518be196420f44038b72255c080871707aa28a45df8a7b094a1bbc36c846f08f6020403e81b51372323c09b8359006a014410f824903ba05a432a83fb8c32219c2f188a682d316cc2d783b707921f3c24380731a2d003e00f85b912ae1c5c0de8101001e00d40288405080628a45df8a7b094a1bbc36c847b001a05a429b8c8f06b2087c0ee83fb0bb625c42e1857b1156183c45343fb87ce0f642ed830d07f6186432acbaf10cd186612c886687f7183c2da83fb165623b21fdccf51761003e00f85b912ae1c5c0de8101026e06440da81bf0106003c019c999001a0904691400f8e2e29ec1fd83d50322176c2dc800f110a165430c869d0fda00cc03688630caa290c43347ed8d3a165400781eb04320a3432ac57b061a22742df89510d060f0432a8819102a202c3c087230fd9221638b8a7b07f60f544ae803300da257c4388a431109257e2ed860f12be25c633e87170b7e1714362821f08d61d541b8853715760d624aec8a703d6176c307821512ba257e4398a43110d257633e85bf0d9a0ca24abc1010e2e0f8c5148a7b094a1bbc040807d036a323c09b83591896017a4a3c1d50b85007e00f88ae92770be41828082925b23bc493cc7111150e5611b835f041209cc17c839483a314042eb417f82fe07441ca4301847609ca00fc01f1149014e1e68d3500a60c0463047c38a9e1f0c118491581b20032483c4990d8e1b2c3ac8d110b85007e00f889e91eb241400680d911e9241602780db11eb04b409a81b5010523ae100878891bb1a0c5b8436386c622a44568771137a2a7463b80ab085a1414341899090af2bb41b1c8a911422ffc451425386f2024c5d289a91295078e4d7832a825b01540df8134803f078c00f888303c6094c26e86bf04f214f4671812c84f30c34469412d91ba04b402d84dd06be0d8c13c8135036a06fc47483710696027c46d827a84f3016c1af8459046e25941b888db04f225fc1048856919f06d46a1436386be25bc1b141e384a6078c26e80e115d628fc45141e38a96078c096825300b613741af801f095e0ccc08688a911462bb4238849b09e621ec1b6814b0a0212242b580c117cd078e12984dd025a12bc46781e311bb0c8c192812d00b60d7c46e843d02692376096805b09ba0d7c00f81bf036a23a446e88a906e2236e57688da91d326141a748dd86860e5415f827a91b718545fa875a919f137402d835f095e0d5411b836303c7078c29e88cb928e213a1b1c36308b204d2129c01f025a094c2a548c193be04d241ccc4110b5094e270810106be094c06c80db18921c5c1aa82370019094e270810107c6094c1928323001a0d7c0278135032206fc0da8083047634541a7425382021c5c1af835506c6094c11b8838912f0f5c361488f888a15a2441c30d11d121de18688ba825b04b445246b3873a0e7c1758aca825b04b43598877061a) (q (ReplayFast.packedGroup 6 0x1aaa323c37b06f21acc4de86390c8e27445ab8cd48d670bb41bd837906ee1c6c2ab855f0bfe26f431c8647074624f454e81810a120794355867d0f2619a232fc65f0eb11a6e38b89f28d1b202c5f1829119e519c60b78aca8523065c1484669969e2d12333c04304b5199600d880a8cc305ac201465f96c20e7c0b786b28cb32f5c20c4619890a0cc20a3c64910fd040e0818147017d17ee02a813e896711c42598ce88b6f1c5451e458b856a24422abc74d0732005a2a5c01b091d041623e8105094d14d6021860304b9122629684888a0b201452d40e78e7e039a00bc017113d13fe15c85c089e7144c52a44b98b0e15345e744898cd61d2a225c79b0ffd10f66018cc48237302408d44319806106654a832b0a1229ba208c3c1091d0fae28784490add012638a823f1289005e452800f15fe0fac28783ef0356242c4918929043a28941d1837704a2012400b43ef801e20da1f5c00f15fe2c1452940178d9e0c6c18e8a09002e153c54487ab0fba0f1c1f783eb0ada1b0c57340498d9e0c6c18e8cfb14120f142a787970f56012403a8b171811003e00788ae880700644ee80a70805103e0208bf8880307cc2004403873a0e7c4b5808f0562339a1cacb13159505fe33e8bb4801f003c0bf8895063222d41bb810d13ba0e545fb43f38b1234a21cac39d073e0cac158808f02d60b3606a8aca83cf079c42a422b9132224c6218890837f291c3c78c1b01a505fe44f82cd021a05fc2878377073e066c0d6856313b62fdc3ad82bb174905fe0bf83190656035c115417f86ee14f45d58377098e14f41f981bf11fe1b0c3ad81ad07ae0aec1ca817e84570ddc2638bf706260d8c5b380f508061ebc11586af035a0e84049856e8813035c5bf41bf86ee14f40df86c30eb626bc2de8338880b03245b44403922e1e2c2a787af01ea01e403a8b6718ba1c8454f44018a9e2fa452343ff901607cc19443fd897217bc1eb8c0687f714f425c85d687e712ec29e837713b61b2436387210e460ce447f84990eb615b415d85bd07a7262c34387b9104a112c3d440538cfa014a1cac75b0eb21a044f38ba486c703244d2434184521fc219fcb7706710c5612d82fd967a011a166c00f11190b2606a8a55091211d464f429981ae327c5ef427999de0f6a120c5d50b9e07745b741e581222b2a0adc08f02b506fe361829707b61c8439186c10fca143c3fa417f93b61d6c390899c8297011c00981fe82770ddc446412f992e239204fc4730a91003e00788ae81030c7466e40538b821b14584401f99b6126a007c8a500a621dc029800f003e0204097835f15e609e404f80e102fd027e11f871506be052a040c0530d7e014c0408af300a602040078333021a09e429e809f00b60d8a04fc053010209e404f80e1037e220a04fc0530102003c1af801f0666043409d813d046e25940da8371013e0e5413d829911b622a20dfc1bf10dd04ee22c813a8103003c00f871701021afa029c053113d05fe29e849b0d8e21420bec609188a25e2029c01f001e014c0978af3047e1c541af88a30a7a2144363849b01c2052e6a8896f06aa34b44a0412f847e1c541af8101146635444b78d2d001902061af808101b205f2029c54b00a604bc454800f03ca016c1af801f066604340bf853d062a28fc1b6814b01c2140409d80c10f0d0796454871711f2003c1af85df02fe14f412083d7114105fe38b88a2825f014c38b83e5001e0d7c00f812f00b60cfc0f2871702fe228a0f2c8df0c26103c4bf8d0282ff14f436f800f066604344538a3f0c2613cc4be887a825f014c454871711ee228c44b88a080a7014c17e812f02fd06f630a81bc82ff05fc063885a82ff228c0f2884e825f003c1af82fd0202007c164805b027a05fc10f8053025e0f54166883882ff05fc1a742fd801e0b2402d835f003e0cfc0be835f00b60cfc451853d147e03844b7843d02750b26007835f003e0f8c09788f906be228c29e88a911421fbc164405380a6152a050c05b06be184c4bf8411081e0f34006899901f204f40508960858b310442c4053801e007c1628053114d05f61af8101010225bc21e405386be016c19f861312fe003417e80db07ca05f4029433f81f2036409d43158a7a1a3443d42fd88b20202162c00f06be007c1f1812f058a233446f88c30a7a12ec16fc5eb05930f5c12042c5801e0d7c162836d0efa084430888490cd2235c02783d0858b007c007835f07c604bc199810d053322a4451853d11f221ec279885684a71624319424199ae241a0f4c5130ad1079e42d885d1886214a0dec463082105a6528813c825f04045d9400f801e2292090c1750935003e007889e8217302412d400f90ce14a409081010e2e042c060800f003e152c06d80d9133200344548bbd06e2131c2a5816906da04bc3ac8537094e236436c86e70ce1042e433810b0243043457983330ee22d845f58aed11461abc4db87af0155042e294854b003e003c08586db0dd21bbc51488a907be14d433281e70861042e2a58717003e06f4080800f024222a443d836d03d209044ba83df11b2042c647806d177a0032120c6650de617ea0f4c6e70e521cac25389b90aba06d41f941e789fe1df2099cc230b3d003e00788a481371e443fd400f801e227a040c71702022ecc04d813b03ce0f8a007c00f02662bcc199810d0101) (ReplayFast.packedGroup 6 0x137c38d80490b2a2a7428085090a3626f41ca813b1146105c08087170c6a187430f87550a6e129c4c383c916d50e5637c837b06ee04a420c88370a160e5423886f906f60ddc41b80490266165428584170c8e18843aa86d10a6e117c0c883a305d62b4c65f87a0872b1be4425864703861d5429b845e810f142c2af8087072904a64568619087a0934285855f0e36012456781288c3322b421e850b0abe0e5638d86f9159e0e741cf82e505aa0e5221ec6f9083204cc41b837106ee22b4043888d10f60d7c3318849087a150e0278998887b0d7c30882111092323402a890c810f0de41bd808687ff0bd4183c0d704ff08041984087953a142428d843d010226f460183a30c7e252c51887cb010e0bd4000820104fd0bd61ff878882531be40944133826606c62858773009222aa099c3070a16157c30c81330a86238a099c619060e142c2af8133036222b2099c133115906c637c80490e3625cc094c757073a0e7c15a808f16260bd409481b0826717e40998a9c8c33031c56788e28a871c6c37c80490cbe150a183c049060e142c3b988aa860f142c1838501153a22b2285c6f90aad0c1e453850b106e04ec37c84190c7a22b41bd837710f6031c42781c308be14dc30c85db0bbe17e44548867047e0d7c1838a848c33031c427871b0df21cd43268755153a1424099864710ce228c1af8980826707f430c81328c7b25cc456450b914e04ec1bc837b06e21be441b88a1115a17dc26583bb0e362a7420289630e6a146c31e894b0f3604cc04289b51146219c1ea810106be142c474479b88e20eec53180d70a4a1b44193859e826707f409944bd897a250a3c9c51b082d1d4e29e8a4e88af109422b856c886303444d983bd086118fe328863f14e9005e0268016894311dc24d4031806200321fcc37906f612841fc83a28e7f0f5c25987530b7d103e01d840e8d73009409f468d8bd6177c461431391a60404423404980921a3435c80d106251ae61bd83790cc20122346c049145e01240ce8ba90d190c4e02486f9099e1cfc2ab855f06261cc435c43138d3a1be420c40498df20122166c8a9114e304c4504235846a21ea024c69d00920c4c166888c8973075448e43c382d62c4c364833a867f0f0c24741738d02089419f417182e605c44d7833a846b176c2f285f1115208d445342cd8d3a012425c839d05e20b7441b879306be0b34454884d0aae157c1cf8191114219c456584cb135e05ac4db832b1146030426d8ac4859b1a7402482cc897320dc3c9869d00920d7c1cc80d506561b24063846b114e12e445447938d3a01241ce82ed10cd19c61cf839d011e19c2200c201080110f616a843c8ec7035c65d44b98e2a12e221fc4c5087d1d2638a87628d871c543a443418e120d02258c4b10d851dc63888d368def183437b46b38de61aca282c71b0a090ff638383fc8973182425c476386b6352a3a8c24d1961014e380805282ff1c040bf47498c122f4a2f3c7070bcd178e38b876281ef093407b43418bc60d02361c7030d851ce638a8d4e8def137439c46eb809a29b2081c325020512ce38384b2837b01640de42a38de60a8a35fc70714991ace2938cb289a7072c269452b809a2772285c4db1399041638b81048927157c57f43f38de60fca0acc71502b10b0e2ca8d00848f0b0c12342358b0e25f2055c05504e501261bb888d01560dc420c8235106e0d7c02485e50be222a43b888a6809320dc4278557038614ac1bd83790abe012443d836d09260c5c1918325065600340608b5e892720dc1af824d06e216dc50e88a90926228a024c2e70746079435586ad0cea19f432288a90092229a249c4b50d6508d6055837b06f20ddc2ab855f10ce17fc040823489131bcc244423585da0e8c0f281810d562d3c12d825d0cfa08d40fd8b24891b0c7419540ab82760dc406a80ab0942219c1af832b062e1b242db8a1d1152124c45141bf8bfe096a055c1a1094220c406a837b06f20ddc2ab855f15a61eb40df85e50be217f442186f714c2210441d823f01560cac4f886cf093a20f20dfc6af10121f1441880d506561afc0df86cf0636253c246848b0462142c37b854500a5115635386ab084e11520d0c2f103420e8a35fc0d30cca0caa35cc5050eb22c6c375468d86f6198606884cf06560874367868d0036122a20cc41911590c4e189839f123e198452c42cd8aae157c33e87570eb60e741cf86c902de0bc416e82cd06551ace249867d06e21b143a885c119e2007a249c5e50cfa11c41bd837906ee155c2af87550926035c06480d50d660bc4569880b0f12160c36846b38d660e8a20cc4191155191e25a87530c3e1d244db45438e361d5c2ab855f0a860e7415a880c8a872a74284851b0e362a3c3ab839d073e150c15a843d1225106635f864701a2133c19589d10d9e146c10e848b17ae006c20c464786ee191c446837b06f20dc44de86410d7220dc3bec8a9114e0d7c3b8c54d0b6d1ae654e85090e362d4c5ec86b88d1b0c6c346449388e20cac19886cd06360c742df85c1092608c4593848a8e7f069c67c46f78996210c2b98abd1075191e32388ac8a0b1c8439185048dd71d5c3ac86811001141636385048d83155c2af865e8c8f22ac32386bf8e362a745a98509073a0e7c5898bd88c8f191c43346b98e36155c2af867d0bca0e8c49e86b383ca))))) (q (q (q (ReplayFast.packedGroup 6 0x23e61b08a8491ef161c37848eb81fa1b0239fc3df0e7d239e16e83730741237e02a813c91bb352409e48db8c8a2f823acc75900aa2ae246cc2e31995235e1b083a912b622d607e834e8b7319f42f283d7179a16e2437c35f0b6d1b5e36d86d70e1a08fc1af835506a204043b0886e9073278448244039072100a454c40501ae149244ec541162615aa231c0cb1699110638b8a290202136c22041b18c2a118c0d845b987ae17ac33e85e701c22bdc0bf42c78b720b1a310c6211151086610c88a88f371e6c45447598eb222a2240c4811151225e2dc8ac88b6f16dc4544895990e22a20f3c5b903cd05f60be88a88483090445447398e7222a2442c945115115362a688a8910731ac45448779aa222a20acc15911511bde37b88a88e931d2445446c38d8622a2437c9bf1151218e64288a88ebf1d7c454485b971a22a242bcc0f11511e963d288a890a3305c454484d969622a2425caf911511fce3f988a88b6316c4454484993ee22a2122c245115108f611e88a88b9b173445445cb8b9622a211cc2391151090e12188a887bf0f7c45445c98b9222a2349c69311511a3e34788a88b1f163c454423f847e22a22e3c5c711511c3638688a88e271c4c454460b8c1622a2304c6091151183630688a88e2b1c5445446078c0e22a2408c5b9102109262dc82488d2f16e434b424b8b72092a2ecc5d91151174e2e988a88ba3174445445d58baa22a22e7c5cf11511a562dc8694908716e447345938b72164a2c6c58d1151161e2c388a887cb16e41f246178b72185a1f1c5b907c5210648488a88c0b1814454461b8b72186a228c4510d5520e60b5839e8503010c140411b8352046a3c9c4b701d6289a3c8c79306550ff6356837503c9064e5f88bd707f9034e3c8819311d6034a419c51d14a50ff628f83fc904b016c08087c912d23522406c35d076a0b4452580fd026a29441a74805842a16d2400c51115ad1f863c787e112951ffe226850707f614f428b856d106606545ea84c50d55049e6a4812712d11fee1b48b1c89f7131c27d47f181ae26c400d83308fdf016c1b0827c8fdb288451883c517451f860d38b028fbb069c51847cf97aa131435347cb857a1aaa3e4c4dd15590a8616d8b9284370a84014821a84ff033413f429385c60a4a0b9c37d02e5039e39880e68f8314743c340ab86be0c8c11b80ab0ee11ee61af80f9064a04b43b84087800a021a37ec21300190ff604d8a3087eb180c37e822907ae0ff42a38a910b8a14fc36685830b0232f419e82bd01de0fd2246c1f70f71030e061848c87f302041fc47bd896a0dea3dcc64916e91e6e2c38a0a8f27020406b82f5067f300c19f896314611e0e27c8a408eb3182c63585b68e7f11f407d84a887eb29ac4a58a47088a153c01d83f48d83008462640f5867a0ce40ba80f4843308640ee89be8d131b34195401f8e06007a334c67f044e1712333c0410ccb0bbc12d46618bde199a00bc0171179197e29e849e830305b40c046598d4e1ab433f81e48c9f1f24206464d98061cec28a8a308903002c2c783df0901191e32085f113dd09e625a8471147e126407782788c7f126c24c80f114c113163aa875b05662e9221fc3bb098a17dc51080c901ae04ec21f463d8c9e27ba310c23d1a791866550873a8b172544453455782ee14aa007c1cd1a92003a2a3c6fd07ae17ac2e1450b994a1a2221ec32514d10c1610883f2801301fc18280088523038429541a7840a307209dc50f0a06121409d408b83f62472002c005011622ba0cbc2b10739001600281a7052200140cb429192462cda0d3c1a71159065e1ce82dd073e065c33041b180b210320d3c00501a2133c494839d0d920c6c18e839f032e069c10e89b10e6a10f400d81b10b322a243de820705b20a42284c9630d8a15ec2c087370f261cd222fc1770a8d10f64b1833f18060b544a540058116001445744318bca17020d5cab5065500160028769099e10c40d588a488631ed4068808b0861001600288ac88630e8c1598419187a242a208c91f11350e563da889a870b114c2b740af8d5615b433a80ae858f18c4163869686f3143c2084005811622bc06883950666022c267832b152a1b2418d831d0a36087420c89b10e6a006c2cc854f000a2a243e987c10fba0e141e382b9056610c41bc8206883305b45a443f992c6246a1cac3f90f6a0e521fcc4cf0f6a034454a851b043a26c400d86590eda22621cacb6d11290dee37e8bac86f3180c333433f8a36194439d419d819e0cfa094c51b19c9022e37c84cf0aae157c0248379073a0e7c047819d032e022c06882d905aa1414094437986f60de4045c4cf01a2087449489b10636006c0d88be305220e8c045890a8363199410e413b8a4a167a094c6f90eae1d6458d858a820b2e642d74087836222b4567812908be04a404383950e361be420c88370266142c54e85090a3626f41fc813b0c6a1be438d80490b2a21ec451841709b6040438b861f0eaa14dc0828155094e27941f186d9146d0fe645086030df211c4040804902661654285855f082e1884368873f06360fe41758ad30f061e821fcc08106f20dec1bb83a307f206040fd8b250cd104a60948866872b142c37c883708320e5421e445f8e361be4360443d8df22a742808a8f073e14dc0c8845e872b2b3c04388370a1604cc37c84190c1e) (q (ReplayFast.packedGroup 6 0x131223bc0010a7a08ce19b8a3e823714f425d815b10350456000837f0a7a12ec37f80eb066a126c08d833d08f204540668bf8822b14f407586ff0976127c1ea8001066a0cf410f840f09361b1c5b886750ba6176c1be837f023601ec41187c714c211dc365823303aa12e45dc84f7022a247225cc5db0d0e187c2ce84b910e2182c47044b98c12181443943358d9e0cd424d44298a7a1b2c24c86c50b762dc2207c00106ee14f425d83d3003e179419b805287a7227c14bc775115500063a9853d09761bfc47e82970eb626bc07880ef0d8e1c8c39086750672126410f82bb07aa16f42e983d30bb615a425c879f00f618fc5d287950f8e10a41fb840f008a000411944b98a7a1bfc25d82970e461d6c39088fd01e226bc19c82bb0d8e12642de83d30ad2087c33a83d50ba6176c077850b18120fdc2148a31090a0ef425c8788812302442b4450b80ea14f425d82970eb6056c36387230e4212641e983db0ad21f943f387f5103e10b4356868689ef11342eb8bd508520fda085c53d0216056e29e815a89170bac5b9443b8f1a24ba066c1fb019a247204cc099012a1032217c03d0cc9108602d88c8882f1c5c55c8ac3020d0ffe1eb857b077612cc55286bf0b7e17844da83f102ee0aec4dd869f0a150f2634e88f1025b144426383c8820703e406c812d0206020a19fc33f01020ffa1e4c08112c61cdc553873b134e1c7421583290f22105a1d8c0d5091d0b665c58beb0f1e0b64170c37307390b7e33e895502fe344c2e2417d8d8603e40be41c7838e020a13bc7170a4613bc23d8abf095a0404272426f897e14f416f42178452010c1408661105a07e416982e114ad016602c827683a701f447541418fd22022073c72d102d00e61eb844d1782127424f803908f214fc490406f8cea173a035ca19182901763ac826f00ba01ac3b681eb0dba1ba40738191160a01bc0708d070c4501be2498117106d01ae02e81eb156601ac137824d00ba1b74374806f01c204043b68a1500d6228c25d853d142a1c0438c8b09002e2a62037c35d06aa320c1c381dc80d726341e4806f00ba07ac374833101a210bc41b852d109a01ac1d8406f8e561ca420f873d0de6212c1e4826f00ba28543b68ab5084209340f5832d0182034406480d7085e20dc29681c10762005c037816100e222ac10b814110f6074c27682e3123619e45c988a083bb0774124400b800e002c10b426f931a0f2413743cf912a08fc51983e087930dac02e81eb085e0cc2137c8670e7a285402e82130416003438c86dd0dd21b941e480d104de305421d8437076303042178a13106d09be0f5861104de0ec455943c98e7a1db4263805d142a1c6436e86e90dca1bcc1e486cf156a122c1ad83b70b5a18243088263115613dc1a843c9941a01721d8c60904c60d541a880f906e211ac42242c18bfa21aa157c44d07e20fdc020843884572364171821f10910596226884880bb1cac394841f0dca1bcc33585b507920edc02e832b0d9e30a4450405d8de61b9433585b5086e28e43ac872b0dba1ba4060805d156a10bc1b5816502ce27f4683405d81821b94379866b0b6a0f3c21b83c914721d6450a86f90e4e1cac157897b0f360f8c217836b02ca059c60881b70eda27f41d881c5076607042ae84e512d2129402e822b04e6087c2d442af8e82030416086e50de619ac2d785db0b6a10dc1e483b714721d6450a87270e561c6436e86e70dd21dd43b6861b06520abc0b3842e855f0ec41d582af038210be06a884e855f006406086f90926139406a842f02ca30440db814f13fa0abc2ae80a506a6129c61683e10b52087c0ea85d90a9e19d43f28c5d16e20f744da88a08b530cf42d48836885f24a441742c18dca1bcc33585af0b6a0f3c21b83c914721d6439387290dba1ba4398877506d20ab4155830314960c241d983af058227fc30d805f085e17640c483e1156a03fc48c4759913e1c2e0438a1489ef0dc423544f589ea13da16bc67f05ae1aaa30cc5110c31136626c84a284f31c2c13c42df8e020b7a2dcc7010b7118fe385863e8e070e645a345ef873233aa1e1c16d07850a062f7828082e71c140b941718e0a05c2092c361024919a61b087588ccf17a433446018c02199a32fc7030cbd118e30a84628bf70d842fd473f89ba1cfa03fc35d1049003e03f800e802f1dd400b455f8abe1dea270c55f09c113962af84e489c7157c27145318abe14c2297c55f0a5d11b62af846c88cf157c233455d8abe15722adc55f0ab515de2bb88a4839b073445241b983722292291c5231149073e0e788a489b7136c45244d989b2229226fc4df1149117622e88a488cb119445245758aea2292230c4611149154e2a988a48aa3154445241c3838622920e3c1c711491dde3bc88a48ee71dcc45247698ed222920e4c1c91149005e3b38773002d1db63bb88a48a2b1bcc335884a89fb1c4c1ef85d4840f247c1948019040d118e18888f887df1db445240dd987214545f6401787de005a00ac0c309aa013423180cb033e0cac08e8331123e1b2418d80150f4213f429e82971812329c06e47a18832316a1f7c005009a0fba20bc7dd082d0a6614c87a0824b352411d812512d11d663ac884090fb001c06d806d10f9100e18c804d14b20cac201833a920f185462948ff8c2627ea2fdc1cb0bf523ee306805b0e91) (ReplayFast.packedGroup 6 0xbfc18788d7075203f43b8890d043e08dc13381350dbe1b4c06082df11a2235422c85e50cfa2154327851314310b7e06080fd03960d7c16f884313a616ca16fc31505be241448a432f80fe016c03281cb024e0e641af83b50fde09cc1b88ab907160d24309821f046e134c2af8147062a27241e9431588b20cba0a3c8d1062a2352032c1cb024e06ec1af83ad074a28740a3805b09be1fbc20389070c2609cc2ed821f046e0c5c3b8899b0ed62aa407c8065066a2344466880111a50196032800c866b1a1442f885d1002216218bc55f06d60c5c46a832f8d0a218218bc2df11a20c5662c88cc85bf14f4029868510b9051e0dd835f074a28740e586fb095e138454387770eda0a5446288c9118e22fc2f2871b0e6e0b7c28e83cb137a0d9c0a3429586be28740e586fb04a20a544de8a9d0a3a0bdc468864918dd0bde0e586fb06be0f5c2dc8aa510ba03844b4835312ca2414370810300190a564b188d511de12cc1eb812917ae1fd4552880708bd09c646288c318b22322101c4ef0ab507a607086fb0626231c1eb85470d9612720ddc1cb06be1bb436d86e30dd20c8c2a181bb04e609f4092821f04760d1c1a183b5027a04d414a82030c2618442da88970e8e18d425781e909b62a1c0608251137a20cc22c886084a323b447888c70b72234a0f4c747018212bc2af87650a6e32a447688c708b211340f4885e8407072c172832304a2030418b8ca9040618543ba88e3118e1164511885e8407072c30b855f06d20dac13881cb065e08e462c8203110d08e611c885885cb1ddc26f861684a3072c3b78a870ed6185c03f821b818232a422c88d30d0a217a0ddc5430dc61b6c18b86ed03960d7c4ad8357037603f4133813504360a542d98250852b00bc4cc425181820c0c188839904a20a54543876b0c32238a14acc7105290aa6063884e852b2a1c3b588011111086e4ad81bb0a860d7c07e813501821b8c1ab826706060c4436d86ed0396266401785b304e21c0410d427191de249c472421b8dc60d5c10f8311062e0e6410d825192a62814470421b8436229a11cc07f09be1a14466421b8fee072e1af823f0e72072c139804f00aa08664cc884c83971ce41af81cb00aa09c4441884c83971d242ed817d03d608fc38a835f043621bc34d83710716072c104858f043219d447d8239009a229c14a82358eae28444fc41cb847e0d7c10d869b0e2a0d5407c823503961ce4006802d0052094402542959192265c445425183960d7c09f87390cd223ec12884670ae909e668488ac84a3138422e421b846a072c1af83250646086c080825084370c8c192823503960d7c10d834504a3095409a421b864a0c8c11a81cb02fa1ce447d835f076a086c5548251027e0956016800c84a313842ba42358e92176c0be871511f60d7c4268ab90dda0c94191887701fa04040418621046a08e418b81eb141e04fc006820f04a2229c4508255077632dc478425594ca1324444425189c21db211cc7390cd222aa11ac10101c205f447d81cf038208d44b38860846b21e442a88bf14462332119c51d10b907e617282d50f1d076e2c7823909f9004664f878e8003004400088ac822b04541ed8b710fca1c843fa411b86c2046a08ac74f0da210a40ed4001822a311c37f853d18ee1444000415b83f2004429e815b034604520fcc0110a7a12dc42341db8c4a2dec1ed41a389760dec56e83e90ad1056e25b8511108d046e18883b4800300041be837f06ee14f425d86ff13ae15ac04885690c3e2b6422280eb0942252a08ac71b00020df41bf853d09761bfc2388511066a12c42f984bb06f60244530401180020ddc44f829709761bfc0ed8115081e00041be837f06ee0dc429e811b02b6024422985010ada1ab40d1889f002207e441b40118022219a0fcc635109e0dac676887b0c8a229c02e8b1083b70044207800106ee14f425d86ff03b60cd4433889f065600643ba88ab0bfa08d40f9827883e3084c47f4091812215aa0edc0010dfe12ec29e833506510046207800106fa0dfc29e84bb0dfe004430181db14c22eb20edc0110dfe12ec207800106ee14f40ad8c0903e22dc4363849b066e076c12a41f18dfe12ec29e8c0902b6004430185f90bb6000419a840f0cea1d3c0f8825508e2126436883db03b218942c287e483e3087c19b8b9b0ba5076e0f581f70bfe17e42ed87d703b6161c37985ae83b717e4154810b8eea22da008c6ff09760454207800106fa0dfc1bb853d0022042c08dc53d0236298431f8a91172219e45ea898b084a15a428b8ad8823714f43ff8ad91771004625d853d081e00041be837f03b6046c008807b104607c45b886c7174a18fc216888e83e3187c34341db897614f437f8115081e00040ed810b8466042a0edc53d066a0df41bf837703e21e7c3e681f904a2126c24c80ef066e076c59e825b0a9e0fb40ec85690ada1b4456c8517174909463c78479193d07e61bf837d0f3e1f343ca81f106ee14f4530863f0cbe11e419b831503b7094417b81f9105a153a008c6ff097614f40008335022a103c1be837f06ee046c0f8879f00f61e543e6882308ee0cf412c825701de0bdc0ed863f008e1b1c0088b710d0e18a414a41db8a7a01ec411803b0a9e125424c86c70d962dc40ed86290d0d125629e849507da15a42b68ad90a0e145c5d287f50256))) (q (ReplayFast.packedGroup 6 0xb6013802906be073c09f802d027203e40064029805e0d7c0dd895b04f6176c0e584af013200a419280f9023e0d3c4cd80c101b20dc4091812709be1db412882771145049e091802f06be026401480f9069e0dc408f83251336072c45588a313920c52091c02f08c613843bb4099805e0d7c0dd895b04f6009c0e5820b0132118c27082e48133009c1058209005e0d7c0dd895b04f6176c0e581eb0c2e137c02583710716229c451892d139222aa025c34f14060384388855f0096026443c806a8133051c4664029824e00bc1af81bb12b609ec2ed81cb004e07ac0068213005a083c08f80e100522ae417283b509c21854025809906d601ac11c8879028d026630c88a718e22222035c76b115d012e44388d111c218f443c8b2111d900a61098029080e13842328616805f012c013823b005e08dc07c82550235012e013825f047635240178349039604041f280fd010608dc07c8031036201ac04c8a870eda012a04cc35f004e097c11b80310476020c0e583e5036235241da821f013200341098843062d0266013825f06be08ec6a483b5046e1dac1b7820f001901ae1af802704be00bc0808349046e03e4018823b01fa020c0e583e50362048c6a483b5069a098c1b5804b150e1384206809908b601ac20e872f0d2e1d943c1820302bd01ae0a7852f02bd012e013855f0aea0034014c029009500be11b811f005e116403541b18eee06c4270406b86e2087c0e581bd03ce1dd403541e78396087c1b881bd00fe079c0f488ec80ff1bec03f41e98e362a74235823283cf06f42948776837b0e2c457406b8df601fc455402f823e0d7c035899b005d01ae013802d046e2502017c11f047635241af813d095e01ac1af8a1d046e087c0e581bd08b221540f3802f0eea21720f3c6bd10c106f6013825f06be08ec6a483b5005a08dc01a87770eda0a5400680d910a501ae64186df06be2874013811f0476352412f83b5027a12bc01680c104c601ac01a87770eda0a544638acf119101ae28981bd0abe0da43a3806b12b106f63ba83c90a262a7434288d2803f21fc46188c912e6007a0ddc3891169060e37d867d046904e61af8138828f31c4440413992d2237208fc35f12d2352409a40a1804e0d7c130805515720d3a03fc5e50cfa334423540658da61b7c0a3403580b6137c09e402f8bca0c5429e8052804f072c0dd8065006a08ec6a480a107ca046c013802f00fe2352050c35f0202237c20b407f81820d7c543876b0bc632a4469402f804e019401a823b0236030403f802f11922a1c3b58ca9118d00be03280350476046c0dd8d49004e01fc09c811f06be03f44ad827d0bb60d241da8083069a03e40e5849107ca08dc10f80a1120e00bc543876b043500be24883e5005e003209cc35f1336108409e407f804e072c37d8065006a08ec6a4821f03760d7c1f385eb097e01fc070899b027a008402a826b1572243464a83ff11c901fe25f83d70bd61bec3fe402780ca00d411d811b00fe047c1af80fd12b609f42ed8d490106072c0138237043e060a017c02f0271060e07c80e10df6030408684b50ffa26dc43c87870a6e1db4280857708c200340f480db04cd01fe013874d0396019401a823b0236352411b821f03760d7c09e802100b601541358ab9121a01fc00680d9192a214c13886850eed01fe01a823b1a920d7c032813d04ca015455c83b500b6009c3a681cb037612fc03f81e6804f1d340138065006a08ec08d8d49046e087c0dd81cb06be049409e8c3b01f204041a4834d12b6020c1f288bf001a0ed43f781bd014200bc2ed813988160c5c230412586be016c02a8417117d009e03280350476046c0608d4903760d7c1f38027027a008402a826b1572105c48686df0da6060c61988cc804f072c2f583e70df6019401a823b023603046a48237043e0d7c08680f901fa04041a4811f12b6020c0068459076a09f4017802710aa012c26586b70c2e2344419867d03d217043a287470af216d208dcd4906be17ec4f08138806b06ec1af869b1146072c0dd835f0d36235c13a827300b601543b88ab9121a0d3c09283b5021a00d408d88af11421cc40e5835f097e079e13787770529046e1cc811b11aa232447884bf0eda2f44591411b81c20ed400f8313117e0dac3ba876d0e8e079c30b84d10d6a0edc28983b0803f046c46387750eda231425d853d003d046e25f807f04de1ddc128407f84de1db2032c127095e072c1af806500fe136c543877709be1db408d83b506e22ae402a827304fa08dc1a485db026a030412888a308b209de3e0826710c205fc42e42678f820f2a08dc07f0eda137c3bb8a8709b6049c25781bb06be256c18788d7075203f4486821f04ce099409a86df0da6030408d81478702325208dc1cb06be094413881470f82298c17b88e480ff06ec1af807f02360c3c20b84e08237046c0e5807f07c6019409381bb06be0ed455c8389071601542af827304fa08dc1a4834b0c2e04d402e86f305be003405986f10b4616944cf84e104ee110216fc02f004e012c23384350866267a08dc07f00ca072c09381bb06be0c4408d876f0eea2ae41c4805504e609f411b83490696184435b81351552009c1f184e10dea00340598afd088210742c984f480ff0d7c03f8311120d01fe0e5807f07ca016c09384af03760d7c19782d112b6) (q (ReplayFast.packedGroup 6 0x394088810f02262d9412c812f04722ac439b82b3193e160439a842d0f1e2064217865284ef09dc13cc319025e24cc2844277863208a42f6832b025e004c5eb86c50b061cdc28d83f884e304f45c3426f85c621ea136c56f15b202244e2426b85de2b620ffc0d703fd099e3cb8047148e332453942358ff621ea056c0ef015900d601a823484cb276407b4263963a21ea130c66310f5067635682b50d49033e0678a9f160206744a5422792c61cdc39d8aa70faa1c7421589ce8423184c10887ee82f717a433e844d08a61124101817b00a61d6c3aa82270d8a1b1c3908ba50b7e1fd40908b8082f717a433e844d08a6112429e854116f2160451a8b7d0ccd05c62a0837f16ce05c41e1817a84bf1acc43d420d841a21ea12ac00510790946108887a84972624125424f8c921a9a11cc6fb19a108d62a685b6824314fc09041158a7a2dc4101875b0d921b1c08a84988467329c0488a46845f201443d422d879e08fc431403f84521c2449f89370b06295a01cc3d7007e1c1c26080eb045a08bc01c4231861621ea10dc8d10fb622fa107c4bb08e2121a105c36910f5080e29d8b9c83d3320422784e90ad9079e0cd81ad148d078e0bc839e83c3140c24341df8a66121a0edc2bd09fd071e326873505ea1b241008328837306e40e341cd85d227020adc15b1079072e32586a4837f179433e86ff08d61b240bf833b13061d6a052c6ff014905560cc837f02a9061e0c3855a8257189c09541b186c6153c3b1854b12390696480822f06e632f20c6c1ad0709061617e81be83070e6c201415581d205c42a0817a82670014099414f852204d20a6c6a5056a0bca037c6350b56169c03786a4828f1c7438f8a308027004c00c8258827b0c84663413989061b42049c6a701261a92078c7ab05de093c52380f501e20cf2097c6ff0bda24fa093c599123904963c987868247146c596411f8c062cea05fc05d017d00d611f860d0069046e215842707ed024e04982f2820716fc2e182bb0461040606187c306363012076c60d03b5034e29d87230066329c048889d15b102fe37988f6814b17a4487409986d2319201ac35b07122ae44ad8a92805f14fc0768a3e805b015402d804d001e0d7c557802d069e228407084bf155500b611f8715001e12441af8771155e1bb41a7862113c100863fa8bfc801f0d7c45181010e2e25bc017809906e2008426e800f07c608fc519883f0d35003e4518021006a0264192835f146608ec01680c1047e040438b80bf095a14dc26e8371005e078c00740359146040438b835f12de00344518101006a00bc1af8103120a02940694103809e0264017835f021a08ec1c882bf04e6084c09988ae81a700bc68a8098817f228c377847d0e2e0d7c080896f001a1a6c11d8905006a02641b8802f073e02960d2884e8043008404c819106e20e7c01740218132228c080835f027a008402d805513321a6c11d823f01a6020a01ac09911461c5c080835f09b602944cc869b047608fc05f8961010600d4069c18d07c6055205fc055039a04f2052c8a309b6026438b810106be008469681cd0686258204cc8a30e2e04041af8a1d0dde026426d8999094e00842a981cd11d1026604c88a3020221dc2ef857b0df60d7c1a7821f005e16542e08a1d0dde170c1ea8a2909ba22841dd89bb192e28b429b84af021a04cc45783bf080a07d46198559122e03044748a9f00aa02865f3856a8133028445084d101310286451810106be0d3c11d8a1d0db61bb402d87c9119e26640f882c4813300bc451810110ee0d7c1a7823b143a1c5c21e896f07c628b429b88cb00972414006402f803e227a016c35f020211f408180bf15fa061427c814c80530d7c41c400f864a003c3b888ae801f03e419288a10df60d7c02a800f115e1c441a9802906e2030406c832b063621ec427839f073a0b54069400f80aa03e4052835f049a0a34016800f026a04f406080d9095e218461b832b0fe230cc18d877e805b0a3402a80a5049a00a4060802d0b2a0cc419584cb06361fc43bf402981f20c941af871100520d4a016c0d90552229a014c3711181009e17c8300803f072c013802900b600b4105868d06be072c014805b01420384080802704da015455c802d03c2082410582610376020c60c81df059e19d40f5801f024a325c466401f896a25541eb801e805b009c01480a101f2008c0064029804e0d7c017802902021c5c519811f12de0952014c027005204e407c804b04aa012c014813901f2009c37e802906be00b409c80e1005e072c01381eb0236118c3b78098823700a42fd835f027e07040c8811b004e04e407c804b006200b426381cb07ca00bc0dd895b04f6185c205844308da106c006820f02461dac2b785130a22217a091c3870d2a0a24167404b805e0d7c0dd895b04f6048c30a8027041608240168029027203842ed81cb03d6012c1b8838b114e24b40c1887911a1048e013820b03be00b4263802902720384017835f0376256c13d85db03961bec0f586170ede1ac4091813f0182049c55288791921049e4668a3b117d048e6a483ab059d026604c88cd117e0eec2c54099813209bc097409990f22322016c02f06be06ec4ad827b004e072c016820b01321ddc30b4099805a00bc1af81bb12b609ec30a80270416176c0e581eb0eda229c2bd82791155) (ReplayFast.packedGroup 6 0x144409685fd0fb611341cd87cb03cd08de5f98cc1073e0e740cd882b0259062663481f882270c6402689d504d100a6013802881571c441af8113064608dc055818905110c2e2a888ae85931e3c1648ad886130c6419481f705a90226281808882cf059c4274305848e18ca181c3d509610c06293884e848b09142e842ff8b06251a117c3cd045d0a4614888ba85fb2a0450342fb81aa0be6574886685ef0014434427b84f622c212ac25511650bd61f788ae85d70cfc42342e582d60cea16fc00110d90b6602680a707862ee20e1c1c3109d0b56571810b8216213a167c1a9181a242a08ec1a9181a0472162c05d04c50b0e0f78223123a2d4437542bf903e1e3c3458b0a85770f3437b42a58e260a9215ac31906522e2c6a2840083d30c6420485f1098e101414681f5034e245c0f489c304fe2e2c3c741e98c6e190c54f81de808b17c426383bb087e0a9c20281f5034e153c3cb8045035a07a458689c2855b3304320812c8557005c45541c98392213a154cbd5022909fe05486a705620acc4b6406f876e299c03740f186e21fe2061c0c304fe03c2153c44d09a20fda108c15304210a96076873f00190a8e1d786c080c31c7431c8060853302044b1812917ae0a64518429f96ce2fe214ec43912622b6214dc2dd176e239a14ac42f14ad071e0ec85250efd03c60e38c0305ea03c45f74291800a211a13dc005107508e611c80828497092c13d41a58b220694319428d96061684510859f0c8604ec2bf81de8423084443d4027804e21ea04cc09910f50a2649d887a850b21f443d400b851a002a141c5b110f50a06381887a84fb203443d427990ae21ea077c0ef10f50026004887a84ef0c1443d427188d221ea137c82910f50966525887a803b007443d418f831e21ea034c06910f508e6141887a84670a6c43d4217853e21ea10ac29d10f5082617d887a834b0a1443d41858cba21ea036c06d10f5060e1b6887a82a70c0c43d4073851a01ca0a3c2ab10f501c6038887a828719bc43d4141854e21ea09ec2ad10f504be336887a8227082443d4111842a21ea087c30910f5042e1b3887a81e3194417a814681df16444d540e98bde0cfc43d40218ce205e401040e58bde21ea054c2bb057a25b2053c1790aad0296152887a811b003c43340898a761c8c37c84ed113a08cc580856b0f66054c054814280f719f400840538f02205432b40378e422d52009cad90112023c12d40118022004c248808c8027004c13b80370bda08a4029825b05da01ec0724053806e004c008810d045217b437f80530b8a029c35583ed030a112c22a4053806e0bb444f801304ee00dc17680e5045217b43b68a8711e2029463d849700a50396469876d1165029e1778cf680f70b6c03d893702ea0bbc3c7825901de327a01bc279006d023608682290dfe04bc2c183190652247c0fd8270806f004c01b88ed0eee22ec00983ef00f60ddc478403791561dcc009c2290bda24dc00984bb025e1b3437f8011021a13442e283d90fd61ec401b407b8bda240a009c2290bda1bfc49b812f0b8a240c0ba858300260dcc03d83f501de125c04682ed05d60e6c3cf8456811b2cf412d878918121e3a03dc5ed1206004c09785830d9a08a449b86ff0b8a0044086837306ee05d411485ed0dfe023403d86af0f5e00da046c6ff03062cf416c832b027a1e2203dc48b011a010403d814107b101ee687856c806f03d4053891e802700dc09785810b061b143668579045217b448183410dfe0044086891f065204f40098c9f0a9e1eac07a83f517de1bfc48f813d0f5603d4000832903d624cc03d80e501d223b43b588b881d303a43b788ba81d31dd415188b081cb23c458f88bc80f71bfc03d82b301e1033e31a866d04de1a9a03dcb9304b61a9c355808d084e061432b87df0f2d00fe1b4893310f500de1a088a6802320dc01f803709aa033c11485ed0dfe330c49b812f0b8a240c07080e90af2160c1ea81110566042c1ec83e700860a0410b81eb01ca0044161807b18fa0edc35a85b509ca1b6437984a911a501ee15980e9021e30fc03d403f845217b40758936806f20dc089803f045217b437f8cc3126e04bc2e289030b0600dc26b83d90fca03342a740378bda08a408882b301d206941ec87e50fd6153c3d4803700262d620d2c2b301d208a42f68217034a043c03d839b142d069604780d1142d01ee03d87d0807f08a42f681a5126e04bc481842f047203a436285830b02135c02186610502043c08e82db036600fc00d83f7088e1a8c4a5850d0e65044e08980118bda20dc114842f0dfe08e466189370cc20a0407482db002108e62f68229085e1bfc661812f0b8a24dc2c1811107b203a416d8934822720dc08988ed000a1ddc45d4113906e1dcc002876d1171033e41b80e5019e0d0447181130ee62382067c4d5022608a42f686ff198624dc09785c501d6160c2c080cf0221042e3f287eb0a9e1ea400989ec819f240c159834111c6238406782eb0215033e114893701d200fc3d480ce822708a42f686ff022613546618937025e171421780eb01d2160c08882db0f1e00fc3f3803707b20964226801b07ed044e2f68113034b0bb411481a5085e2cf401f41138682238c3b688b68223198459e8b82821f0444087801316ca0acc52b40e5906e08a42f6831915c22bd463d832b01d2)))) (q (q (ReplayFast.packedGroup 6 0x69418d831d0a1e2e5a127c62d0c561e9211bc9170c76192c53a41ed85c607b208ccb1514ae046211ac1c102ce04d40ae830113f908b6111891a844f179433e824e84430714041417b82f60d42021c04300e903e6093818d01f20c142ec40db80da036c0b3409b81361e3a103c67b054107e6571889a83e703041ea8c75026d07a636c847d03e200320f3c2bb0549078e558889a83c3133c265883a831321d4008889a830706240c1808283bf048407c841e83bb22a42cd41d989ba0f920d2c75d0659062e254818b034904fe198832901ae0c6c48d405180a2036c09f405981060a2402c41c781b200320a8c1510a6105760ae884e82c7058c427415f82be213a0b0c161109d06d60da884e836f06dc427406980d2213a036c06d109d036e06d884e838b071442741c18382213a0ddc36b109d036606c884e80e301c442741b98a5a213a0a4c149109d06ce3a6855e835b1d341cb41a58e9a15720d1c74d0d31066e3b288ae832f2a1c457418d8d1e22ba0c4c38f115d060e1c688ae82f70e444574171872622ba0a5c555115d05162ac88ae82771a4c457412b8ede22ba093c70d115d048639788ae81f31cb445740f38e1e22ba073c711115d038e14e81b2815f1c140b840ad8632081a055c70102f5028637c8754802b001400a408d805a08b203cc6fb086101d62fe82a680c711cc0f0404f8e361d5a01ac35b0069012e00f8812805f1ca4017404780ba08d2022c35d037500be32d8252805b003c44a849107c100a60dc884e804f001441b40098ed222ba001c00900060204183804f1119000e01480090006009c44684c7009a15ac0cd83630ad2024400283190fe200b44b6837303ce1e3c3d187ad034e03d40d18add08460f1a016c4c703aa06c40f38373032d009e04f8009111a009c48f402980122aca013c0290e1631044278501090a1d9c05681e91155002604f80290006310442784c7000a20dc031802f0012009c280856b012215a41b18a550322030406b802d10ce0aac002844d0bfe0bb412b825d008e1e5c3ca854f04421e7a016c35f001e02ac51f80e1008a04d411d802c808b0d7c3dc804a804f131c620884f00c600a40028837005e1c2c3b380ad115617c45948b03087e009c433835f001e28fc07088a100b6011406080d7019204ec050404596021fb2013c00505da095c6698c0903fe011c133879501c61e7c58082210ec5002604f8c41109e000c031870b00120234001809f0012310442784c70a02302c00b88ab1652131c433861d03de07ec0ef81eb076e0fcc32a400983d6018c0028029106e3104427800f015628fc01385010f0e0304004402781c200a4620884f0ece22ac002883706be02ac12681eb0e1602b410280451142016c01388f4805f018c0028029106e0ccc385804d1882213c2638079033615ac212856d0a02140c3b388ab177201d4056808d03ea07f4102800f08e22eb401781210a9e1f0c0e383a10fca1a8421883da811b02b40fe886680eb066c02684c700c600a4620884f0ad614043b388ab17721c2c2818075000a20dc05685f101c61f943cb808d001e219c176814b19a502360cd84c7177215b42388bad02420f6c1d086a30bb9018e0148063033629243b388aa80c702041838005106e0ccc620806303e607dc2a787ab01e628fc046406386520c6c405854f0f3a07e41d1839d035a079c15b8062809f2e2c027409f844e22b2001c227000622b2027ca59080206241704003855600140148003106e0ccc3a6804f11b623cc52482e719ea0dc40bc89eb057a159435585ff0bca1df4433404f9882213c0028029000620dc3858537098e013c04f80ad015e149c0c188a718162cac348868f0c621d840738325064600345e4806d028d039e379871101ce11bc24383b707e609dc5e481dd01f20d62057c52703061c443b288a718162cac3a18391155e06944678069050a003406c832502ba02f4073409f8006013c26380290e16027c2b280af0d9e121c1e2880b1a160e8a057c70b0052000c0028711106e31044278183009e027c22485650be2131c0268363031a14dc20481e3015e0b741d08371057a0ae43b286a718ae17d431a868f10ce302c36b874a815f01343f08415015d027e2638363031a1c4429b856f0336027c636867519721d92057ca471296153c23984eb1005027e16e878f0fe23002027c4c71882213c0268029000a1c4441b870b0a02140c28785630ac202b42f8809f10ce003c238853f009e0b741788be50fc218dc18e812b0d49013e02783a0813f0bb4598804f86e202ba001c0290e9a089c00180171156013c44680a700521d343858c41109e131c04f80ad0a0206340d88d45148d02b60c18263114d027e18c80a71882131c2f881e90812027c056818d1386121409340ad8632131c3c78a470d5e1e243d981b1101211d406485030a920514056409f81520a6a027c4c711b623cc524830705ce020467a81790aca158c15a89eb0f16245c15e88090fc61aac354809f0bfa192c1e34029810e22ba001c88d05560c6c19481d50dd6029c0ec81f503e6000c3858c41109e001467a8d450d5e2e143a6804d08e214e436887250c3a229c0c1825f0912107a004c1830f720d7c006804f001200a204fcadd013e121a113c4c70a221cdc5f98cc1154e269c38e842b046e1fd41948599044e) (q (ReplayFast.packedGroup 6 0x22642ff808900ba042415a871305e22244226803f03d60a740dd81c10e96140418081b90bae295420f81050a6e1504060802f11b20b8c10f825d0d5a1aac424804108562f52017c71303fa11f407d802e807f113438984910bfe131c08482b502720edc202807507e200ec1ee87e50a9e0c6c01f822b0049014e086820f098e1dd41cc805d02120ad40008053057623442ff8173061202243a58501015e026445f821b055e026c07183b700820bbc5878138813314042ff84c702120b3415281eb053a0c0420f861d131609b2029c10d041e1be426387750732017408482f103ba0a5c0298c4103761d2c2808363015e034c433817303ee2364171891d04462a2c06b823680a7082c56f8024805f02fc25680bb0b8e0574015c233005d009602e81090e960ad409c802b086e0f4463c8099004a0ebc1d9813504b1010e294820f098e1dd402e81090e6202dc41a889901a2022402188930d0a1e1c0dd8d048087219426380d113da17fc248815f112211344e389310086133421c83b9033a081c02940b78a52083c2638775000202dc15d815b11a203342ff8173058603440aa89ed023102de294820f0df2131c3ba839900ba042415a871302be13940ee8319016e31040dd874b0a020c040dc8363028e0edc09c81eb083e281c48e861d1076211441880d301ae0ee411688d8828f131c2808487091e22ac23780d1031620ec1ea8c92816f1dd4084815f0e26131c0238501028e07ac1068111140e20ec00688450bae11f429b80bf016e129a0a3c4c7008e1404105877503ba042415a8139076e00ac24788ab0132051c06882d1048e059441d420f80ba042415a82cb056e0aac0f583b705fa0c1462081bb0e96140421b820f020a079c449430582122b7c15b42fd898e0bf441a80d103490bf65e2883681372d0404d413581fe04d2178c1e702bd0906128815304820a0a172c3eb17a90b7e15a827903450b0619f88ac848300ac09e415f8e260ad413c83df04820a9204ac0bb016e057c09a809500e50aee16f886483d307a4456425383d222aa11ec23d057507a6246886681df090c10680ef083d01be16582b500dd056e0ad883481872fcc06141dd83d222aa037c2b700de07720f4cd1b058100de0f4803683cf079c01b40938126094a08cc093023108be1178036805f00bc01b402d805a00da037c06f006d0446088803684a3094401b4035806a00da108c211006d033e0678036825f04bc01b4283850600da029c09300a508361068036808f011c01b42c5858a00da170cb2b006d026604c8036817f02fc01b405d80ba00da16ec0930efd0196032803682fb05f401b41f183e200da056c09301590b3e1e78036859b145401b42cb8c1200da15dc885006d0ae644a8036856f1e6c01b42b58b0e00da155c851006d0a963f98036850f216c01b42798c0e00da0abc157006d098660a8036849f09e401b4105820a00da10ec0930599084e1f98036840b0a1c01b41ff988a00da0fecbc9006d06160c2803683eb196c01b41dd8b6600da0e3c213006d06de307803683570f3401b41a78126195a0c7c093078d050e0a18036830f19ac01b41398b6a00da099c589006d04c6130803682131bcc01b40c78c2600da046c037006a0d6c04640938b2a00da031c3b5036e042201bc1c7049e061c0c780c7098e229c2f881a701a208741bc82cf05fa30840fa82050b2e018c45381870df2031c26383790112069c0cc803680c7229c0638131030e1be426385f103fa018c4508867011204e409987cf17aa14f404986a7114630bc3af41a7830e04cc44f8837027207f400f8866827306ac0ee83270192061c37c88a7018e131c2f88089034e0a94586857d0e4204e45b141dd81ae03240ee41fd914e031c26385f103fa07fc0ee828d863a032419641dd818e131c0c388a70be20224581828d078204fa0e3c1dd018f071c155829b018e072409882b485570a6c0c388a7055619044eb85f917b612141b2421d899e229c59986cf1412166410e42ab830e04cc155889e856b0a0445542ab90ce0a6c06381c90262039214dc76d1159031e06388a684e3007c062c76d10e900de20c80c5006e246a0c5cabf0316128a127c8ab002e22b2098c8a711b604c20d1c7a5049e13f416581a283c7078c43a42678eee22aa098c187026222ac0e387751159071e0c3818f8266227a0a6c1990352159c0a64187914e099c0c3829b10020ab2053c0a717710636289849314f1061e15588ac81f3049c20d818d01f214bc0cd818702c1053e0e0810b003e0d84137889b06e2060c4b68055043e053c0c78271038d0a7e1b8818312da14ac042829e844306dc11042ad825622aa155c06b0535076620981d90819077615688a680c7131c1dd806314fa143c0ee41b5836a05240b042a796ce14fc4db42a58812020419481f5034e246c586850f078229f20a6c14d0d590a8618c827f15b205b4172429b8536227a14ec4c701aa13ca14dc00304cd0a26034880e813f027c44f410986a204241a742859202252a124c0fd008a09241918c8284cf002445382f5115622b4320826682f7039c11d817a84ef21a4002883084d3009c44f40f98b1a0f7c07c42678c8e07d4102873b0e6a146c38e83f883bb132c1dd85f703ba32aa131c15306b60ed212fc00508060e8c1b983fc84a713540688a070ae2) (ReplayFast.packedGroup 6 0x124c41b8333005a03440fb8019034a0a4c1de88c4803307dc1468093140e14d408f831b05a632ba006c1bb0eda20dc1628501060206e4003800d064603ba003c1bb058a06e4180812f00661c540038325083e0f4405f8213017202f405983a71a0e05742e4802a801b124c0068111083e084c1db8ad4801700140358001000a042404687150eda124c00c800b04f201740118323048605640ab894907aa120425883010ea221b2005c1090e2a0c9400580bf054a11fc1704023800200143b68493003209e43ba82b5115600b417185ff001a06ac13082050c6a068c01186ad09c624aa016c109011a219a00cc2790376042438a82b5025e0b14155822f0a020edc4cc8bfb017d00160168001000a006404f82f5115622b4014805e805b00640304029805a016c0be4019803200a445680d51952065a014c083003300640cb800500520064095806f000206f40e0835d003e1c5408583b5021e0964426804503a61ba42708145033617345164019800a000429488ad003e00643bb8252805300140008029115a065c09588ab008600661cc80670382042c06d8018805322b400281c100020d7418684df00a20cfc00cc35d07321c5400e8209021e213462a8c48800b0064148807d000200d401782f5115600dc0f0829104f60bd445585fd049a0ae41ea800505d604a45eb808112c61fc409f8a311236075c3cc832b051612141db80290e750016002889e806b0064148807d000200bc17a88ab006a00de14c8276806b09e401a804d0e2a0ad411f82b9006e0f5412a8573154a0cfc070825101160d640b8805881171b6c0f88998805f00bc00cc019115900d638a82b50276091200cc00100fa00d40cb8019011500d6000807d032e00d4045c12b011322ac41b886701a213ea03ec07d01072b3c456407d804e227c29481c9115a03a4039c02700ce03dc433404b80ce03da00cc23f05960ae4046804b06b60f8436d8107059e07fc04e4001800200640398008806f03b401b4073800200643b9876d1156012444f40298c6a0a0a00cc019095607e200cc00100520224041801905ea22ac0f1848d00e5006600c82f503ba22ac03e889b1176231c43a8319000a0bb452c840309960cac04583a304be07bc1b98375019206040f28a890d56046c40a861f034d01f617a88ab053221a4432886b1a8a04a44b1807c803322b417a88ab05320bd445583e7009a0bdc434801910c901ce03988648117035c0454075850201d204ac22303de095a048c4db01fe0a8a044c061010700a400088ad0eee01d6455805f8532219a014c0010052017c03a88ad05ea22ac44f88a10252258c4468d4500fb2f5c2fe84030fea0dd440e8bd912961a2c22840198632351452c8081123e04a44b18bd70042006451883f90fce1eb40ea83db0f7a03d2039c3190f2100a6026800100be049c039802900ee137c02d81e7156a223445184b502260cac0f9828680ef2ad43394037824e0ad418583df006e136203ac00100be065a036cab50f21017e02f8061810e227a02fc0010392099c4568c6701c900ee278815080670174084874b02120ad4155843702090006017800100d62234456800100660c640268399098e144403384ab0f2204ac16a88ab00ea0774030886709f6030406888a10fb600ec0c88491003a05840b384e1012e02d4036805f026e20da01dc44d0fb615a40b7803a80eb12ac2888319098e1e4409588ab06c60e64033886709f6030406b80d1053e20dc0e0801d02ce085c12c821500e20a940da86d501f2107a01fc1df033500ee01d83dd0fd61f9c3dd82bf00ee06ba01dc9f514d600ec07181af044a0b6c3db8b93063e0af419c4033800201cc01f889b098e0cfc019403f800200fc16084c700e600cc4698685029e211c068812480e7049c09d823c807f00fc03982d4807f00fc039c12b00df22ac029c8ad00871924660403f898e00fc120824f0c6a22ac02180b11159010e45684c70a2203946158191038203443ed883a807f0b2c15a87a5027622b4019c0b104420392000c001005f000c44f40018a521dd41cc84c7005e18d40c381f5025e00fc08680011132107c62084e70382010c44982df112217f422686ad05c621941b080328087131c37c853d096221e459480430bfa11345dc81cd033a05ac56c4043822a0f6c33c8b7a80670c04084871303ce11ec44880bf0bfa113403781c703fe036404a4001821a04bc31a8775056a0004455803304f2068c15d85ff03ee0a340214033825e310431a86f9098e1dd41cc81dd039a0a8401983eb00a6113416c8bd50d49014e097886b019e07dc46c8679051a24741118ac080030004086812f03ea061c31a84c70eea0e6408482b5059622ac62081bb00a6107c273830100e622fc2fe844d05b2073413f86a515b20b92039c1c106c207c402d89a300e601f418781ad076901ce03980830292058a029cc410eea22ac000810d098e0e64084871300a617f422682d9039a09fc0378ad9087207ac2b7878507e1014e0f388a0807f2234000803f1145010e48e80d703d900fe2948775005e0b7c000812f0c6a131c455803f0bfa113416c808904fe0734352843917962f5201fc7b5107500be37c8529098e1dd402e8109041e010c02988651132022401788930d0a14f40dd8b290e9614041fd82a701220aa2017c4c70eea))) (q (ReplayFast.packedGroup 6 0x2e3b688ad003a000438d867d0df6013c5848bf117ae147c005401d80021db426d81cf021600741388875113609bc1b881be803b042c0e780110732008c00e810f01220962011c00101e209ba00cc0010012179433e86fb000a003400c883701960cac48f86c90d9a11ac03c81db06620804080401980221db400085e50cfa0784633884701a214140128a97014211ac27481790a8a14843d38806801b0034002876d01050036002876d00120724006807310e90036000810b03921db40068847099e0344282846b06e2098c208400d82a607241cc801c801705e421d400991561ddc002c00500d6002401480050016003462080e7037a07a400ac00103820d740858026801b00a4005869d011222b2005c009003e002c45680df106d002e01480110012007c41380050032002c41b80c31159002e000835b003e039c0de801107c6054c08583b5032208845dc817b047614dc377806309ca128a004c00500d600a40028009001a0064000844d0732219c500888d00160002006c019001a014c015400d8002134437d844d0bca22b428c8ca117ae2fcc53b8b410ade1b140ca894b185e2f1a004c029000a00441cc8827002a0024226800d000220d44188a01001708a463d8af50c02002a006c0010bca0054006889b031221d433f822918f603341618294801300441cc88c710762244004886a802b000400885e50df60e64011802d002a113416b802f108e20d43248ca117ae2fcc0e682a1014e252a017c0c30729008e00085e5115a146401180df194229dc5eb8bf316821f6c41a86c5032a0a12016c019106e0004226810b02a6094412685e50d3a00441cc802f030602140e28069027a18d40a186ad033a00b423382f3014606640bb8938805f2234000844d0216054c128824d0bca1a741cc8039114603cc017863502860614352802d083e19d429b8121033500be00080f3027a05040348071058e00fc0a581450472107a016c001089a17945dc814d0ad100ae000815304a20d840e0810b04de060c02a806904e620440524029800a0ab2011c8c701be20ea002c0010a52131c01185e5000a00a400c80010e0219f4101844d0c5e1aac16b864b0c760ba45d3894b146a05b45dc4029821a0e6402385010032000426385e50cfa11342eb86ab0ade1504047802905920bca014c00105620acc03f40058002008c380867d040617940028019089a18bc355864b0c760204147813e800b14a4263818d000a20da011c2970a5100361cc800c803300444504015918e030c41d4011805200440358019002a00b462080010bca007c00884c700460004263867d0bca007c08683990056011a016c015002201ac6208001005a00642f2802f098e008e43380010cfa008a017c00106c2016c06381c1002206ec4d1824b05a200b400c867d0bca1bec02e810907ce080c35386ab0c6a18ec32584430e961fd40ec85010fca0edc263848f15ba101406b83d914be16fa016c019021a00441cc8211008e131c62080010cfa1794015c50110ce02ac500856f0ad21aac0b7826a80531db40084025966a072a00ac0110eda004403588370926006400a80010e0219f42f282030022017408481bb01a22a5c280850f0e9618d44d0811d0ace158408b875b02ea1f3a011c0ab05c61aaa002c0d1021204bc0238501060206e42b8848f03d60edc0028138803322ac3ba8011915a12ac456833f0021004e1718226802300040098011003217b426f81c90732008c1ae801d05a2096402280fd02d1008e44680130eee004400c8197000201ec4554019867e08444334011915a004c00881c90732012a008c013067e00640088866803301b40e480e500e5004e16080010032131c0868399042200940118875113606242f6822915ea31ec0548175002600a4476807b0cee0e0c49287d30fb2025454f81b0805319d40988231036e1aec2218b8f02550096000810b003208440e0835d004a06cc07381bd004f0ed4104824904b100961ae810b038208c41da82891571008e10881c100e90066456833f00ee22b4263801107ce14441b1883710ce03442b88c2b132a048c0fd81ef172a063a008c10b018e054c128835b04ea314411d8ab90442098a006c4c7111a20dc0048866801705d456d400980021bec2f680cd058608a40088af518f6330c054817514ae153c3c4803d03521f4c12d80dd0d060e0a002c133083d00060008005113e001e001808700110006002800118821db2000c0050eea000400580290e2a1db40dd806b001a001c0ee84c700ba042415a88ab10ce07dc17188d904ba228410f8041089a2e4c42486ad0d0219e41dc8635146a07443a540078002002c002800d03821db40dd8047000e06e40fe812f00020d7408482b5004a04e427083d118f21ae2006c76d00d61dd4006827907ce1c5415a88ab003217fc46c821f0baa0c0c10e40198052219a006c27903760d7408482b5025e0aac152822f04320834018806900ae036411a400b804e227c0008005106e0424046800b0196003417d800500021dd438a8837099e04bc035876d0416011c019819f09ca140408b80e10ad612f429b821b1042129437785cb074d003600080050016003441b80cb0212023417c400d859a042438a82b5025e1db4023822f0076266405f400b800a0004005800d021202343ba81dd0eda) (q (ReplayFast.packedGroup 4 0x60ed80008023004432c800080271794000400d802622b400080110012002c00285e50df612d43f880030386093404080490252258c5eb83f914be003409f831b03aa0f5c19580791142030433f84df00b60084671813680270024007824d115a000400880050df62ad419580d715660204094896317ae0b7451881d50f5a03d444640059156005c00288ab0026018417a4013800a000c09688ba80230434004400d8002258c51887c50f7e020409f82ff07f202b406b86890205002e002889e801309a4002c005032e001414d80010012002c12680050022099c34e861b00260004133807b0ff20dc40c98001039e17b412680110216223400a827d01b207f40324009800a0a6c00580090326002c002871b03920992005c0010df60014008800b001a099c33e85e5003a007c43584bf07ae179c00c817e803f099c008801f097e228200fc001003e179437d80110eda000433e88c711360f5c2f3817f066e171200ec005001600341338c67039e1db413388ad0002179433e86fb00221c6c072886b097e0f5c23585e70033171419b886506ba16e2006c00b000a002400680c50002004424884c30cfa20dc00c876d00020044463889b06b616e200cc001002203ac2f3876d118d00360048c670019002e00280090032228c0058c670535) (ReplayFast.packedGroup 2 0x4003800a8003002c0028013009a012400482e711e60e8c0b6800301aa2b8c0d0832b13d61b340004003800a004c0058003001223cc17383a302da0b9c0088649115900260028009053222b2004c8670102093400680d509562b8c61b832b11360c6c00482dd0036253a004c00f0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h29 h30 h33 h42 h58 h60 h64 h90 h93 h106 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z881 26),Z1853,Z2666⟩,⟨⟨(R u71 Z330 71),Z4009,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1050,(R (R Z2112 u97 97) u106 106),Z2815⟩,⟨Z529,Z1215,Z2329,(R u57 Z3010 57)⟩,⟨(R u71 Z740 71),(R Z1574 u29 29),(R u57 Z2499 57),Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z918,Z1905,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z369 71),(R (R Z4053 u29 29) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1119,Z2198,Z2869⟩,⟨Z575,(R u57 Z1251 57),Z2353,(R u57 Z3116 57)⟩,⟨Z772,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3384⟩⟩,⟨⟨⟨Z160,Z3954,Z160,Z160⟩,Z954,(R u101 Z1941 101),Z2764⟩,⟨⟨Z440,Z4107,Z440,Z440⟩,(R u71 Z1165 71),Z2232,(R u57 Z2921 57)⟩,⟨Z599,Z1372,Z2392,(R u128 Z3188 128)⟩,⟨Z796,(R u42 Z1729 42),(R Z2616 u179 179),Z3495⟩⟩,⟨⟨⟨Z247,Z3979,Z247,Z247⟩,Z999,Z2055,Z2790⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,Z1194,(R (R Z2270 u106 106) u124 124),(R u121 Z2937 121)⟩,⟨Z701,Z1437,Z2437,(R u128 Z3246 128)⟩,⟨(R u65 Z845 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2650,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,Z1865,Z2677⟩,⟨⟨(R u7 Z339 7),Z4015,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1074 u69 69) u93 93),(R (R (R u42 Z2140 42) u58 58) u170 170),(R Z2830 u39 39)⟩,⟨(R Z541 u67 67),Z1222,(R u42 Z2335 42),(R u57 Z3014 57)⟩,⟨(R u71 Z748 71),Z1585,(R u121 Z2519 121),Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z392 1),(R (R Z4060 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1126,Z2220,(R (R Z2883 u64 64) u184 184)⟩,⟨Z582,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2370,(R u121 Z3136 121)⟩,⟨Z776,(R u128 Z1641 128),Z2578,Z3390⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3959,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z966 u67 67),Z2025,Z2768⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4113,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1172 71),(R u42 Z2236 42),(R u57 Z2925 57)⟩,⟨Z629,Z1384,(R Z2408 u39 39),Z3201⟩,⟨Z800,Z1750,Z2627,Z3506⟩⟩,⟨⟨⟨Z287,Z3984,Z287,Z287⟩,Z1004,(R Z2059 u103 103),Z2795⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,Z1198,(R u37 Z2278 37),(R u121 Z2941 121)⟩,⟨Z705,Z1541,(R (R Z2456 u64 64) u176 176),(R u128 Z3293 128)⟩,⟨Z859,Z1819,Z2654,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,Z903,Z1869,Z2686⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1097 u30 30) u150 150),Z2170,Z2847⟩,⟨Z548,Z1226,(R u42 Z2341 42),(R u121 Z3038 121)⟩,⟨Z758,Z1597,(R u121 Z2532 121),Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u3 3),(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u42 Z2224 42),(R u128 Z2890 128)⟩,⟨Z590,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z2377 u106 106),Z3158⟩,⟨Z780,(R u128 Z1651 128),Z2590,Z3430⟩⟩,⟨⟨⟨Z182,Z3965,Z182,Z182⟩,Z982,Z2030,Z2773⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4143,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1182,(R u60 Z2240 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z652,Z1389,Z2414,Z3227⟩,⟨Z808,(R (R Z1760 u97 97) u106 106),Z2642,Z3550⟩⟩,⟨⟨⟨Z293,Z3993,Z293,Z293⟩,Z1012,(R u57 (R u42 Z2067 42) 57),Z2799⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1202,(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨(R u7 Z716 7),Z1553,(R u128 Z2464 128),(R u128 Z3300 128)⟩,⟨Z868,(R Z1839 u164 164),(R u60 Z2658 60),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z912 u90 90),(R u101 Z1891 101),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z364 71),Z4046,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1104,(R Z2191 u171 171),(R Z2856 u103 103)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 (R u26 Z1239 26) 57),Z2345,Z3105⟩,⟨Z765,Z1606,Z2560,Z3353⟩⟩,⟨⟨⟨Z156,Z3945,Z156,Z156⟩,Z947,(R u101 Z1937 101),Z2755⟩,⟨⟨(R u65 Z428 65),Z4075,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1146 7),Z2228,(R u128 Z2903 128)⟩,⟨Z595,(R (R Z1363 u28 28) u155 155),Z2383,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z788,(R u42 Z1723 42),Z2594,Z3472⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,(R (R Z994 u28 28) u148 148),(R Z2035 u39 39),Z2780⟩,⟨⟨Z467,Z4148,Z467,Z467⟩,Z1187,Z2254,(R u121 Z2933 121)⟩,⟨Z693,Z1393,Z2427,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z821 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2646,Z3612⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4000,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1020,(R u57 Z2080 57),Z2808⟩,⟨Z522,Z1209,(R u101 Z2317 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z725 7),Z1562,Z2488,(R u128 Z3310 128)⟩,⟨Z876,Z1845,(R u60 Z2662 60),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z882 26),Z1854,(R u60 Z2667 60)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4010,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1053,(R u42 Z2126 42),Z2817⟩,⟨Z531,Z1219,(R u42 Z2330 42),(R u57 Z3011 57)⟩,⟨(R u71 Z742 71),(R Z1577 u29 29),(R u57 Z2503 57),Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z386,(R (R Z4057 u29 29) u93 93),Z386,Z386⟩,Z1121,Z2217,Z2875⟩,⟨Z576,(R u121 Z1276 121),Z2358,(R u57 Z3117 57)⟩,⟨Z773,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2568,Z3385⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,Z958,Z2011,Z2765⟩,⟨⟨(R u26 Z443 26),Z4108,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1167 71),(R u60 Z2233 60),(R u57 Z2922 57)⟩,⟨(R (R Z620 u5 5) u29 29),Z1378,Z2401,(R u128 Z3196 128)⟩,⟨Z797,(R u42 Z1730 42),(R Z2618 u179 179),Z3500⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3980,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1000,Z2056,Z2792⟩,⟨⟨Z494,Z4156,Z494,Z494⟩,Z1195,(R (R Z2272 u106 106) u124 124),(R u121 Z2938 121)⟩,⟨Z702,(R (R Z1442 u90 90) u124 124),Z2439,(R u128 Z3247 128)⟩,⟨(R u65 Z847 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2651,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1866,Z2680⟩,⟨⟨(R u7 Z340 7),Z4016,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1075 u69 69) u93 93),(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z2832 u39 39)⟩,⟨(R Z545 u67 67),Z1223,(R u42 Z2336 42),(R u57 Z3015 57)⟩,⟨(R u71 Z749 71),Z1586,(R u121 Z2523 121),Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u37 Z1911 37),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z401 1),(R (R Z4061 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1127,Z2221,(R (R Z2884 u64 64) u184 184)⟩,⟨Z587,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2371,(R u121 Z3137 121)⟩,⟨Z777,(R u128 Z1642 128),Z2579,Z3424⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,(R Z969 u67 67),Z2026,Z2769⟩,⟨⟨(R u26 Z452 26),Z4140,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1174 71),(R u60 (R u42 Z2237 42) 60),(R u57 Z2926 57)⟩,⟨Z632,Z1385,Z2409,Z3209⟩,⟨Z801,Z1751,Z2630,Z3525⟩⟩,⟨⟨⟨Z288,Z3987,Z288,Z288⟩,Z1006,(R Z2060 u103 103),Z2796⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,Z1199,(R u37 Z2290 37),(R u121 Z2942 121)⟩,⟨(R u7 Z710 7),Z1542,(R (R Z2458 u64 64) u176 176),(R u128 Z3294 128)⟩,⟨Z864,Z1822,(R u60 Z2655 60),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1870,Z2689⟩,⟨⟨(R u7 Z344 7),Z4042,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1098 u30 30) u150 150),Z2175,Z2850⟩,⟨Z550,Z1227,(R u42 Z2342 42),(R u121 Z3039 121)⟩,⟨Z761,Z1598,(R Z2537 u97 97),Z3328⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,(R Z940 u3 3),(R u101 Z1933 101),Z2748⟩,⟨⟨(R u65 Z422 65),Z4071,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1137 7),(R u42 Z2225 42),(R u128 Z2894 128)⟩,⟨Z591,Z1341,(R Z2378 u106 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z782,(R u128 Z1652 128),Z2591,Z3443⟩⟩,⟨⟨⟨Z183,Z3968,Z183,Z183⟩,Z983,Z2031,Z2776⟩,⟨⟨(R u26 Z457 26),Z4145,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1183,Z2241,(R u121 Z2930 121)⟩,⟨Z653,Z1390,Z2415,Z3231⟩,⟨Z811,(R (R Z1763 u97 97) u106 106),Z2643,Z3608⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3995,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,(R u57 (R u42 Z2070 42) 57),Z2800⟩,⟨(R Z514 u3 3),Z1203,(R u101 Z2311 101),(R u121 Z2977 121)⟩,⟨(R u7 Z720 7),Z1558,(R u128 Z2473 128),(R u128 Z3304 128)⟩,⟨(R u26 Z869 26),(R Z1842 u164 164),Z2659,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z915 u90 90),(R u101 Z1892 101),(R Z2698 u124 124)⟩,⟨⟨(R u71 Z365 71),Z4048,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1108,(R Z2193 u171 171),(R Z2858 u103 103)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 (R u26 Z1244 26) 57),(R u42 Z2346 42),(R u57 Z3106 57)⟩,⟨Z768,Z1614,(R (R Z2562 u58 58) u178 178),Z3359⟩⟩,⟨⟨⟨Z157,Z3948,Z157,Z157⟩,Z948,(R u101 Z1938 101),Z2757⟩,⟨⟨(R u65 Z430 65),Z4077,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1148 7),(R u60 Z2229 60),Z2908⟩,⟨Z596,(R (R Z1364 u28 28) u155 155),Z2385,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z790,(R u42 Z1726 42),Z2606,Z3475⟩⟩,⟨⟨⟨Z187,Z3975,Z187,Z187⟩,(R (R Z995 u28 28) u148 148),Z2050,Z2784⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,Z1189,Z2256,(R u121 Z2934 121)⟩,⟨Z696,Z1425,(R Z2430 u103 103),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z833 u145 145),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2647,Z3613⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4001 u29 29) u93 93),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1021,(R u121 Z2102 121),Z2810⟩,⟨Z523,Z1210,(R u101 Z2320 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z728 u143 143),Z1563,(R u57 Z2490 57),(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u26 Z878 26),Z1847,Z2663,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3746,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z884 26),Z1860,Z2674⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,Z1056,(R u42 Z2135 42),Z2824⟩,⟨Z535,Z1220,Z2332,(R u57 Z3012 57)⟩,⟨(R u71 Z745 71),(R Z1579 u29 29),(R Z2511 u33 33),Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u37 Z1907 37),(R u37 Z2712 37)⟩,⟨⟨Z387,(R (R Z4058 u29 29) u93 93),Z387,Z387⟩,Z1123,Z2218,(R (R Z2880 u64 64) u184 184)⟩,⟨Z577,(R u121 Z1277 121),Z2359,(R Z3129 u29 29)⟩,⟨Z774,(R u128 Z1636 128),Z2570,Z3386⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3956,(R Z162 u3 3),(R Z162 u3 3)⟩,Z961,Z2022,Z2766⟩,⟨⟨(R u42 Z444 42),Z4110,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1169 71),(R u42 Z2234 42),(R u57 Z2923 57)⟩,⟨(R (R Z623 u5 5) u29 29),Z1379,(R Z2404 u39 39),(R u128 Z3197 128)⟩,⟨Z798,(R u42 Z1732 42),(R Z2619 u179 179),Z3501⟩⟩,⟨⟨⟨Z284,Z3982,Z284,Z284⟩,Z1002,Z2057,Z2793⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,Z1196,(R (R Z2275 u106 106) u124 124),(R u121 Z2939 121)⟩,⟨Z703,(R (R Z1444 u90 90) u124 124),Z2444,Z3263⟩,⟨(R u65 Z849 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2652 60),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3757,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z897,Z1867,Z2683⟩,⟨⟨(R u7 Z341 7),(R (R Z4034 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2837⟩,⟨Z546,Z1224,Z2339,(R u121 Z3036 121)⟩,⟨(R u71 Z751 71),Z1588,(R u121 Z2525 121),Z3324⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3870,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u37 Z1913 37),(R u101 Z2732 101)⟩,⟨⟨(R Z410 u137 137),(R (R Z4063 u29 29) u93 93),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1128,Z2222,(R (R Z2885 u64 64) u184 184)⟩,⟨Z588,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2375,(R u121 Z3142 121)⟩,⟨Z778,(R u128 Z1647 128),Z2588,Z3425⟩⟩,⟨⟨⟨Z180,Z3963,Z180,Z180⟩,Z970,Z2028,Z2770⟩,⟨⟨(R u26 Z454 26),Z4141,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1175 71),(R u42 Z2238 42),(R u57 Z2927 57)⟩,⟨(R (R Z649 u69 69) u93 93),Z1387,Z2411,Z3211⟩,⟨Z802,Z1754,Z2639,Z3545⟩⟩,⟨⟨⟨Z290,Z3991,Z290,Z290⟩,Z1008,(R Z2061 u103 103),Z2797⟩,⟨⟨Z506,Z4163,Z506,Z506⟩,Z1200,(R Z2299 u173 173),(R u121 Z2943 121)⟩,⟨(R u7 Z713 7),Z1546,(R (R Z2460 u64 64) u176 176),(R u128 Z3298 128)⟩,⟨Z865,Z1825,(R u60 Z2656 60),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u37 Z1885 37),Z2692⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1101 u30 30) u150 150),Z2185,(R Z2853 u103 103)⟩,⟨Z557,Z1229,Z2343,(R u121 Z3040 121)⟩,⟨Z762,(R Z1603 u93 93),Z2541,Z3351⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,(R Z943 u3 3),(R u101 Z1934 101),Z2753⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R u60 (R u42 Z2226 42) 60),(R u128 Z2899 128)⟩,⟨Z593,Z1353,(R Z2381 u106 106),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z785,Z1653,Z2592,Z3469⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,(R (R Z991 u28 28) u148 148),(R Z2033 u39 39),Z2777⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4146,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1184,(R u60 Z2242 60),(R u121 Z2931 121)⟩,⟨Z685,Z1391,Z2420,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z814 1),Z1765,Z2644,Z3610⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3997,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,(R u57 (R u42 Z2074 42) 57),Z2806⟩,⟨(R Z515 u3 3),Z1205,(R u101 Z2313 101),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨(R u7 Z722 7),Z1559,(R u128 Z2478 128),(R u128 Z3305 128)⟩,⟨(R u26 Z873 26),(R Z1843 u164 164),Z2660,Z3668⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3820,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z916 u90 90),(R u101 Z1901 101),Z2700⟩,⟨⟨(R u71 Z366 71),Z4049,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1114,(R Z2194 u171 171),Z2859⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 (R u26 Z1245 26) 57),(R u42 Z2348 42),(R u57 Z3110 57)⟩,⟨Z770,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3375⟩⟩,⟨⟨⟨Z158,Z3952,Z158,Z158⟩,Z950,(R u101 Z1939 101),Z2758⟩,⟨⟨(R u65 Z431 65),Z4078,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1149 7),Z2230,(R u57 Z2919 57)⟩,⟨Z597,(R (R Z1365 u28 28) u155 155),Z2388,(R u128 Z3186 128)⟩,⟨Z791,(R u42 Z1727 42),Z2613,Z3488⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3976,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z996 u28 28) u148 148),Z2052,Z2786⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4151,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1191,Z2258,(R u121 Z2935 121)⟩,⟨Z699,Z1426,(R Z2432 u103 103),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z840 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2648,Z3632⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1022,(R u121 Z2106 121),Z2811⟩,⟨Z525,Z1212,(R u101 Z2322 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z736 71),Z1571,(R u57 Z2493 57),(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u26 Z879 26),Z1848,(R u60 Z2664 60),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z887,Z1861,Z2676⟩,⟨⟨(R u7 Z336 7),Z4013,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1073 u69 69) u93 93),(R (R (R u42 Z2138 42) u58 58) u170 170),(R Z2829 u39 39)⟩,⟨Z538,Z1221,Z2333,(R u57 Z3013 57)⟩,⟨(R u71 Z746 71),Z1584,(R u121 Z2516 121),Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u37 Z1908 37),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z389 1),(R (R Z4059 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,Z2219,(R (R Z2881 u64 64) u184 184)⟩,⟨Z579,(R u26 Z1296 26),Z2365,(R u121 Z3132 121)⟩,⟨Z775,(R u128 Z1639 128),Z2573,Z3388⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3958,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z964 u67 67),Z2023,Z2767⟩,⟨⟨(R u26 Z446 26),Z4112,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1171 71),(R u60 (R u42 Z2235 42) 60),(R u57 Z2924 57)⟩,⟨Z626,Z1381,(R Z2406 u39 39),(R u128 Z3199 128)⟩,⟨Z799,(R Z1735 u33 33),Z2626,Z3505⟩⟩,⟨⟨⟨Z285,(R (R Z3983 u29 29) u93 93),Z285,Z285⟩,Z1003,(R Z2058 u103 103),Z2794⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1197,Z2276,(R u121 Z2940 121)⟩,⟨Z704,Z1540,Z2450,(R u128 Z3292 128)⟩,⟨(R u65 Z853 65),Z1818,Z2653,Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3767,Z35,Z35⟩,Z902,Z1868,Z2685⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1089,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2843⟩,⟨Z547,Z1225,(R u42 Z2340 42),(R u121 Z3037 121)⟩,⟨Z754,Z1589,(R u121 Z2529 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z415 65),(R (R Z4064 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2223,(R u128 Z2887 128)⟩,⟨Z589,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R Z2376 u106 106),(R u121 Z3143 121)⟩,⟨Z779,(R u128 Z1650 128),Z2589,Z3427⟩⟩,⟨⟨⟨Z181,(R (R Z3964 u29 29) u93 93),Z181,Z181⟩,Z971,Z2029,Z2771⟩,⟨⟨(R u42 Z455 42),Z4142,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1177,(R u60 (R u42 Z2239 42) 60),(R u57 Z2928 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1388,Z2412,Z3226⟩,⟨Z803,Z1757,Z2641,Z3548⟩⟩,⟨⟨⟨Z291,Z3992,Z291,Z291⟩,Z1011,Z2064,Z2798⟩,⟨⟨Z509,Z4164,Z509,Z509⟩,Z1201,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨(R u7 Z714 7),(R (R Z1551 u90 90) u93 93),(R (R Z2461 u64 64) u176 176),(R u128 Z3299 128)⟩,⟨(R u26 Z866 26),Z1831,Z2657,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z911 u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z363 71),Z4044,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1102 u30 30) u150 150),Z2188,(R Z2855 u103 103)⟩,⟨(R (R Z569 u28 28) u140 140),Z1235,Z2344,(R u121 Z3041 121)⟩,⟨Z764,(R Z1605 u93 93),Z2551,Z3352⟩⟩,⟨⟨⟨Z155,(R (R Z3944 u29 29) u93 93),Z155,Z155⟩,Z945,(R u101 Z1936 101),Z2754⟩,⟨⟨(R u65 Z427 65),Z4073,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1143 7),(R u42 Z2227 42),(R u128 Z2902 128)⟩,⟨Z594,Z1358,Z2382,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z787,Z1712,Z2593,Z3470⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,(R (R Z992 u28 28) u148 148),(R Z2034 u39 39),Z2778⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4147,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1186,(R u60 Z2243 60),(R u121 Z2932 121)⟩,⟨Z687,Z1392,Z2421,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z819 1),Z1773,Z2645,Z3611⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3998,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1019,(R u57 Z2076 57),Z2807⟩,⟨(R Z519 u3 3),Z1206,(R u101 Z2316 101),Z2999⟩,⟨(R u7 Z723 7),Z1560,Z2483,(R u128 Z3306 128)⟩,⟨(R u26 Z875 26),(R Z1844 u164 164),(R u60 Z2661 60),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z368 71),(R (R Z4050 u29 29) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1118,(R Z2195 u171 171),Z2862⟩,⟨Z574,(R u57 Z1250 57),Z2349,(R u57 Z3111 57)⟩,⟨Z771,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3382⟩⟩,⟨⟨⟨Z159,Z3953,Z159,Z159⟩,Z952,(R u101 Z1940 101),Z2762⟩,⟨⟨Z436,Z4106,Z436,Z436⟩,(R u71 Z1163 71),(R u60 Z2231 60),(R u57 Z2920 57)⟩,⟨Z598,Z1368,Z2389,(R u128 Z3187 128)⟩,⟨Z795,Z1728,(R Z2615 u179 179),Z3491⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3978,(R Z190 u67 67),(R Z190 u67 67)⟩,Z997,Z2054,Z2788⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4153,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1193,Z2267,(R u121 Z2936 121)⟩,⟨Z700,Z1428,Z2435,(R u128 Z3245 128)⟩,⟨(R u65 Z843 65),Z1799,(R u60 Z2649 60),Z3633⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1049 u5 5) u29 29),(R u121 Z2109 121),Z2813⟩,⟨Z526,Z1213,Z2325,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z739 71),Z1572,(R u57 Z2497 57),Z3317⟩,⟨Z880,Z1851,(R u60 Z2665 60),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
