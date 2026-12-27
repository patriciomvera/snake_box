import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2332865 : Store4 := (node (node (node (node (node (lf 286739) (lf 97318524526761) (lf 7584161895) (lf 17047388286)) (node (lf 14026940553) (lf 55530505183301) (lf 508967238281003088) (lf 14026940553)) (node (lf 990879889489035404) (lf 101553901283135817486237712) (lf 3285391) (lf 990879889489035404)) (node (lf 56628540153895) (lf 139103322218709) (lf 100065759117336) (lf 56628540153895))) (node (node (lf 10000343173) (lf 1499191) (lf 132506789404841) (lf 10000343173)) (node (lf 86321931657349) (lf 8486466157489704943750) (lf 67078128943186) (lf 86321931657349)) (node (lf 12819095703) (lf 990910679573102740) (lf 3227943) (lf 12819095703)) (node (lf 22542605918217) (lf 105785658223678075989245982) (lf 17046929534) (lf 22542605918217))) (node (node (lf 40133852274697) (lf 101717040758936) (lf 1639371844329750604) (lf 40133852274697)) (node (lf 6715326495144419672198) (lf 1925325) (lf 8523833435) (lf 6715326495144419672198)) (node (lf 123708011454617) (lf 6510288969) (lf 3293515) (lf 123708011454617)) (node (lf 8560081976655523119240) (lf 141302345441489) (lf 13893025846) (lf 8560081976655523119240))) (node (node (lf 112711552966797) (lf 140200551833775) (lf 110621361578709332567638062) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 140203706269886) (lf 7969714099905612644488)) (node (lf 55528088969221) (lf 1008925627771322520) (lf 3285391) (lf 55528088969221)) (node (lf 4228259887) (lf 468429893160960036) (lf 14362894422) (lf 4228259887)))) (node (node (node (lf 1335429) (lf 132504104607919) (lf 7047274537) (lf 16913186902)) (node (lf 1543675923) (lf 112713432342661) (lf 132507191877809) (lf 1543675923)) (node (lf 6375612447) (lf 132506252353737) (lf 3178761) (lf 6375612447)) (node (lf 10847144907794660253730) (lf 139103053717709) (lf 117657945423896) (lf 10847144907794660253730))) (node (node (lf 11074183301) (lf 64874877337622) (lf 132506789159081) (lf 11074183301)) (node (lf 1237015) (lf 3837319128084159971336) (lf 16913301716) (lf 1237015)) (node (lf 53328528793625) (lf 4353854988144777674774) (lf 3309873) (lf 53328528793625)) (node (lf 468400752277372936) (lf 140202833862815) (lf 12215222326) (lf 468400752277372936))) (node (node (lf 9740205152083120300036) (lf 4228309039) (lf 139104396091597) (lf 9740205152083120300036)) (node (lf 18143619768341) (lf 1053962173398220994) (lf 2089087) (lf 18143619768341)) (node (lf 6644097059) (lf 123709622509781) (lf 3277139) (lf 6644097059)) (node (lf 1400875) (lf 9445746397716005191840) (lf 131953610063926) (lf 1400875))) (node (node (lf 1433745) (lf 141300197744817) (lf 132507192058031) (lf 1433745)) (node (lf 7969822190145161560200) (lf 778319) (lf 141304358904001) (lf 7969822190145161560200)) (node (lf 95119098552453) (lf 8255152219) (lf 3219847) (lf 95119098552453)) (node (lf 7449600047) (lf 4353927054535982596134) (lf 14228717640) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 7047258185) (lf 16913301604)) (node (lf 10403111059) (lf 1630279) (lf 9445818464107209818288) (lf 10403111059)) (node (lf 6375858207) (lf 8265082710607389065360) (lf 3244303) (lf 6375858207)) (node (lf 100617059377319) (lf 1826911) (lf 139648178307096) (lf 100617059377319))) (node (node (lf 1368199) (lf 104465954168982) (lf 7449976939) (lf 1368199)) (node (lf 47832446984211) (lf 8560262142083443769540) (lf 974903) (lf 47832446984211)) (node (lf 123705863954589) (lf 122060287959190) (lf 3162439) (lf 123705863954589)) (node (lf 128104447402149) (lf 8265145767599913156766) (lf 1736876) (lf 128104447402149))) (node (node (lf 110511187435657) (lf 8523341855) (lf 139104127393965) (lf 110511187435657)) (node (lf 396334361072549908) (lf 6241755205) (lf 572024230804963390) (lf 396334361072549908)) (node (lf 11476983971) (lf 119311441666201) (lf 3342685) (lf 11476983971)) (node (lf 128654538793122) (lf 6913040483) (lf 14362869846) (lf 128654538793122))) (node (node (lf 3288473609) (lf 1153027620231119024) (lf 9372026984762366017742) (lf 3288473609)) (node (lf 120407060603027) (lf 1827023) (lf 141304224555201) (lf 120407060603027)) (node (lf 1026913085091496068) (lf 1810525) (lf 12214919222) (lf 1026913085091496068)) (node (lf 16040452267) (lf 130857454854342) (lf 2064463) (lf 16040452267)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 62129453998121) (lf 16913399920)) (node (lf 1677893637) (lf 1468229559387799623) (lf 974947) (lf 1677893637)) (node (lf 14966595743) (lf 5839151123) (lf 3178773) (lf 14966595743)) (node (lf 127005875364007) (lf 69825498701911) (lf 1736860) (lf 127005875364007))) (node (node (lf 22541666164741) (lf 106115288719529) (lf 130857723322538) (lf 22541666164741)) (node (lf 100615985504407) (lf 745549) (lf 7986798679) (lf 100615985504407)) (node (lf 123705863938201) (lf 53332287348809) (lf 3162443) (lf 123705863938201)) (node (lf 128105521160357) (lf 436900847076180048) (lf 2064556) (lf 128105521160357))) (node (node (lf 1155085) (lf 106115691372703) (lf 62129856897071) (lf 1155085)) (node (lf 88520954929289) (lf 15906513101) (lf 140754603065566) (lf 88520954929289)) (node (lf 55528088969251) (lf 123709622395033) (lf 3178861) (lf 55528088969251)) (node (lf 1062946280693907596) (lf 6913024035) (lf 2064576) (lf 1062946280693907596))) (node (node (lf 5436219409) (lf 1153027619828400288) (lf 62129856946257) (lf 5436219409)) (node (lf 121506572181645) (lf 62128917192781) (lf 3187075) (lf 121506572181645)) (node (lf 30239321546787) (lf 139103053766869) (lf 16107233392) (lf 30239321546787)) (node (lf 62125695688745) (lf 130857387475110) (lf 15302557796) (lf 62125695688745))))) (node (node (node (node (lf 141839281831940) (lf 106114751783085) (lf 62129454243913) (lf 125358687682646)) (node (lf 11879587985) (lf 55530236715013) (lf 508967238281003056) (lf 11879587985)) (node (lf 1302559) (lf 132505178579145) (lf 3293443) (lf 1302559)) (node (lf 56628540137507) (lf 123709890928797) (lf 12886147096) (lf 56628540137507))) (node (node (lf 10000375941) (lf 34638307581975) (lf 128108608430249) (lf 10000375941)) (node (lf 117108525703317) (lf 1646665) (lf 2072805) (lf 117108525703317)) (node (lf 14966579351) (lf 4353854988144777773126) (lf 3309863) (lf 14966579351)) (node (lf 26940786663433) (lf 123710025195735) (lf 100066832859176) (lf 26940786663433))) (node (node (lf 40134926016521) (lf 516139) (lf 139104396091627) (lf 40134926016521)) (node (lf 7895918115861830975622) (lf 1794243) (lf 1040507) (lf 7895918115861830975622)) (node (lf 123708011454609) (lf 53332287234073) (lf 3342667) (lf 123708011454609)) (node (lf 8560118005452542083208) (lf 123709622460577) (lf 14228570166) (lf 8560118005452542083208))) (node (node (lf 918828892453707908) (lf 140200551833759) (lf 132507192090855) (lf 918828892453707908)) (node (lf 7969822190145161576596) (lf 8707854109071898083468) (lf 141304359002353) (lf 7969822190145161576596)) (node (lf 6778298373) (lf 1794139) (lf 3342703) (lf 6778298373)) (node (lf 7449485359) (lf 486445941139210276) (lf 16107724912) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 106114751766697) (lf 57731273269289) (lf 139652339056726)) (node (lf 5570224147) (lf 125908377215173) (lf 141303419314385) (lf 5570224147)) (node (lf 2080595991) (lf 123709085524113) (lf 3227913) (lf 2080595991)) (node (lf 10847144912193109418018) (lf 121510330736797) (lf 125354526933016) (lf 10847144912193109418018))) (node (node (lf 13221798021) (lf 105015642742935) (lf 1080992019110461640) (lf 13221798021)) (node (lf 30238247673875) (lf 3837319128084159954952) (lf 1040503) (lf 30238247673875)) (node (lf 53328528744465) (lf 122610110881991) (lf 3350935) (lf 53328528744465)) (node (lf 468400752277356552) (lf 140202699612375) (lf 1573036) (lf 468400752277356552))) (node (node (lf 92918464454789) (lf 4228309023) (lf 139104396091565) (lf 92918464454789)) (node (lf 13745439023113) (lf 5436448837) (lf 69826438225983) (lf 13745439023113)) (node (lf 441375855776923683) (lf 119311441764553) (lf 3342675) (lf 441375855776923683)) (node (lf 1342130966160039970) (lf 9445746397716005126304) (lf 16912924726) (lf 1342130966160039970))) (node (node (lf 927837191354318982) (lf 141300197744801) (lf 140203907735727) (lf 927837191354318982)) (node (lf 1269787) (lf 909391) (lf 141304358772929) (lf 1269787)) (node (lf 125905692598437) (lf 14967087323) (lf 10201653272) (lf 125905692598437)) (node (lf 11879702695) (lf 4353900032388126785574) (lf 16913072200) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 132504104607917) (lf 7047258153) (lf 139653278580836)) (node (lf 84672462880915) (lf 56630687899719) (lf 9445818464106941382832) (lf 84672462880915)) (node (lf 3468267126628559306774) (lf 8855378520966094717072) (lf 3260687) (lf 3468267126628559306774)) (node (lf 127005338443943) (lf 53332690034775) (lf 12215091254) (lf 127005338443943))) (node (node (lf 1630343) (lf 101167352037526) (lf 7449960491) (lf 1630343)) (node (lf 47832447049751) (lf 7969930299079227113608) (lf 8523800679) (lf 47832447049751)) (node (lf 106113677910169) (lf 118761685827734) (lf 3211591) (lf 106113677910169)) (node (lf 97318121824393) (lf 9371954918371161129118) (lf 14362706006) (lf 97318121824393))) (node (node (lf 110512261177481) (lf 69823216672815) (lf 1957999) (lf 110512261177481)) (node (lf 396330512580509704) (lf 7315497029) (lf 572024230268092478) (lf 396330512580509704)) (node (lf 93469629776035) (lf 123709622493385) (lf 3244383) (lf 93469629776035)) (node (lf 130304007577741) (lf 7181475939) (lf 15033958496) (lf 130304007577741))) (node (node (lf 5435957257) (lf 1153027620231119008) (lf 8855513644349823500462) (lf 5435957257)) (node (lf 119857371898002) (lf 1958095) (lf 141303419248833) (lf 119857371898002)) (node (lf 1026915284316102788) (lf 191321265094732) (lf 13422878792) (lf 1026915284316102788)) (node (lf 12819226791) (lf 130857454854310) (lf 2064591) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 132504104607889) (lf 7047028777) (lf 139654083887216)) (node (lf 1243006692703223812) (lf 127008023060679) (lf 1007715) (lf 1243006692703223812)) (node (lf 10671579287) (lf 1522266157846519826) (lf 3277077) (lf 10671579287)) (node (lf 6715398561535624495238) (lf 53332690001951) (lf 14362574934) (lf 6715398561535624495238))) (node (node (lf 40133852209157) (lf 106115288719513) (lf 1941613) (lf 40133852209157)) (node (lf 118209782161559) (lf 876635) (lf 7986798647) (lf 118209782161559)) (node (lf 106113677893777) (lf 6510288983) (lf 3195211) (lf 106113677893777)) (node (lf 128105521160329) (lf 436900847076180000) (lf 17047060606) (lf 128105521160329))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 69826572574767) (lf 95118293082253)) (node (lf 119307817394327) (lf 14832738501) (lf 140754603065534) (lf 119307817394327)) (node (lf 6778298403) (lf 1008925627905638600) (lf 3195245) (lf 6778298403)) (node (lf 1062946280693858444) (lf 1876069) (lf 17047224446) (lf 1062946280693858444))) (node (node (lf 2951695242168969035784) (lf 1614019) (lf 62129856946225) (lf 2951695242168969035784)) (node (lf 720662262378037388) (lf 62128917192777) (lf 3195139) (lf 720662262378037388)) (node (lf 56627600613411) (lf 121510733455517) (lf 2064519) (lf 56627600613411)) (node (lf 62125695639569) (lf 62129454243941) (lf 15436775526) (lf 62125695639569))))) (node (node (node (node (lf 1106053) (lf 106114751783081) (lf 62129454243881) (lf 126458199326806)) (node (lf 14027071633) (lf 1459208065542299652) (lf 508967238012370992) (lf 14027071633)) (node (lf 2214846487) (lf 132506252353741) (lf 3326211) (lf 2214846487)) (node (lf 56628540203047) (lf 139103322218701) (lf 13087473688) (lf 56628540203047))) (node (node (lf 11074117765) (lf 64875347238950) (lf 132506789388457) (lf 11074117765)) (node (lf 117108257235077) (lf 40136939708425) (lf 2072789) (lf 117108257235077)) (node (lf 14966841503) (lf 4353854988144777773078) (lf 3309867) (lf 14966841503)) (node (lf 468400752277372964) (lf 140202833862875) (lf 14228455464) (lf 468400752277372964))) (node (node (lf 40134926082057) (lf 67074370387994) (lf 132507057873069) (lf 40134926082057)) (node (lf 7896026205551422750854) (lf 1925315) (lf 16980484317) (lf 7896026205551422750854)) (node (lf 1335331) (lf 6510288921) (lf 3178833) (lf 1335331)) (node (lf 8560118009301034123400) (lf 9445746397716005191888) (lf 117659958689846) (lf 8560118009301034123400))) (node (node (lf 1216014783430770704) (lf 1144019320927797406) (lf 140203907735787) (lf 1216014783430770704)) (node (lf 7969822186296669536392) (lf 663631) (lf 141304359002337) (lf 7969822186296669536392)) (node (lf 95119098552483) (lf 6376104027) (lf 3252619) (lf 95119098552483)) (node (lf 4228243495) (lf 1892455) (lf 2064579) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 7584161893) (lf 16913268832)) (node (lf 10134659219) (lf 117111478853765) (lf 9445818464107210014928) (lf 10134659219)) (node (lf 4228112407) (lf 132505178546321) (lf 3162383) (lf 4228112407)) (node (lf 100616656707747) (lf 139103053717661) (lf 126454038577176) (lf 100616656707747))) (node (node (lf 1122439) (lf 855785096552431766) (lf 1080992018976014504) (lf 1122439)) (node (lf 30238650343447) (lf 128107132035269) (lf 974951) (lf 30238650343447)) (node (lf 1297054836638023696) (lf 122609976533143) (lf 3178821) (lf 1297054836638023696)) (node (lf 97318121824421) (lf 140202699612319) (lf 1597612) (lf 97318121824421))) (node (node (lf 110511187370117) (lf 8523341879) (lf 132507057627309) (lf 110511187370117)) (node (lf 18143619768329) (lf 6241787981) (lf 572024230805094494) (lf 18143619768329)) (node (lf 11208532131) (lf 119311441764505) (lf 3178845) (lf 11208532131)) (node (lf 129204361732267) (lf 9445746397715736690848) (lf 139650191573046) (lf 129204361732267))) (node (node (lf 1187857) (lf 141300197695649) (lf 140203773485287) (lf 1187857)) (node (lf 87421711769747) (lf 1712335) (lf 141304224686305) (lf 87421711769747)) (node (lf 125905424130181) (lf 14967070875) (lf 1278087) (lf 125905424130181)) (node (lf 16040468655) (lf 4353927054535982366758) (lf 1736783) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 7584161865) (lf 16913317990)) (node (lf 1220629) (lf 1468220762757857351) (lf 9445818463007429755056) (lf 1220629)) (node (lf 10805829783) (lf 8855446076609906966672) (lf 3293455) (lf 10805829783)) (node (lf 127005875314855) (lf 69825498701915) (lf 1597596) (lf 127005875314855))) (node (node (lf 1122313) (lf 855785096552431766) (lf 15906726059) (lf 1122313)) (node (lf 100615582834835) (lf 8560226109437932765320) (lf 8523800663) (lf 100615582834835)) (node (lf 123708011454623) (lf 122060220711062) (lf 3227975) (lf 123708011454623)) (node (lf 97318121808009) (lf 9371950412022486253726) (lf 15436447846) (lf 97318121808009))) (node (node (lf 110512261243017) (lf 69823216672799) (lf 69826572574827) (lf 110512261243017)) (node (lf 396334361072549896) (lf 7315628109) (lf 572022031244836926) (lf 396334361072549896)) (node (lf 1351717) (lf 123709622493337) (lf 3277151) (lf 1351717)) (node (lf 792728653582860428) (lf 6778806307) (lf 15436611686) (lf 792728653582860428))) (node (node (lf 3288604689) (lf 1153027620231053472) (lf 9372026984762365821102) (lf 3288604689)) (node (lf 121506572230797) (lf 1712209) (lf 1157564759124345056) (lf 121506572230797)) (node (lf 1368103) (lf 123709890978005) (lf 1736839) (lf 1368103)) (node (lf 8781505959783715651750) (lf 127558852591782) (lf 14363033686) (lf 8781505959783715651750)))) (node (node (node (lf 2483200005) (lf 303125) (lf 128108608659625) (lf 17047715966)) (node (lf 86321931657363) (lf 7896134315035445444742) (lf 1007699) (lf 86321931657363)) (node (lf 12819095707) (lf 121510599237829) (lf 3178785) (lf 12819095707)) (node (lf 8486285992611741450374) (lf 69825498701855) (lf 16107405424) (lf 8486285992611741450374))) (node (node (lf 40134925950981) (lf 101717107875993) (lf 62129722712165) (lf 40134925950981)) (node (lf 118209782145171) (lf 1486246157188972620) (lf 7986667575) (lf 118209782145171)) (node (lf 123708011454621) (lf 53332287348761) (lf 3244363) (lf 123708011454621)) (node (lf 6789194545579406164104) (lf 436900846807679008) (lf 12886392886) (lf 6789194545579406164104))) (node (node (lf 112710479126669) (lf 140200686117039) (lf 69826438324327) (lf 112710479126669)) (node (lf 119309428007061) (lf 13758931085) (lf 140754602934462) (lf 119309428007061)) (node (lf 2751766533) (lf 1008925627905638552) (lf 3162479) (lf 2751766533)) (node (lf 1433647) (lf 486445941139456068) (lf 13423370312) (lf 1433647))) (node (node (lf 14026940557) (lf 1630403) (lf 62129856716849) (lf 14026940557)) (node (lf 990879889489084564) (lf 53331750363153) (lf 3227907) (lf 990879889489084564)) (node (lf 30239724216359) (lf 139103053766813) (lf 17046757502) (lf 30239724216359)) (node (lf 1369121227842846736) (lf 7047274597) (lf 16107864176) (lf 1369121227842846736))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 7047274569) (lf 131955757547606)) (node (lf 7674638256168252833928) (lf 117111747322053) (lf 508966138500743216) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 132505178579089) (lf 3350935) (lf 4228128799)) (node (lf 10846928735012546469922) (lf 139103322218653) (lf 14228324376) (lf 10846928735012546469922))) (node (node (lf 13221601413) (lf 64875347238934) (lf 128108474212521) (lf 13221601413)) (node (lf 954846693886673028) (lf 3837319128084159971396) (lf 1876181) (lf 954846693886673028)) (node (lf 1318945) (lf 4353827965996922093590) (lf 3178801) (lf 1318945)) (node (lf 468396903785332744) (lf 140202833862871) (lf 16912810024) (lf 468396903785332744))) (node (node (lf 9740205143287027277828) (lf 1564735) (lf 139104127639725) (lf 9740205143287027277828)) (node (lf 1253401) (lf 1925339) (lf 140754468831452) (lf 1253401)) (node (lf 2617548835) (lf 5973286937) (lf 3227987) (lf 2617548835)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 126456051843126) (lf 8560118009301034107016))) (node (node (lf 1302673) (lf 106115691389089) (lf 140203907735783) (lf 1302673)) (node (lf 7969822190145161576584) (lf 647239) (lf 141304359002305) (lf 7969822190145161576584)) (node (lf 125905424130211) (lf 6241869907) (lf 3187075) (lf 125905424130211)) (node (lf 7449468967) (lf 4353927054535982596166) (lf 17047249022) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 132503030833321) (lf 62129454227497) (lf 139653010145376)) (node (lf 10403094675) (lf 8412634141899923931268) (lf 9445818464107210014896) (lf 10403094675)) (node (lf 6375596055) (lf 132506252353681) (lf 3211535) (lf 6375596055)) (node (lf 127004935774371) (lf 139103053652125) (lf 16912678936) (lf 127004935774371))) (node (node (lf 1237127) (lf 104465954168998) (lf 1925227) (lf 1237127)) (node (lf 47832447000599) (lf 114912455598217) (lf 974935) (lf 47832447000599)) (node (lf 106113677910173) (lf 122060287959238) (lf 3227973) (lf 106113677910173)) (node (lf 92919941079177) (lf 140202699579551) (lf 13423181896) (lf 92919941079177))) (node (node (lf 92919001391241) (lf 8523341871) (lf 139104127590573) (lf 92919001391241)) (node (lf 18143619751945) (lf 7315529805) (lf 572024230805094462) (lf 18143619751945)) (node (lf 11476967587) (lf 123709622509721) (lf 3244381) (lf 11476967587)) (node (lf 129204227498147) (lf 9445746396616225063072) (lf 1736896) (lf 129204227498147))) (node (node (lf 2214731785) (lf 869299194036617376) (lf 140203773452463) (lf 2214731785)) (node (lf 120407194837147) (lf 1695943) (lf 141304224686273) (lf 120407194837147)) (node (lf 1026915284316102818) (lf 122060556427418) (lf 1409159) (lf 1026915284316102818)) (node (lf 11745452199) (lf 131407143297191) (lf 1736911) (lf 11745452199)))) (node (node (node (lf 873787397950718084) (lf 132504104607913) (lf 7584161833) (lf 139653412798566)) (node (lf 1677893651) (lf 1468229558850879559) (lf 1007735) (lf 1677893651)) (node (lf 12819112095) (lf 6107619411) (lf 3326223) (lf 12819112095)) (node (lf 127005875298467) (lf 53332690034719) (lf 1695900) (lf 127005875298467))) (node (node (lf 22541129293829) (lf 104465886920854) (lf 16040943787) (lf 22541129293829)) (node (lf 118207768879251) (lf 8560262138234951729288) (lf 8523800631) (lf 118207768879251)) (node (lf 106113677893785) (lf 1777753) (lf 3342663) (lf 106113677893785)) (node (lf 128104984289445) (lf 1843297) (lf 16107536496) (lf 128104984289445))) (node (node (lf 6198790635083801870468) (lf 106115691372719) (lf 69826572574823) (lf 6198790635083801870468)) (node (lf 396334361072533512) (lf 14832771277) (lf 141304358887647) (lf 396334361072533512)) (node (lf 2751766563) (lf 119311307448473) (lf 3318163) (lf 2751766563)) (node (lf 1062946280693907620) (lf 7181492323) (lf 16107700336) (lf 1062946280693907620))) (node (node (lf 5436088337) (lf 9445602264933327044768) (lf 1974385) (lf 5436088337)) (node (lf 121506840682637) (lf 53331750395977) (lf 3162371) (lf 121506840682637)) (node (lf 25841275035683) (lf 139103322218715) (lf 14362402902) (lf 25841275035683)) (node (lf 1450033) (lf 1071984270166769830) (lf 15034122336) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 294932) (lf 132506789404873) (lf 4630683653)) (node (lf 117108257235091) (lf 8486430125394151096454) (lf 811091) (lf 117108257235091)) (node (lf 14966579355) (lf 121510330671253) (lf 3211559) (lf 14966579355)) (node (lf 1384489) (lf 69825364451415) (lf 2064540) (lf 1384489))) (node (node (lf 22541666230281) (lf 106115288604825) (lf 62129722662989) (lf 22541666230281)) (node (lf 118209782210711) (lf 1679555) (lf 8523833451) (lf 118209782210711)) (node (lf 106113677861009) (lf 5973401673) (lf 3260747) (lf 106113677861009)) (node (lf 8560118009301034123428) (lf 436899747296051232) (lf 13087719478) (lf 8560118009301034123428))) (node (node (lf 95118293049477) (lf 140200686117023) (lf 110620845065368920025317422) (lf 95118293049477)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 1153061708313116862) (lf 6789122479188201341064)) (node (lf 6778331173) (lf 977398781112287384) (lf 3244399) (lf 6778331173)) (node (lf 3288719399) (lf 486445941139456036) (lf 1736899) (lf 3288719399))) (node (node (lf 10805715081) (lf 1613893) (lf 62129722499121) (lf 10805715081)) (node (lf 990879889489084556) (lf 62128917192721) (lf 3252619) (lf 990879889489084556)) (node (lf 56628003282983) (lf 123709890928845) (lf 10470227992) (lf 56628003282983)) (node (lf 1369155862660497424) (lf 57731273498665) (lf 2064596) (lf 1369155862660497424))))))
set_option maxRecDepth 524288 in
private def p2332865 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b260ac83de8b7f121c2df82ff0a1d006e0d2801b03511b1e02281a68d8b0f641f54397872e0eea361c4e709e2183a272c4e50bb51b0617282e90779186e27d851e89c7186c2ed84e30bad186e27384ef0c3501ee095807a8bcf130c08785e68213041c08484d080f700fc0fd82ff00f51ade261839d0bcd16fe243848305f216fa34ac4c3049e116c2674693887e14f229bc5370531029e0e98527020203fc04780ef0016029a33dc45709661332328c08f014d192621e83d307bd179e12884d08ad3002c2b445e584f209cc12c85268bc705d405482368a93002c2a445e187a20ffc1ef45c18152034a2adc5c1002a002c009855a8bbf130c2d645dd898616520f6c1ed076516fe22a853a8b5b12d4328459589661ada1b7c4bb03020ffc1e883ea823b0474092836e8b0b112c2634579872a0e7431845258072069a0e5c4b702fa0892001c0030a4a072a20cc0450831152600a80130a9115de0228343083115a600a85688ae705f40bc868685cf0b9c28b82988ae312dc11240c582360244062456f841608fc13740878956185c0cb852a8097012c043456d872a0e642a185010a2214142b5c3d5094115a600985568acf0d0433d40178af2005a2b2c57b0acd15762b585648ab715c42ae45578aea177a2a5c5770ab515262b685568a5715f42a544738ade1522177c5730a550b26177847284fb00cc13e42a185de0a8214ec2ef05390a7e177829e85330b9c14c429785ce0a5a14ac2e70529005600a82c88017002c164401380260b2200bc5e3002d159e2f280168acb161400b455d8b7e005a2adc5e1002d155e2ca80168a97179c00b45498b5a005a295c5dd002d0b0e161801684fb09f400b42bf857e005a13dc27b002d14162958504857b155c15e40658aae0192001c55700050c6e2b2831a8a43159429045358aca14d229dc5690a7513ee2b484fa8a8f15a42ad450d8ace14322a0c5670ab914c62b385308637151c18d45158a960c6a288c54906350af62a082bc80cb1454032450d8a1a0192281c51100c9000e28180028a0b14140014639847a192230fc4bb0c3d13562148692809b0d5c02644d387fa1352239c27d09a5118611c863888bf0bac230430185ca0c021d0c2eb08bd0c4e17483a085e7108434a408385e6020a02bc02d00ad0bb6176831286230bb4188431585da0c52061c02f0185031601780c4818300bc060419d806206721d9c2f308e5066e018819a85e30bc41d9428f84f60a3a238c2f308e111d61798474876b0bc41da43b185e20ec2150c27d05410a7613e829c853f09f414f46bf88ae1af61e883e88a27144c03246bb815e08a227dc4fb00051ae602581bc8d6f115c26746b58302069a359c1cf03ad1ac61c884e08d5f013c34c80e905c2008c03146ad817e08c216fc2df05c20762355c02f006208da354c2d705be124228ec6a9044d04b6032812d0a1a159c28e41bb83760aca354c0a901c51586054803501c1144e2b085128d4f090413745cd895617322e2c4af09621712352c12704e9024e09080928c9308c411780b90c911a8e0c8822e8d430dac19746178956185a34fc0a904691a7612c825700d516de10a85b684c70984131806a8d3702ec0734699809e021a34bc0a907220cc234ac19308d20fca349c21900a607121c9c31707260c8a27bc56709ee000a297c5650a5d142e2b2850a8c7b08e431e4691841609c22a1c54305791a3e0af840f03551a360ba823685fb129430041f385fa0aa208bc233046207cc08b468b894a1872340c0350d011a2614d83f08d0f02b405584fe8d0b057c10f468387220cd2340c175035112f605784bd044d149e108820300d507f60fe852700c9143e2878064823f047c079467f8962089233ec195045d19ee17d83be8c5702f411945cd8962173229ec53d057914e615e862b0a7119ae048866a8cf3091c1174617895a185a33bc09502aa087a33ac061020119ce10b84948ce303640de466f8852125229fc18d045d140615e85010a7d19b60be8249044919ae08d80f28833106417d82a88cd302ec119466787fe06040d241738302102c0d3416f82de00240b94665827e085411f82768a33000c04d84f70ace1462331c4430919198623183f08cbf02e4035465d88a60fca103c20700d50136026828d056d082610d820900d5020e04181ed00d513e627c8539057913561e883de89a70a84211829c892f135424b84d28cb712dc12682268cb3115c240465785360cd229dc53b057919561d384dc8ca709342ed465187321342327c35701460382326c25d04be01aa325c1c5029a071a324c19100d5070e0ca81c28c8f0a6c1994645831a08ca321c25b09b519061e883fd07c118fe00b827b04fa0ada31ec1910c75045e08b806a8c77095c1164639840a06440e245b7840a01aa2d5c5ab0416083c2eb45ab8b56085c2db463786ae027c07245df8bbe005a2e9c5750bde01aa272c4e50ba518d610b848e8c670934268463180ca0af428785690a7518be1cc83ba8a1306541fa404980ca012428685670a11145e29b850780ca141c28b462189761882316c1db03b2053c0e8462b89f218a62ac844089ff000c03284fb0ad2143a27ec00309fe13f2313c003057a13f42b2853c8c4b08fc13c45278a1a159c2934623884206540e242c5858a005a310c1810449187e0c2845907d1) (ReplayFast.packedGroup 6 0xe242e745b5895e17421c4c68b0ec60e242568615017a12c425685c70472096c27386910b69181625684af0c090e262588389017a1a2c3b18655832a096c3ad460d894a18522e4c4a50c190e2625285ca86f70e241bd40bd817a169c20cc4a50b49017602e8100817b02f43b2868b09d612bc2588419096213ac3b384a50caa096c2e1449985fa187220cc5cb0d9a182220bc00b002600542a540bd8d1602f42cc8765095a17ec25885c3083217f420b84990b9217e40af83df0bfe10ec27384c70e76190c1be846d0ad1172625185fe8b5316a42e4472d8026005413d40bd8d1612c42568765094e129430685cb0c2a106430c80bd0b3d106627484670c8502f6308841302be12bc30484b10b960d142568615093211dc342809507c20f7c2dc82d3017a17ac21680450832069c148817507e902f613f815f0af60a8c1a5829b0e5a191c19780bd064205141c883ab06e20dec16283bb00be049c33580fa8ed311b43214767895e12942fa47658b9e1d8e25285d88ec30a3419046ff88920c0c246468b89561804255868a80631bfc321402f805e00c4116475f8bee0e1c2cc460f8c1e0e1c2d04741821a0352391c1750bdf091c1164313877e0d9418945b78bde16da386c5ef0e811ab62f787228d3b17bc356465f8bde1c32326c5ef0cbd081e2f782068bcb17bc2f2400b8bde002a009c5ef0025149e2f78526802b17bc00a46398bde1a72131c5ef04c517ce2f7864c8a9317bc31c41178bde045a104c5ef041101ae2f7806a86f30b1c1bc837a85170a2c19042cd87760b341de437b8bfe167c1c5837b00f50e261c68379071215222f7c5ef094a17ca3aec2a501a51d6e11c822e8eb3025c04c85048eaf13fc11447198e32062a3aac19f00b11d4e24e867a8ea30f540a5470182a2066a285c0a90651011e023850b0a0516b61cc85ad0e020eea3a7c15f034d1d3605582288e97169420985f88e93126411246978d2e13420ecc1d903aa10ec0aa83de83e7010c0f94571849a15c23a3c4c1072a133423c83b88e7f13ec28f818a8b531cfc2d482c90b951d1622184c68e8713440f484cc8e8309e4139821b0c991cfe2e5838d0b851c460dc848e8cbb05740ab84fc846308ec118444d82ea1972222c44d088a01ea378c40d09091b9601f87048d830104372456d85d215b2088c6c102211b961a181f288ab0bac22a457985d215e2361c2e90dc9045e39c81168b2f10742cb46b9841a1ae2043c0870b99161620f871089cb1b0c27242c989de1612019c03305910a8601982a0853f00cc14f419d82a20672201c40305261bc419346b982d21ae2372c399072a1b9239ec2470bbd0a76019829c8d5b1a74356806a8e770e3c263472f8806115c397428385020a0c3134739805e00c411946dd8dba0c9a061c09101851cde12685dc87f712cc1fd473580aa071a08dc053038d030e08d80c28e67118c1fc4197832e08ca010c0e30042039a398c007002205c22cbc16d02ce09f41fa45498b2e1522397c293096a0e641f3849b09990fde211829b07ed1ace22286b28e5b1cac10f801f09ed1cae0af8097043d1ca61b883be8e4f06541194725816a08ca36dc3d30db51c8e11f8215040a1a740358235817208d2390c0b50c6d1c7e05d834d066513de27b852d05091c76237825d09b5070e11e81c28e3708f405c80e6822307841df83bb00f2044428147198a42140a38bc23d0cd11c560ad84fc8e27076c0ea844503a11c3609d870c8e23118c344470f88c60fca386c12f00d51c2e1a5832e80e701c403984868dff096c13982710dfe020a384c6dd06451c1e107848e8e0b04ac06a44ff82fa05e427f470384520fac054829106651aee25d86ba8db31b6406a4701848e049c13746ff822a08c222dc15f07c5103e207815f0349115622d84550c6110d621a81d08dfb05d41f646bf88060a4c15443fb87f61afa37dc2fb07790236199832f0246023406046f98b2a126c1f346f5897e1bd2349c43d0d251bde22b8595092e12fc2bc46f5898218c2379c281054d1bc624f83e68ddf130426645e182be1782376c29307cd1bae1cc83b88dd3085413c46e78a660a5210cc163043d081e10c82068dcb0a5429a853c8a2f0fa41f3817f0a2e0a5232fc23b0d3a08bc11881990cbd1b8e25a8399099902f605e86468dc309342ef42498496092428146df83ce078c0d24575815a15d236ec49f07d51b6e29e83d509f91b6611181a88daf093426746d583fe06a2369c3470bd11b4622a84ce8d9f032c0d346c987aa1b2202cc0590b491b3612d865480b301642ff4573844a15cc11346758356051c0d445d3831606a22bac24b044d113e12d822e81db096c11840a788a610e203dc5f3002a002c009856480b3161c02c84c70aea17bc2e785b1089e114422385f902be087c04a8599014e040413a86cd04f1016602c8413094617e202cc6cf00b217f427785ce80b3180425585b10bda15d42f786950da2173c27885f70d6e128c2fc815f043e025404b80990cea166408080fd00b2017c02d807b0a0613f40a281710aae03c407685690a4e174c0e681d68ceb025433a85988da3180425586950b6217b421d844f08a2111c2fc856902be0d8c10f83df0b9e025c04c83d509e213f42fb86b70b7e07ec28145698bde15a2367c4e70b9d1b36120805b0d391b2e12a82530a1d)) (q (ReplayFast.packedGroup 6 0x115c20082930dfa100a053c021014d199e11e867c8c7f02e40354071815e196a023c181004208a4310810d0cce1d3c0f08071008d0fb610a8698800b00141f64639800a1a0218fc005063d036e00280da851b001414643ff800a0ffa08dc0050235081e00282068c2b001430a4623800a1aaa2fdc0050d2116de00285b68b8b00142e245f3800a1a722f7c0050c45179600285e48a4f0014293427b800a09ea161c005058516f6002863e858b001416242bf800a0afa2d4c0050c71164e00285f28a9300142a44083800a020a104c005041101ae002806a83d707ac0cd4509852a1b1220ec5bd0b52164a084c39d02120eea029c429061a014a201c293080e115c20180a90bde10721f2c4210a1107b61f281ec83e30f940f8425384a617ea0b7c16f0bf501461f28050889b11342fd46618cc217ea33ec67d0bf5145628a85fa8387070c2fd4197832e17ea355c6ad0bf51a2e34585fa8cab19542fd4033806617ea32bc6570bf50fde1fb85fa8d131ccc2fd464d8d1217ea2c2c5850bf5191e38785fa8c4719342fd42f385e617ea284c5090bf515ee32385fa8327064c2fd43ef87de17ea0c7c18f0bf50a6e14d85fa88d311a42fd446f88de17ea236c46d0bf5118e23185fa832b06542fd4421884217ea211c4230bf5107e20f85fa87f30fe42fd43f387e617ea1fac3f50bf50fc61f885fa88e30f94238446788ce17ea150c3e5054110ae1f2842a853f0f9414f400f8c4617ea006c27504e6082c1204005801e0034002857b0aad1aa60d28071034d1a6e02286b48433026410c4697815a04a4068457b894a15ea145c37105151a0e047811e8d03015405d86170c7a1a4218fc23b04de07dc29380b901be1a04116431d863a0c7c074460d85fe07ec24345fb8c1a17ea319c5030c6618c206dc69101b618f233ac055047e071a319c1630c91185e1a8869a806313a4018458b8042162a257c4c30c650fb613c827304b216da1c9c12b007e0efc03c81aa84a7107c231848e807b106c25781810526094c30b839307da0e6c1ec83d70e9208a40f480b10079197e1b384a080ff01541a6807e823f0db408f453980420baa17bc1f903f6144a05bc0b7066500f60f986310a1e0bdc27d803d055106ee0dd82b0851b0a34143872c896b05d433f416f82de053401941a1834214e2192c4b50649116622c817f07d919160fd81a88833093420c40a789861b5a020c0410e0901460ba8051014e0fa231dc5750ead18de18684928c5f11ec333410f8496043c2224617895e0a4c20383ea8c0b057c0d545e3820e1d02168c2d107b9176e05786088bab0e4419445d38d061bea0b1c1630e2905260a4814707bd10de17a848080a7014c15a43b388020fa20f8c43703e20eca2e6c4c3099d15761128227030a060c343433d867a18ba226c4b70899142e013832088ab02943b043ff805609ea082c105044d042e0858226867312ec1ff42e985d21152147c021051d094e25c83388397094c0e542e585ca142a1d7c4b3075d1076259855c864712e419144038972100a1ffc3ff0839171e01082288b8b13a438644458042089a16ec44b0889009e16e802683df07bc38045b5815203822cbc5e301a9164633a85d2840f10a4103811b032206fa08dc429040e046c035458d809e03a2226c571089a133a170c045083606aa16fc2df05c21aa40f8862c8b170c6c250458982ea00d40e0458189820e54268438985a20e222bec3450b0d157622b86f88a2b05940c781c08a0b141428a4539828e0622175c4c309410ba617582e9092d0ce619c840b05261c22285c2cf0a710ebe22b83ae88ab115437a84ce817b05e405e441d83021af220cc4c3051f1a5c32d4027804e0a3a1c4c2d507c5067603a819c80ff08f405d871f00fe19141c443af87d2126c33d43258ea60c921c4c637014a09f20e1c195083a165c0e1432386520a4c2f44199880e0a4c0cc42318e5e0bba0ccc50b0331045e086832481cb10ec22d407f81760394071807f022d067603c83bc83330c8c24e849f09a21c8c1f5405183de0672016c02d00a102f6044851880bb129c30840218042181425684b10b8e02f42c680bb0c2e066425680210ba900c63328262804312c401880210b9500c6018819500ba1c5c01080bd0b1d00c601080310b4d066612d823080bb12bc3048021804212c402e40218042066401781990b6a02ec32a80310831066605e8087894a161a018c0310962172c04387650042096c0cc84af006218220ccc0bb0461021e05e858f006300843b284b1006200bc02ec4a50b8500be12d823b005e1852018c03100421d94273871d096202f42c0825b0ed213741c483af010e128c355858b00d61a1404a857f0cbe0e3c02e4087801600542ae403180421d9427384af017a17142c4825b047600bc01840218956173405e85910afa12bc30580bb0042176c11d8691033218ea010c4ab017a1644257860b0e0e173425580bd0b2212bc30585db017608ec01080e3095602f42c884af0c16173405d823b0466021c04e85a08bb712ac2ed4707869a1802356c1950d591b3610d84948d2304fc099806a8d171084383455d80261572131c23d0e72098c2a4405180a201aa32ac23d0e4d0e261d584dc80670fe401983f2817b0e2425680bd0bf518562738030817b185425883890d1602f432a85c28c2b) (ReplayFast.packedGroup 6 0x66426185550b2a17f2090c00f0046027c119812102ce14ac018842b02d611ca0b3c00f004605940b3842b006216ea090c233013e003c14f871f041a008c090854b02ca16ca090c4c9013e003c14f871f004606c40db823d067e09a40a0835504621c6c051830f05860ed40908403002d04860a0867d09e604842d4430f8282008c0db800f047a05940b3842b0cfa13cc2d4830f0d5e0f3a134c00f047a0662119c20d004608f40148231001e008c0b6842b006205a411985ba84c70c5c1934233801e008c0b4829f0e3e08f40cc85b2846305041aa80e8813f02d404f81b2841b008c0d8823d0e4a083417781650b5d083601181690b5d081631e85c8836708f431e85fb01bd06be011823d035e013c2d4822c81cf01541ac80e68047008c0d98004838f08c429541b3840a11620c6c33f0526101c25686dc8067013c0e14023804600cc0c885fb047a0634073804f0366070e2d4826e831b00cc0c885fb047a02e411585b704dd036e2fd823d09ea18fc0714033847a1a040de804f0b5200ca052c33b07320c92011c0db066e003c11e8023069e13ac279835906aa08cc1378247014a17a42fe84010c01029630385dd0c15008e06d800f047a070c01185b7042a1a0405c82630be606340d980df06b602940b740238046003c0e180db047a09bc2d4825b009e0edc0e384a30855008e0e1800f01b608f410b86bf041a13bc2d4804f037a071c0c6822b084a122c06f8699004612a40b7c29f0e3e05ba0e1c23d0386085c2e241c3838608ce10a82690a91070e1ab845500aa003c06d823d04de19d40de824704b6109c0ba81c30bbe18020e1c6070c160fec301416f813e152c17781990a5500ce22c826e801f08f40ca8623001e00cc0de400f801e00ce02785ee801f070c0ca823d0cce19a4123825b001e05942e6816e801f065411e86690cce096c11980b5048e17bc0348623001e11d40b480330b9b114c01085cd0b7500ce0ca803288eb0b1423a80328ddb08f413746db894a186236bc619094a17f2153c2d3059e0a9a0c7c18f0b251b2e1a98309079d1afe11f86be8d8b14d429e46bf842e09ba102c2050bf501de03b83ba8d6b01541ab80e880ef01dc1dc467d89e6050413b466f847219f232ac23909e2001433781350b6e09c22aac239042e155427982708aab13cc33745018a02155231ac4f30c6905760ae8099043d142605780ad0a0618e429a85088a4b089c11280ab02f213ea0b0c1610a49191601f86448ac31d3c2b082288c5313e431445f38b521a8c2f943c389e60f0a0d5c421032a191a01bc1fb006e06aa0e1c655016a070a356c4070dd90e161bb83850ad11a7603684b683330cfc1cc81988cdf16a40a18004841f083c337455f826a050c035454d86e613e42a64121861e04821e1c30f07861a72297c3a709b911362af83a086330a14297853c80770a4c17d86bf064e0ca401d8319073613f42814047889a011a319c44d0c6500f6226803c8d57113438c42f7889a0bda349c44d0d25041e22681068c77113431d4627889a189a25bc44d096d1a6e22686f48d0f113436d412d889a04b20fec44d03f90a0e22682828ce3113437b44ff889a13fa28bc44d0a2d16fe22685be849311341244573889a15ca331c44d0d9518c62268630857b113415e44f9889a13e2280c44d0a0114ee226853a8a8711342a14507889a141a289c44d0a25143e226850e80cb1134032450d889a143229ec44d0a79140e22685028c7311343434049889a012210dc4f1098d04ce099821a8be30a6c38543c5879202141e2458d878a0f3c08c814300d6082423484928abb0d640a083ce896f12ec2ae419989660662200c4b30801041e083812c820b041c082440b88161a6a085c4b70215116611f8670801f08fc0074133847604ca1a1c40508b101061a1804089eb08fc2c640b786a202da1f6c13f07d912be25b84ae88ab08ec31c4005847200121e6c35708a90e061c0875e876f0edc27a435b876e0d6a1b0c3b706c10d761db835c86230edc1884315876e0c52178c3b705e10ec61db83b082430f3409043c7878e04821e5c3cb02410f261e48120878b0f1409043cf879e04820a1c143024104c60988120826b04d409043a3874604821bbc37702410dd61ba8120828305040904349869204821a7c34f02410d661ac812087870f0c090430f861e04821e0c3c102410c2e185812086130c2409043a9875204821d2c3a502410e9e1d38120860b0c14090437f86fe04821c2c38502410e0e1c18120827304e40904387870e0482279c4f302410d561aa812087030e0409044ed89da0482275c4eb024104f609e812089e313c4090435386a604822f6c4630cc5164e14d83f4889b17b425285f0854b093422641738c8205cc152836e841b13a42c94201841a080403546718bf60644338863c801f1aac00745c588521cd22c6c13f0b19164e2e28271027e164a26ac195047213542d4867c82671ab40998208816f0a6c05b457b869615ea30dc463087117de21084ef042e110c231848e8b9317ec07345c18ae2196c0c480ab0c3501fe03f829f0e3d04862e485f6822b06540078233006a1702060c0c10242045413a46ad843609c412b85fa8d5719f402785a88d3b16a413b403184b600c210dc23b04e609e410d85a88d2302a42224681847e09a411a85b68803))) (q (q (ReplayFast.packedGroup 6 0x8e408a420588c618d205dc413017606040b0420389e60d241ba83a30792157c197829f05e506e6372863a836706e421c4029836600a2100c20f005107fe100802883eb145401441ed8d1600a2006c00d005107a618f802883cf0b7401441d983b200a20edc6b90051075e359802883ab1c4c01441d38ade00a20e7c527005107360e68028838f074c01441c3840600a20dcc1cf0051017e02f8028835318b4014406180c200a20cec1d7005105ae0ed802882cb05940144169842200a2088c34f0791016e02d8028816306e41f9406583ce07a433f401d83020074342405983aa00a2023c169005100f625f86d08037188412380650eca071c023801b00ca1d940ce84b10812167c2ff80590bd600f40b5834d0c11016602c835702d501660518181045202c431081370cda092c06380590152193c01a81a9034e0d5c2b0865d0c220a2c088419d8812188412381af08a60cdc19d81c302d718242ff8181094e05ac1e8861080bb01742ff4065830215c430e81810ae20bf200dc1810ae2006c30e81810ae20bf400dc01b0b0e006c252858e80b304b403780750351006e25884090302011c310824b048e08a433681af08a6067c1a281ed09be0e4400d81270256033403281a90a5207fc23e81f507720dc402c401b8302092c1de82cd033a006c032850d0a52151418080450da907b63108247035e114c3588047068a12c40c0874d0812188412382290ae219b40d781ed0bb213a40fa8409008e0d142588181045219b40d7801b0c31067601f819d0db107d62ec81810812088409380cd035207dc0cf86a683db060427186450492006c066865d034d006e0c08645077a1bec23e801b0a11071e0d784530387139c26d41b785f603b2023c621048e12c40c082290ae206bc229819f008e06dc12385830ca602bc0e1852f0ba106de0e381c309be0e9c0db81ed0bb6163a0f6c13d070e01620e3c61d0b42183c09e8059894a0162023c1810c4215c40d784530eca00a412381410932070c26f83a9008d070e27284eb0bb106de2bf80af0b35011e2938274803b057c00e8046836b0c4c1de41af835e129c2ff84a3035f0ce4089402f85f606bc17d81f303f600bc24341b388a213bc10982df059106c61cc84c30cf506be17385070de6150a0d6c5a904e10686185835e8333111c014418f859200a20c6c41f0c9906262288028822f112c0144043880a115c17d82ff05f2042c02183af092e13340bf849b093a12fc34d83e70a76045c3734043880a115c17d82ff05f20e641ce851707ae15e43618342805f0a641738533008600bc29d4185829e12520b7c3090ab905b600a800b002609f20b5c4bb0e05045e1cd811682cf1d0c03b850e82b31794014403b85261b0425c86bb015e060c0c2803a829f084c014414d8b3e12942cc413f89e209e409ac20b0051048611c861505f9044e2fc84a50c2103b607683be82170e5437740ed86ca0ef2073c1e5030d037e1a4841881b7130c1524029805216e206cc4ff045102d60948255016902ee20984b103020ce41b7874d052a14cc29284fb03d2056411486a90a11020e09a808304e102e623b85ab0852123a025c4fb009502d6056810b073a044a052c69101bd027e094839680ff0684290850280f312c420c406383ca062200ec019003a069a015c48300561202025c6630ae500ce20d86c6806300b430b402f85a60b3c155402b80f207f2014c4a50b6100960ba86bd0329008e1f383eb03ce061a00bc423031d003e011800f036a08f40d780d90065003e0178063002e003c2ab80b5036602742cc400f805e005c23085fb0046003c11e802b005200940d980db017202ec2db806b05420714025822b0cca0f041ad80530241005e0318023001e08f403f8031002e00a40b481b3015202e42db81c502ea16cc0c685ae80c7008c11e814d0c9616dc026c2590469005e02683550062027c007807f00460b142a58063042e06b40f680170d02190c0e34063806201341aa823d038a05d404f800f00fe152c177823d031a02a40d980ed02dd0136018809f001e01fc23085fb047a053c38d80a90b6e192c0e282ef0a9605d40c64031801e01fc150809f08c217ec11e8357009a1c6c2de85b70c9500be0078023047a06dc0d8803108aa10a41508121005e0d5c39080630566053c054816701ce05ac09f854b002e0294295413f89ea028c011800f02ca04fc123859d0bba16ea09fc13f0dd905ae2d483150a7e0afa0b3c00f08aa0a841ab82b3047a0c2c2d4822e829f08f410240e7847a113a031c23d0e420d5c213842908aa008c0d881b704fe0ffc1568287029e0594073806304b614fa031c455001e008c0aa8063027e17ec2d481f508a61904309860309861b8a031c23d0d6a028c03183ed0385039e007823d028208c438d831d01460f3c1e3806309d60ed41f682c70b5201ac23881f4805f08f40078023006211542148121036217d40738023047a17fc2d881650aae00bc05a86010e7a08b2073c23d001e008c0188455085204840a080e7016a05aa090c2a1005600a40b485b106ae0f3411884f505660b5c18a4031804606c40db800f047a08340908167046605b40148025085606cc01880bb0c0217d40cc81410cfa03a42d483c30d3108ce011816b8aae05942d84167801e08f405a862b045a03b42fa82470c02) (ReplayFast.packedGroup 6 0x27401440c58226103436b409d87020272050c76505de03140a88239039a028407485b682a305443b281ff018905460a88765018a0bbc0c2802882a31d9406285cb03fe1d9412380c5047e163c258815083ff0bbc098c135026107ce02d80ff0d0604020f7c4bd0b85020e0418272818b1d9417780c5002e1d9417780c504b60bcc0e7813082a312f4304822701520c9c2ff4131827a09d208fc2e705f9031606285fe81bb09d40a881ce813b016c08080ff013a037408f813081d30bcc00b40c58eca04f417780c5048200340748278818b08443b2813d05de0d54051802705e20f3c07e82af018906461648421092505b60c8816c83db0b240f641eb8866117a0ebc0870b1d03161e480e1045603120e8c2c3066603020e6c25b04721a8c2af41bf85ae0c2a027c247009e00a2074c25f039d038e09a823904dd0246108835501460bc401380e901c603f41578091023e0f1a013c21106aa028c0134079869a01e2004c00903a207fa088c377028204420cec2df06da073c07f80f9805209d206dc01b01b60d641e48391095e09a206dc42d053a036c1f8826908a610dc1e540f5826a019a049c14f03ae06740b581cd01ee03e407a805b00be01ac13a80930589036606580d8836701ac09d8274835f01ac0d6c2d705f9066e18b80610201036601f80d883271a7c06a415982b204bc09d81cf0359063609d806a830b050c3744181842a00a20b6c261045d05461798300824b0cec37540c18052030205dc0af0c1202a42f580bb0af5046e05780a90446060429285330c1215ec14c81f30bd50466115830081830b2416182fc8143096c1778276810b0a441fa4081826a05542f58021061e10a40df8175010204bc137824704b219fc2e5408182ea17ac08d82070326172c1e883eb0dc20a5202bc211069204f42858100804f009c17840538b4e06bc2e5402984be0974035401784b60c0200ac4ef00160b24184801506d6063a00ac4ef00160b2417e825f04120974035801704b600a40b6801507e20fe4210819a805308a400584ef05920bf412f83090762096c104825d00d617dc22181ef09220cac1968081010a09e412080e1014202740d982c4802f112418384908017063c1198029083e13bc00b800b000e014c33080130606112437f8235098e0ce423482db056a015c099819b07e9014e014841f09de014c1f786ff02da110c0a7825280a7005c0058029083e13bc32380530025005e01484ef083e030408c8647002d046620f815107de0a1c37f8014818300a420f83f10052107c2778463002f014c00a400b894a00a4277841f002e046400586470181002e20f84ef024a0c0c00584630886053c2474125883e08a427785ed001611241448339092a12340f583ef02660d741584119805213bc20f85850183002c029c3030892061200bc02909de107c162827d04f60afc15b818d0b2611a4186819b00a6085c00b806b01820cd4092811904e90c36234841f09de04cc1f28117046a16a402b806b056a04bc2448274856f1294014841f045213bc20b86e10ab604cc1f2835d05620adc1868056805312940148233031d0b0611984c680cf08fc09b8278805313bc014844304520b0423185f7094617e42d2815f043e02540a78491062201f40428067067f03ec0b5873101e50ce62108672805300a42b443378626131a199c41f0c6d0cc62eb82290bb10c9e1a4822b066103fe02d80fe864b0e440548656863f016c0804027804e040200cc01f003202da178c0a304220c82167c33302460bc2098c3c9078a04c4035414d859e0bf207dc0fb029903fe07f814c826304c40a6412f825e053202dc05b029903de07b814c81f303e40a6405f80be0532050c0a1029904ee09d814c826f04dc0a6431d871a053204ec09d02990c5e1c5814c86270e3c0a640f581ea0532077c0ef029903c6078814c861f13241db426589920992178c4c905e10c2e27084988613136424c430189ba126217ec4db09310bce1d4849885df13ac24c42e788da126216fc3ad0931097e12f849884bb097424c426184c2126216ec3ab09310b5e237849884b7096c24c42cf88d61262166c46509310b262338498858f135c24c42c389d21262159c4e709310ab61a5833082cf04240b342a589721ab2145c3450d2d02de20a80b680530b04014404d84760132143c4430c3508c61a3823084d30e9424c425587b20eca125c5670bd108f616582cf07c508ae1d3849882e3085c279822a80b305c402c843502d50406080814c81fb03f40a64235861a1b32119c37d02990186030814c81bf12c406f42318bd61294369411187460442116c5f5015e170a114c229045a05320f7c4430c3607bc344422d89da0e1c3a2422b82821892114c4ed022e12941c284c683ff07fc023805884271d0c22641058042043c08286fa827304e40a640a381460532024c04901a5035e095807301ad055e0ab8179043e1b3c2e3401786a2005a027c04f014908461c1814c827b04f40a6420f8b1e12f4304420d80ca120c0ef81e10cfd02de17d8341055501562558694802f108c02a8017016e16f20b7c4f302dd070e0d7862f09a5068e11d81590bf6095c0e1827080870ff4256845707f6010c085817f0de219640fd81a3087a10fc33885e30c6100e6204818109621b7c0d386a900721424114420b842e)) (q (ReplayFast.packedGroup 6 0xa416186190c9200e427b84fb0c4e00cc17082fb02fe07ec07681290a1d00e60bd825508f60692014c58f02be096c01482e103ee09d4093807c8053057c2c784d30042190416983d10e56104c10f8099050a13dc296817b0a8206941f4875103c611ec0f540138b1e0084395815f0826067c1a282210d0a0574120801300520b0c30c8041017606e2014c021023207dc0e7860502060362009c221033e014c2058038801b005c25287650b4e00342e5825b0472038c097813b02da01aa006c113002e1294004801f0b1e0d1400687650586031430c82190052004c17d8049012e01040ad84fb0a3e011c2e380630889011e056804680830bec0248097068a008410c8649009e171c222804102ea0794123805f0ace1bec0768389021e18c202fc0950252033c01d8507055202c429b404f85f60d1405680af0196032405b80ed036a0a042804049868a086410f828b008e034c2e384450082079403f404782b602bc055816309f6154c29981b50532033415440138b4e0d142f584230302171c222817503ca02f400980d102560122009c37b026a025404b803b01aa00d40e281c103ea09b40238565033603f4078801280770dec093812b0252066c08080fd0a1e01ec02f80f109f605142b24029802e1294089801f0b1e00241a2800d04321d9416180c50c32169c09a83d10c3e00a4151803b08561824027815502b60874049812b0c72034c2c485c6809f0a8c14f82fb068a0864320821f0c92025c03385c703060a0c27e804f01d9019e05480c90ba500a61e8861f043201dc0ad8029012e058c04d804f8256050a014c345012604ac31c8048801b1d9400b84a50b4e04d400f80090226046411c804f00ce1864062800d025e04ec13381ae801b163c2e58219001a091c014820f088a01b402d80a90af617ac17d80b3043e05540ad816b0c7210ec10640b3868a025406487290201019e2d3813502a20b240c881ed05460b640f380c106220de40f98308809f04d408c82390b96163c1a2802107fa0864033800d024e04bc09d806b03ba013c30c809b0c82087c32480770106025c0db8282813708641a2815b043a024e06880ab0c7213f406b82ff01da1a4a03bc2190042134c320821f010610fc04b84f6809f04d42c781190472172c10c8092803f1d9400b84a5022604dc051804f0b4e104c00f85cb04b607a200fc017094a1d94051804f0b4e044c03b82c30c32057c20981370336031c004821f0386007c21685eb003200b4123809b0b8e05d405980bd85ce0fca04dc223011204340d2809b05ee146a016c67f017a111200fc0a3009e169c010815f058618640e18413043e04dc0cd83570ac200b40ba817902fa0274304833b003e02c4059c37b00f6040407e80ef00b60db40df806a81630b9c1fc830b0522175200fc15f0c92031c05480890166038428c8035003e00dc347845b025a143c21f847f01da14ea04ec5f105360b1c1fc40778226005c25287650146013c2d3815f082604dc06381a30b9602c410f809d048e00a433f844500b605e404481010a320de400f80e500ed027605181370336047c13a837b00f602740e7402d848e097c12e8445005a16d2058c1a30b96057c20980c7003b05cc00e404f826e003c11f81d3009e172a00bc0170bfd024e033800d025e04ec0a6806a80cf091c34e802880a30b240a781d0802f1d941598067033e024c02880b10482096c00b811f035a03742b48189066d03761598233030902c6159811902d203740e740518012024c2be811300ce104c0cf876505660f44256815f09a610ec19b82c1098e15a41b880510036170c12d8017046e0e4409183bb039e1a92049c067033e1d941598113026e024c3428095016203a41198313023e15a2074c765016208cc262807681630acc263810100b6071c07c40938eca0acc0d180670036170a03bc76504be00a40e7805b067d019e3b2806700ee005406285a5002a1b5c15981350242046401085870b86024c2628233062615a408f82e7048e00a433f805b02ea02c40b540938566131c21d8189033208342b485750056114c17e830904ce067203bc00900ce1d9408985a507fa15f41598121026a024c23b85870b8608640748391031a0dc403b83bb096e049c123800c831b04d415980e90722161c08c812107a2131c21d818903320f742b4827f033a0b7409d82a106ba08b42fa831503760c8a07bc2330ad103a61e882b306120c040f8802900b60762049c13505661b5c08b818f01d2024c0d4805b01ee00a40064093826a024c08c40678eca019c2d24185833a0b7c0c6409381260b343884181815202bc2bd860882a30b242d385eb042e0742060c13b0181052e2d2800f0b850376014812f01b9050e12484b6823309c413c813b005103a6159825d0299037615982728143028c35a4067826e08fc15982730302019a024c3450516012204ec0ef01f9020e1e8815b0306052c121822480fb01142cb8032801300243b2807d05de020c17e407d80121d941778029028605a413c400981421d9404e823f05de129406e822b0232097c014825d04ce0e0426383cb033201f400480ff0ca2040206ec2ef02620bbc252823f0052099c1c081f3078a06841e5409d813a1d9412d813d01b90276120809d0eca050406ec76505de037204ec2410eca0284177826704ba) (q (ReplayFast.packedGroup 6 0x6ac1bd401f87fa104426a85ea8037003400484ab0006001c1a285a70032003c0898219047205641878477098604d411084f9057a14f429d85590a4614d40b384410ada000404b8115043e0f441fe80810a720f74011808b0eb900660038113001a002400185a7098612ac110837100220f441fe853906ce00641b9854d0a9e117429083e9099e1b8c07380010b15006616a82d080230024001834504720564187866f041616a41358095063d003e0018009072a16041dd8247024e038a006c0070006002408984ab068a17fc2e58219001a104c0af872b00721b9408d86a8801b001c08985cb0012000c10c86e10956003408983d100060024126865b05d6020c2c08040801b001c08985cb0012000c10c86e10c120d1425584c3049a029c2b8865b095e00ec2c08065015202ac1c885eb0b820cd420883d5028e0a441ef858b054e10c429e40078032003400380870442002409b823b003e12942fe814b09861654123802704dd001e2c7800d000600240d181370476003c2ff80a3061e053c13782570b52096402d810101f60de4079800700220162006c0190226006c0018009094a170c00687370009006e2c78019003600242598003026e028c010802d0dc2169c304823f03a60d34123851c805b000c01f800880430064089800d0b95006e2c385c30036011a00cc0030012044c00c802d002a021c09b823b001e12942d285fd0e9600840af84c30d6e1a54013864904de091c12b85a904b2177c268806d0bea15e409680310712092a016c0190bfe163c0018009034604dc11d800f01460c3c0a7826f04ae16a412c805b020203ec1bc866b01e6065c39881d4803300dc2528037002a031400180090956161c2e185fd026e1b842fa80190b4a04d411f81d3048e00f42c0867f02ea01342f4802d006a029433b81bc805b000c17d834102260aa405b829905021b1200cc1130b86000c0048037002a17f40e586e10bea03140af86850c9201242f4834105f6041400c802f005a03b4083807500de1812024c03b001100fe20e803f0b45011e00180090b4a001401fc0f508ee0c3a01bc58f006e00242ff85cb00f2182201bc00300121b842e540338a3e143c01f81fb0b2100a603682e8804f044c0fb81cf0052103a001c0030bfe00cc08980270826067c00185cf027a08a42788381043617f40d1843b031206642e185690222036a019c027000617fc2e7813d07021d52013c0030b4a173c09e8027047e04fc2ff4027800616942c385ff0006173c09e8009045213c41c08655043617f409885c303120664123856903de04742fa82650e6e029c25783a300d2012417683ca8017002408983d108ae187c01540038ec6002c08984130012000c1aa81410422024411d802105e209fc013816f094a031c36d85cb02be130c126821f03960a3c32d802d09a2182422d85e7011200dc1cf843f0c65005e02d85a88007000c01984a5008e1862001c1d70226002c0af841300121cac324803306a6012c1108211027a130c02a821f0432025419080fd04fe03ac1f0864107aa1cfc00184fd0c8a005c122404b80c200ce089800b02be075c0258211027a087c04a810101fa015c252805b018617ac2d4868d0065012e02780088017002c25285a680170144005804b0ec501860048353094a172c12684c3051e083a028c02700171d8c005800904220144027c4a5009e172a028c13d001208e432a80e3048e16a4261859500b603fc0ca810101d6023c0ed82450aca07240b28152804f04e4013400b8dae08a419885a702e208a4004858f0aaa172c023800b00a201c4304405188420d24030820300a2079c102406189e60dfc182858c80a308a4101807a8017044c114858f0b96002425585eb04620f440058609015e0a4c15284bd09960ca2005c349053e023402b40058dae00242ff85cf0b4a063c277800b06e201442be858700c20a7c1b080630bea1b84002833c80c71a84167832e80c3173c277818f06e2045c00480b90402114c17a83bf014e001609380050b85017e261800880a70c4c07b405189de03d2025c23f0095013e12680df041d01362118592809704dc050404988a6132c25a83f6808f13cc09e82110d9501060558504807712bc192865a807312ac0ab815d009500a60ba804c803f13bc099401d8012044c1e983d50d0e15b427e82130215005e12885028027144c288400d82be104c00e40098226005c25280210eca002400f858f001a067c0af872b0026172c12d8219043e00a401d82c30c3200e415180330aee10b40ba80848073057c20980210c92087c10c85cb0e560d1401c86e5008206940d380cf0092011c1ea86c907c211fc076831880930be41c483be808f057c32484f70c4e116c23f80ec808317ac0ba804702ee13f402080b1013a1822023c6490e7e0f5436483e1087e0c64142852d0a1a027c1b4865e8073057c01c403b812a172c12d8345023e011c01982e103be00ec03e40478b96096c08f837b012a104c1a285eb00721b9402886190c9206b402383d50d920f8421f827f06320a14190852d069614c4304829704c5011e20984fb09fa147c020818b0a1e069408181f7036501061bd81f90dbe121424182f508761a4c1b1828d00f6018417140398152032c34681a68053163c01080130b960864395815f08260d14269864105a6) (ReplayFast.packedGroup 5 0x2000c02e400189460002001c3db000300042e784a50bb2000600680070006002408984ab068a003c0008413000a010c2fe818f06e2014c0af85e1072610bc32082d30032004a002c0090956001c08980030002104c007800b0442003400a85fd000a1b2430686b700aa1aac28181610e5613f2002c00f001a00542fe800b02260004209800704420042000c003001212ac089800b04420034002840d0d6e015400b83d107f6115c0d88539021600ac3498521063600040c34017801a0014004800f00161694255800300aa1adc00e800b001e16940ca800d000a00242558113000e000c1a2840d00aa1adc11c801b03fa16fc15c8016803b044c21f8017802e19ba008c113087a10fc00484ab00060d1402a86b7098600cc29d874706ce004200dc06d025601cc2d48192802f000c00484ab048e16a42c080288017001c0018009022612ac1a2800b0826003c2e1872b02be1a140ab80390eb21b941c986a90aa20e24111858106e5002e00380030012044c0068005081a003c2e180b50432005c005820d0ae205242e04017800e044c00484ab0006086421f843d098612bc32d80ab0ad9003e252800c800b000c00286d7063a063a006c0070006002408984ab068a003c209815f002e0e4c00680430bc2190416980130576006626083950882151c0b34013822617841e8872b0006002402f81090c5211741f4817f02f6140c10c84fc801b000c089800f0826001c00683450012057c00b83930956088400c8013057613041ca810b013e1d0c1dc85070022158c24f83a108f20f7a00cc113082617fc0018345001208f41dc8125072218242f885eb008a0a0415540138006044c0078413000e0d14004815f002e0e4c39584ab00be042400c83d307be10c426786e30a72093c00940198a76000c0898413068a00241c985ff095604240b3863107220e6436f8609099e17c40f082e10bd5005e089800f0012001c255801909820d9c00b83d10941006608980090006057c20983890e560dcc2a6854f07a612fc1ef84310dc6162a00bc1130012000c003800d001e057c209838909560884260839506ce1d0c008c1130e56000c00486b70ad614e410c84fb00660072007c0090006001c00684ab0226169c11c8159061e130c00f8011001e117426780250cf1003e0898007001a169c00883d10006002411c8159061e007c26183450bfe04d400c85ad0c1212ac00784770036005c26983dd02aa0b2c14083b90bd60e4415680bf040d005e09a800700060d14089843b05ca0b4c1df8641024e0554071801702d5004600180090472056418785ff0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2332865 : (runProg 5 (evenMask 217) (s2332865,get4 s2332865 0) p2332865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h29 h30 h33 h42 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u32 := (R u30 (R u29 (R u26 Z1501 26) 29) 30)
  have u14 := (R u30 (R u29 (R u26 Z1506 26) 29) 30)
  have u62 := (R u30 (R u29 (R u26 Z1507 26) 29) 30)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2332865 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1209,(R u60 Z2652 60),(R Z4139 u42 42)⟩,⟨(R u71 Z367 71),Z1724,(R (R Z2880 u64 64) u184 184),(R u71 Z367 71)⟩,⟨(R Z704 u94 94),Z2034,Z3324,(R Z704 u94 94)⟩,⟨Z926,Z2367,Z3943,Z926⟩⟩,⟨⟨(R u65 Z63 65),Z1341,Z2680,(R u65 Z63 65)⟩,⟨Z477,Z1817,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z477⟩,⟨(R u71 Z748 71),(R Z2165 u105 105),Z3501,(R u71 Z748 71)⟩,⟨Z973,Z2408,(R Z3979 u14 14),Z973⟩⟩,⟨⟨Z159,(R (R Z1444 u90 90) u124 124),(R (R Z2777 u22 22) u62 62),Z159⟩,⟨Z540,(R u101 Z1892 101),(R u57 Z3117 57),Z540⟩,⟨Z803,(R u60 Z2240 60),Z3668,Z803⟩,⟨Z1019,Z2478,Z4040,Z1019⟩⟩,⟨⟨Z293,Z1597,Z2830,Z293⟩,⟨Z594,(R u101 Z1940 101),(R (R Z3263 u123 123) u125 125),Z594⟩,⟨Z880,(R Z2275 u124 124),Z3823,Z880⟩,⟨(R u7 Z1137 7),(R (R Z2565 u58 58) u178 178),Z4088,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1217,(R u60 Z2656 60),(R Z4145 u62 62)⟩,⟨(R u1 Z389 1),Z1751,Z2895,(R u1 Z389 1)⟩,⟨(R u7 Z714 7),Z2054,Z3351,(R u7 Z714 7)⟩,⟨(R Z940 u3 3),Z2372,Z3952,(R Z940 u3 3)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2692,(R u65 Z69 65)⟩,⟨Z493,(R Z1843 u164 164),(R (R u122 (R Z2998 u90 90) 122) u124 124),Z493⟩,⟨Z765,(R Z2195 u171 171),Z3550,Z765⟩,⟨(R (R Z995 u28 28) u148 148),Z2418,(R Z4000 u22 22),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R Z164 u3 3),(R u29 Z1564 29),Z2793,(R Z164 u3 3)⟩,⟨Z547,(R u101 (R Z1904 u69 69) 101),Z3211,Z547⟩,⟨(R u1 Z827 1),Z2250,Z3703,(R u1 Z827 1)⟩,⟨Z1023,Z2484,Z4046,Z1023⟩⟩,⟨⟨(R u71 Z321 71),Z1641,Z2839,(R u71 Z321 71)⟩,⟨Z598,(R u37 (R u7 Z1973 7) 37),Z3299,Z598⟩,⟨Z902,(R u37 Z2284 37),Z3868,Z902⟩,⟨(R u7 Z1149 7),(R Z2616 u179 179),(R Z4105 u42 42),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R u60 Z2661 60),(R Z4156 u62 62)⟩,⟨(R u65 Z424 65),Z1765,Z2909,(R u65 Z424 65)⟩,⟨(R u7 Z725 7),Z2059,Z3385,(R u7 Z725 7)⟩,⟨Z948,Z2382,Z3959,Z948⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1390 u89 89) u123 123),(R u37 Z2703 37),(R u71 (R u65 Z126 65) 71)⟩,⟨Z509,Z1865,(R u60 (R u57 Z3003 57) 60),Z509⟩,⟨Z788,(R (R Z2219 u105 105) u123 123),Z3642,Z788⟩,⟨Z1000,Z2430,(R (R Z4008 u22 22) u42 42),Z1000⟩⟩,⟨⟨Z185,(R u29 Z1569 29),Z2799,Z185⟩,⟨(R (R Z569 u28 28) u140 140),(R u37 Z1910 37),(R (R Z3234 u64 64) u191 191),(R (R Z569 u28 28) u140 140)⟩,⟨(R u65 Z849 65),Z2258,Z3749,(R u65 Z849 65)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u57 Z2490 57),(R Z4071 u32 32),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1654 u94 94),Z2853,(R u7 Z340 7)⟩,⟨Z632,(R u101 (R u71 Z1999 71) 101),Z3306,Z632⟩,⟨(R Z914 u90 90),Z2329,Z3906,(R Z914 u90 90)⟩,⟨(R u71 Z1171 71),(R (R Z2641 u113 113) u123 123),(R Z4128 u62 62),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,Z2666,(R Z4163 u62 62)⟩,⟨(R u26 Z454 26),(R (R Z1791 u3 3) u33 33),(R u57 Z2920 57),(R u26 Z454 26)⟩,⟨(R u71 Z740 71),(R u57 Z2080 57),Z3412,(R u71 Z740 71)⟩,⟨Z961,Z2388,(R (R Z3971 u14 14) u42 42),Z961⟩⟩,⟨⟨Z155,Z1425,(R (R Z2748 u113 113) u125 125),Z155⟩,⟨Z525,(R u37 Z1875 37),(R u57 Z3013 57),Z525⟩,⟨Z797,Z2228,Z3661,Z797⟩,⟨Z1011,(R (R Z2456 u64 64) u176 176),(R (R Z4015 u22 22) u62 62),Z1011⟩⟩,⟨⟨Z247,Z1585,Z2813,Z247⟩,⟨Z577,(R u101 Z1934 101),(R (R Z3258 u123 123) u125 125),Z577⟩,⟨Z868,Z2267,Z3810,Z868⟩,⟨(R Z1126 u94 94),(R u57 Z2503 57),(R (R Z4077 u32 32) u62 62),(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1658 u94 94),Z2862,(R u7 Z344 7)⟩,⟨Z696,Z2025,Z3318,Z696⟩,⟨Z919,Z2361,Z3932,Z919⟩,⟨Z1189,(R (R Z2646 u113 113) u123 123),(R Z4134 u42 42),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1210,Z2653,Z4141⟩,⟨(R u71 Z368 71),Z1728,(R (R Z2881 u64 64) u184 184),(R u71 Z368 71)⟩,⟨Z705,Z2049,Z3325,Z705⟩,⟨Z932,Z2368,(R Z3945 u32 32),Z932⟩⟩,⟨⟨(R u65 Z66 65),Z1358,Z2683,(R u65 Z66 65)⟩,⟨Z479,Z1818,(R u122 (R u121 Z2977 121) 122),Z479⟩,⟨(R u71 Z749 71),(R Z2191 u171 171),Z3505,(R u71 Z749 71)⟩,⟨Z976,Z2409,Z3982,Z976⟩⟩,⟨⟨Z160,(R u30 (R u29 Z1449 29) 30),Z2781,Z160⟩,⟨Z541,(R u101 Z1898 101),(R u57 (R u29 Z3118 29) 57),Z541⟩,⟨Z804,Z2241,Z3670,Z804⟩,⟨Z1020,Z2479,(R Z4041 u42 42),Z1020⟩⟩,⟨⟨(R Z298 u69 69),Z1598,Z2833,(R Z298 u69 69)⟩,⟨Z595,Z1957,Z3292,Z595⟩,⟨(R u26 Z884 26),Z2276,Z3825,(R u26 Z884 26)⟩,⟨(R u7 Z1139 7),(R (R Z2567 u58 58) u178 178),Z4096,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1219,Z2657,Z4146⟩,⟨(R u1 Z402 1),Z1752,Z2902,(R u1 Z402 1)⟩,⟨(R u7 Z716 7),Z2055,Z3353,(R u7 Z716 7)⟩,⟨(R Z943 u3 3),Z2373,Z3954,(R Z943 u3 3)⟩⟩,⟨⟨(R u65 Z71 65),Z1384,(R Z2694 u124 124),(R u65 Z71 65)⟩,⟨Z496,(R Z1844 u164 164),(R u60 (R u57 Z3000 57) 60),Z496⟩,⟨Z776,Z2201,Z3613,Z776⟩,⟨(R (R Z996 u28 28) u148 148),Z2420,(R (R Z4002 u22 22) u32 32),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R u29 Z1565 29),Z2794,Z179⟩,⟨Z548,(R u37 Z1906 37),Z3231,Z548⟩,⟨(R (R Z833 u25 25) u145 145),Z2251,Z3706,(R (R Z833 u25 25) u145 145)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2485,(R Z4048 u62 62),(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1642,Z2841,(R u71 (R Z333 u69 69) 71)⟩,⟨Z599,(R u37 (R u7 Z1974 7) 37),Z3300,Z599⟩,⟨Z903,(R u101 Z2304 101),Z3896,Z903⟩,⟨(R u71 Z1161 71),(R Z2618 u179 179),(R Z4112 u62 62),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1223,(R u60 Z2662 60),Z4157⟩,⟨(R (R Z436 u89 89) u105 105),Z1773,Z2910,(R (R Z436 u89 89) u105 105)⟩,⟨(R Z728 u143 143),Z2060,Z3386,(R Z728 u143 143)⟩,⟨Z950,Z2383,(R Z3963 u14 14),Z950⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1391 u89 89) u123 123),(R u37 Z2716 37),(R u71 (R u65 Z127 65) 71)⟩,⟨Z512,Z1866,(R u57 Z3010 57),Z512⟩,⟨Z790,(R (R Z2220 u105 105) u123 123),Z3644,Z790⟩,⟨Z1002,Z2432,(R Z4009 u22 22),Z1002⟩⟩,⟨⟨Z186,Z1571,Z2806,Z186⟩,⟨(R (R Z570 u28 28) u140 140),(R u37 Z1911 37),(R (R Z3235 u64 64) u191 191),(R (R Z570 u28 28) u140 140)⟩,⟨(R (R Z859 u89 89) u113 113),Z2260,Z3753,(R (R Z859 u89 89) u113 113)⟩,⟨Z1118,(R u57 Z2493 57),(R Z4072 u32 32),Z1118⟩⟩,⟨⟨(R u7 Z341 7),(R Z1655 u94 94),Z2855,(R u7 Z341 7)⟩,⟨(R (R Z651 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),Z3310,(R (R Z651 u69 69) u93 93)⟩,⟨(R Z916 u90 90),(R (R (R Z2354 u14 14) u42 42) u62 62),Z3916,(R Z916 u90 90)⟩,⟨(R u71 Z1172 71),(R (R Z2642 u113 113) u123 123),(R Z4129 u62 62),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1228,(R u60 Z2667 60),Z4164⟩,⟨(R (R Z462 u14 14) u42 42),Z1799,(R u57 Z2923 57),(R (R Z462 u14 14) u42 42)⟩,⟨(R u71 Z742 71),(R (R Z2086 u33 33) u42 42),Z3417,(R u71 Z742 71)⟩,⟨Z964,Z2389,(R Z3972 u14 14),Z964⟩⟩,⟨⟨Z156,Z1426,Z2753,Z156⟩,⟨Z529,(R u37 Z1885 37),(R u57 Z3014 57),Z529⟩,⟨Z798,(R u60 Z2229 60),Z3663,Z798⟩,⟨Z1016,(R (R Z2458 u64 64) u176 176),(R Z4016 u22 22),Z1016⟩⟩,⟨⟨Z287,Z1586,Z2815,Z287⟩,⟨Z579,(R u101 Z1936 101),(R (R Z3259 u123 123) u125 125),Z579⟩,⟨(R u26 Z873 26),(R Z2270 u124 124),Z3811,(R u26 Z873 26)⟩,⟨(R Z1128 u94 94),Z2541,(R Z4078 u32 32),(R Z1128 u94 94)⟩⟩,⟨⟨(R Z360 u136 136),(R u101 (R u65 Z1692 65) 101),Z2863,(R Z360 u136 136)⟩,⟨(R Z699 u94 94),Z2028,Z3319,(R Z699 u94 94)⟩,⟨Z921,Z2362,(R Z3936 u62 62),Z921⟩,⟨Z1201,Z2648,(R Z4135 u42 42),Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1213,Z2654,Z4142⟩,⟨(R u71 Z369 71),(R (R Z1734 u33 33) u42 42),(R (R Z2884 u64 64) u184 184),(R u71 Z369 71)⟩,⟨(R u7 Z710 7),Z2051,Z3327,(R u7 Z710 7)⟩,⟨Z935,Z2369,Z3947,Z935⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2686,(R u65 Z67 65)⟩,⟨Z481,Z1822,(R u122 (R u121 Z2978 121) 122),Z481⟩,⟨(R u71 Z751 71),(R Z2193 u171 171),Z3524,(R u71 Z751 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2411,(R Z3990 u42 42),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z161,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2783,Z161⟩,⟨Z545,(R u101 Z1899 101),(R u122 Z3201 122),Z545⟩,⟨Z811,(R u60 Z2242 60),Z3689,Z811⟩,⟨Z1021,Z2482,Z4042,Z1021⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1605 u93 93),Z2834,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z596,(R u37 (R u7 Z1962 7) 37),Z3293,Z596⟩,⟨Z891,(R u37 Z2278 37),Z3854,Z891⟩,⟨(R u7 Z1146 7),Z2594,(R Z4100 u62 62),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,(R u60 Z2658 60),(R Z4151 u62 62)⟩,⟨(R u65 Z415 65),Z1753,Z2906,(R u65 Z415 65)⟩,⟨(R u7 Z722 7),Z2056,Z3382,(R u7 Z722 7)⟩,⟨Z945,Z2374,Z3955,Z945⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1388 u89 89),(R Z2699 u124 124),(R u71 (R u65 Z115 65) 71)⟩,⟨Z499,Z1856,(R u60 (R u57 Z3001 57) 60),Z499⟩,⟨(R (R Z779 u14 14) u32 32),Z2214,Z3632,(R (R Z779 u14 14) u32 32)⟩,⟨Z997,Z2424,(R Z4004 u22 22),Z997⟩⟩,⟨⟨Z182,(R u29 Z1566 29),Z2795,Z182⟩,⟨Z551,(R u37 Z1907 37),(R (R Z3232 u64 64) u191 191),Z551⟩,⟨(R u65 Z840 65),Z2253,Z3742,(R u65 Z840 65)⟩,⟨Z1053,Z2486,Z4049,Z1053⟩⟩,⟨⟨Z334,Z1651,Z2843,Z334⟩,⟨Z626,(R u101 (R u71 Z1988 71) 101),Z3304,Z626⟩,⟨Z906,(R u101 Z2317 101),(R Z3898 u14 14),Z906⟩,⟨(R u71 Z1165 71),(R Z2619 u179 179),(R Z4114 u42 42),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,(R u60 Z2664 60),(R Z4160 u62 62)⟩,⟨Z440,(R (R Z1787 u3 3) u33 33),Z2911,Z440⟩,⟨(R u71 Z736 71),Z2061,Z3388,(R u71 Z736 71)⟩,⟨Z952,Z2385,(R Z3967 u14 14),Z952⟩⟩,⟨⟨Z141,(R Z1392 u123 123),(R u101 Z2736 101),Z141⟩,⟨Z522,Z1867,(R u57 Z3011 57),Z522⟩,⟨Z794,(R (R Z2222 u105 105) u123 123),Z3645,Z794⟩,⟨Z1008,Z2434,(R Z4012 u22 22),Z1008⟩⟩,⟨⟨Z187,Z1572,Z2808,Z187⟩,⟨(R (R Z571 u28 28) u140 140),(R u37 Z1913 37),(R (R Z3236 u64 64) u191 191),(R (R Z571 u28 28) u140 140)⟩,⟨Z864,Z2262,Z3754,Z864⟩,⟨(R Z1123 u94 94),(R u57 Z2497 57),(R Z4074 u32 32),(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1656 u94 94),Z2856,(R u7 Z342 7)⟩,⟨Z687,Z2011,(R Z3311 u124 124),Z687⟩,⟨Z917,Z2356,(R Z3922 u42 42),Z917⟩,⟨Z1177,(R (R Z2644 u113 113) u123 123),(R Z4132 u42 42),Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u30 (R u26 Z1305 26) 30),Z2677,(R Z4167 u62 62)⟩,⟨Z467,Z1813,(R u57 Z2924 57),Z467⟩,⟨(R u71 Z745 71),Z2154,Z3469,(R u71 Z745 71)⟩,⟨Z966,Z2392,(R Z3976 u14 14),Z966⟩⟩,⟨⟨Z157,Z1428,Z2754,Z157⟩,⟨Z535,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3015 57),Z535⟩,⟨Z800,Z2230,Z3665,Z800⟩,⟨Z1017,(R (R Z2460 u64 64) u176 176),(R Z4035 u32 32),Z1017⟩⟩,⟨⟨Z288,Z1588,Z2817,Z288⟩,⟨Z588,(R u101 Z1938 101),(R (R Z3260 u123 123) u125 125),Z588⟩,⟨(R u26 Z878 26),(R Z2272 u124 124),Z3818,(R u26 Z878 26)⟩,⟨Z1129,(R (R Z2562 u58 58) u178 178),Z4080,Z1129⟩⟩,⟨⟨(R u71 Z364 71),(R u101 (R u65 Z1698 65) 101),Z2869,(R u71 Z364 71)⟩,⟨(R Z701 u94 94),Z2029,Z3321,(R Z701 u94 94)⟩,⟨Z922,Z2365,Z3938,Z922⟩,⟨(R (R Z1203 u22 22) u32 32),(R u60 Z2649 60),(R Z4136 u42 42),(R (R Z1203 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,(R u60 Z2655 60),Z4143⟩,⟨Z386,Z1749,(R (R Z2885 u64 64) u184 184),Z386⟩,⟨(R u7 Z713 7),Z2053,Z3328,(R u7 Z713 7)⟩,⟨(R Z938 u3 3),Z2371,(R Z3951 u42 42),(R Z938 u3 3)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2689,(R u65 Z68 65)⟩,⟨(R Z490 u90 90),(R Z1839 u164 164),(R u122 (R u121 Z2980 121) 122),(R Z490 u90 90)⟩,⟨Z758,(R Z2194 u171 171),Z3545,Z758⟩,⟨(R (R Z994 u28 28) u148 148),Z2414,(R Z3997 u62 62),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R Z163 u3 3),Z1553,Z2788,(R Z163 u3 3)⟩,⟨Z546,(R u101 Z1901 101),(R (R Z3208 u94 94) u125 125),Z546⟩,⟨(R u1 Z814 1),(R u60 Z2243 60),Z3701,(R u1 Z814 1)⟩,⟨Z1022,Z2483,Z4045,Z1022⟩⟩,⟨⟨(R u71 Z320 71),Z1638,Z2837,(R u71 Z320 71)⟩,⟨Z597,(R u37 (R u7 Z1971 7) 37),Z3294,Z597⟩,⟨Z894,(R u37 Z2281 37),Z3866,Z894⟩,⟨(R u7 Z1148 7),(R Z2615 u179 179),Z4102,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1221,Z2660,Z4152⟩,⟨(R u65 Z418 65),Z1761,Z2907,(R u65 Z418 65)⟩,⟨(R u7 Z723 7),Z2057,Z3384,(R u7 Z723 7)⟩,⟨Z947,Z2375,(R Z3958 u62 62),Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1389 u89 89) u123 123),Z2700,(R u71 (R u65 Z125 65) 71)⟩,⟨Z503,Z1857,(R u60 (R u57 Z3002 57) 60),Z503⟩,⟨Z787,(R (R Z2217 u105 105) u123 123),Z3635,Z787⟩,⟨Z999,Z2427,(R Z4005 u22 22),Z999⟩⟩,⟨⟨Z184,(R u29 Z1568 29),Z2797,Z184⟩,⟨Z557,(R u37 Z1908 37),(R (R Z3233 u64 64) u191 191),Z557⟩,⟨(R u65 Z843 65),Z2256,Z3745,(R u65 Z843 65)⟩,⟨Z1056,Z2487,(R (R Z4070 u32 32) u42 42),Z1056⟩⟩,⟨⟨(R u7 Z339 7),(R Z1653 u94 94),Z2850,(R u7 Z339 7)⟩,⟨Z629,(R u101 (R u71 Z1997 71) 101),Z3305,Z629⟩,⟨(R Z912 u90 90),(R (R Z2325 u105 105) u125 125),(R Z3902 u22 22),(R Z912 u90 90)⟩,⟨(R u71 Z1167 71),Z2639,(R Z4115 u42 42),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1226,(R u60 Z2665 60),Z4161⟩,⟨(R u26 Z443 26),(R (R Z1788 u3 3) u33 33),(R u57 Z2919 57),(R u26 Z443 26)⟩,⟨(R u71 Z739 71),(R u57 Z2076 57),Z3390,(R u71 Z739 71)⟩,⟨Z958,Z2386,(R Z3970 u14 14),Z958⟩⟩,⟨⟨Z153,(R (R Z1393 u89 89) u123 123),(R u101 Z2742 101),Z153⟩,⟨Z523,Z1868,(R u57 Z3012 57),Z523⟩,⟨Z796,Z2223,Z3651,Z796⟩,⟨Z1009,Z2435,(R Z4013 u22 22),Z1009⟩⟩,⟨⟨Z188,Z1584,Z2811,Z188⟩,⟨(R (R Z572 u28 28) u140 140),(R u101 Z1933 101),Z3245,(R (R Z572 u28 28) u140 140)⟩,⟨(R u26 Z866 26),Z2264,Z3756,(R u26 Z866 26)⟩,⟨(R Z1124 u94 94),(R u57 Z2499 57),(R Z4075 u32 32),(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),Z1657,Z2859,(R u7 Z343 7)⟩,⟨Z693,Z2022,Z3317,Z693⟩,⟨Z918,Z2358,Z3924,Z918⟩,⟨Z1182,(R Z2645 u123 123),(R Z4133 u42 42),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2679,(R u1 Z44 1)⟩,⟨Z470,Z1814,(R u57 Z2926 57),Z470⟩,⟨(R u71 Z746 71),Z2161,Z3500,(R u71 Z746 71)⟩,⟨Z970,Z2394,(R (R Z3978 u14 14) u62 62),Z970⟩⟩,⟨⟨Z158,Z1437,Z2765,Z158⟩,⟨Z538,(R u101 Z1890 101),(R u57 Z3116 57),Z538⟩,⟨Z801,(R u60 Z2231 60),Z3666,Z801⟩,⟨Z1018,(R (R Z2461 u64 64) u176 176),Z4037,Z1018⟩⟩,⟨⟨Z290,Z1589,Z2829,Z290⟩,⟨Z593,(R u101 Z1939 101),(R Z3262 u123 123),Z593⟩,⟨(R u26 Z879 26),(R Z2273 u124 124),Z3821,(R u26 Z879 26)⟩,⟨(R u7 Z1135 7),(R (R Z2563 u58 58) u178 178),(R Z4086 u42 42),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1712,Z2875,(R u71 Z365 71)⟩,⟨(R Z702 u94 94),Z2031,Z3322,(R Z702 u94 94)⟩,⟨Z924,Z2366,(R Z3939 u14 14),Z924⟩,⟨(R (R Z1206 u22 22) u32 32),Z2651,(R (R Z4138 u42 42) u62 62),(R (R Z1206 u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2332865 ok2332865)
