import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2443280 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 12482838586) (lf 10805829789) (lf 10805829789)) (lf 46734412161093) (lf 15772459235)) (node (node (lf 647199) (lf 3473749) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 123159664394326) (lf 127005875364007) (lf 127005875364007)) (lf 15906611405) (lf 16040960235)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 990910679573217428) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 139648178307096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 139103322218709) (lf 208915598884956))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 87650737709102135901454371) (lf 14227767363) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 130307497681093)) (node (node (lf 3288604689) (lf 3375457) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 53331750395921) (lf 62129722662989)) (node (node (lf 7822230220957683957892) (lf 11543830572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686383) (lf 999917328870719638) (lf 132507192107185)) (node (node (lf 18143888236565) (lf 138548935098396) (lf 18143888236565) (lf 18143888236565)) (lf 94905178124557991190806554) (lf 69825498701915) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3277119) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 1695816) (lf 55528894341157) (lf 55528894341157)) (lf 647245) (lf 13208364209916567371814)) (node (node (lf 5570207763) (lf 3506535) (lf 5570207763) (lf 5570207763)) (lf 1053944579064430763) (lf 6107603027) (lf 139104396091621)) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 14832853203) (lf 1666398938913718322)) (node (node (lf 990878240020267148) (lf 139649520484396) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819325111) (lf 9371954918371161129118) (lf 3326211))) (node (node (node (lf 10268844169) (lf 3195211) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 15302516836) (lf 99517413499013) (lf 99517413499013)) (lf 1053962173398220994) (lf 7047274569)) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (lf 1062946280693907620) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (lf 1387137825643986964) (lf 53332555767837) (lf 8523833403)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 12752126112) (lf 123709890896033) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3522851) (lf 1335429) (lf 1335429)) (node (lf 10805813401) (lf 117660227125306) (lf 10805813401) (lf 10805813401)) (lf 55530236715013) (lf 15772442787)) (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (node (lf 15637733541) (lf 138552827412566) (lf 15637733541) (lf 15637733541)) (lf 663631) (lf 16846282987)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (lf 100617260679318) (lf 139103053717709) (lf 139105000063196))) (node (node (node (lf 78582687194285503361908741) (lf 3424565) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15235063971) (lf 15033172035) (lf 15235063971) (lf 15235063971)) (lf 98531217821735768159698950) (lf 1062977070778040484)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 58826892337187) (lf 139654889193596) (lf 58826892337187) (lf 58826892337187)) (lf 62127843385361) (lf 62129722466349)) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 123709622493337) (lf 1085498367919587536)) (node (node (lf 18143888187405) (lf 102266124582956) (lf 18143888187405) (lf 18143888187405)) (lf 1126004372998078618) (lf 69825364451415) (lf 140204511707326))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 15301640264) (lf 11611185315) (lf 11611185315)) (lf 876623) (lf 131407143526567)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 59926403964965) (lf 102157552558725185994768402) (lf 139104396091565)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 14967070875) (lf 1859795)) (node (node (lf 4228128799) (lf 13087703092) (lf 4228128799) (lf 4228128799)) (lf 12819292335) (lf 53332690051105) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 3391821) (lf 24740957888517) (lf 24740957888517)) (node (lf 8412526040113556504708) (lf 16107823216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7315529805) (lf 7584161865)) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693858444) (lf 1531274456545656852) (lf 62129856897071)) (node (node (lf 119307817394325) (lf 10201096216) (lf 119307817394325) (lf 119307817394325)) (lf 99517749035156) (lf 68725718556749) (lf 16980599019)) (node (node (lf 14966579351) (lf 12214460470) (lf 14966579351) (lf 14966579351)) (lf 12752126112) (lf 1013431976714764448) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 131953878499386) (lf 15100813465) (lf 15100813465)) (lf 97926681079912863791333380) (lf 57731139264549)) (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (node (lf 11879620745) (lf 131956428636256) (lf 11879620745) (lf 11879620745)) (lf 1712335) (lf 1941613)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 1540282755446259734) (lf 62129856716849)) (node (node (lf 102815008776339) (lf 10469629980) (lf 102815008776339) (lf 102815008776339)) (lf 450585) (lf 9298167940976811344076) (lf 16980476124))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 15435874371) (lf 12013887651) (lf 12013887651)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (lf 102816082665643) (lf 123709085556881) (lf 68726792233005)) (node (node (lf 84023517546408279781031942) (lf 1105987) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174686353) (lf 1794139) (lf 1085498367650955440)) (node (node (lf 10478164982626875768844) (lf 13892943916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 34638576148511) (lf 123710025195735) (lf 1148555359906676926))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 17046683720) (lf 125905692565667) (lf 125905692565667)) (lf 1679555) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786292748) (lf 14698602707) (lf 130307497500845)) (node (node (lf 1677910025) (lf 15436144742) (lf 1677910025) (lf 1677910025)) (lf 12282388627) (lf 53332555817045) (lf 3080296)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 17114325151) (lf 1585320401457348640) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 10846928735012479320070) (lf 17047347326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 100344827939109294114897932) (lf 16175145189)) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 121510330785989) (lf 110620845065368920025317422)) (node (node (lf 972861642219094152) (lf 13892780056) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309043) (lf 105181121517887267174711324) (lf 17114816731)) (node (node (lf 53328528793629) (lf 123157516910646) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 1859683) (lf 3195163)))) (node (node (node (node (lf 1089541) (lf 3375405) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 1597512) (lf 2617548835) (lf 2617548835)) (lf 125907840311429) (lf 13134568226422340206628)) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (node (lf 127555161342116) (lf 131956697071716) (lf 127555161342116) (lf 127555161342116)) (lf 1712209) (lf 68726792478821)) (node (node (lf 117110136283269) (lf 10200743943) (lf 117110136283269) (lf 117110136283269)) (lf 1369155862660497424) (lf 999917878962176198) (lf 13577312605488510992432)) (node (node (lf 981871590655615122) (lf 123155772080156) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909034) (lf 9298154428528259072156) (lf 69826438225983))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 16913031292) (lf 29140078338083) (lf 29140078338083)) (lf 12101424440460528091144) (lf 61029942616135)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 1008921229322190992) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 647175) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 6376087579) (lf 1007667)) (node (node (lf 720662262378037388) (lf 125355869110316) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216672815) (lf 140202699612375) (lf 3227907))) (node (node (node (lf 9739988966106397196292) (lf 3408201) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 14362992726) (lf 15369347237) (lf 15369347237)) (lf 1925327) (lf 7047274597)) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390292621) (lf 1744981) (lf 8855504637150434525356)) (node (node (lf 10330320810210796666888) (lf 16912539772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 51133398294557) (lf 8389615707)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 123710025212113) (lf 3326217))) (node (node (node (lf 918828891648401540) (lf 3277139) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282355879) (lf 126458065109076) (lf 12282355879) (lf 12282355879)) (lf 14027432077) (lf 7449960547)) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (lf 34638307581975) (lf 139103053766869) (lf 9372081034554964132026)) (node (node (lf 53328528744465) (lf 138550679928886) (lf 53328528744465) (lf 53328528744465)) (lf 1630403) (lf 7181492323) (lf 3440927))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359011) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10805829785) (lf 12482895930) (lf 10805829785) (lf 10805829785)) (lf 55530505183301) (lf 15369789603)) (node (node (lf 647215) (lf 3490133) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 125358687682646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14832738445) (lf 15906726115)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 10404369013426501148690) (lf 94568469331996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855784546461073558) (lf 123709890928797) (lf 1711436586065690716))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 14228676692) (lf 11208532131) (lf 11208532131)) (lf 56630687899719) (lf 130307766132933)) (node (node (lf 5436088337) (lf 3408225) (lf 5436088337) (lf 5436088337)) (node (lf 32438747504683) (lf 139653412798566) (lf 32438747504683) (lf 32438747504683)) (lf 62127843418129) (lf 62129722662957)) (node (node (lf 7822230220957885309060) (lf 12080021511) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16174686383) (lf 123709622509781) (lf 132507057856721)) (node (node (lf 51129505521691) (lf 139648446742556) (lf 51129505521691) (lf 51129505521691)) (lf 105015911276699) (lf 69825498701911) (lf 140204578824383))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 55528357404677) (lf 14227767368) (lf 55528357404677) (lf 55528357404677)) (lf 745549) (lf 13208337187768711561254)) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 5704933395) (lf 132507057823949)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 16846135515) (lf 2056419)) (node (node (lf 990879889489035404) (lf 100067638165556) (lf 990879889489035404) (lf 990879889489035404)) (lf 12819325103) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 3244363) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229502117) (lf 15435874383) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 7584161893)) (node (node (lf 46731190509587) (lf 3391859) (lf 46731190509587) (lf 46731190509587)) (lf 8707655931444491223180) (lf 1531274456545771540) (lf 62129856929895)) (node (node (lf 119307817394327) (lf 98966247473176) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 68725987057741) (lf 8255266875)) (node (node (lf 12819095707) (lf 12214362166) (lf 12819095707) (lf 12819095707)) (lf 1556656) (lf 123709622460577) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 123157785346106) (lf 10805813393) (lf 10805813393)) (lf 55531042086981) (lf 8634112179769926238370)) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (node (lf 11879637129) (lf 139652339056726) (lf 11879637129) (lf 11879637129)) (lf 647239) (lf 16040943787)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 1540282755446358086) (lf 1974385)) (node (node (lf 102814874558611) (lf 10469531676) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 121510330736797) (lf 16980590828))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 15033983072) (lf 11476983971) (lf 11476983971)) (lf 963883583311200390) (lf 8707908163813707907236)) (node (node (lf 14026940557) (lf 3228003) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 12482723847) (lf 47832446984211) (lf 47832446984211)) (lf 16174686381) (lf 123159866687700) (lf 1085498367919587504)) (node (node (lf 10477894764999764770828) (lf 13087637548) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1126004372998013082) (lf 69825364418591) (lf 140204511576254))) (node (node (node (lf 1122439) (lf 3227973) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 15435874376) (lf 12148056227) (lf 12148056227)) (lf 876635) (lf 1071984270166999238)) (node (node (lf 10403094675) (lf 3195245) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 14430150867) (lf 132507057627309)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 14698569883) (lf 1859763)) (node (node (lf 6375612447) (lf 12080185396) (lf 6375612447) (lf 6375612447)) (lf 12819292319) (lf 53332689952801) (lf 3514795))) (node (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 16912449615) (lf 1368103) (lf 1368103)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 121510599237843) (lf 69826572574767)) (node (node (lf 119307280490633) (lf 13087473688) (lf 119307280490633) (lf 119307280490633)) (lf 99517749035156) (lf 51132995575837) (lf 16980599003)) (node (node (lf 14966841503) (lf 13893025846) (lf 14966841503) (lf 14966841503)) (lf 1441952) (lf 1013431976714698912) (lf 3326231)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 138550948364346) (lf 15100813457) (lf 15100813457)) (lf 97926681115943859833552900) (lf 55531981545509)) (node (node (lf 1695903) (lf 3178845) (lf 1695903) (lf 1695903)) (node (lf 15637815461) (lf 138553498501216) (lf 15637815461) (lf 15637815461)) (lf 1695943) (lf 62129722712165)) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (lf 62125695688749) (lf 119311441748167) (lf 62129722695761)) (node (node (lf 120407194820755) (lf 13892812828) (lf 120407194820755) (lf 120407194820755)) (lf 434201) (lf 8265136760400524181660) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3178809) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 15436636262) (lf 15235113123) (lf 15235113123)) (lf 57729796874311) (lf 1892455)) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (lf 129204361732267) (lf 132505178579089) (lf 110016824868412175078228012)) (node (node (lf 87421443301523) (lf 1597575) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 6376104027) (lf 1085497268139327664)) (node (node (lf 121506840682651) (lf 116559775957036) (lf 121506840682651) (lf 121506840682651)) (lf 69823216705591) (lf 140202833862875) (lf 3162371))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 14227767375) (lf 125906229436579) (lf 125906229436579)) (lf 1794253) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (lf 11068532857727317475340) (lf 14430134419) (lf 139104127393965)) (node (node (lf 2214797333) (lf 16107044871) (lf 2214797333) (lf 2214797333)) (lf 12550824099) (lf 68725987057755) (lf 2056315)) (node (node (lf 4228112407) (lf 117659824472116) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 1585320401457250336) (lf 3178761))) (node (node (node (lf 95118293049477) (lf 3260753) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419427) (lf 117661971955796) (lf 11745419427) (lf 11745419427)) (lf 14027432133) (lf 131957033582820)) (node (node (lf 46731190509573) (lf 3473785) (lf 46731190509573) (lf 46731190509573)) (lf 4228243499) (lf 121510330785941) (lf 110621361578709332567638062)) (node (node (lf 972865490711134344) (lf 116558433779736) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405335) (lf 123709890978005) (lf 17114816699)) (node (node (lf 53328528793625) (lf 125356540198966) (lf 53328528793625) (lf 53328528793625)) (lf 680003) (lf 6913040483) (lf 3244315)))) (node (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (node (lf 6644080675) (lf 647235) (lf 6644080675) (lf 6644080675)) (lf 125908377182341) (lf 13134550210374361710628)) (node (node (lf 2214731785) (lf 3293535) (lf 2214731785) (lf 2214731785)) (node (lf 127554490237064) (lf 138553766936676) (lf 127554490237064) (lf 127554490237064)) (lf 53331750395977) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 10201653272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702701) (lf 999917878962176150) (lf 13577312605488242360368)) (node (node (lf 981886983952629915) (lf 125354795368476) (lf 981886983952629915) (lf 981886983952629915)) (lf 11585104751532957909018) (lf 9298167940976408625308) (lf 1720444884832075870))) (node (node (node (lf 13221666949) (lf 3473723) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404707) (lf 17046683715) (lf 55528357404707) (lf 55528357404707)) (lf 12101532526851584983048) (lf 61029942616103)) (node (node (lf 1204243) (lf 3408231) (lf 1204243) (lf 1204243)) (lf 129204361715875) (lf 1080978823360118928) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 1105999) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 6107586587) (lf 811091)) (node (node (lf 8117288054694580748428) (lf 126455380754476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216672799) (lf 140202699612319) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 3457353) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 15033172047) (lf 12148056197) (lf 12148056197)) (lf 1794243) (lf 57731273498697)) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (lf 130304007577771) (lf 51132995625029) (lf 9298240007368015970476)) (node (node (lf 88520954929301) (lf 17046683655) (lf 88520954929301) (lf 88520954929301)) (lf 3557187621) (lf 68725718605853) (lf 8389615675)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 140200551833775) (lf 123710025212065) (lf 3162383))) (node (node (node (lf 918828892453707908) (lf 3375445) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15503581351) (lf 131955623329876) (lf 15503581351) (lf 15503581351)) (lf 14832738501) (lf 7449960491)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 121510733455517) (lf 2072701)) (node (node (lf 10625473221738958618640) (lf 139650191573046) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1728707) (lf 6913024035) (lf 3178785))))) (node (node (node (node (node (lf 1106053) (lf 3391779) (lf 1106053) (lf 1106053)) (node (lf 15100813471) (lf 13893058618) (lf 15100813471) (lf 15100813471)) (lf 55531042054213) (lf 15772475619)) (node (node (lf 9961593105864873607174) (lf 3539285) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879637157) (lf 126458199326806) (lf 11879637157) (lf 11879637157)) (lf 15906480269) (lf 16846266603)) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 87421711769747) (lf 98966515908636) (lf 87421711769747) (lf 87421711769747)) (lf 104465887019174) (lf 139103322218701) (lf 208915598770268))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 14362001475) (lf 11476967587) (lf 11476967587)) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (node (lf 58827026571307) (lf 138554572243056) (lf 58827026571307) (lf 58827026571307)) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 1450157) (lf 119311441764505) (lf 132507057856689)) (node (node (lf 15944730714125) (lf 98967589650476) (lf 15944730714125) (lf 15944730714125)) (lf 855786745484361882) (lf 53332690001951) (lf 140203773386943))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 14362001480) (lf 55528894275589) (lf 55528894275589)) (lf 876621) (lf 13208364209916567142438)) (node (node (lf 3422740499) (lf 3391851) (lf 3422740499) (lf 3422740499)) (lf 1417261) (lf 6107619411) (lf 132507057823917)) (node (node (lf 6715326495144419672198) (lf 14362402902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 14832853147) (lf 2056403)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 1843297) (lf 3416479))) (node (node (node (lf 1155085) (lf 3260747) (lf 1155085) (lf 1155085)) (node (lf 125905692565637) (lf 15436734566) (lf 125905692565637) (lf 125905692565637)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907596) (lf 1531270608053633044) (lf 69826572574827)) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (lf 12148162724) (lf 53332555702301) (lf 8255135803)) (node (node (lf 14966579355) (lf 13087719478) (lf 14966579355) (lf 14966579355)) (lf 1556640) (lf 1013431976714764496) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 125356808634426) (lf 15100813469) (lf 15100813469)) (lf 55531042021381) (lf 1876069)) (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (node (lf 15637815463) (lf 125359358771296) (lf 15637815463) (lf 15637815463)) (lf 778319) (lf 15772442795)) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 1540282755446358038) (lf 62129856946281)) (node (node (lf 120407060603027) (lf 13087506460) (lf 120407060603027) (lf 120407060603027)) (lf 3691421721) (lf 139103053717661) (lf 16980590812))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 15301640259) (lf 12013854883) (lf 12013854883)) (lf 1035941177349128326) (lf 1044961022799544484)) (node (node (lf 10805715081) (lf 3375461) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 12483354682) (lf 47832447049751) (lf 47832447049751)) (lf 1450129) (lf 123159866687640) (lf 8892402629997261095088)) (node (node (lf 10478164982626875818004) (lf 11543314476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1126002723126591642) (lf 105784551419033653416149022) (lf 1148555359906676926))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 16107044936) (lf 15369281699) (lf 15369281699)) (lf 12175328519692063703106) (lf 1071984270166999206)) (node (node (lf 12013707411) (lf 3211631) (lf 12013707411) (lf 12013707411)) (lf 59926403915789) (lf 14698586323) (lf 139104127590605)) (node (node (lf 1677910037) (lf 15301927012) (lf 1677910037) (lf 1677910037)) (lf 12550856883) (lf 9224371956933029675162) (lf 1728691)) (node (node (lf 2080595991) (lf 12080242740) (lf 2080595991) (lf 2080595991)) (lf 17114325175) (lf 53332555735073) (lf 3522821))) (node (node (node (lf 86321394720901) (lf 3457357) (lf 86321394720901) (lf 86321394720901)) (node (lf 56628540137507) (lf 16913129596) (lf 56628540137507) (lf 56628540137507)) (lf 7315497029) (lf 15638257893)) (node (node (lf 46730922074117) (lf 3408249) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 119311307530437) (lf 69826438324327)) (node (node (lf 720660063086346376) (lf 10201137176) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148048020) (lf 68725718556701) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 1013431976446263456) (lf 3490073)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 8264866511433774596240) (lf 139650460008506) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (node (lf 15637717129) (lf 139653010145376) (lf 15637717129) (lf 15637717129)) (lf 1827023) (lf 68727060930667)) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (lf 62125695672337) (lf 122610110881991) (lf 62129454063665)) (node (node (lf 120409073901723) (lf 116558702215196) (lf 120409073901723) (lf 120409073901723)) (lf 171527438237720) (lf 9298167940976811344028) (lf 69827243663455))) (node (node (node (lf 11074117765) (lf 3227961) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 16107724912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 57729796874309) (lf 61029942616163)) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 132506252353681) (lf 132507057873125)) (node (node (lf 100615582834835) (lf 589831) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 8255152219) (lf 1007715)) (node (node (lf 121506572230805) (lf 117659287601196) (lf 121506572230805) (lf 121506572230805)) (lf 69823216705583) (lf 140202833862871) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3342663) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148121765) (lf 14228774996) (lf 12148121765) (lf 12148121765)) (lf 1925325) (lf 1908841)) (node (node (lf 12013756563) (lf 3309935) (lf 12013756563) (lf 12013756563)) (lf 11068532859376786243596) (lf 14698569875) (lf 9298240007368016167116)) (node (node (lf 1677893641) (lf 16107233392) (lf 1677893641) (lf 1677893641)) (lf 12550824083) (lf 53332555816989) (lf 8523849851)) (node (node (lf 6375858207) (lf 123157382692916) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 1585320401323032608) (lf 3211529))) (node (node (node (lf 112711552966797) (lf 3195219) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290339) (lf 123159530176596) (lf 12282290339) (lf 12282290339)) (lf 14832771277) (lf 1925227)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 117112149942421) (lf 110621361574202983892762670)) (node (node (lf 972865490711117960) (lf 117657945423896) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228309015) (lf 139103322218715) (lf 16846250171)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 811075) (lf 7181475939) (lf 3277083)))) (node (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1597519) (lf 2886000675) (lf 2886000675)) (lf 954875284410613892) (lf 13134568224772871192612)) (node (node (lf 3288473609) (lf 3318163) (lf 3288473609) (lf 3288473609)) (node (lf 127555161342088) (lf 139653278580836) (lf 127555161342088) (lf 127555161342088)) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 7822122132367603810436) (lf 10469212167) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702701) (lf 972895731106496662) (lf 13577312604388730732592)) (node (node (lf 981886983952621714) (lf 126454307012636) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957843482) (lf 1826911) (lf 1720444884832075838))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275619) (lf 17047249022) (lf 55528894275619) (lf 55528894275619)) (lf 12101532530700077023240) (lf 61029808365639)) (node (node (lf 1543675923) (lf 3424615) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 1728595) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 1695879) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 104576584825608357357961242) (lf 811059)) (node (node (lf 990879889489084564) (lf 131952938975276) (lf 990879889489084564) (lf 990879889489084564)) (lf 11732412989545260630046) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 9731907717) (lf 3490121) (lf 9731907717) (lf 9731907717)) (node (lf 15369412773) (lf 15034081376) (lf 15369412773) (lf 15369412773)) (lf 1925315) (lf 7584161895)) (node (node (lf 15944596496403) (lf 3457393) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125925) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 84122774184073) (lf 17046757502) (lf 84122774184073) (lf 84122774184073)) (lf 3557187605) (lf 53332555767885) (lf 8523833451)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 140200551833759) (lf 123710025179345) (lf 3211535))) (node (node (node (lf 647185) (lf 3391829) (lf 647185) (lf 647185)) (node (lf 15503646887) (lf 138552693194836) (lf 15503646887) (lf 15503646887)) (lf 15906480325) (lf 7181459499)) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 139103053766813) (lf 1711436586065690716)) (node (node (lf 10625756950164884619280) (lf 12482797626) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1859779) (lf 106993846205060452603936802) (lf 3211553))))) (node (node (node (node (node (lf 1204357) (lf 3457315) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 116560715481146) (lf 88521223381137) (lf 88521223381137)) (lf 46734143692805) (lf 15504007331)) (node (node (lf 1187975) (lf 3359063) (lf 1187975) (lf 1187975)) (node (lf 11208532105) (lf 131955757547606) (lf 11208532105) (lf 11208532105)) (lf 8707854109071898083468) (lf 15906726059)) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 990910679573102740) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 100066027552796) (lf 102815008792731) (lf 102815008792731)) (lf 104465887019158) (lf 139103322218653) (lf 139105067180253))) (node (node (node (lf 4630814725) (lf 3391797) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 14362894422) (lf 12013838499) (lf 12013838499)) (lf 98531217785703672605851654) (lf 1062977070778040516)) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (node (lf 32438613270563) (lf 139654083887216) (lf 32438613270563) (lf 32438613270563)) (lf 53331750363153) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 12214255623) (lf 47830433718291) (lf 47830433718291)) (lf 16174686381) (lf 123709622509721) (lf 132507057660081)) (node (node (lf 51129237069845) (lf 100067101294636) (lf 51129237069845) (lf 51129237069845)) (lf 1126004372998078634) (lf 69825498701855) (lf 140204511707358))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 15033172040) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 745551) (lf 131407277777063)) (node (node (lf 5570256915) (lf 3441003) (lf 5570256915) (lf 5570256915)) (lf 24741897609229) (lf 5839151123) (lf 139104396091597)) (node (node (lf 7895918115861830975622) (lf 15033171975) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550840499) (lf 14967070931) (lf 2056371)) (node (node (lf 2214846487) (lf 12080144436) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 53332690051153) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (node (lf 125906229436549) (lf 16107044943) (lf 125906229436549) (lf 125906229436549)) (lf 6241787981) (lf 7047258185)) (node (node (lf 15944596496389) (lf 3506547) (lf 15944596496389) (lf 15944596496389)) (lf 1062944631225090188) (lf 12544200348022960848916) (lf 69826572574823)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (lf 12148162708) (lf 68725987057693) (lf 17114833147)) (node (node (lf 12819095703) (lf 12214403126) (lf 12819095703) (lf 12819095703)) (lf 12752126112) (lf 8302034753247350751392) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 126456320278586) (lf 10805780625) (lf 10805780625)) (lf 97926090784102505085681668) (lf 57731139264581)) (node (node (lf 1433735) (lf 3539287) (lf 1433735) (lf 1433735)) (node (lf 15637733513) (lf 126458870415456) (lf 15637733513) (lf 15637733513)) (lf 909391) (lf 9224444023324234498218)) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 1540278906820018198) (lf 62129856946257)) (node (node (lf 120409073885339) (lf 10469572636) (lf 120409073885339) (lf 120409073885339)) (lf 450613) (lf 139103053652125) (lf 139105000063196))) (node (node (node (lf 11074084997) (lf 3522869) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 15302418532) (lf 15235080355) (lf 15235080355)) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (lf 96218878664867) (lf 132506252353741) (lf 59930162339885)) (node (node (lf 84022336846697872777953286) (lf 1597447) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1974449) (lf 123159866671256) (lf 1085498367919390896)) (node (node (lf 10478164980977407000588) (lf 11543371820) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1564735) (lf 105785658223678075989245982) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 16912449608) (lf 99517413499043) (lf 99517413499043)) (lf 1695949) (lf 1044962122311188646)) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (lf 11068532859376786292772) (lf 14295916691) (lf 139104127590573)) (node (node (lf 2214797335) (lf 15435874311) (lf 2214797335) (lf 2214797335)) (lf 12282388643) (lf 1810525) (lf 137454121795762)) (node (node (lf 4228112411) (lf 13893009460) (lf 4228112411) (lf 4228112411)) (lf 17114325167) (lf 1585320401457348688) (lf 3547567))) (node (node (node (lf 112709673787525) (lf 3490125) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628540203047) (lf 17046683727) (lf 56628540203047) (lf 56628540203047)) (lf 7315628109) (lf 16175145191)) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 119311307530389) (lf 69826438291503)) (node (node (lf 972865490711134356) (lf 10201194520) (lf 972865490711134356) (lf 972865490711134356)) (lf 1499191) (lf 68725718491165) (lf 17114816747)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (lf 565315) (lf 1013430876934635680) (lf 3522841)))) (node (node (node (node (lf 873787397950718084) (lf 3326251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 589891) (lf 1335331) (lf 1335331)) (lf 117111747289221) (lf 13134568226422340206660)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768164659336) (lf 126459138850916) (lf 96768164659336) (lf 96768164659336)) (lf 1958095) (lf 62129722712109)) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 1369121227842879504) (lf 122610110881943) (lf 13577312605488510992464)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 9298167940976811278492) (lf 69827243663423))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (lf 12101532530700077023300) (lf 57731273482311)) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (lf 129204227498147) (lf 1080987069898670284) (lf 139104396091627)) (node (node (lf 118207768879251) (lf 1105992) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 8255168603) (lf 1007699)) (node (node (lf 121506840682645) (lf 123156845821996) (lf 121506840682645) (lf 121506840682645)) (lf 69823216705567) (lf 140202833862815) (lf 3195139))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185285) (lf 14362001487) (lf 11611185285) (lf 11611185285)) (lf 1794255) (lf 62129454243941)) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (lf 97318390292645) (lf 8043744303020015894674) (lf 9298240007368016167084)) (node (node (lf 2214797321) (lf 16912449543) (lf 2214797321) (lf 2214797321)) (lf 6863008549520194945170) (lf 68725718605909) (lf 8389615723)) (node (node (lf 86441664369572614550798358) (lf 125356405981236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 123710025212121) (lf 3227913))) (node (node (node (lf 918820095555379332) (lf 3227987) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503515811) (lf 125358553464916) (lf 15503515811) (lf 15503515811)) (lf 15906513101) (lf 7449976939)) (node (node (lf 46732801122309) (lf 3539321) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 3691307031) (lf 123709890977949) (lf 16846119099)) (node (node (lf 53328528777233) (lf 131953610063926) (lf 53328528777233) (lf 53328528777233)) (lf 1614019) (lf 6778806307) (lf 3522845)))) (node (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 6644129827) (lf 1695939) (lf 6644129827) (lf 6644129827)) (lf 1026932878448541828) (lf 13134568226422339960868)) (node (node (lf 5435957257) (lf 3342687) (lf 5435957257) (lf 5435957257)) (node (lf 127555161325704) (lf 131956831289446) (lf 127555161325704) (lf 127555161325704)) (lf 62128917192781) (lf 68727060930661)) (node (node (lf 7822230220957885309074) (lf 10470088732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1450159) (lf 999917878962077846) (lf 132507192107241)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 53332690034775) (lf 1720444884831944766))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 647240) (lf 29140078338053) (lf 29140078338053)) (lf 12101532530700077006856) (lf 13208364209916567371846)) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 5839167571) (lf 139104127639725)) (node (node (lf 100615985488019) (lf 14227767303) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 14967087323) (lf 679987)) (node (node (lf 990879889489084556) (lf 138550008840236) (lf 990879889489084556) (lf 990879889489084556)) (lf 11732696719070564040734) (lf 8265145767599913156766) (lf 3293443))) (node (node (node (lf 10268778629) (lf 3162443) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 15301640271) (lf 15369281669) (lf 15369281669)) (lf 1925339) (lf 62129454243913)) (node (node (lf 46730922074131) (lf 3482023) (lf 46730922074131) (lf 46730922074131)) (lf 792728653582860428) (lf 51132995510293) (lf 9298240007367613317292)) (node (node (lf 119307280507029) (lf 85772107743256) (lf 119307280507029) (lf 119307280507029)) (lf 3557072917) (lf 68725987057749) (lf 8523833435)) (node (node (lf 14966595743) (lf 139650057355316) (lf 14966595743) (lf 14966595743)) (lf 9371806279240076607646) (lf 123709890961617) (lf 3244303))) (node (node (node (lf 253959) (lf 3424597) (lf 253959) (lf 253959)) (node (lf 127005875298467) (lf 139652204838996) (lf 127005875298467) (lf 127005875298467)) (lf 13758931085) (lf 109412288176133265261609002)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 990910679573217476) (lf 140203907735727)) (node (node (lf 10404224882845128286226) (lf 138548666662936) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 100617327796375) (lf 123709890928845) (lf 208915598884972)) (node (node (lf 88521357631641) (lf 13087752250) (lf 88521357631641) (lf 88521357631641)) (lf 1613893) (lf 15504023779) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2443280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce41c98981071e27ec25f87530e8e184c272887b11061f443e588e1105a1d041b085f3046e090455189c104fa0c941c483eb18df058414b46138ece1db450a8339097e184c3a84c6d8e8e1d0c3178627049a0a2412f8389026a005a309c3ff0ea61d0c47588ed0fa21f1447088270e820d8411b86130c5e2a72308c76d0ece285419c8a3d14e22fd43a9874310f621f444187d10f8a1f2c47088ed105a1d043a883610caa184411b8a9d0d9a18a2635c2750709219619282e88f7b11343de886498d30c1411582c298cf07840ce4c3d8bfe19b461e4c65988a097c14d86290c5a11f4018841c98c704f41c44bf18eb60ecc5f8877e98c319b414c4c5f915e23fc62ec6190e6a1dfa5f9cbf30f1611ec5fa4c498af2312262dc90d110d31661a683c10751315e065854503313156107832d07d121063f088d31081314e331869f18a31d44565877e989f077c626c0b3012d312e20a84fe989313342824c4784ba266a622c25f083618b2621c6f70c0a192a620c139012d2c6658c8836987f133427f4c3d849a18a261dc6b50c02189a61cc10f0a0530de37d827d0c9930d61998323012d217e0598303012d1ed63da885f089930ce37385a30f4130c62f98618985f12ac38e4c2d8eaa1dfa57ac33906c22bd43bf4c2b91e2240a5f9c7910f1a1adc3638bf2985307942a485c0984f12fc2864c258876027c21b4c238be61902610c7610731307e39c879e8f8f157c3e383610e721cfc3c084e71773240c414c8f110fd1f1e414882d0f8e1f2c48188831771300e1928c02983b08441f54c058562301260dc32f053d30663738716982f1d0c3c74c158c0618a2609c861089930461a28366981f0ce41b04c0d8caa1d42605c38f13dd0f661eb83d9012d302658e8360980f16d43d54b25869e2c92602c187012d300e124829698030ad41d64bff8216163426585008f871f0c4334ba187862e825fec5a30f3d2fee0ec8bdf87520eb40ee8bde97f30c6c04b4bf782020d9a55dc36706ca040455d4bf58ed22fce3b5846097e31e7c5f7cb3711f92fb61e783d1012d2fae14e8223053d2d3e2af85d491732d3c45c4be987820e1a5f3c27507112f9613c809697c70c8414e4b17962e0d825f0c35506a6005a5efc307012d2f762ff862697b71b3c3144bd9849e0d925ebc5ff0c592f56360862897a7153c3c44bd18e8a1e3a5e7c8db179b1f1c4778750979711f423d8788979309f414d4bc78ece1e225e2c34507112f0e07e836897831d545dfc6ad0efd2ef62b68bbb8eb61e025dcc4e7176f1cdc3c04bb5871e2592482c8df12092ece1928255053d2ec613a8296975f17cc32c861a8f93186c3e488b2975b0f343d44bab871e27ca5d4c38f13d92e9e1c789f0974b0d141b24ba391061d443e588f497430f1404b4b9f9166237c4404b9d84f22e6e1e4838a973322a44834b978be6186c5cac8af17271f14476875097230c040ee8096971f09d41a7838890570c7c13c829c8f930d843e4882a8fef1f3c3fb4b8d959222ba5c5c31f012d2e2648088ae84d30a7c14e822304d12e1e1258364970b0f1c1d44b8386920d925c0c7c5114617525bfc6c90f152df6266850096f71f1c4524b798f161e443b48ad696ef12fc27247f191f61fc25bac73b09c92dce1a580fd06cd2dc6192832f13792dbe1928255052d2db6367878a96d715842744b6995a623b25b3c34706c9288e511801696cb250452a809696c7133c06c4b6191e222c24ffc9ff125a005a5afc11116bb09741b64b358e8e2cd25adc21102e52d663e3887f09d12d5e197872a96772cec5244b55865e1cc25a9c79b16a32cdc4504b4f921a23625a6c3b30f3d2d2e042844d0fba23ec4304b49870a0e240f38146968f16343c64b458ece1e2a453c8a9114d2d0e2e888ff1202228a5a0c4cb0a392cfe59b88d8967b0d2c0828366967719c452648bd91e222f259cc41b0a092cde486890a966b0d941b3810515752cce478891096631db43a74b2f91e223ba596c5ff0cda1932595c64115ca23aa594c5a30ba12c9e1138b2586a2005a591c58d0f1d2c864888b1f91e2222a58ec7cf105d2c6e26585189633243447e4b1795e620b258ac0ff099e1402589c9371432044408680fd002e180c316862908fa1072588c8e10e812c3e25f856d09c52c36042805b0fb623e43e94b0b822e0daa584c11106d92c1e42a87e5810a1f0c3f24b058406083c04b4b038ace1742580c26b052d2bfe115828295fb0814109809695f70cbc14c4af987fe139257bc6c504c618a257acacf12052bce3e5888295e30ba4172822505852bbe48088fe95db09741b44aeb896a17aa574c38f13952b9e4568ae5921a22e2418c90d10612b8e114860a95c306c40d6806902f605e456fc003010a1edc47d87dc95bb000c56dc7bb0f712b6646f88b295af15e42c4846095ab0e3c4f34ad3920221f2568c003089a1ee44748862959f1f1c4144331896a0cc439847c180061f0c3e04acd8eb61dfa565c8ff159324044764ac79202209a562c7db11f22072561c25506c92b061a78386957f1dbc3b88460957b196413e8a4a9577092c12d8016957319bc13e829c956f28045068a07080a138222ec45d002d2ad62be858f08c12ace13786e90c812ac624f85650ba92abe32e89f6955b2ab454b865d15312ab63318659153d2aae4f9866313ed) (ReplayFast.packedGroup 6 0xa34458877b09b21eb457ac32f07d52afe24b84910e611eb6677859504160804104891b12e20cbc04b8ce1079e1bfc3618591157e14fc3d648b1851a0e4c458832f071e2594470c3cd07c522c62a7877b09b2165410488b111de23c44818bbb0f0a1ab4506832f078e0fa2458c77b09b21654104854f116225345308cdd175522c612086ad0f0a0e3c47e8903121a23c4470887f11621d445cc8af50e76183c2704af595ea18725ccc32f07d20f1c1e689e095eb0ce43ad8af509ba1d02146c54f07260a344be86a70f0a23fc48088ed0f8d2aae32e87508f8f1d442cdc66912d90a363bd84d9058a339c677854f0b2a08242cd823715561f1c1e6828d0c620ffc23d859108be115c3b8853f0f622e643538785120623c443f835f09d12e664aa8cdb0e0a0c0c1868298851b19546758bbb0f0a1a9c508834d070a0a341f047c797320e3c3e34b99955608dc31883ff071e0d7c4fb84e90d4e220e4418b990f0933a647788ed11e22404481887d0f021cdc2704aab84822e4c3c28ceb19d22a622cdc54f0b362aac1e68b930f0a23f447f890d1202221c47687510caa2ab46718cf58cc633a63348a4899c709f41c2838b0e96049409e864f150e108462fc4bf0a1d2e4e35686a715312aae1c789f7155627cc35386479726317a2cdc54f071e33d42cd877b09b2165410482c519ce33bc1e68ce30c8e1d2c3018387070a013409e8135002e041c6748631051e08240838cf699d300c467b4ce38ef61364677859519d20e1c1c2804d026a088c6714cef88a2116c2c84ce999d2013412f8b2499d30e2c0278b25020e00bc0b646478ef613641628ce70c8e11ec31747c78caa33ba323c54f071e1dec26c859504120b14673859108be116c22b87710a7e18bc1ff87c701b618a432a8cef079a1ec467486470e0a023c181830d164a33e601882968c8f191c20e838b006204f467bc52b02e933d64fb8cf38d4e1e1447f890111da1d44678c66913cd33be4fb86a719db1e14675cb9311fd33a61e683850f620c34323870499cf120436d845f0b213396252871c99c7097c00b459b8726166c4bb4ce1812e1bfc39784750971337e2ff864a8b3729744a48cdd174d16562cd84530b2933761e68c5519ba09e404b820307c933761c2838b0e8e04f409c87ab0a7e16fa66dc66d04fa17fc1c5864f027a10aa66cc5ff16f5335e19783e899ab24b404b4c2b98561e02669c5ff0c021c22668c68b057d333e12f8628999b092415a82de999713142cf850a99931d543cf47b391f21ecc001484b91d2212a663c6630ea1331647788f111b51ff60fd884911f61ff23ebc8e90fad2dee37d864a91172dec4454cc38d8e1e225c0cb8111fd330619283e282cf02b4016816700c532fe2418076997b163465dc5050a0e132c2964cb98eb632de2b3878090cf219c2264cb584f20e12659c383050e0da2658c77518b132be3a48652995b0d141b44cab86d21d3428148b391661862654c65f080e32a4321863f04da1b8c5684ca98bf217ec5684ca78abe138a652c73709c5328e12e862c990710146414ca1894a10fa64ec3ff0d2218ba64bc4bf1927138c44188a9120e1e025fcc7831772138a5fac4230c852f9e13a8b48966b0ca45fc4ac5862e2b14042490583ea1752459c90511651fb65cc87ec8fdf1a7c3bf47cf8f9e1fba3eec7dd01092b5e3b38ad713be28f43088a7f12ba2cd256bc76715ae2de61c9898095af1d9c5388769147a184453f8ad717ea32744ef8b79153a10545f3838f13f52de63b38a3d14e22fd43088a7f16f22704528876915ae324c64e89df04820e3c4fd8be707fe11f42398c96993f17cc31f4be78e8a13fc5f3850496f31b4c5bc4c9d8ece29c43b48a3d0c2229fc56b8bf50e8a0444282847d16f1326e088836697cf257451e810f01fe005c3a3815f17cd325e5ca8c9699330ebc1f44c978c3e2ebc3518aa3154e19bc3e54c95822e0d9a649c7670c2229fc51e8a7117ea199c64984151539324e3b38a3d14e22fd43a186550cd2199c5538a9d0d8e189a648c1e50339323e13e8384991b004416146118ece18445284c8b8ea22e346184c8988ee11d43c84c858e8e2aee12e8364915f098c1b547c588fe18ba3dcc66b0c5118463b38a3d14e22fd43dc8a9d0d9a18443a1879108f6097431747b98cce1ee23ddc4a50ba91ee620286110ece28f45388bf508c6257451d895b14de1d1c55d89a30ea223b43e287b9046e0d923dcc8af10fa321430d80f301c61cec2fa85f7000613843dc85590f76218e431844c990f1d1c1b24c8590fa22bc5ba4c838be6185a640c13d0a39199620286650c3d319e0688c6698ff03d463d4b7596ea186a63ec40516ed31ee2b08c79880a13a255ac2590c5118463b389df0c222ad45454c778412070a63ac01718e705041c44c7181de1392636c13d070d2ad63b38a7112ba28f43b587470e8a0e3c1c989fb130204f45ce8389070e09f41e58097041e01840b985270b8210b42904827875e0c441f046118ece28f45388bf50ed2184406d80f501de268c4c08ab504121e4424281c28c231d9c3b68a15147a29c45fa83390c221b1c36686d3154e2a744e086630fa30904309c3611726209a308c7670c222a74309866714a11f2e19787328c231d9c51e839313020e3c4fd84bf12ba31b41ff861109c9184e3b3876d142a)) (q (ReplayFast.packedGroup 6 0x103e1f7840e80b7010c02d405980860162214c0490851109e0248426884b01242124131808a04c2668c49719a516461ea859090bf125c42f4c4f892a313a5ecc34917b110761fb841c80c7012c03144b9892212e225bc491096d051e0268146829301340a44145809a051257fc30515fd1c1624b87048507013c14145c1892a170226bc3fb09ad107e1fb841e8e0f125c3834ae387fa2b8a305c3fd0c15170e24a85c28b7f12542df442f87f210ba215c3f908551c2624b8708885b0fe42164c57861233420b3c04b02cd06d60da8c56985312546144c2389321c6a478c6e7184523be3308a0090fb23bc47688f11202240c43e8d4d994a1e02599cb330ea1352e1e683e887570eac04245918ee61ec21dec59107792f5e3368bd69a9317fc31447b78f6e000a5c8c05d052d2cce37388ef16661e7241ec845107920de4868836959302cc5c848ff91fe2b245554d478c0608d26a1c73d0c3135060a0838699d333a43a84c758cc21d42588c90d16212b6e15a83a690c31dd41d348178266135406c47f383021f0e0018adb0fe5113622686f110c223ec4664331966e23aa146c2ad089a1f0c40b41b3851a06cc1c9833112c12de602f817286630a3463a81b316f235041984c2b91de1d546154d41936224841968bb499c701845d58175090600cc03d4b7989b21dec6a0839312c10cc626c877b19c60f920d9cc7503660c94198490b82860e1a3f0c7470f55150e2a1853f0f551f1e240848305c90cc66a1833107c5166634487ab04f216563a3838486630f041e683af0ef613642cc85950fc223f447f890d1202242c4768b790eaa1e743708d4706620e4c3e3897c9a8f2ed4606c39312350cc660683309a8b00340268005009604840b64d438ef613646a0cce307d534f63348cea836706cc1928d3c9a7f04f428f4cd5940a335269ec20d07d534ee6968a409a731a043d34d378eea0ae41d34d1399d61df20d9c32518ea1dec26c83930366153c689804b009e24b414e8bbb0caa33aa689c3e30ef613646898bb504160faa0d9c3c107c2338c48d81b29a5711d4240872e98eb0a346958c74845b08bc116874e9a6b01840b64d3383320ea2698cacb0f0534be33887329a5734ac6844d2d8cd21d42695c77b09b2338c6914d298b5616a45a54d2789ba13820d9c20b036e06ca692c6fb0e55348e19283ea9a431b8438b47fb8ff6021268fc5cf0862142a68ec9450b3a147a68dc08503f61fee3ed88f90ff5345e045808907bd33be38087a8980b125424885ec90832b2c3c047e18a9e2eec5928a148b33113c22b85988b23210404243ab91a61f820d9c5951a2616440d98201012e0ac41d2c3ab0e8e0e925f0c5a319911646677859517c230142408590980b344c677859517c2164424181b9180a0b925f0c5451a2a06e40398be09a2b150c2a283a89a27113c22b85909a23282c50a85a3141134261c7839312c931d61c789a6964f067c2cc4b258eaa1e0226ec73b09ba186a443c1370a3518ae12c8bd686bb09642ff862a851b0e4c146888706ba345243fc4bf09c520be018862c86bb0cbc2a787550f02240c478887f1212211441788ff120223b426c877b0ea20e3c1ae8b25148225b449b8a1913ce338c6898a19126e195414e8beb053e2af411b8d1114912c962a787550f02240c478887f06ba23fc48088ed0ea219541c7832f1212211441784d90ef619843338b2513ca24a44f5896513e627d46718b27053a2fac14f827b046e097c1b0801701b603d40ba816d130e04cc09b80970a5612d42bb8d08964f017c2ff877b09b2338c4f2854f0eaa1e0447e890d12162c9c14386290c5a120420e4b278bfe0cbc32686e119321e72592c32f164a25ac48d897112f625e413e8ab90bfe0a64327802f164e093463a842a964b0cbc26c877b19c62c9468b435d8e7e0d742714b2589b2338c197804b00c22c9413e8d19176a0fa268cc49709261942592c05f00c2012c5198a651649345e55c8beb053e25445198a97046e344612f8361002e036c6884d15930229441c789fb0ef61364671854f065e345455c8aa30cc21d4447788f112062eec50a83c107c134564ae8a3d14e2344e030805f164b2c945da8be5870e0e1409c8be49a2304d40b64d0f976a0e12684c7310e661204340846099c70824108859499b700e40904887851a0e4c2a78cdb12fa2a9c3aa878111fa23fc4868901110e242c4768a4d0ea20e3c32a86610cce27dc54f8a9904fa338c2ff8d0899b70a341c9854f0d4e1e1447f890111da336c686c7511a1719743348a4a99b71a9c3c288ff120223b43a886550d4e1e1447f890111da23f4486890b0ea20e3c331866914922944520896d126e279c50c85ff0eaa09f466d8d098c9a341e1d786e10f3934162a0853f0a312ed61e583c9012d17663a287a6851b0a341c98bb50bb2246c4b883cd1a0a1eac3a3838504f22bf41f24d058bb616dc1f48ce7865a2e2a2ecc211079a31541f4832f063e1a242ec85d719cd1a263d787ab092e1d1c344838504fa1c12681c381052d34061ed83dd012d33fe19683ea99f711d425dc49109752ed61c98bb5051a084460e832d19f633845f683e499fb1a9c3348cec99f70e3c4944ce78bda12542db8097009a012c0b94ce1871e27aa66ecacb17752eae03080b8973319c4458c6b50f5b1804314428d8726) (ReplayFast.packedGroup 6 0x2ed43cf859d15d536961f58da507c937d6301862e9be70cfc1cd4dad9b3e36b435088909be3233437a4def868a0f341c24ded879a0e1a6f5ca6d002a002c00988e28fe729543f94d4f8ed61da44b8800b1a9d37a61ff862e9bcf1b043c44d639bc6358a6f2c6c90da637826f1c6c10d9a378653480150016004c00b4d639532298436380150016358a6efc9db0d82275a6eec26b0c81376e3b4876b1ab937664d286d30d7e35726ebc3bb07721f726a7c9710ed21dac6a74dd583ee17526b8c71d1ae212ac3ee4dd38202044c46f4dd19b660cfc4f14dcf8aa217426e6c489091e1c6a6e5c46708ca13a26e4c3fb07fa1d3a4c6c8670f6a1f044238341131a10426e3c489091a174a6e2c49f0aba173a6e1c4e308d6139229ec4c102fa15646dd853c9b8336ec2d64dbf87e60fbc2724dbd8d9e1e3a6ddc4c10a66138a6dcc4c10aa2168429e4db78392072c3cf4db5891e12343cd4db387e60fd45884d998ec2169c6cc4d718e3a1c6424f8d709b631d841da8daf8dd61e726d6cd9f0c3e102c4484c17982e18ba6d5c1b109d201941ff803e9b5309841b64da78d42218a6d2c3cb1869368e45085d09b431b9c3cd4d9f8d2617d430c4d9d898215442714d9b8dca1a4c38c4d99876e1e7a6cbc6e71af6365659f87189b271da435d878e8fe7002c3f94d9182f60e7a6c7c3eb07ca0f2c59a4d8d951e2a1425f8d7e921b002c4864d8b895a1ed44384d89971221626c3c8b70c35361636686bb1abb273c6ae4d838d021c126c0c9eb002a002c00988dc9aff03ac2b084e29afb1d845fe4d7b8ec235aa6bcc64b0c9e0c343834b218f362c842854d7786061c126bac4050c3535ce253849b1aa535c637288909adf17fc42d88790e3a1c6c34886e10c4e192c1ff8d6d884210da6b5c6e70f3935a63df8851084d304e0058c129acf078c0f5854c9acb1b243c84d538b42169c5a54caf995e14824dec9b1137a1b1c0058d529ac7004c4634d618986138a6afc9cf0f221e3435b86c70ed6357600a80130016234a69bca051a6d356e35186649ab319ec04288d50de135561a488e29a6f355469b4bf786962fda6abc49f1695205628f851b00a21344269801507f50ab60018815055935563c687910ed21dac369800a9aa7004c00a88c29aa31a4438e4d4f802a004c46f4d378f1a1e443b4876b0da6304e00a801313fd243600a801311911fce00a890c8a7314e43f94adf85462b7a583c48b160e10a25fdc6810e0d2e16316862908fa107257fc1e101a2052251ec7450a0128e61e08a35864a0f82519c2b510c20052517c3551a6e004a515c6010e9d0cf61aa835308b50cee19d833d15b9289e240847d0a09288e3bb891f0751287e1a683d5143b1dcc1d34a1980ba02e24f2c7731709272618e8329128126ae2d085a310ce1ef440487c1131b17dc588496b86aa133c099819101b125065d08097030e0e92499c353075924be0ba816d0a4a0522490c74d0a09247e0cb845a921b004c47449018e9a0d4c47dc3f70a0923e60468bfa802f255400b48e592922392471c95911c5237e48d88de91bb24a446e48d3924a234a474c941144523464a288d09197254446548c9923e2322463c94d118d23164ae88c49187248446148bf926e22fa230c93d08c1227649d889c9087010442143f980a20fe21f6c93107d9239e0278afe885f124c217442b892610aa216c493085922ae49e88aa8853122c21444278916109a212c48b084910a61f88428884f0fc4213442587e21092230c93308c1005600a84608017002c23040138026118200bca35002d2396515801691c728e400b48df92d6005a46ec9e5002d234e4e4801691a3289c00b48cb9466005a464c98d002d231e5178016918b28f400b48c39356005a45fca19002d22ae50f8016913b287400b4843925e005a22dc45b002d0fe61fc801687db0fb400b43fb87f6005a228c451002d0fde1fb801687fb0ff400b48239086208a400c84310011fae42187ea8fb3210c3ec4085913a0212001c89d0005226e44e889a90a7227442948a991a62342439c8d310e517f647485fc899323a4264483591d220d2409c8e9102521464748850900f23ec403489191f6304a3dbc8fb0f6d213647d88ca909323ec42447cd91f21f32407c8f9101d211647c884c844321141104029908a00a240dc845103521be480886e90d3240443447f992021fe23edc9010fb5200e4548802911b22a4446485d91522172435c8df10d5201646f88048fbf237c3ef487991be237243bc8df117d216e46f885a90db2434436453d921a14f23f1c90d0fc51d06472874090eb239c3a0486f91c61d0233fc8c70cfd21b6461867e90d7232433f4869918a19fa2fec8ab0bf914f6448853c899321dc264480990f21322403c875099111c64358470900b21b4238480390de11c23fcc86908e1088640482208fc7200c11047df900e08823edc8050441075e3fc81d6810b1f8c04247cd8fb602123dfc7df010900a63e6802880071efc0014ca9880232a2632c00b18c91136247844c97e70fdc5f94bfb81262fea586c0431619334e1a6838686bb19b41ae4c318cb230c255ec667157909c60238270825f011409744c987e613222fec3f50bf91bce24786f2895b1224256441187de1042378c48f0de11bd624786f48b5f12342d745ad891a16b2209c3ef0825))) (q (q (ReplayFast.packedGroup 6 0x14945a047c38ce60a62032ced7071e27841c98967140a24b43a888eb11ee23b447a8c5b166e2c743fb8ad3114e01943e1813d173a2b041c3835113fe017c5828b028f870334505875111d6316c59b88f7163a1fdc4768ad311ea229c03284b114261f0c0f785d10b3a34443b387aa8f870334505875111d6316c59b88f7163a1fdc4768ad311ea229c03288f310f20fa4188832f064a28444d486a31d0e1c72032c0cd14160e3c4f0839312ce2814496892b13fa0ebc5da83cd065a083c0308a15160628246888bfd0ba2307c2e787370ebe07c424c850d17560494032816d01b60d840d7823d048a030c3e18182960704f40b6817301b614945008c79140d12c60668a0b0ace3b5c258832f14222bae34f8cec896303345058ed70ace1d4447688f515de229c3c087530eaa28541c789e11a960f340f787ab0b3a2c0a1c1c39312cd03361c7839313c2259c1c18a131dae084425880cd15d522ce4598bc095d7352c50a8755140a24b46298751142223ac4768b3715de0fa47588aea896314a45008a070cce10142b68ce887070e4c4b38211071e27840cf83590c1a28144968d8f13520e0c2588ed78cce28021c1c211140a24b40668d4b07d22ed41e58382896309041c989670a4e14a45048a01140e101407a8ef9110a220458e8ad91dfe0d821c1c06102ea05cc1c080c9027a0a5c01c81210b0217bc2f484b10b86107c61f40cd940a24b4196831f176a025c09c8f07158205bc02f828b13fe03341c1455b8ab63b5a60ec32518393c362aa85a10b9d3c2e37c8bac8f671ecc423840e9e130f3c3d44f07827205ca782c17503b605c2781c2f105da1902780c40509c93bfe39e861a9dfb08f456e4efb8cd62f7277cc0f518f93bde2c78cc29deb0ba416f86b905853bc61058ef09de71bdc302864c9de3080404b4ab58bfe1b1455a409f813a027c38e4eef84120faa776c3cd07ca0f8c3f0885e9d0b14fc2a18e850f4d3bae00f841299b319ac66c4ee98df61e9c0f587a89dcf027c04d85d297032e043c24ee597de1e72771c7570d3a1dfa5dbcaef15a6157c5db8ca69dc30ffc27f4edf86920d2c4ff4b518f3e2d442e84d959ad61b9c6ca4edd8216141a6c4c6171b1210da76dc5ff0c060a0a76cc5531daf1d643c04ed58ac61a943c24ed38f021dfc237855310c53b461d78ecf83de0f82766c1e90291222e44585ce8fc3076c0ef87e09d971a9c3c24ec9898a16a4373842316413b1e34a87570efd3b1637586e516952d0e5a187809d8700b401c829a9d8300c401e829a9d7f129432f8c189d7b07d45814ebb84d6191242dc85b087d3ae620084369173197c21186e9117102f605e812e9d6f197c211843c9d6b229c68f84e09117222c2854eb38cae1b9c64f48f18cae23c2758c54f0f013abe39a8d129d5b044465547e18fc20e1a755c4d302820d4428e838904fa10b2754c6030c5a18a4366841c9d4f35ac39a863e978b09f45e24ea5894a174a74cc75d1d313a8e25f850a9d4310dc31f8e9f95ca215a6d3c6931b4d3a7626584fe9d371b9c6b587a10eba354a74cc75f16953a5e2d18d53160e3a5620184369d271cec31f4e918c0a1d3a747c5790a013a363af879a9aaf12ac6ab461d8e76187245cc8b90e353a2e3b585790f1934de69b89a89d13168c2e74e718f4e1ea41e885be917322e431f4e65940a39c435b86c71cca39cc6094e87894a2802742c3cf0e0938be31f88c1117a2234488850b02471cdc71f411f823e001c0914b8b9d0638bc5da820117160f8a741c20b19fd3a062b08e7c9cff2b4c55b4e7d897e138c2858e7b95a6222273cc6171cef2e7c2704ab7897e136455b4e75820a04644ff4e738ed61e32738c78b0f221da47324e6f89961d3a736c299053602bc0314e65940a15e47324bf38d821e2c5f987430c4d39ae44688c09cd3096c12589fe9cbb0da4655834b06923972733c5ff0c9d39962c48c129cc71414312878e9cc319c45ea4e5f86d61d2c1a583490c5e397620d83f69cb727843ad89f89cb30c2c18687a8860b0c1472c4adb86a62b6a72cc22b057d395e12a8b669cab00e408e4e53868a0e125f4c34d17d13946212885110c5393e0ed81449c9b13fc725c5010076107a620cbb5070a0e1c1408c409c9313142638ad09c8f0d3c1a883f69c8b103c42487d49c871e6c59f87169c830d2c1b34e3f8b461e6a71ec4e91b3a10045a54b5981d615b45ac8bbc9c770cac1f54e398c2e1cec2704b5396a6173a71ac26304ce094c71a4e3786ce0db41a5834904c6099c4614e3593062fdc4614e27933a044c7134e33930e044c46e4e31931e044c45f485b90b62202717cbb507c938b630f8617046e1cec1b680db09c938ae26a8e2986961d3a5accb591205382652d8e089c4f267408088ca9c4b130c2724e2387ca0fac1948bec915316b437888a911313886089810111d1387e1a085f710dd38761a184c310dd386e2fa86169c331cec3214e178df21dbc3d34e15891e122c2f885ff0c7e298a709c8630bee2b72708c91d13162d2a6d7c8911bae36bc5a54e0f8c0e09fc3264e0d84c60d92705c3b30f3938264a38a291695381e372879c9c0b2664080811311c9380e2b486a50ef93806244848d0b9d37fe1a588dc9bfb0fcc1f784e09bf7122424787169297297c516894b169537e6268874e9bef1b8c31f4aeb875e) (ReplayFast.packedGroup 6 0x9344694cb18cd2129460c8bfb91b6121e5978aaa8857273c4928923138e2734385879313b209f44a089c5090e275c33685ff08563ee45fd864c890f1d8433484a50ea223ac47a8c5b166e21746d8843f087a100c58385a31c7e14342628ec480df19a425289cf124a01bc4ee875111ea229c2ea85671f6901be0a5806f0cd2129424386910ea223d445385d517a3153c3c8442b84fa249433685ff1cce30f4632842b18e6234a243c6691246271c4e6848708421d4425288f511e621744538879087a10dc2ea85d30e2e015c23585a10b4e3b12243c9d904fa19a425289cf124a248c4e389cd1cce275c3a888f511e6217445388790ba61c5c2d386e10dca1bac3298e970e960264687406f8cd212947d589d300de2aaa0aac41b0c5e305c30085790b12002a037c4cb124a18cc21686e711d623d44798b37114e21e42ea85d318321c6c2ce869106223e7429081430a9e17140aa89850ace27743c787531bb635ac1d78c6b07c2234c10a841700de02d42434155939e24944a089c51af60ebc1f141538cd212944928fb10b8a052c26c852f0ea223b447a88f315a62e2442e88a710f205544e981530c663064216869119622d3c2ea85d313ba153c2ce8bd10a3132c625286690ea223cc43c8fb10b8a052c26c852f11da2b4c5c488f510ba229c0aa89d302a61b9c38d831111d62cdc4e7892503de07d44c28941138a32646bd41558cd21d4447a88a711d6316c2d18c27029e3a920a9c9d904fa129449289c7139a14247558cb1084210a44278e6713ae10140a9843f0aba15440aa88910d263442733c66d1ccd32c621e843700a610144eb866d19613eee3b486bb0f15054e0a985d495f317c439d8af90c590dfe3a6837f0a413ee64158279063e3ee4017829896933dd45a44fb98116018c4154fb7976a242c04b4fb5971626121e9c34d04f20f4c1c24ddd9bba0e127d9c58f0f213cde12086a31e6d0176196805d053d3ec61c98faf8722270a7d6c3e307ca0c7c7784fab8cbe1b9c5904fa9801200b4761803b053e18b417f85ff05053e9e0758c7a9f4b2fbc6bd4b9f973e19927d1c60704ee19325f3c01117cd21b6155886c9f43107c2824f9f8eaa1e727cec4d3028214826bac65b0be635d2253c4a70ba53e6e0c581c097eb196c2f98bf49f33096c08c8cac9f2f129c21f4f9586ee190a7c9c40308122b4242dc03b0839054e202815702a6216a614cc290a413e463aa879a9f1f1cac3988477016a12e27c6c6810e653cbe3998f2f0e613e062028f809eb3266c0898f588fb70cfc2f9826d054e08ec32187db11753e2e287888d10e93e26371867f855619fa42dc85b18f13d7e22a8f5e82a305442884f87863e0f8a7c2c04d009e0e2a7c1c351028d3e063c1890310522d8471c4f7f84820d827bec6910f153dee2678f790e9a0da27bcc24b04b60fea7bbc5030a0211ec20f4f75809a013c1c44f73894a2e027b8c34b02020da25c0c1f50ace2e027b7c27907b60e12735c7350e6e190c735850e9edb0a64017829c97cf0d3c5f34c6b869e31aa70cce190a1d3dae13e83889e433c846494f4d8d4e30b2658cf15053525061a683c1070e0e1413c82751e9a0c9419680971282078465882be9ed3097c14f4f678d2230b2387c55f0b461d5448188a512221df42e7870f1c7d3d96125825b11892e1e1a48b869ec7044c7a9414d8b4605327b0c3b31af93d7e22f8592910703ac2b6888309c53d7611b825d1e6e2a327adc0eb0ada324a7acc8c70202266a7abc3af16a13d563b68347075138ce4c38bf71ea20d2446e8e331ea7096c1b64f51930e2fdc1b28367049638ca5eac25d17a93d2e2a7878c829b12fc0a68153029e3d2c653414d8abe174445088a318b62b4c613814d10fd3cae795890e9e9f2bcc4818e869e9b3bc41f04f218e7e3c841b04f4b9cf6309a7a4c73f06c13d1e2a78b509e8b0ecc6bd4f438a0213fc08283f69e830c1c15f4f3f8932173a79ec3c107c53cee25f80eb0ada1ab45fc4f2d8eaa168c7964f39879e1bfc3d44f378be6195c30c4f358a9e07bc2e84f338b46316c59b8c2706ea2ff209fc351176a04fc04b4f31892e12543d347ed8fda0562797c6810e113cb62b381f516853cae5778bc09e530cfc1d9837a9e4f17cc32b8640827f04fc1c34f2587e60fbc2734f23869e09fc1c44d439a860d82790c82d159e2bcc4818d4c9e3f0d3c1fc40af853202bc14d4f1d81ea03a44b94f1b80a210aa78cc7551e2f159c5a14cb78eaa32da639c35118e53c562ff825f049a0fe43274e2f953a294453f8c7f13bd24364c9890c9643108c2d18e2f0e6a1cec5904c4d83b23132789c76d0eee37aa788c093012a0f7a787c6cf168937e63b88df88bb3124c24a84970bb214823e2c4850f893bfe1298b829d6300547584ed789aa032c2a64eb18026002c23083571b913a1e652877c9a6f1d5c34c877e9a231394495c73b0c2d12c62aa85a10ba1033625285ce80cb12c450980cd141601942b285550a9e3b5c3a888f711da2c745c48d111d0e0d8439e86190c3634dc49589fd14061a6c431833b08122802743c4b11426090469b4d11819a282c2b08a070aca15542a784b1142624ac4fe8a0301b60384078835f1a22384e2fa8e129a231d444768b890c32186c34883ff0f121d142824b05865a0c7c5da8097160704e41c5492d827a)) (q (ReplayFast.packedGroup 6 0x40c639b8da0a05f153c592502d899e0fea815c10d06d940a6202869f09c22ee43be502782120db23f1c5f70fc540960928510a047108c5205021826a0e2280fc493092a148c58d4a69807a107a118c23114d2124424b832f0e5d407606d901b846e0db280bc13d0a413f8612b8fe0a013095c01982e89e232cf41b68b8704b622aa72ac25506d937962928b1a99bf2e9472a8c10980b168c5fe8ed10ba12afe0848c10937b125424b89bc9467084460246cb807222aa118ca690462115c6f286cb064e1a4424884970e62195462887530eaa28ca4dec3cd0f5d1d060888e5c8bb3337c53242c1a0120e3c532827d13d508c6788826b136208c43488a69092611642488495089e125c1978abf0e62298436e86550cde0a245328a410be60b0450289bd139e090419c8c31115a2b64572864308460e3c1c98a5913d625c409e85d90a4229c425e87610e8126f61b2874713793c464d88a6908b2113c7889016a03319c412e8afaa01f0e4c4b84f1194d2403c532823108ae11646b182c11e213cc61a28367170e0d941c480391e61322e32c8c8a9e23403c53286910922125c5aa832f0caa3c4280acb950c313c462f989bd0e8e1d9c7889015139d3c465c383e306ca0d9c788825b07123cc606488aa937b29042f9878d0a9e40644e783e3137a0d147988f10a03317cc80ac241203618624decb8706ca0d9c11b825b01b6186445588b5167a2bcc63c8a5485831a44049876d203a273c1a383ad0f1a06d41b3423194d2115c04a8459058237944de8d63057e0c141188225202a1a4480c901d848230c480dcb8911da402280cc365139d0b065348459089e0b0480bc6dd157f19c41978abea01b08342f5500998ea290268cc6590d8b2f344818c2c858329a416086c50c660b6c79e82dd13d6239c1c7900c8d8b29a422c844f14ca1b1436e82db0cde2afa362c4590d8a19ac1828d188587044c45542c194da025422c82c3058208ac1199008a02b2994807c66f1a3140364e7836d16de059c71d50098d8a29848048a65140a1d6c348865918a1402624984970ca53eb610685870bd53a0e1c789ce999b093412486d89803161c3c64a33892e12543d38a7092673a0c5d08fac85cf24cc00782b5146630046668ac90492403417381872011300615a8a33201e0e92499c00f0012300415a8a33002a403c4995013880a279a808c90f0f39402624081be9467003c0048c0100ea4024519500f830e40360078b351999402e3b68b46a013003c0388ba0a00f276c6b589d8a00b1d9c801c78b09021e32800c34706cd3ffe2bc85891b0130060c78777067a30027fec0df1ac128761e38a1c9ff70cc45fe4ff987860e927fbc4bd09c53fd63a38f389fe7106c4904fd995ea082468489c31ea33f647a844778e6211dc3954ff18cb21d427f7c55f1a253fb62ce83af19913fae3338fe9880a34427f3c55f09d13dfe19c8f7e9fcb33ac5e04fe384a60daa7a8c19f06da096c6ff8f509fc301cc1744dff869237fa7efc79f05f61e6a7eec25b11b93f6e1f583e506662fb27c0c6ad1f013a1e5698aef1d0d3f660cf8113020223741a48f5092671dd44994fd78eee063c1d448618d0e21827eac20b00da070a7e9c6b71b01221e35b878a8fd3134c443413187561fa40984c978ada325a7e8c6d10c5d3e4e127826111c537ae42e84368d971b2c35c8dea9e4b15e43c449ab9b6626aa742c7711d0910ae1f8842a832f00340cb46df8ee61dbc3b88c1283a7157c3aa878111fa2cdc71f8c5b097e168c28589031052138448388a71a3e2ff417d8c2703a6123c02285d10b9e028c3df8851084e11943e688710dce12b236bc6d708aa1b7a4d5c48d135526361f7898c9b5f36d46d74e3d9e4a38f2654c3ef19513c561f78f929ae712346b94e8588be3a12762c48f1d89355e2448d569a531234694453d8eca14f26a9c48d1aa510ae246842a827f003409f4ab58cd62ad23d9c3ef0f653aa60048ea89d931d7c7644e4987e63922708c9911c2128ce1a98a3297cf19b478a47e1801e2f9a1eec3dd0fc124061aa8900832f1ddc0cb4c838cb6320a3dcc5ff0f7136e63af8db8960f012458349bd9bca26f247cc08911f13bee3608efa9c43045c7104dd38212374a6f2c6bf1bc9378e35d8de298272814609496b81fe25aa789c7751e253b7e1a38ede885f0144217442d80a210b26fbc4c109861f0442a8867084a37da7e7c423097e17cc32d84050c3622b445a8c5b10ba2bcc287843b09ca049402980db02e13f3614f82ff05053f2e086825b06d13c1678281489f930ae41d64fc78d7e1e2a7e2c4a50cbe10da7e1c08900c205240b94fc18812091430d4fbf93963eac4e94fbd97ee2e1c7b188c49f6b11cc25d4f418be6196c30c4a2387860eb411282be832f065c1aa8011000e117c5118f4107593aae32f84231d27316c5728e930a1d01be1c9806e9d2f09f47334e518d9e0ba25c8c32d1721343e13e867299630f046584cbd86221c72658c34d070901be03789ca8857168c2d08e5083e71d4c3c741538d460c4c38c414f822a040c469406f939e24947d885c50e16052c0a989d100de07bc0f981f502ae07e40a78985085618cc4a08cb10d22343c2c68cbd0f1e275c33987691bb61a8c7dc89a5064a01d45784d0f93ba1a9c69189a4997b16343c78ddb082a32f460b81150206) (q (ReplayFast.packedGroup 6 0x412e0188f76a08f04f45f450438ee216e43d3503d826e05c25edc25917b52ffe2928bfea067004c46f502982de05d409d8061012d081e1038096a047002c0098015118d000e37a800311a9407e4de8ab8a02f1c0c78f4edd8b1a3b72807c729016f02dc395500d9e3633627edc6cf0c5d28167ba8a05139d3ede5158cae9f5b109c42288469ee3017c13e838b07123a0c7618a2302d93cc63368c649e4f09f41e685950f553c7e78d86529e2319bc37d86509de3036c2834eed8ece30aa4a0c941009e32c2758c6bb0c5d3a0e3a5827d0c9e3db469d4e5f8cda17fc6228dd50e9d388e2c48ce699eb33d454c86671499375613e8d3b1ccd369613c80969b1f32bc3164d3f89a61d3a69dc3511e3d34060058013002a2342673c013001600544724ce1802600544654caf883610542308013002a0fda626c013002a002c4654c418c061d3a61ac015117d30ae7768bac97e71a042304bed94ea161c4ca4be58a7e1e9a5efc26b176b0ebc1c5454d81aa1532499c6fb0c99024e049893285cf024c1734ba18126339a5c5c09317e52cd60498fda960b024c62641558126055257ec09316092b260498eb09283024c4a0413f812604fa538c0931f6d29b60498b8a94cb024c7784a618126388a52ec093188129660498da494ab024c6c7400b8126002a009c093002528be0498a2e9483024c59a4815812620524e4c0931391005604980149467024c5da4a2381262b22502c0931a010f6604983d893d7024c5f649cf81262f924dec0931869264e0498afc92e3024c5ef493d81262e8204bc093012d22ae0dc81c30a8a0672435c4170a0d1b7e5f38c60892f19b424b46cb89fe00ec28044978bfe2f9c6328e6c892b17fc6c98d78892702c405b829c88cf174423385d2892316342bc8589121908c61a68388812708c40498d3a88b30d1455d444f8ec223ac59b8e0a873b108c7e242c18dca21aa049c39d012629c41e68496812b12ac6ea4093873a0ebc4758b370462025404987930922296416089cf089e28141ef8d7b14ca09f4657813d201d113e1ce87930922296416089cf07823382160c2c1012a024c22c844f170e124c1ef8f13068e2d9c72b836704b6288c06588aa89272e1c24984951f3a30443658ba4892308c41ce83af11d62cdc49e86df13d60f045028d7b14ca09f48238a611482124479889ce89230b04536849509223eb44c988ed15a60e4c77c8971146629524d8c4bf01ea138a36fc6df209924f61ce83af11d62cdc62d8a5d1afa2ff42d18a050e6e0f0428689eb02521b7c4b84779841228d21cec39d092f27ac24b86df871e273c5c38b731156164612d902a892f41344f5439d846240cc538839d14ca1b9c32e88eb15ca124c24a849704d63c9c3228a610b2225c436f837f15763c422c8c39d14ca164436fd02314b116462498495027a0dfc1c34497846240cc538839d14ca1b9c475838b070a04943a68345139e29041c98971202e40f21cec493092e09f41c2874b0ca50b0661586df11da2bbc47588370ef2295411882c10eb624f44b8878118a61dfc08582090a9e298434886a713620c9412c8a3505c206f41d782a102ee0e72160c6df058229c424a8497140a16444f58e830ef234fc52a46df91da2bbc4de8a5d058229c44c98cb90dbd24f64768aef0ef22954118893d0eb6314c3bf8a610d221a9c4d882591cbe3c461c989ce9a7f045c7884cdd8eb6314a615cd3b046126f63bc8a55137a25c4519c529146526f61608a71137a0e444f54779858229c436f877912062cbc1189043058229c411886df0ef2240c5979047198e29823bcc75b177a264c3c08491092a153c2af900d14b917666758bbc88af30ac3a842c395de2c92160c7550462115c16089cf058617645308f7114ba28cc3bc85270a9e296452084bf2051176612e8b67140a409c4c98bbd12062cbc2ec875085870b044e784570462337469f8a5d1ee2298412e8eff05862d727b8c7551ad71a7c3318fee9a7f0b044e78cdd12e21d541188491092a08341f585eb064a153c4d886a70efa0e4448189eb165e0d143a88abb0cc6298266ec45712e20b044e784d90eaa08c42498495132615b41c889eb068a314c5928f5b14c2240c25f825d165e29641b487511f3a3dc408e42c188ae0b0452c81b3072625c43bc81d314b91de62488495042217aa160c457071e0e4c4f589711a7e04f480b852717d21d3452e8a050712157c66e82c088af29546b58a592096298422b89cf19c235ac52c904b14c2115c2658231202e407c4b8806f14b9115e26587930ef624f4249845708b2125412e8b670ef2413c4f58f9d068a1d3c1b4860302320ff2827c93d04ba1d04826c39112e11d062928740a09708c4824c75518a535ae3aa82311ad629948238c5314c1411e24984970bfe19b43254d6b948208c4373865d0eaa108c55588eb15ca2cdc75586451ad604941358379075e0e2c4f5480d8006203412345d98462124c24b86550cba1762822cbcd12213dc632a82311d86290413e865f14c90b0e7b882c2a0872aac5325041846e32b204dc09b087d40fe211850aa07b3aac52c4e5f822e397a36fc45908ae113c6098495092e1b7c1e387b0a0771a9c3bf503994460ea2657c493092a125c65750178926125480b503784120f8281ac5a3184d34fe24984951a7d40ce24a84970f5d) (ReplayFast.packedGroup 6 0x451e02480470c8528b63558616839b2a2409e897e82630734061813093fb27f43b08dd087eb0fbc1fa8a2d0cc6186a346c18b1195182e34682330c15135e06b84d6a28b002c00a8dc89bef37dc4d451439c66270a869ce6906d920360868ede8433086440644e788161a842735073a1a6270a5edc66d17b537de32a865d0cc6283c5ed8a0c9b0f12fc6fb40e78512361a014c0e7005140463ae90109cef196c73b4f898d2e3e22128c25120e543663b38b46a19743648654d8784fa361a014c4090051128624784a09c270fd47094f718cda3dc27c4c7631f113ea612f8fa8840f00141035099801e42626b4c0491ad118ae336862a9a6b083c69a506b821241aa711c5811c4542e623f90b89bff0d146ff5109a21240025edc5ff17b545064b1911112c1050e0268143012d35263368d48a27f1b4435e8d5ca27b1b2483e513b8d06182a89cc26b11e130d6009800b186944de3b4876b1219446e4d08101223544d61f783f50c2d44ce44f85aca2631cec3204b3f9b6a2cfc6e64d8784f20a1402ac7310e661adc384402980d2090c02a80291b0d44be13a82989f9b3b0c736492b83360362273c92b09cd3b067e68ec0a25b1d84599512b80c205d2835c0fb20d544a632c8a48a24f094c1338016a24b0fc41fa863e966719745994d33860a117c3ba8d32a2472e1c29dc25b1191060e29d84c3030544861b28b73223f0954125825b118530561298c14a237446c4d04037806e1072098c0450261447626981410a35446e08988e2a2331f1c2418d2b06122bc288bc25b0496005a88acb8706da0d9c12d825522270d2c4615111868a2b0a887c58f221b1b1c3c8510b8496096c46f5109970e374a883c2f70c814416370872ca207132458847b99bce1ee477d51018982130c0c041ab80ce06aa87fc6bf05720b8287ec40b09d143ee2c7857d20653bde77b878d0f1615f487cc6b7206543de74c8b4b1d8a17d443450f58b1e43ce369878e98e31d7c2d0879e87e70fcc1f78a2118e225a2237c46b08dd42ee3a287770eea42ea878c10d04ce0db2877cb8716e63d9481588c4a1db217421e50eb8e960da2753c6e715ca2cdc7534f958846196c2f9886f1f1622ec7ca4bc386962f0a874cb7311c93ac63008eb08137026c2e94e8f899a3a3a161c2c3121d439e1b68b3d215f2e1c12d88e2a05b044481690af099e41961b4825d20c92f563378bd4a1cb27dc4f78fab13cd392e7258e9ca1c716445b988dc8c3b2d84414861d09c143863338ba318f52f562ff8bd4993f196464f50df970e2dcc474908520554376333875090eb2bcc43a50db8ac22322712c0e51c494366247848d0f41434612f90d0a1af095c12488dca1ab199c4f350d3868e2e1c1b38fcb01fa23727eec24b1fb9434612688dca19f168c06650c7874e431c1d64b318c0e0d4c59844a19aae1bc422688d709421f92866c579195d42b637390ac9d732c1c75c50cb9d8a3a643ce50c98f421e7c3af8ec49ac303946b050c783c606626d4c10d1b51431609d851ea1871adc3f950c18212400285fc08900f1388e2bc8e22a17b036c80050bb995e141285cc037083d380e3aa8e031d8911be237861ea16f0d1c59850a18142428285ac40d09c130a62698c2901b142ce7bb803d0a0542c67e78a9ca05b017c025811106d2092c12e902d1eed31f6476817515a6036c63e50af822205c41b48fcb009a092c7bc83f70a0542b65728b370c821cd46d05031a0621432855c751066236825efc66108462f7a5f3d0810ea12f2613e866d17ce2f22854c9d70cce272a853c04b02e1428e33090a2999f333c20e8626a14b309c28884231485428e21185a317bf1d445ef88eaa04b3eac45f4bdf98b640945ef4b639f5629ca2a5c13516c5135e2a584d6947b163451e878ea14302942e94f138e5a373e24c85d49a7716846e74c818e9a34ec64049719e2625c284fc655213b33ac3c0509b919a1bca84cc24914820a5a84bc0fb11953a0607a8e809f7f3efc4ed509581862b42849cfab002d424613c8296a11f0da4846c24b04b62392845c7b7102209c25efcb3717bd42263c090878cb233aa842c24b04b623a2841c24b04b62342840c8a711e92f7e62d8ae50a161cdc39d879f17be190a103c05f020e081a822c661208923ee1fd88fa840f05b40ff82069b4b3e146d2838a9fef036c7fb8520a0ff099c12988e49cef17cc2028e770c3540462fc86ed10de404283ec76d0f1541ee1f883f3144a168c2855079a06a26d283bc0450092144283ac6c71ab941ce3678df4915722ac0f181b8936315844d8507198f2199c5d1506f91d61d42836cb2f198d41ae08388d2894f07dc2534ea38b463a8a6b4c48b1ad11ee623d87b8a0d315e42c484eb20c61d3c230800b002a004c1fe50678216419a693c40517122b4c6938c788f733bec360841d007a1ee275ac4bf121e2454569888d1d69419e07d810711d141961b4825b1eed418e3b48e90a0c3041408c8dc89e6310b4496443b8876309402c4dd58e9609f47988dd4a0bf25b42028ca0a0bb1624819505b827a14944968b791a7541661e68f851dd940ce005801520652e6e3b7877100290a06826828117353dc613e8f711cce34ec1c44c39883630e282bc27d15f933be3b78ceea0ab09f457e829ca0a7017c7bb505180be05d2827c27d071541361078203012d))))) (q (q (q (ReplayFast.packedGroup 6 0x154c3be491f923e31325a6c761169947363cc86e50ba2174c2a984a09a1b022c048821497e30d1c50e4b1992062cbc68648039a1646ca251c3b30d4e1d6c19f8c2d17e22c6447e8909120e05e40bd817d106e2cdc40d85ad1842460417a88971132227c15587c111220eac034856f062a128c401802705a922a63ad8837166e30840e882f5073633243ce82ab02fa22a27c0c56d1f012e7e5cf8fa6a2df1dac3b48c4c836b0d1c8008b67078a06d48b790389327264c4fa83912399479e3ad8755141e0f1c55151cd92f62dcc5c38591119546b61a38aba9e5f096c776c11906d9389e0f885d0977f158448242d785ae0bf415f4993868a264c50783c116ce30441c391ad007203244654993868a0d94608803913262cf48f34993a39a25ec1a28bbf15420d94608803912a23bb45518f2f14f22e1c71388cb01922e744c98d8d87d60f941e58ba093272a144a881ef13262a3c6c685610eaf20a43ab4bbf977e240c59791eb21ba292a8f5c34515762a5a5dfc75b174a095412e89bb177e2a5a7fcc10506d13cbe6088f2f141e0f045b391a1007246b44654f2f974a2e1c71380db1ff229e41a289510072232c8d08c73075e0f2c1e68a3307922e841449111157626ec1f5809903de084c05a8a8f0ac247ac7978aaca3d72a8c3b08a631462253c3a891b311d623dc5508837166e1fdc02a91810f3a2b843758a9e9ff30d141b2836700722cf47fc4c1f876e307a8f4cb8f1195479e12588caa39b0d141b2836716e600e47fccb8711953e4e10388ca96330e6c58c877e9cc701cc7c94d939ff206fa670cce1083e14143a2878c99c3364c67084cd18921dac7478e6307fe1e3c2948623151e12943348751239a23d4188885d053e014c21f51cd8ed61e3c3488669239a1d428f2c10b0385453e3aa8b25229e23f28f1c38f13b147861a4824b1615104601284109d5f3abc30c42c18ec20aac1604c918a9232428efc3390ec22c428eec25f00b9476e3378e83191d476626981370a39475e2b38ecaa1d7106c13390eb0c5d47561f583e3041e24f256fc761073630840bc817b15bd3e3e10783ea9e573cac5f04a2d971221bc7e08a2c9e832f844878aef196d28b626384c51c923c545164ae797ea2b9c7a0497187c60fac826830f1f1d0cf60c781c112e201cc19e51d38ece1e32832c34b020a4192727c15b0192393a8e8cfb1239f34244b151cd998a1c728e5c4f50e9d47261c889f688c3118400a800b00260fdc1fd84fea0631d143b587690a0a289c005841e9fc3316c59b90309c171d847054fd78ada1df448380eb15e613a2289c5131e3516963488fe083af16940bc8511163e075a28ac5151e352ca611b824116e20a7a3abc8a516511a663ab86990ef935365698aef1a99388671089949977106c65d4a2f85ce01d40388073127a23ec4808fd7145d07461db839b03a21e7a8b1c2cb0e3541762bc905c8dc71b8c8b148ab927a2182036c06d11553fe653282b11ff1471e46f834b06d147161a28aeca3872e5479b42f5876a0e6417a879ca383114c22f86d8a37f1db43c651bd8eea431a8ddc50d0a1604b46b451b98f361e841778e98a367159c84e509984ea426261bc66f186d05260038033029234d26a0c3451a8146968d28ba49d8300c47604f058d5a31720b8cf0502e1429e02690a6a02f09ec80b425384ce094a85fc1bd038646cc01a90be84a7094c1fd51b783b6051a8dacbaf14193a463b78e90a367133c266819ca36304442948174a35f0974338829e9083210455551ad8446089c1c251ab8846198432151a9893a12a486551a788d6185a8d2cb3d223d1eb635e87aca3471d1c3d851a186a23502656c2551959467e5778cb8a2cf09647584fc5995e459a788c27d1e21285e126829887e30fc41f78a171f8a28c28c1c2411e813bf61228efc89bf15742a884df2305387e70f8410a33b1034568519b81d62c3a5e2ca8f178a27528ccca23015a0a728cbc42d0a4146564db8a47151a090433250fd8aba43f219bc337067227828c9cce70d6e2a428c8cde31ac61adc54c518f87aa0e125e5cbcb0d9a2f728c6c65d0c81462e2a79158980f301c3c651898f521e342a190030f161a048a250f581b63042345d0f522890c2634583090e0945162309144a30f13042714c07980e400c2a18592a28b004c8a2487394ae28944a18b4a8feb21cc3fa51859b6a1d5453551839c26186a8c0c341054e30828bfc6c10f1545be3ba916e9f931dd47e44971838206f403a807112e100de23f8036a2fb0b9c4655105a20a1e6a8bdcb73170e45ec860810921a545ee4c4853b16cd45368a68790a2f3003400288dea2ef323c5565175868a31b27a5c76d1e96174260fc76102f2169c60f839aa2e73d8c5fb9171970e23a28b7c687075945463a287690ed645428b6c7691c451a76358869d10cd45ae3ba8a2aa2d3155c2608c929167090445951678d86189a8b2c119020a23928b1c5f90c7d458605884ba9f2704540e14f77899e3dda021c049008610f24dfcb3d1f2626fa8afcb3d0232238a7a1c6cb1e8532561a38c94a2bb04640828016a2b70db41b283491c4122ce35688b2a2b31db43c751578836043c28351558dce197c31f5153807a0fda8a8ccaf09fd453e59b8fde9fa71b1c7e9514d8d8e353a8a5c119020a237a8a4c10d04ce0da2894c6612251) (ReplayFast.packedGroup 6 0x5dc4ce81f314f2047c1678a9f12a242ec13285050836105448088030d1a1d548f389bb154628744f28adb0572247a132c99d0e921d3426684cf0d1a26ec86382b50572232c6268caf04ca3f42346c567059e2a7c58c8eca82ef00fc55081f314f218341678a9f1326276408f85c514c628c44a8894f1496342c252875111d623dc47688f511e620dc58e8aef10ba21e43e189bb0d1a283c19c8bbb0eb6158c2a98ec71da6219c448884b10a2208c517843f086e10a441082eb14ca06f40bb839b05e647b2410c8cd0ea223b45778ec711e621e447a88a711d62cdc410871b0dea2f841db87991dce1f72517c413004a009c1b04821813a0c5a3e1c6a70e3a1c5c18991eb1d8e30b43c28563112237c2346c951145e3e6c34682e7041232ec465425184b23f6a01fc1f314f20b3c54f899313b2047c4a88393071e25ec4fa8a4b1a1612943a888f510ba00fc0298061087e28cc1ff8921139d00fe4a882510b9205b409c813517421f0c465841b04be00fc6248eb10a0a31343a487c48f8709345d845c9a09a058c5ce42519496141c8ab841519c107ce08f84d903e609444ce45c7837a0f840f08ba084a317144c989d912a20e4c1c7897b13ea082409f825100be01842958a3302de04d463588ca84a304fc1048cf683e70b3c54f899313b2047c2b080f507260e3c4bd89f5027e2a145d1887e827f254409e8d35171e2e74826813f02da017c465411f859e2a7c68581f31546264c4ec87c314f21d444768aef15a609444ce811f13622a142e38d47141d171e4c989d919722a8482c8de884a307cc3e18a790ea223b456980db0b8e2a1425f8ca7154207e6308878c83e71f0c53c875111ea229c0f985a3150a07e412885d50ac226742e3c99313b20e4c1c7897b13ea04f407d810723d109463e1899313b22ca41678a9f14f21d447988251154207cc2d18a8501b623b45698d9d171223ac59b8a631462253c25585c709d235841ff85c9141e36c46ab87bf0b9a2a5c3678259182d173677e8d9e8b93264c4ec838f13ea411c8fa425194f2036c5db88ec83f3264c4ec83930f8629e44c989d9059e2a7c3a888ed15a6036c0f985c909d20ffc6b085cb1e623674479887915de23ac59b8b2914c628c44a7897b03f22674410810701f6283c4658db11776085c68d8aa1014209446b8871b152e19dc236919c83f31f0c53c80db0ea223b456981f30b9213a465281ef1e623674479887911d62cdc59481f7058a0b3c54f8a631462253c51a83af0f3a1bac7628ac508da35c20f9cf310f8629e406d82cf153e1d444768ad31b3a23cc43c88f5114e23ac59b8b2914c628c44a78dc503e607bc2e681f912f6398c0fb899c9cc7208450787610f3e0ebc51a45cd9d8a1e6c8dc8ca50b9a1c6a0f9c2cf153e1f0c53c875111ea229c6e28f3101b623b45698d9d11e621e44758b3714c628c44a785d10ba6157c2558aa11cc63b1434881f30f353cc63e1899313b229e43a888f5114e23ac59b8b291b32169c5078e27133a20848fa4e278ac2389a731cdc51d8a46e438c4de9871e27d2594c9bb0f8629e41678a9f01b6264c4ec8b29141e46fc550855f0d4e1e141c9838f120625ec4fa8829208e21fc5424d47871e411c4fa4b298f8629e45948d47154245bc3c64d47859e351c54f4b29859e2a7c3e18a7916522a846a3c55f0eb6342c84e4b29859e2a7c5948ba39a162e8a3e8c99313b20ce454b8aad0fa12ca64c989d901b60b3c54f83390f8629e4685875111ee2c741b0823704822a5c3668fb30f1226743a18de916d50ca61f583e5065224f2410c0fb020e45f23acc75922d11f0e4c989d91652283c19c82cf153e20844bd810b01fe043c4ce88cb071e27d47988275069e2a143e1824d1a8e0a841848a4b1a161d444768e6315de3fd465c8aa09feb2a8c56b8bac9cc7129447a88a711d620dc3b085a3219e47b40d185d28f87264c4ec80db153e2a5c66388f7163a0d8411b824113760c943e14b29932627648fa810f01fe232c59489f51ab309d4658468d85ce06f4731868c86670f941f5833312790b3e16789f51653264c8f142cf859e28164bd882193260e4c4ec42cf94960b3c1e68aa30782283c3b0899313b20ce44a88a3301320ebc3858a63129e208432a875111d620dc59b839905ea07446ac879c9043425c4ce899313b20b3c1e08a0f0672254451980610792413419791f30e162ca414f8beb053a0e040b680db00720d84465882d01fe2bcc63f8a78859f254418c82cf15450c661978d4b18aa41347fa8a04859f47cc5258667212e2674197899313b21d4447588f711da23d441b8b3710362b4c4538c7f14f23cc454285a3094e0b3c79e8a0e859f264c4ec91f30e16298c4a783390ec2366417a8e3f0fca021466088d7104226ec3788319048219dc15582cea12f0cbc10491f71a96283c5518761212e1954216875111d62cdc81b8f93875e0f245fe879f150a167409e8f9d171e3e4a84bc32f12a247e44158beb053a47ec51983811a6a081c84b51fb865e40da8fcc32f12a2018451990369fcb199c7f251f7878240da8f9c99313b247cc8fac39312f547ce54b89510b8a25c6338832f12e13da602f8f68942f09d450b51f1865e1b04338872b026a2e748268d4b07d21c246688a3308aa34d407f8ccea3df132c2928500a3db0ce41cf51eb8eb2)) (q (ReplayFast.packedGroup 6 0x14118400f8aae461a002c087011e02340028b6500a2009c025800f088a08448d84005801e009c0288005128a1114025804d0a4e2d6a006c479097500161ac8027001e0014006804f11da2b4c0fc88c90b8e1112027c04f0ea107e610d891b00a20844025804d02da036c25f802706de023c04684e3161e153c4ac81f90f2646fc1ef83e484370e440134051804e086c217846f043e0e3c02789250ea223ac4768b3715de14ac0078005001a23940cf88e9126e10144a68abb0e9a3b7c65c8959001e003400288e9004e014402685210b3a2d3446281f9168a16e42408592843f003c0068005085e23a4472846f0ac2009c1c78925009e1d444768ad317122dac27080db0e760db45ae823708d5013e013838f124a013c0258655053a0a6c197825d043d11be002800d001e23242378027071e171e104804b001e0134835816c885f009c1188005001a003c2378111009601340b682091192086c2928945126e2394013836706da1d1c76f842f0ea223ac4768b3715de32e44ac8f61118a1e342bc878d168a16245f98e7088df003c222802688d7186c4a6442f8cce10ba10dc00f004e086c222c39122f1086e0138231001e0034002821b11d22394027804b009a05cc85381ef0412036c4648561088a1d4432a829b053a09741978cf4888b014402688ed11ea2b4c453887f1a3a174210dc21b004e08c61c78924843f253433189548437044485340418ada4272013c929001e00140068027118a0f347c2402784621d84222821f1252009c026804f07160e243a3892500a2012c1c9891b125a2514020816d02e613e43c64041875e003c002800d03de0844472878d0b463d1a013c445124a003c2358929009a013c222823107160e243a68747043e0ebc007800d000a23a449280411192351407a8211004d0106025804d041205b406d8c01004f1d8419c8931127601040078005001a23942378945097e168c5fe8917121e245458e883d15a621bc446836118420e6c6ce8b771b86086c61380270cfa4252237c793011a014402685210b820a3629f878c843f08c44ac8445124a11bc494804f009a171c3a5838b075e0f344ae89450eb60144027804b001e0014026800d181a1a2c0b6817301b61a344a48529126e23a425f8759192615a410f87510caa19843278950843f0ce43ad8931127623ac47b88ed106e2cdc8ef8b1d15de0e6417a821f0cfa303c3bf82c905191a360078005001a074c7a0906711911a2e0078005001a084410488e51e8223222e3cf75125111be4ac800f001a001423788e9046224a4028804f009a171c48d838907161d3464083af079a1484293895d0b3a23946648bef023d171e2228393124911be222892512520144007892d08d70e4c8bc4445925200146ff8f74846324a4047808d010e013c026823119a910be12e894c85170a2c1c5403f9326276401f8a8f140a2544108838f1b1a27d219ed1d507ca0cb449e42cf821e21aa132c75b207504fe1878708807f264c4ec91f5132627646f4803f0a9e0b3c54f8a63146204fc5508a4b1a1612943a888ed11ea23cc57788a710f22eec2ea87c3141e07bc51c89ba827f292c1678a9f007e153c2528669085a1d4447688f515a6229c2e7859d03e62a8c2d18a85125a04f409f8ff714f107ce3b383cd0f55070627b84fd02e906761e0834d074d047e2af8bba807f09944ce82cf007e2ab454b899313b2047c4a8875111d623b459b8b8903e629e40e0833d154206741c9838f06be25ec4fa861f0c322ffc10490d907fe1cd42178aa312423e4c2e38386833b0cf455081f314f209944ce8691033a1d9c591433d8382264c4ec82cf153e00fc556875111da2bbc5c48a970d3e0d7c62e41c193262764167803f155a1d444768aef171209944ce8a9703820e4c4bd82091a4626ec1208f04838307cc53c8265133a2a840e090d9154507060f98a79067a264c4ec82cf007e2ab43a888f310f223d4453885d11da2e244758b3718b609944ce8a97023e1e4c0ce844507fe31244908505097a1d142658a850b46143409281c113761f44507838f17d227d20e0c68b0d7e2c8a0cec265133a00fc54b811f059e2a7c2e286910d4626ec8ac8a3d16461d1c8b7876b00ea070c0e0842d041208040ce8c67185214b2222c2cf153e264c4ec8a631462253c30f8e1b0c2e090439a8a4b094a10fc38e8717013a0bc46a98ea51b6e2b1219ec1f314f2264c4ec82cf153e00fc556875111e621e447a885d11da2e244758b3704ca267454b811f14c625444a78463093e1a8438e871705e211142b1846f08d62a84120916f13762c8c35f8c4d067a283c86c8aa31b322b1404e843f1495111601f8a97059e2a7c3508aad0ea223cc43c849f0e3a1c5c178844503e629e447a88a710ba047c531894f0b9e17540e580a10fca235c37a85a3150a2c1c265850507fe10dc5254265859e00fc5568a97132627641328a790ea223b45698c7f149517363df85cd169509964c989d923ea264c4ec82cf153e00fc556811f152e099455091ef150a1d44479887911ea229c4758b3714c628c44a78a4b094a0e3c4fa880315461d9c3468d211759200e2528f0d219e168c2b285d3094e07c476291b90e351a36348878e84cb0b3c54f869f02ef159c676403f859e2a7c01f8aa102ee26741328a0f0eb6200a132c03f1542) (ReplayFast.packedGroup 6 0x184c18f838f13e229b449b896b152a0dfc555496b8ece2eb42e38a0f1ebe2f1a309cba716f6282c19c8eef133229d407a8bcb1522184c1f483af079a2a54896896a8c272d6c5ce827902c20a7414b8655046e184a5e5c38f13e22ede1978bb697930cbc5198061009e0a7c14e8beb070234d401c826914f223925dbca5907c60f245ad45399496018451943a194660fa218cc3cd06310ab619c80f701ea0394156853907412ec61c9897686ff23ac59b837f15022c7e5678a4695f31cf44768ad311ee2c741b0823715f12b3e57286e70cba108c75d8a8e86ff411c09e8a0b00a21d846bd8da1075e1674636837f071525ae53a8acf174e24a41a7835104fa24dc4728cf500be0a5c12b8751171a25aa567ca75071e27c4345827d041e01841c4883d027a1814540852b151a291c63e90dc92d72a344db86a3232919ce04c809686ef2c7c45e8c5f06ee191213fc27f0ce622ae68383848daf389407b8e128dab04448f742ff98b62b9470c40b387ca0bfc0ed80b3012d0e8e1948b7b04062902173c10d16e6005a158c32d17550656158819514210b6e00882b505ce431a0cac19505b50e3616286d685b7078416d89f7071e0e444ed8c9b12f90b6e0f083c11ab2005c5e489db072625f409a80ff12d634d46d241e186a60d5400b4195832a1a1416d81e1075a0d1c4ed819d1545078616d819508be001c45581e1071a06640ec91bd07460f921c6c58d022a1b520f0c8ab0d0a06744fb8007007600c4805845f237a06641a381d903c2276c1c6816d12f922ae342819d13ee2f5455c46d592423f54455419585b62edc5eb83a50daa00cc01c8acf08a606545e586da959f0b6c5db8bd7074a1b5408a8007033207845f48bb08dab0e9436a8acf0e9a248451385451bc12b3e1d38745159d2f5e5ea89db07822a8a5eac009000e0d1c8ae836b224e098436b4bcb94820b7a16dc2db0d0e2ede8df82dd8b1215e46f042db85ba1a1c36a834d07820b6c5db46d5883611f436a4bc9a2ba0d9a5dbc3c1069a2a943488bb7154e30b44818b2f0ea219548bb85050e9231125dbc10f023225f45dac39313b50b7616e89f697632ec408c89da976327dc087838d12f90b760048007071e276c1a3915d06d6449c16e86d685630ac45084005800a363219ec0050679172600285c8865300141944333800a0cca18cc005063125c6002897094f3001453c4ba3800a364a129c00504a522ae00288aa974300148a94b7b800a47525bcc00523312dde0028f4296cb00147bd48fb800a23ea49bc005126d2d6e002904c96730014814491f800a247a140c00505012cd60028c2a907b001441e4821800a2082598c00520c1024e00280928e8300143a04b2d800a2cd2582c00516092bf60028afc965300147bc4a71800a29c2536c00514d929960028a64963300147234a61800a2982345c0050d152c3e0028e5c95c700146e44a59800a296252ac00514a929060028a4087ef00141fb43fd800a0ff222dc00508b51176002845c87f700141fd49c9800a2722228c00508a128ce0028a329447001451143d9800a0f624f5c00513d5273e00289ce90bf001442f49bd800a26f256dc005189d24f6002893c812f001404b4acf944e378436a8d1516712ae61c789da956b00145d04a1f872225f2158c3c7143e1dcc55a89db068e2184158878d05b7120468a8de0856327dc5f88347078e2ae416d82b1000a0e441f0904d12f92ae655d86d6956b0f1c50f8aa3871e27da50fca1f15460b6c79e4aad872625f2551ca1f069a21841828cb09543320409e8b78953f261c7ec89f6952f169c6db85d0951f108c33086e71d5604945da8ea6950b192413e84448c6715b407a863306c220b45678f4e8c671ce439f8bf8827f18cc09f4a798c6647c2531c6331aed182e319860a861318cc184403fa02e00fa52ecd49007d292e8ed803e947b30dc01f4a319d2200fa499c933007d28763198ec0941f18cc6c14a058c66465a1f8c63307e127d6788803e93cb2f2c01f49d9988600fa02ac63300a926ee7d1803e933b18cc89d49939ed600fa4bdcc8f007d257674b803e92b32f6c01f495597ae00fa4a8cb31007d1ee63dc803e929f2f5401f494da0d200fa4a4cbc9007d2516791803e9277418c01f4937a0ae00fa498cb2d007d24a66ea803e924b3a0c01f491fa03e00fa48dd04f007d0a06140803e920333bc01f48e79e4e00fa465ce5f007d21ae806803e8c5718ac01f483da0aa00fa410cf71007d1f4678f803e8dbf1b7c01f4495892a00fa24bc497007d1f0e31990068eb3399c01f47098c663a12382cab5007d1c0e6bc803e8e032f7401f46fd9de600fa37dcefb007d1bde774803e8d1b336401f468b94ba00fa33ecd25007d19ce707803e8cdf35bc01f435d86ba00fa336cb7b007d19ae61e803e8ca7318401f427b84f600fa13bc277007d09fe13f803e8ca31bf401f464f8e0600fa326c701007d192e37b803e8c0f181c01f427d84fa00fa324c66f007d1816336803e8bff18cc47345c78c661c12141c633050511e6329803e88df194401f446b8c9a00fa222c64f007d10be325803e885b18cc55642318df600fa10fc649007d086e3198ae283f3181401f408f8bfe00fa046c6330e11021e319867280a318cc216404f957200fa026c66b007d012e1a389e4804f0cbc6974005804e))) (q (q (ReplayFast.packedGroup 6 0x39c3a888ed15de30b43538a91158219c41978f6911c902f652389f1152a25ac073875500a2198405e9047125a282c53a8751213a0ce42b4855711d623b441b8b3715de074417a8ee31c122e7433940bd948e19844f880e70eaa052c52d8a29128e2a040cd84230ea242745ef8a9111d623dc47685a90b5626f441b8c5b163a2bbc616869d0fd6000462f856d017a04bc4cc80c5018647dc1b08a0b05920e7a000c5a90cc21d444768aef1dc630b4358886310961a743f587d911ea217447b8b1d0b5623ac21189c9025e0004209843a9393316c2118e930a1e1bbc39f89c91a5125ae0738a5b1452251c092813d150225ac4598a470cc2108c5ef87510b5223ac47b88ed11ea316c7498b1d15de21742878c5f0dda1bbc616873f0d62218c694884b139328bc61248b38cb217cc459496b827a039c5238f1b1fca2574546494d97620e3c4f8896b1392273c4a68a8c939f039c4e489cf152209f46588cdd1415273e78d89f4939304f41e6891a92d72ec41c789f101ce26dc523866106322a4435389c915021d4447588ed15ca2bbc3bf8acd0e6a282c4b591aa9393039c8238a0b1a5a2b2c566496b84d60d348c7494d9e36257249dcdf9195d24ce30183fc925701340478932919708c43d4454b811e1d3a16cc9c914820b640c38ba289f731141bf44ed89f60da21bfc34906962392145c203137905a63a5847882c70d148a4415f84621e9a073ca9302be27545c3828b1c0a067c1bf897702c62a4419783eb07c634340ee8097016a05a41a580c906ca105c82c80e70711105e1c889f082d3057c4ea8b8705160dfc702819f02d2337c08e908d00ba2e44141864886ff057c4ea810d21d1058e0b182b993e20e444bb428b82be27541b3836d069642320b4cb3d11ca4234776416382be27548888ba518220d1422c89b7211a2a3406486a31326331c5c68f5c82bf2a4c1bf8163136e05a4229876b0af213341c7839313e225dc1458a8d04820ae438586630d46057c1ff82fd972a187a15cc9b7048215e43b58359128e28a452d8a91065e0c643c48b4705fa070454a86911332282c15c8c31115a22dc41b8b1d06c2036c0788e8f0b920fa41d78a330132144a15cc32f0c922f24525428b8516379c548428b91962f2c52386610e16057c20d8b1903362a545d68f6f141e1e220b4c169176107063b68f3d078231641f2831f160905a60b18a9306fe26dc0b481c119ce32bc20b847f08e62a341208ba7148e199c1ff8b19172e24dc345820f175507060b483ff136e1da414581f909e62a441c789f1126e09f46588a0b06720ae45468cf504821a8c30f88b7163a0d8406d84ed038224ec1a88b19174233e2276c74d09da05ac895868a857309f446584cf0dbd0a2e0b489b7174e0ffc14582b88337066c540428b85161da42a584f109ee180461c8b190e9d184e567906e8a970ffc5468241172d0ae63b484550572184c34886bb0a962a32309c7690f11066e3a88b1f11d505a60cd816885171984523419b936e066c1458ba689e7192419786b70c961caa145c4f309f2172430983e9156a04e4145816c8c27291c27c84ef0b1a266471189471452296c1d783cd078228cc54a8a0b013234d419c813506fa25343a786610c12239400c8513179a20e2289d18115bd13ce2778e230a0603fc08788e50c120702277c74d09d613cc0b5817500c20b3e51989ce82d71d345ad820f0792273a0b4c19b02d60ae41c789f10e16057c26784b7059e141c76e810f11ca05a40ad8b8e859f132c38584b7148e133c3a684ef0b920b3c4728169171e09d44a090bf02ca2bf414b42cf8cd22a0402f816d02722ad42df81f3152a1d444758acf0d1609f450c8035172105a603d88e5056228cc635415f89fe14140b480ff021e042c0af84b700f6239456082b114650ae68c9878882d726dc0cd8455198605ac3a4874d099e132c15c8451059e043c02f8a470a262e9c5488669150217240b681390b7e07cc54a875111d62b3c345827d01161c1c23c42b99522115420f8a8d0cc60e3c4f8827518d60f341e4870723861f42134cb5b02e505ae1ac84ff0a0a057c07f816b021e114420f82b904d20e3c55a89f107962b0220fc6cd049a37d215cc087128a2e9a0cdc7450ed2388c67384ff0a0a057c07f810f08a22e3c5d3416395260dfc30983250336388c5d882b90e861d1c3a2876b0eda339c36981630a0a13fc80480ff02d611446018beb049209dc317808682c70c9423f82e505d22bc41248ba101220c1c58a80ff07c21de40b1892a8573066c711878f1b7a1b4c67384cd0572095c12488e501fe3e8215ccba7099a1e3c36986911b7a0c943098a91083e312407f810f0572239220fca8d07fe152c13e829700be107a2a5c6630be62e5430b42b984ea0a6404382b38c0e07061a7874e83371da40cd82b9033a2e9a0cdc6bf0ed22c8c3c7845f0c260c945058339071e0e4c4f8897712d60acc51a8a33079601840cd90990382459c2a5829f1a1e0a5a2a5c23704ae0d8447280db06a2152a159c32516b6083c15982e105ca095c65f4bcb80a224b24b5c61315222b1c476896b155625624b5cac711da184c67a87508c271b246b2916d0f1505160a281e703b60f9a1d4c93d07510dfe1c9837e85fb0cd419c8a0b0eda0f041d38c59000a3cf417e8b0486ff2a4c4bb8bcb1522) (ReplayFast.packedGroup 6 0x299c32e8e431b6a2cfc48b8913163a21dc32282711022213435982cb06c203c4070908a857339843388a790d8209345d0862684eb1234247827514be196410e88bd1222105c5338393071e25bc4f4832f063229bc3cd8b7b057109d613a8a67082f197410e8ae506b723ac55542b98ec2280a13ac67107260e3c4b789e9065e0c6450b8a6f1ed2227453c9185122621dc10e8661147d0876245848f0c7d069e24d85630ba9010619581fc800301044cc800112ee0e4453689f0800301044cc8eef064a0002097c0610741010613a82b900020c940208a8d04b2348c073cb5b04f231bc5ce404184ea039c000832508760104548875111da2bbc3f7875b16f6282a020ca47057209d421d8001064a039c52d8a29128e0c6454a87550ea223ac47b88ed106e2b9458e8b8915de010453a812f13aa1e04616855b1a6e153c2b7886306fe17cc5e5835b1f822a041ff8615067646ac1b08a2d01b6069c10e850723da172451c8a0a86ff14e4027435b84ea0ae421d80e70ea223b4577800114b6291c0208a75025e275469b8b890eaa251c2f98baf17960d6c11e8a2d150101063aa8040857309d400080e713e20e3c4ea8e5501b604440868a7506fe15b47068a8d20e2291a13ac977082e25dc0008393222227520b8c0a91de904be16291a4817b076c669401186a24082000c17104ea02f4097800113aa0d141c480c9002219248468afa817b02f415c4275825e02f44bb827d082d04be0b880db025e29d407389b704ea2a34356865909f623b45698b891fd2291a27dc2751fe22a3213ac00113aa00441978171235e2aec016837e82e302f44bb800113aa09d44cc87eb01ce00044ea812f14ea15b44db823704ba2a343568171120618742028a4684eb0db45fb908c825f04bc07389b70d5a2a343488011000227543388c1509f504be00880bd12ee04bc13a832f0ce2285c20b4275825e004400089d5151a09d454a88a911cb092c13b864915f522a668c80e684eb04bc00089d5017a25dc12587fb115209d420b48a980220cbc05e8977052e059c6a584168ff70d24125836889f7004400089d504ba19c4454874b09f504be00089d522ca04bc54680bd12ee00044ea8391238a27c2097c00113aa02f44bb812f12062d843fd82370fd71fac1b447fb800227545b280e70ff60ffc282854f08763aba3fdc43b0c3d0046008823701ce00044ea8a91136e1a9c12e8a8d0cc6314c339c7352029004600880e70002275454889b70d4e02f44bb86730ff60e444f888e5115229d42b688830e6e4272472c6550cba09f44bd80af146522a68b283688ff700044ea80bd0fd625da339c0110002275405e89771c0a19cc3f5c345082d19ce000836913a90046008800113aa42345c140c58eb6314205ec0e7000227544db80c5021204444cc8a750ada02f43398a910d631a9c47f87848ce700044ea80c5021a03f44728673151a180c83f81110ce22e1205ec00113aa031408680fd11ca19cc54680bd0d622a4413b892a8d6300044ea80c501ce044453a8109133215b44db86a70f0a240c5978d2d148d19ce07389b70d5a00044ea80c5022229d408489990ada036c523840509d22ee40b840c5936e039c0628a8d0d5a19ca062c00113aa02f406289b701ce09741b4874b0e8e0d1c1a4837f1416017c52386b10c5a0a7c50e87d915221bdc4de47d98eb634f481d46b181ce1d6c4db86050ce22a4447f903a8ce719cc000812f13a919ce21d8cea8947083c895443b8cce291a164c05f160107f659683e3041e27aa0cec32f16f505c63c280e6825f039c3bf875b2002282a05ec00113aa02f44cc902716e6423205ec00113aa03144f880e7152a1d544db812f017a291c7f28a8d04ba2d9c5e1836914161d2c1bf83b300be05c42958c450c0a19c45998a90817b2a040738755017904be073800113aa2a543aa80c513e21424097878111fa240c597819d03fa0b247e58a4708761d443338a8d04ba023c5c2443b8a4a40b2164c9b701ce00044ea8a5b1452251c19a834714160ecc25188a883fb039c00089d5152a1d54097909e833b039c00089d5152a1d54097878112062cbc63a8a46825f039c2a7856d0daa29d2062c00113aa0d1407380c5026a04e409781fd0ea61d6c3aa8a0b152a0f048c78d33033907f600089d5018a04d41a2908f01ce04bc4cc80c5027a2a0400080bd13a904be00089d5018a04d48469026818b00044ea83451bda2a540628abf02c6266409783af078228cc50580990336039c00089d50eaa052c4db8a5b1452251c06d80fd0222239453a8217128a15b45de88fd12122cdc3fb879d0dde2b846db87fb03f904be00089d501ce0d146f68a95157e26643aa9175150204bc05ec0db022202f2097c00103362752062ca8d00022754062812f03370d145ce8d3516b628cc659816c825f00044ea865901ce26dc35681090222266453a856d19d903160008bc481870d144c94001936e039c1c789f11762253454a896b00022a345e088b31212246c58e8be91466282c69a80db1efd00064db838f1762253400040bd992e29d2000c60d13e22a544b580c3000202f4410400193e20d44523896b01ce1d540a58a5b1452251c04482030796242c3458a810cc22f7c84e859d000207b42b681851331030e523860d13e22a544b58821017a0f2c4b588210cc2)) (q (ReplayFast.packedGroup 6 0x12bc2bf85e48597054433390dd09f6273415c848d0916122447588f518b62cdc42e850b230a10dc25e84ff14dd054613182b9091a122c291852914ae25bc51f8f1b0cb6297c0a890dd11d6316c59b8511230a04a453789f513d10546333848d09161224165841710ae230421e888d02a1196e27d89cd0916122432d86610596215c21e867104ba014c60d465b85721234245808f0d1a29bc8c28915111a14440948a8513d1098e246848b14ce239c52b87eb1216098c294875112de3c6c4758c5b05961444094895d13d1098e15c8a670fd621344e6826314de22a432d918484c7299c4738a570fd621344e6848d091612241318a3f0ea223ac47a8c5b10ba142c21b84bd09ff0ffc27f426394ce239c4858a570fd621344e6826305962362131ca67057229ac24784890e2e373434886a7062226bc13182e105d20c243d789eb042602ac000490b94be0ae45358a670d3e1fac24784890e2e41b446d48e78a462c6c0288a670fd621344e688a911ce29ba27fc50309fe0464082857f0ae6227438083491461239e42689cd0a46242c4b7839111ce27a2485c211022217a400081750afe4582454c2b914d6112422384410106020403e848d091e12243aa8e430d221a9c34f89af1296023c131862f08362cf45ec889c909b13ec51f47eb8cd228fa227c5e9016a179215cc44f04ea27344548a67057221343f548a9922e22a43b4890a925716143c848a9922e221c45442b9922e0ae45378ad7168a16d469c88a8922f245c4b7844f04ea27345c38449088e1104041808100fa1224495889d167a2fdc5298e11177e42043f5492b889e245c4b78275139a096c5d2839113d1245e2278275139a2e1c5b9859111391fae2278aab0ea2299c2278449088e1104041808100fa1faa489c91714cd1fae32a86591716252a32dd045147d0ae615c8a3e8597123424582ca8573113c52b866120de123462d8ae5057240fa227c44f14de1d9c51f87eb20061e2c3c686910af21c0435b865a8fd7112403e80830882111c0408a3f14a618744a5844f14de1d9c3f5878a8c3b122c244861c8fd71a443dc865b8cb6299a227ca3f1226113c3f584fb06ca2732227c4fb139a123c1a2834713d2280c22790dc922f2bd41088205042625bc4de839107c628cc4f447eb947e244c333823721ba23ac4768b3717121fac6da87351efa1862426c8eb109a2cdc34887eb0f15244e22484470882020c040807d129628fc27d89cd04ba253c52e8a670d2213ec4e6848d091e12243348e430ec22d9c5014703929e023c55d8b5d0c0a2e1c22c834b1f521174381490b8ed61c042c2910c91531e3480185750e0121de2c0878c909b112422384410106020403e848d091e23ac4798b3710f21e6c6fd87610cc6280c8d6894a8caf195c5ca41d783e2075a17ac76105e907463b081d0903b011c84547ef88a63f122f6c20923c902f60ee80bc8563083c15845c58b022fb2295c5c50a5514be2e2852e842b171410a45978b8a165a2c9c5c50b2514b62e2852c8973171425c44b78b8a12da2e0c5c50b8116fe2e285be800317b400045e78bce00022f5c5eb000117a62f480008bcb179400045ef8bde0002109c2130001081610280008b6316c400045778aee00022bac575000115ce2b980008423084400045238a460002293c527000117762ee80008bc3178400045df8bbe00022f1c5e3000112d625a80008bb7176c00045b78b6e00022d9c5b3000116d62da8000895f12bc000457f8afe00022c2c5850001160e2c180008b0f161c00045d78bae0002294c529000116062c08000841b083400047eb891a123c3a987670f3629ba380c0150026002c44e4539998a1c5a27dc4fb00020e4c4b78c1d135e14e43348275091612243f587510d221a8c47a8a5f10ba181421b83ff0e011fae32d85388d67096452e453994ce09d435944fb84ea13ec29c8a670d670cbc1c9896f071e0dfc4f44539891a1224334865b0ea21a4447588f5166e229c8c28db50b9e1d4c5e944fb8916122427d83ff0a72299c334856e8a7329bc13a86b30cce14e452f46b389f60ffc24584890add14e60478a3d071e27a227dca6f04ea13ec529853914be18140478c450c5a1c041268691113a196c533868d046230ec3618f1b2086004a32dc669179e37ea29cca6f091a123c24486670a72299c3a888f511e6229c43c85cf0e2e153c348869f178e29aa29cca6f07260e3c29c89e889f7122c24484fb14be187633384050adf10dc42e88f50ea114e618c896e89f709d4302808f09f629ac37d853914ce236c2adc669179913ee13a84fb114a2cbc696838f14ce28f44f44539811e123c24486fb0c4e299c34886690e2d13ee2af8e008877123c24584890be6196c2028ea0882f17cc32d821c8597316c572850b05731cec10e4275857229bc13a873b07260e3c4b789e906320f345338a3f0cba1234247848b155623ac62d8ae5207e191452b826b027a0e2a15cc2750be6297c2fd873507260e3c4b789e9057229ac8c2890f12262bbc43b82cb14ce19c41978f69142e227409a877f173a1a445ad873307d228cc25a89708597020c03e848d091e122c244865d1c862cfc32286a704e20c5c407881c85730e3c4f4839312de09d42f98a5f0bf61cd439e85f114361124220808312721234247848b09121dec53689910572) (q (ReplayFast.packedGroup 6 0x27141da86550c0a19c43a8848d11d50ed62208743076903be220874301de1d4432a83b58832189a077c44112562b5c11c825f049a114418087530e8a1d1c3a188eb166e10e406d80ef01ea1254313847f08f611cc1da84491f72257c53281c2892b18143388495154636841c7859d21ca259409b8a04887323b4569844104722b5c3b687530e8e1d0c27d873f06720cdc27283ff0c4e18143388289142210e41c244fb847208dc60488f6892b18141448389070a04d41d78b3312f9124612e8238891f084c519444184721dac220825d1b09110611c876b0ed21b340098441071e434220cc47b0f2108e664382390ed61d0c6c286290c0a321c11c876b0ed235743a18d850c5e2b5c31486550ea223ac20c876d138a1d4c3a38671091b2cdc4e589db0f860ebc1d989c318d60e1c56784510282274a11cc76b0ed208e42208489871e3602220c3931a9e111c21dc20f000908e618087430d9a1f14317847308f60e4c11c83b508923c747d9895e876b036c1c78d0918ee110211cc76d076a0cdc11c43b58e861f14366862f08e60e4c1c7848908322b5c3a987470892398452e897d15562ccc47583af159e31ac1c389750282114211cc7430d9a18bc1c7843b0c5219541ff830115ae1db43a989e113c627b44d38e6114ba27dc5558b330dce23ac47b88ed076a2b9458e8ad306c23894272823f04722074898448b889227b2244c9e712da112615884478e8e0b3a220c98701ea27b221dc7430d9a1f14432441f9752274220bc3b316650f663b587690e8a00e400585890a090c063a383d906022aec4e5430186020f663b4876b195e1d9c3a28743082e189c3168c450d9a1b043c38ccd04ba004c28283f91b0a125420f83d88237067c08d44178ed21dac65787450e86181433884170c5e1b343c38013002a002c282841f190a36141ecc11b033e0f6220bc6710c0a097c12682890526097420b814b083e162421d8dda882f2b5c3b484170b020b74037905c882f1da43b58caf0e8a1d1c282841711a611044b144178caa0e4c20b444181920e247d844178c0a1da43b58caf0e86105c317825f049a0a24149843b8ce218141ec819f0ed21dac6578ad70e8a1d1c1ac843b0a0a107c08d80c9071e0e244b2443b8ed21d4c16e83e308730ebc599441f8ed21dac6578ad70e8a454428285290a4a03fc84988d0882f2b5c3b587690c1a1b346b187871a9e1b9c8a885290a4a2c8468043d98ed21dac6578745092214143a183d9226e1b3420f862f0072232407f839312bd0f663b4876b195e1d14248850502161d0c1ec862f0d9a0e4c6a743d982060454085824d0726237a180c7690ed632bc3a283010a0a162461a43018e861da43b58caf060218bc20b824d07b1105e07f82ca87b31d0c3b4876b195e0c043178039117d0c063b4876b0d9a30d2165c39312d902be12e89eb079e0f348ee80af05060d243fd8603182a18b45c2847d09ea2e6c3a742638eb646ca117c9eb065a0f3c1e686550cc21974894825d23ba02bc14f8a4d050602c41a487fb0c061cc43168b850f46472a0abc55f0ef6055c1e683c71cb608bc84e41578586055c1e6826302ae12fc1a28abb085a1d444768ad321ea329a0abcaaf02ad0b0e19783e285731ba4189871a84eb2d141f183e5065e0c7c56d8a0f0f5d098e04184d913de3d4413189f90ece301a131c157045f19844f341579ea2261c3a888ed15de2ef44f08347157627cc2b081510f0a036c3568e55134d020e1a28ded01060f8c55a81e90b3105462af887d0ea1020e19788e08103081404b407d947e112403e80830882111c040815114a608bc21d894b0cc209d44e6848f0916122412e815714ce4064197826b235e191402990ed118108be1178a5f02a2294c30e8a3e845f28fc27d89cd02a2023c11789e9072225bc302825d170a055c7b4832f14cd08be51f84fb08b2273210ec25d1785055e334821c82a3122c244815714be28fc27d8667139a1d440a888f507fe37aa0abc22f02ae054451f86550cc2023c6514151857229ac0a8848d091612243a888eb11ea316c45385cf0a9e159c4c881170a0a12f4265850b14ad055e245848907fe106c51f815714de0b0c2b78a3f0cd21984533826310d50b0e1a582c282af054451f841b07fe0ae4535848d091e122c24487551f222d4c48a856710ba229c4c884391b8e045c0ab896f04ba2f0c1b482c386922272131c4cb1462023c49d422f909a27320a8c15114be08bc3338a3e845f244c15c8a6b02a2297c24784890d3e2f3c38b415182a2299c3f58a3f109a273412e821d891e122c244875111d623d44798ae510ba21e470a8437193a1c5a0a8ca3f02a208bc338821c845f148c294851514ae196c4b7421d89f6273412e848f091612245878119022204147e6889d04d608bc13b862d0cc219141ff8e9f086d05461318151082e087451f84fb139a0b0c38084cd0ae617a42f28b770a02059c33891af0e4e3052161c21d04c628fc27d89cd05720b0c537918512222cbc3a8865504ba22c2161c6010d6a13ec4e686f90ede1ebc34786710e5630548078af706020f6415e421d94be0b0c51f86590be6087457288eb21b90b0e51f8a5f02a2098c20b8449088e1104041808100fa0b2c43982c309ff132c72542c384c6054420b82b914d6153c2b987011c2e29bc1619184882f) (ReplayFast.packedGroup 6 0xcbc192899f13061a8c38e84a5131d1c3e3a888f5114e23ac59b8b2f0eaa3fbc2af870f0d5a2dc4602489989ca22624b8cfc100b1252613e8cb0928f194413d893092730d2c69f419186aa0ea40c88096922724f41f348f9811e11aa460c17113be0e3c53689fa8c23199c84e421b871e277c0b8cfbd1182086c554817116ce30445f480c91ec9086e460834521de23e422c8ba5170e29fc66f8c110c22033c064899311fe1d3c4ce821b0f1e11544a348ff92e225aa0b8c9a3142a1d6c46088ff154e05c4489491f946632d453849139182116452889c1153a199c7c088f914fd23fe3ad88c108b2314c54e48f9967a2e1c7b28eed118923064fd90ef07222602454cab5065a061c1d4486784f62f8a190c6af0d360c823e0c667080a185c7f4861f1c361cec2fb802301c613843e085590ad6124237ec64904fa1bf233fcad31712138427484c1098603cc26e832184761f1214dcad3171238e20b1c25d0012017c7b4816305360c84141419b81fa04d40cd42cf8cfe0b3a3f9c5810f1119fe1a7835111890b5e410813512910226044886714fa03bc3c690030f161aec3f985450a7e0f2453d86910dee197416b8f5507c6281c1888a630f5e29fc3b084591b2a0ecc4f642d78112219c53e80ef0f1a1e2c35d88c120061fcc33f83dd12e60f2437b82d711f20fac0ee82150116171c47f8bad115123fe22c83de91f3219c53e82d7140e0ebc1e48a7b011203bc3c586910dee1974188894f1b2e29fa433c3c914f61bdc0448913136609745b38a0711fe0992362c6a70d891bde044808f04ba18144aa8b8500760db233fc57d0f190f7677f8b7321e223a21e4c089079219fc53f83dd015f19c419780af07d10f7604483dd13da19c480c832f127209747b48b5b178609cc47443dd811219fc53f83cd065e0fa41ee80ad235d0f7633f8a7f065e0f341f483dd068a3dbc04b40bd94b23cf405e89bc8cff02242f18a7d07921e4c12e867120320cbc37b86910cfd1bde314872b061a334233fcc2d12062cbc63a8a4287930f244b98089009a09744488bc304ee23a41978f68879302241c8845913d90e960af86f70b7d022648989b314ee0e941e480890cfe25cc197886703fa29fa433cfe5148519fe1c889ed068a25ec52183cd1fca29fa044c3a514fa19fc86f83a507921924197886707d60f8c0458089015a02d416b891f0e6208c41ef47cd88ca1f3233fc70b0cfd23062ba85850fe522a61c889ec90cf0fac8b983e30e03077410a43c99486437c1e4467f90ce1da43b588a912561fca1e4c3c90a1f24e44f644c78aea14bc68243c9879229cc02883a5174a30445db88f90a5e421406480cf0a390f2653b86590be6244c4d9893f08460f241a2897714fe37b41e681251ca609ac8d58e6b1176230445e8b89111a4294287859d098a131c0f987ab0f5e29f43b986e10d5a281c5738617047619fc38049918b0a1e224bbc3c9214623e61d287c394b2123c4b545c58486102430d43a58f86281c4bb83a513d90f163b685c4874b07641e28ab516f624e216bc91314fa1db483e81b50f1907661a383e307ca2ad447c81d90eea0e945b38b8705ad25de3e18a0707823cf41f280bd15691f0e3e18976931b0f444f58ab504260faa4bbc96b079225c65198213000925be0bd817d0f8925ae1f183e5040a2ad23e1d0df0f85253e1e88ab48f871f0c4ca894d92e60e4453689ec8f8725cc0fa819f14f629dc3318913136624fc510875111d623b447a88f3166e2bbc453887904ca29f43e18a7f15ae474c5a290030db2251e22f85928f872ac43518d991b6212c430e83150f860aac2f249458c5e1d2c55d493b85d20b84054886b83ba21aa489d1110793244c4f643278c3217c44264171864e095452c8cc1170628cc1e4817092730e444b9491782ce0faa489c3911139242e1028213012d239e198879a91c303bc6f348a98d8e430a433ca7b0f161e3480186b710cd224e2b884fb1125227686f89729123023c12e860518ca2e1243ec39313a121ce25a80008bc703bc8bf43a1896a178c1d0486b860e025a194c32907c6084c49e45c58b8a1e323dcc0ef0f71219e2ba87f290cb04448598175209632aa431c8b11b1d214e42988d4909b0d143a7484b814e0a5a40ec84b0881016e722805a856f0adc35f82e0900715fc2b98d808fd72b7421c45138dc210ba03ec07d0a251b5e03e86d68fcb01f440145cd80fa17323eec07d1b4d1f3603e8d8a89bf01f426f469d80fa1a723e2c07d15a104c603e81308f8701f487b47bf80fa3a621dec07d07791ef603e8d1a8f6b01f46c347a380fa2b12380c07d1e291ba603e8e9a8d1b01f4724465b80fa38f230ec07d1ae1180e03e8dd68bcb01f45a5456f80fa263228ac07d1b5913ee03e87b489cb01f43de449580fa2242248c07d10cd123603e87e4875701f41d5448b80fa1f72042c07d0109112603e87cc888301f4431443980fa1efa20cc07d195108e603e8b0c81df12440778238876b257413e8c731e350c0613e89308473110411c8ad70ed61da43a987470e86004c00a8d5d1742189c302867105123784599838f075e0e1486840ef892208e412f824d08a21104495830115ae1d0c07789d1076a189c23f847307260e3c2458972876b18143388289083e290c53d8c7316c503be56b823904be1db43a9874701de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e1c16c83471cd239d41b642d986ce04441c8914a83c3021405183b303c226844c483471576266c333870f132a2cf48918b6683c3028c1d981e109b2325459e8e6922b5078605181e1075e335c1048085072225cc0e9897e85870e444bf41e181460ecc1618a1103c2028a161c6690ea223d445385a31d4a07bc05183af07c907861d781d8832b021405183b907760ecc1d78509138e248c4ee89c50eaa272c0ca8fbf13b619a450187510a9e159c2a9856311d623d44798985166e229c43c8e3f239a3b140f7898307ce187416c86a71349065604289dd0eaa028c1d785a30722258c19783e103de082478b898482470c7c5ad40d78722258a065cddf0f1502162d180a3075e0ecc06b839101961d4447a88a711d6316c091843311da2b4c59b83b907760b0c2d190770a1241ec3b6819d03c2173c31b808511aa18f453d81950f1e0b7433a86f11c7e1cdc3df849b237518f631b84bf09c2347c8dd41e1833a1db42a781e1133e158453d81950f1d078610483e1156a22a40c381e1037a00cc0df443392ce25f419783e703de3d2a091c0cb0ea223cc43c88f5114e0e4406b80a307720eec1d983af0b46048c4c186370956153c2e9871d03ee1a44219915912cd10ce34891590d2226243bc89a90d462834077878e860b09dc22d40cb819608dc1c880a3076618f4112c36d16ce0d94406896681970e4406b80a307660ebc2d1838f06ea0c1440c887b114218f411284331eaa400406589ce844b12fc38982c30eda0d1c7aa8b6720020e9c11280db019600e46e990db10fd0b0e1618a108e27183c2b085d10b9e138c38a871301b606a416a90011bed18f605183b307220e3c31e89c4860b19542d18c5b166e309c286851108661cdc2108e3f0dc211bc182863d89ae19a44e543058eda0d1c7aa8b6720020e9c12a824b04b6032c22e83048c6f26642e84571811e18a2091c5a311d6316c83b850920f623d44538b370ae235a48dd8ccb0246119e3728ec51aae119c2e785650f7915c62d188eb18b641dc284907b11e621e447a88a7166e1f943de8ea488cb173c2e981f70ae1035e1c880d686e72cdc62d85a30e7618dc28540d78a12028c1d983af08ca0dcc4758751071e195432c80d686e70dcc05185a318b60dd461340d781ae28445c58a0c81af135c1a38abb01ad18de39a863d1c7d119605185a31556197447584651fc10dce1c7837288cb0de4856437381460ecc28483af0b460dcc30686590ea223ac219846501ae135e4ce896288cb2b9447883791fc1035e3b683471eaa0e9c305874f01ae135c4e48b2906d510ce4e28a0712ce044459e89b686e70dcc4e28a0712ce2d7c506437386e6258c4e5819d1f56276a1b9c3470eda2d9c8008b8704ba2cc453b40a3814610cc1c8838f06e61d84232875111d62cdc4d789e91399119633089cb0cb211942168979033a2832232c25d16ce23ba1b9c0a308660e441c78bfd122241145978751139627a44e740a3935e0e4425f84330b4614244f8887b114223ac3a88aab0cc21964232890f122a223483d8c271d460dcc31b901110de1d843af860f0ac213842e785d101461f32232c4bf0b463d845fe87a10c1e1d7c3ae86ef0c7215847138e7d111613842e880db014611945ae894a93e326bc1c884bf0866168c2848c5b166e3ccc83d9077184e3a8c7b087a1025a183c37786390ac21d4447688f515a6229c27085cf0ba2028c23287be935f10cc1c8838f12c61c0c4758b371ec230cc4e2899d833a276a381c7510cc2272a219c38f13e21364219870313ba272c4ce88eb0ea2437433489d70f72276a4cec38f0866272c1c88963166e3d844e2819d13b619a44fa87508e07168c664855f1d6a272a219c391086626bc21987610ea6142478d89f1097e0e442d187930e06183c2b0899d19ea1d444768ad309c642f455b499d865e0fac1f1878d0f1607bc36485d1036a39fc45144338a123c6c4f884bf071e0e442d1879317fa3ccc487891510f62284475888d0ea2309c751837310de2814219899c940b12fc75a8fad082126762af8561149e268486e899c88671c0c67a832f07d607bc2e985d1086615844b68eef131d26be3aa876112fe2dcc4d7460fa2f6257c88489668823138c27085cf0c1e119420849f1871e27544e889f1139627d43a890dd0caa19a44eb89db011e311419788d304ee093432949f5871e0e444b18923138e168c47588f511e6316c59b88a710f23d845f08bfd0f4227144ee87530e6e067428689db025a280c33484a50fca3a94375854f0f7a1e3c4c18d5093e30e3c4f889dd0722258c07f84cf1396281428289f508fa10543c789d70ea63fec86e4a058a9e16242bc8a03002613cc4ed4a038cd22f9c86749f59bb61e324f8c38f0722258c2d1850906de33244878aef01fe133c0038cb7185a2c944c286910a9e082428281bd03862bfc85c847f1a6a1acc03c49d593aa0e444f4cb3d113927561c889cd12222cbc3a889cf970e22744e48b5d06da096c4638667117d27367b089b7113a27260888119170e237a4dbd00121a526be8578b67142526764bf8a9b13ba04245ae49998146173a4c5c21107d1260e2d190a0923b041408c845089431d843a888eb166e2ff43cf85a10f3a366447a885d123a262c5998db10dca432c58384a11d2a263a4bbc8ff0ea223cc43c83e30622) (ReplayFast.packedGroup 6 0xf82113c4bb007e2f2c468845b08ba22fc2df8281024a11b41148319079a37b42e391a2842f12ec01f8bcb10562d6c1348f07024a2ad45f5829d117e23441358280839b23dc4768b1d17122ebc8da8c0f13ad05ae32b8f36807b039c1448293007e128c01e816b039a097c01c8035010e11b418c813d14fe29cc8518211131605d451983a1175507360738289052600fc474822704920934631808714e60c6453f90a30422262c5198a6d096a0dd4158416b807e0d4409a8c73071637b453983af078229fc50390a30ec21f0c5998a7a807b128c01f805101ce0a24149892d097600f40b581cd08b623141e6838b0272073e1e683190b320fa42df8210839b00fc028892d09760bfc32a80e7042e0924126824b010e1c2c18c895b1476270454e89df039e28540e688c11345073e07382891961073601f85f30846039c11b836f0672073c41288ad06c22ebc6188fc101b60384201869b08da1f1409281cc839f0ce42f98423106e2b945fa863f05f209c4409883f119e1bcc3b182ab073247b40e783be85ff039c01f88d11516093418c808682d700f425d803f00a224b4251865501ce08dc0b58943144a234484189d3042e092412689b5010e2a0c2f9819d14da28244cb83390ec20bfc3a888eb11ee23b447a8837166e2c745c488a705ea307c1b08baf18623f0407084030d3626ac56e84a708710bfe29482fe82d71e4c25d803f00a224b40738289052605ac10885290a1a3c1c08582ff08b6170c2778017151e0d6a277c211131621cc51942ff8422039c149803f04920934043898b146612d467185ee82d7428c01f403d807e014449684a301ce096c12f8039010e11b418c850d007a274c85189de807b00fc028812501ce097c0438319007224b401e8a8b05fe05ac2e490b285ff00fc18c80e704be2a742f9842304ae270451d870b006a0064149865502960fa41d78a330782026450c8a1509320ce40e683d905fe1d8c155869b0732460c56c883a85ff108c22084950fae233402c843d10ae0bfc74982f90de50f6620186af1b1107363b284c51f1500f601f80e704be021c12b8039007a0064028892d0526195411b814b21461d444a18a83136a23ac47b88ed0be622cc59b8b1d171207345d78c31033a0f6420186910d3628243c483390ec2477c2778361018242cc4d585c919321e7a286c2110a5205d2251c0e7148612ec28688bf04be128a286c0e7049a128a25dc13501fe11b2251c03f176e021a134cb9d04d111b65ce8b5b02d910ee14283e886ff039c143806114660e2a1bec65d06f90dd603d848306e90df63738b330ea21cd459542d78cba184a167c751066235f2073c0e700090a5681288c481cf048c07342818846198417f906e8453014449680ff02cb234445f90a31189057629f85be828715b46a6403f84fa24dc1bf8143052e194c073805f00c21a2c519874b0e9a0d441a7891b118e117445f845b08a2049409c813d02ba059468084bb012e414c86e803f11d223ac47682cf0b86101425f8c5b15a6138481a850c828724dc0a18061052a249434541438876050a103c751171a356a0a1c2370d1628cc3a5874d068a0d441a7891b174204e409e8097007e050a0adc23701b600e41b088d28287246c09e8125107a195416b893706fe0fa481b821102b6172428181430ea223ac47688f511e6316c59b8ad31712229c43c83f5040e38bc4d14207840e24fc4ca8a430fca29ca103d03513a6265c5228c7f1505050e52681430ea223b456988eb166e09f44a489371422081c543828112f61a2c1c483af079a018409a8aa7052e1d846be91170f3a276c37083390fa217c41148b1107fa12fc01c8a7b0a52128a140ca4d02861d444768ad3040e3c6c4ae8a99150e24dc13e88f7163a0cd43a6834506a20d3c4ed80170032017c14b8237007200d41b0828114f642cc2e483e906fa05b2140cb8915a6254c25f84051df20394270899f0a9e137c10681c2840f09f4631813d18e611b41a2834f12522e741408a7b13b6005c54c8aa1040e149c63f899e88db318c09e828120b5050e67a866112ba0b5c1808821125225ec78d8061061e050a234c46d08d210da1fdc4cf07f514362a785e6882309ac32a86e10c7623e21bac453095e17ac0f585c286e7160c294810b162a17a464881bc85bb0b741b8c39112bd0b761c7898516e62e1c464853b20550b66191864904f60a620f0c6370f7a17420cacb37032a109c71f884f0eba12520cac79716220dcc28640a3871e024e0ca808501460eec1d985a303c20b6416e84bf07220dc41ba8c271112316c45088eb0ea2024c56987550abe21bc31b85d10ffa1042049ca130126268216ec2d9032a078405183b305ba0e4428842dd8aa6262416e89948aa74304500451192e6259c64a895e8a1b19e4213843390a2110216cc2d903290b761a38c9a85b3021405183b3075e0b640e981d914250b661c880a306ea0dc40f0808507720eec1d982dd05b229f216ec5a30eaa159c16e88a11146229462d8b3715de2cbc2888f910efa1d4433b870d0c72109c42986f085bb159c3aa85a30c6e173c16e8c5b166e36cc83b850d0a223e4422484c51ad221c42338639095a1d442348d3085bb23f459241e183c2074c4ea41e183c2021405183af0b4627542b08a03154a0dd46138cd718b607bc6d142d9967a)) (q (ReplayFast.packedGroup 6 0x26425045a580fa0a4c19285a48c7321443ee4635802241640b8c98102e20e4c4ef4537872625d226bc4d71389104e1f7881d0825131662d84c5162214dc81f46238a462c6a310c69b0d5e12522e2c6670b89184e4b2907313c114d629b85350b9d17b62d08e8c89c3154427045e789c2130c26087c485f70bec883427185ee09c22e4c6af0d362b4c33384051bfa19fa2e1c761073646044b745598982156427041af880a13a444288810fee2b646ba8c83048608ec35782cd12de06ba05bc0b7097116fe1a5845c8b3323dc4768b1d1712350a2b1c3930aa70e3c4b6854b8022279a288c2cb139512a618a8c2e878b198c1e2447f9302028c4ba43c9879227441c7839313da2edc4b940a58dce109442a885108fe306438c80a5093e12341dd86e888ff1a5c354842b1d1a110223ec6a90e2d0dce53980a313d9040e081894d0022437c20f410382060dcc23e8a6d1a1111f62c68bff0bda08240858011037a2bfc69a816d00be01e423f847d0a0a1d145914373820643642c684a906e6277c4ed806f12c600445ff85079386024e04989d288771414288850686e710ec1b944a98b1a357c08b84a88a8f09ec14b447d8b1a11f42428a270a0e17b428844a98b1a020c3c89031168d0f16120861e86e7045c2828921099e2ca4585414f89521c72081c58d033e083443b83c506e61d143b4876b02060054009800b11f6045c8198393029d040e2c687911912289c24285eb020632440df45139b3a1f12288c4cb0a5913be3d387a907a216fa1dfc32d12790cf63a181f90f16400c36c412382460cf2134c3b3225901f603e89a704d201f44d3839112c22dcc88f836d06ca04341df44bb8ace2412251c5810ed21e32236c4cb0a461402223c6990efa1aac248443b822e47841b68bf717410f2e2828a2714d20daa1dfc34922250dfe34886230c42144c38b43758cce1d4469388ec85271c641ba871684d30e3c4d241cf8f361e741dd85ac810703bc3c6407d91fe073c4e083cd00fa020c4d241cf839e04944d683bf04d201f44d2837f223e23ac0a08c5b20f1073e0e783450525073e3c9826909b20e1c1c483cb087626d4008827d0a5e01440e7443b935a428c13e443181de152a1d0c3e507420f8a1dfcba5052502ce05983e2874308144de4381868a0dbc0ab8f6f01010dfe3a8866708b226e2134c07d04d10dd605287a286b70d3c620433992f644e41c2431b956a020218cc76f1e150bfe2f986e71d66185c218871685f318fc32182f904e109a64d9826913490a5626584cf068a2ca41b481110fc22cc2134cb8704d23042149c07d13490a462d0875f1a763f7c31b8a970f7901f61c9807c8503133c88f4269967a046446142299a2e1c02113c579187d01f6008896080d301a4033833f00f9015647080550b1212e2111c74d099e132c8db8386839f147428f85470b8102060e7808107d1085e12c884b1ca1073e10983e8839b3e94132419b83ea1fb465b4165819230420b0c2d712b9056e82289ca827b05f40bc85e4826b1cf439a839a825f07bc75240e79c4a137a01ec31b21210046073801105220dfc0b0812e8023039c01f8217044e004409e8c6318e60144236826907162e3c3a685210072149c1e6845b0b81004610b8227156a0a7432a803d01ce00441348125026a056c0cd81650072116c468875111d6316c81a81cf118905960cd803d02b600441348135042e089c55a829d0caa039c0ba820902ca097412f88d311a223243a88b691361059600881750412066c01e815b04d204d40928217044e2ad414e8655007e039c11b82290632059412d828113a6265c5418a4501ea10143a8819d0399066e10b8227156a0a74073824d007e021c18c824b007a056c0088269026a049432a8237044605d4104828113a62a2c4cb8a83148a03d40cd84050ea207040e642818502428c8584281939629444c790351cf626c2111c24b09b23bbc66d415b8022085c1138ab5053a039c01f821102b60934043831909de262c2e1853f146612d42f7415b81ce00441088175007209a409a803f007a08dc468815b118e3f3c45f415b807a039c01c8135024a085c1138ab509b200fc12e88d319b622fc8fb842313fe317c19c888f163a056a008c217050200441114281807a1364140852b0f850a06073824d0453085c1138ab5053a021c01f42238b92085c1138ab5053a00f426c803f01ce0a041148a33044508a612f82290a5612d4043428191a2085c1138ab5053a195401e803f0ea223ac62d8b370502049462f8423117d0a06468803f07160ebc1e683c1118a27fc6be8d7b0f86005a114c0351431088e295898a842f09e45ad80048337158409c8a890b4626c4740887b110a2b4c59b8b1d11da0d843a887390c7238fa09cc7551e4100f601e882b16b6088c10b813911d202ec0cd8351026a27442368ded01b603ec4ca828104520e2a140ca7f127e00fc0738237075e28cc1e08099140e0ce46078761104a2b1c5998837166e23b453d839b02fa05e43e18d7d0f3a0bd43a88635220610e2114c43b01cd04e601e882b0272039a10bc2231056039c10b8139807211b409c8ab5012e0a741c08c548447039c1118afd17d5089e1e58b02842f085c29484bb007e2f2c22e88d1044e0cbc1968a63002e111c5d68294844f085c294882b16b60a7413582270796) (ReplayFast.packedGroup 6 0x2bc40458091060e08541f3402b89360f6200cc711123225a402a8973020625f40e08967005605a42cd875111d623b459b8b8902c226043b08db11b320c044bc8019075e28cc63880990a2a122a00cc75111d62cdc180897911da2e24569827d123231ac4bd8e5306a2258c4b688df080a0dd400c80e716e9058602a8973020625f42cd875111ee2c7401581c112ce0f343d08a6d02c105a60b4863482c305844b14169820625f4388805512e62aac479887911ee2c744758b37165e197401581c112ce24644b487611b62366437382231af636842f68975075e468463588df02d217e46ab868b0e361aa418a8d5282d307044b3891900fa44444b185a502c3257c07a8c0e805707044b38711020625f402a8973123225a411b8ba512c6058432e8aab11d623dc47688f3165e2cdc3fb8ad310f218d46d88d990dce088c6bd85ed12ea0ebc8d08c6b11be05a403e8293064a1a442d283e120120ba44af81ef0056158407a8daa82d319742fc8d5722c61a2a0b0c237174a258c0e089670e22058482c898082c3166c3b0827d046e1d4447588f5166e21741808979048201f4192829700a6417a081c5e312f201544b9871103820cbc536896712be1584002905907c607bc4c083af14661d840568b5112da14bc027859d0b460dd40288975046e340c28f40558e22040c07783b502c225f4197867111c20c647dc805502d241748ee84f1163228aa0b0c711020625b469688f310f223d445388eb15ca2cbc33480ef0382259c0f989810ec21b9c0b08b331d7e132c1d7869106b6468446f841b04be18bc2f8874b1bb907ce38884a501de24644b48bad03e6436478786e10b3a257c03e87171d4a129c2e782b90bf21aa40f885550bc9088e32e85a30ec242aa0b4c8e118764172081c96d0382259c82c89810e2225e41b786670ea223ac47688f5166e2e2442e810312fa0cbc53681690132088c2798339a0ba1ed2111c7111b321d8448c89690be60f8c1d78c710f3e1e7437786ed1ae610e42f287d7106a100c1ca8971087d05a61978a3307d2292c111821500a2428c0ed81df0a4225d2081d05913021c440e0896712f2199c3a888eb166e3664479887911ea229c42e8ae509b224644b48db1020601f40b486910d421a4c1d58099067209ac478827c875712941d58d530bca1ffc7528f0d03f50ce61928a3306720e2c1f0874703b62c8c10a4169894a3afc149871d04fa1b843d18099013e28cc21e8339084205a2081c711094a24644b482c50d46040c75f87170e3a257c37283150fca3c34583848d1d2a124229cc4a50a7234b23d0c3450ece4622388c0831302150e4c6896a810723fc04144e794660f8a041c7bf010625e43d0897d0cc625944b583af0fc2153c2c285870b02150c6a7895f12e619d47e3878b1efa01f40da89670e22139c3a84711867e1d8448c89690fda22b445b8b610f9a2cdc40d840b00d61e7416a871108e11fb6331891912d2187c206840b0b8641b441c47e18f7e2e1c04189790f4225f43c687e10e8e2b0c1b3807d229625cc103896c8f9b0cfc45688b7106e2cdc40d839b03a20bd4034817d21960c5416a42078cc6081a273c8ed17122b4c47588370f7e020c4bc87a112fa198c48c8969046e1f3406d87e10a9e16142c3854309ce353c4af86751f8e01f4121823b044a25bc3b083b31be51f8611b87bf190e1e323e6d01b0f7f1efc4b1416192ea25b478d8160829f0c540a7408381063eec2a147a18f421ed23dfc8ff1a111ed68a6878c8f43150c35b85850f37353c3c545438aea1e6a18cc3cd06324014819854323a51e6e2c290328f2f1d9c49c45fd97b201f2178cdbd00f907de38e82f10e2d069e4738750818f028c1d9833f0eb62c9484e88fd120e19843348837166e229c8c0839907360744638879d05ea0aac22686f1034e233c46688d70bfa1fc42468b1103ee440406388068efb10f477584368df71bec47090cd0f710cae19586c912760f8a39cc3b31e551c563b488868e270054005801307f1181e30383fc8e1f03bc5b6425984b201f2386c73108ee12e625c8493011602c4380cbeb05051bce35387188d17355c38b45f98bf23e22180c30104fa24a44554679a10e2f02285c6691a5a331467241958b462cdc62d8e3f0bda1e8439c8737032a142a007c00f11323702336c33f0766308224bcfdf0c6e122a1dac3b504fa125a31dc55f0ef90c6e2db831a874b1dcc1e387a886c70cac03e421f8d6e41d2067c589198501763b38b45170e1a2c8e98481166a1bcc067805d06da0d9c12d874b06960fe422e866d0db1033e31d8767166a2e1c13a89eb079e0a0c5bc405d80ba0d9412d863b23a606dc3b38b35168a12045c3918916622b8c4f583cf019e084c5bc82830e9e164c10f8be480bb18ec3b38b351c9e474c0db86f30d160d8c1d2805d1d8600b44f58e59053e2b6c3d543a586c60d2c33c91d3168a12045c3876708b604741fc845d0b0213e45a086d9074a3ce41418afa8de72e1c12e8abb16ba1d2c1a58fa90d330fdc316468b8c7639540b38bb28cf318ec5ad83cf1f0d14ee5c3853a8cef17cc202840b0f69128625089a10eb6195e629899a839b0ecc0e6463f87260e3c4af8011130d12864cd84a10c7b0b744c3453b967a14ec77688c88c770f944a783ea8943198c82c88ff134625dc33183af1466))) (q (q (ReplayFast.packedGroup 6 0x11966b2807c88970b1462b4443980601f2215cbb300f90f765b7807c80e301c403e42af855e01f218ec31d00f901ee162807a87b30b1436d43c38d7e01f21dfc6bd00f90eae16286dc872f0b1436c407380e601f215ac2b500f90c96192807c80f30b1403c42bd858a0af2171c2e300f90b96172807c80eb01d403e43198da201f2174c6d300f90b86170807c85cf0ba403e42df8d7201f215dc6c900f90986367807c84af095c03e4249849201f2127c24f00f90956130807c82a3095403e401782a20aec4be801712924722163c667080a33a215dc2e705bd07665bd83bf03b1005e00b897d05760c6215fc7551a250aee00b82c712f9005e15f842d15320aec5528151002e267c1c9839113b627dc1e08b67046e445c12a8b3d1a8201f453d8a87172619cc79d42bf82a20e4c8d689da857705440e091c882a30aec4fb8151057e004455642bb871e276c15d815086b72d94432433984ba2c3a18dc5270bd105460a88a1f02a20b1c55c4275861e171a0a8c35b002e267c53d89f7002225f418d833919ea2a64075839704d60eac1e68275154a054414943ab8be6005c4cf801112fa0e4c4ed80eb154e2e9411b88ff0ac207d43a8837511d623b447a8ae515a6229c320864321fa1744376842a872f005c53d89f7002225f41c989db19be28446f78aa70ec200444be8017133e31cc5438c11019223fc1c5856103ea168c7ab435b802e27dc008897d06720e4c4ed81659326059466f4339802225f41a28bb4863727dc008897d08b22ed2149c3cd1ede0c6c34440178526005c4ed4293955a0a4c084831985ce276a149c01113ee0e3c14989da862f348c03e42e780222a8a149cb7305250b7e4ed82c7970e2dcc1738292857f276c15dcb87167a4574149d11706d909ce0008cfb0bd1005e5fb8b871ec6005a129ce5700f908ce3048273057608d2101c09104062ce2111c52509963a7458a86cb07ed048e0918b7a8343021c14c417f85be01f205fc4c10b421d7c22181a70ea21bac47588ed11ea2cdc6dc8ad3114e2a5c24b8d9d09c2033431b85d1087221243f88025034202fc56e8e1f02fd07ce373865d034d05863ae8e06810b0f745b98eff010a106c1fb415f82e603240ba41458422029671d807c813f02244e84085822232ac129850280db2dcc6d48bd907ee18ba02ec3491fc5012e02a90030096027c0368fbb2065012e02a878d0096259c2be895f0af225cc29f8055123225a43c580a50d2225e402e80e71302057c4be86630ea223b45698b890f8225b2025c5450a8215e422f801900aa0d1c68a90b700960eb41e1823313020afc052913d12f202144be409f80aa1e32036c06d068e0154801878b20663f1c0da886080db25e44b38055200640cc3c586830d021c44073898109de1e5c5c388df00aa400c819878b0d02259c38880e713021ea478489eb00da040c04f406d94ca374c036405d80aa1e2c3c6853f0a8215140a2897d02c2259c11189810f4e1c7c02e4161868e42dc30583ac828b15e400c89650e221c2c384847f00a2131a052c01912ca01543c590030f1a1b047dd870f12fa40cc2a280a51302051455586e711d62cdc7058967068e40e411241458e2200644b280a508fe01543c690031f7640cc2a0853f0f161b044be8691011e38ac4b6852f0cd212943a8851b11e6051443c8cbc814b01543c690031f7640cc29f87110f161b044be86910f4e1b844b686690a71027e3c690030b25026e2f986e711d623cc5728b3710f23acc55985ed084a029442a885110461f7438b871909560c5a042c6630e2225944b4896d094a34b447588f511e62b9459b88a710f2021437385f31d7e17b438d8ab30d221a4c35186a1092a207c18b80a123161752042c96d0e22259469688f310f223d4453885d094a198c042877b123225a404f83bb0772026c221844b0b420eac2e790a10a9e1c743489158813712940b086e50f3207cc04d8466813f1c444b28d2d11e621e447a88a710ba23b45c488eb166e129433180850ef625a4638809f0e6a1d740b0879503e610dc30b82298c7210a20f9c403080a102424a84e5109e1f5444a842908ca016421e41618e2e1c6c3ee88510fae10a421b843d0812027402c409f92ca1c4469688eb166e31c4479887911ea21742528663010a25a43cf879d0b4e1bac0b08437087e10a45838639013d0586202816112e5039e00c816101ce01f400c896507661d84388879308fe24644b4897303e625f4331875111d623d459b885d169a36c46cc879d18e216743728d571a12258c114897312da14bc2028d6d0a3108a6331875111da2b4c25e896d1e02036c72a41f380aa2dfa073c01912ca1c4448c896903e625cc073897d0447015477b822281cf0ecc351866301ce1d442ae840b093e23ac476883717121fe433682c70c3d088e1cb879300321c4419783eb04520f8a0f9c01902c3473c081cb87167a452c885836c80ab0154081897c80ab1da402a833912e5015602a807d02c2257c6a7846301de25e4388891912d215844b681698cce1d4420288ed0cfe2e242e48e1a82c3353c081910f12f9040e077897900aa01f400c89650eda259c3b389810766353c2318711123225a4073c6a30cc61d4447588f3166e21e46d88d9918e2432c18a861c80ab353c36983250f22353c369876d0ed21c4487d84830f8e) (ReplayFast.packedGroup 6 0x5042964665822214a458746579512028c4fc457d8afa0102140c68b0502140a31fc4cd0ed621322bdc57b0081095612a9115005a00cc31ec3dd064a31a40bf45c98e96181c1b3803906c916c63f986cd0d7611822d6c38f0a95160e2d88ed68adf15fc62545438ae62df218dc5b1063503a607580e913a1020e041837f8aea39ca1a0c0f506fd00a639e8343068200a456e453b84fa2d22153c2a705561f1226dc6490e650e865698b8907410c861218320895f15ac23844a1880a102c206856e81071c5404144978bea1a6c30c413d87320e6c151813c827f0c447674083892e020c3c5879112561d1c2c385810016004c19783eb06ce084408e4083892e150c0b884a10b0a12bc19787330e5e192409f808d061a262c04184db070a3ec226dc7470f1112866ae8393071e1c440088d80892f150c0b8849301060e443e18fd28927084457a4491871e00447e944618b0214a423044898912357221ac31f07c10ed602f817502da145c766402f8e9600bc41742398ca21d2c13d864908d5045e08b8040833708e40cd43a5919e235456e889b01e621fc2d643a18b921f021c0c0db021231ec02041438ac2050c45188ed0baa1d4421a84e886ff0904008838f13ce199c1bf819d066d0dfe20283610f9220b439d8af31e010bc600889f882bf01840af8fc28217042c020421b81de0bc20b8c21b02e10dc64a08040866700441da417193f600440b843018b06010216ec0f51b390abe24e871a841b0834020429387fe23cc43c88f510ba35b41bf422f8a4644720b2c3330741010602089950c7e14ec4c241578d5a196406240af88ee0eaa036c6190c2e090c11d87b2808301044af863f130a055c05789a100da266c34f898f1a5a07644764041845e2624020839102c908be11782dd130d08be11780af13421d6c31f898502ae0e446b5895f00da266a117c157015e268415789a305ba261c1c8895f045e0a4a16ec0af13421d6c31f898502ae010426c827d1122195a157c157055e24445978d2d131d0abe31e80af02ae26843ad804106021282149c211092d07663318b8915a6199480e8fe882cb25244c341578082267c32480af13420cbc0ec89a3046219f41d284770e621a444c481570eb627ac05884b51fde263c31f866702ca0a7a127c10d20a107660ec863c83fb1d5437086510f3a0ebc04041d9815e26843aa899f065e01043248949002209f44c48f6d009e292c03183af09261ccc39886910dc23b945664165988e26120abc8cb12021dc448640af8c7a070431e86c9015e267c5db804109b20d140b240af9312010416e898700220ed42504041815e1ae44d08041185a240c59781d90ea102be348863f130a1ae44d080af133e1a9c34f899b1dfe124471b834b03fa2322057c6910c7e2614057815713363bfc127836d06ce099c1a588c8849f18fc4c284d903fa04741a58aba83fb00e401d894482af02bc34886b9134218fc4c286ad222a18fc4c2815106c6261426c82e7006604741a58364815f1a4435c89a10c7e2614036899b0d5a18241b180af01fa232412782e1055e2d6c05240af8c7e44544c2406d9dfe2dcc87888c880831ae44d089a302ae257c020806d0d4e02ba0ecc661131d01b60ab895f134601b4057c99f165a0a2c0fe406d934602bc35c89a10abe18fc4c2865d15563fbc476875b1d0e42f44c4404182ae257c4d180af0d7226842af863f130a010400b8aab11da2bbc3c286910d3e266c2488e350e9601b20abc9a3015e1ae44d0863f130a0e440ab40af815e18fc4c281d9130e0d1414941d986e2084424b80af133e18fc4c286b9134207644c4822f8fb2263a057c63f130a1ae44d08381078e27ac1e689890426261c3ad80a5067e08bc057899b09b61d421c0c63f130a1ae44d086cf0702261a367c32f13160dc21c0c3cd065e0e0226dc8ed15de2e2447586590be61ab430b8b1109b61e0a35cc6b90d9318fc4c246b98d72116431e46b98d92267c19786cf12be1b4c1c989850da22d143c883e30ed21ae489b46d38d92267c367895f0d8e44dc368839313091b4631e899b174a1e3411b854f06ea263a367c0110c791b2636484a113111b260e0863c86530c9419446bf85761e2c3a384a6898f0d2c08284c6830306043f8848a89db13b43164333927a084c19946bd86160fa235cc13f1a550c9e00889ee853b1c0414e42b39232004449340c18182202214ac345052a0acc1938b3120811ace26180e309c518be316862f0caa1a447f746778eae21fa30dd115021a37fc25345e7881a19da26fcd9f0c3e2dd430d86a109be17dc2f340ed881a03b45ba46938222452a2cdc7690b351a2e1278ba080fb1de403e46898e1e01f2036c06d00f90cae195807c842f085c03e467fa27e01f2162c2c523810cf6162833c807b00f403e46439ca201f2320d11900f918e6879807c86530ca403e42b7856e01f2315d13d00f9182e49d807c87470e8c03e46099b5201f216dc2db00f90106020807c8be31acc03e45a58c5601f21aec35d00f906d616281b48b373f1c03e425184a201f22aaccad00f915163d6807c8a833f2403e453992b201f2290d0d700f9146e87f807c8a2b444403e44ef8e0a01f2263c8af00f9065e16281968957330403e44a7958601f224fca5500f9125e530807c8923383403e447f946a01f2233ca4100f9)) (q (ReplayFast.packedGroup 6 0x242c2f087310ce2136c1d5830b09550026197808307d202941d5867104ba40642c4830b00120a0a119c57310060e4481940818f861204041845f0d0a1a0c2ed849323a20cbc0f58b27010213e427587fb1c5211720f5c20d07d502063e18493065e47442ed86870d060b7c2408301099e01ec22e83490496162411a82330e460a3c040890b017200040f580968e4f04445b290b31d591af61e883cf012d0d6e088835a8bb71af439286550d0a1f0c348854f01060fac2ed82110ece0afc37dc97f0d8f0e444fc46bd8012192c3e1832f0e623db42f086bd0505192e32587270bc20faa325c64916a9181e4fc838f13b9165e24991d08b131cc414f84b500c515ee33084568acb0a24142873089e70f343af44dba0320eac88a816707b911361c8896c86d70e444bc43238e861ca438a8713085d0a36027823115ae1d9c146804f04622b5c3ae83d1137a0f3c04b832309e6002c38980130c0e165a0c9ce8b03261e2a191c6c709661cba0c9c6b7159102de0098193102d013e0278e8b009e0dac2b186bf01061c2c05b86c723221adc61a87130026002c00a8607089a46fc324832f150a0c8c1f584db07c5113686e88eb166e20dc1f688430c0e0fec479858d0f0e21347ff80a311a239bc19a8edf0766382c5a6866d05ea31c41558d730922113205bc04f06d6158c04180b70f1641f43c887470ed239942a785890b1a326c61a902301ce43740fa88f5114e373c2bd45639abe16242bc8ddb043e1e2a248c6af0aca01ac201880486d70dac02740b7810603bc37d86c1009a279432580b686d70e3c279836b09221e341c9905c89230e4c02a436b80223ffc3c8878d0ed61242195c32f0f09013e3dc836b0ac6013c3c180830ed61e4c07a90e10d9108e612080f5162e31ea027c2390106158c04f836b0f72013c85489d70ea24384476870515a62e243488fea809f0dac3b586bf0f1a1e2c197804e8473027c2b1836b0f72036c195823921510cae3b5879301b6020c2b0875111da2b4c6fe82391246275c1978375074208dc19583ea8e0b15f43c8456386d61dac197856313961afc3c6878b009f0fac11c83e302ce07740da804f0e0a0f7a3c9c57d0f191e1610483ea84730cbc608900107d60d9c1f1823909b707741ef436b89e61ee426d80890f0a408c61a84050cce43744768ad317120dac3488e2c86d743744768ad30f162f441ba8c79046e036c1b547858d8e32242bdc6490f95136e3dc857b0ac61ee42bd84db0f070e3c1c989ed0022006226dc7b90d92020c38584db0e26004c005860721ba23b45698c7f150a1e061c78a9e89b71b1c3c083631912136a3c0c6c717a209041ba46298b1e1e422bdc923138e27446ae89cb13ae087c0b4c4630f22153c241858f06ea05a411b836305cd06fe1978a4a804b01c40df401b804a006c38743d5821647ba1d6c6910d4e096431443a78af62df2184c3d50f020c241d342db856a0b6c0c783ac8f030d3c1ea81708b833a3c2e047798dc216743b347738b1a1e3228ec51d03d217022a0c18b0a8101d603a82e68ee3164c3c442758ece09d43af476f821244522cbc649085d085637f875c833f067c10a4593833e164a0dcc19f0b2d04760cf811c8243067c090407b833e01ea03bc19f00ed06660cf8198808306e402041bf837e01020ddc1bb008106f60de80408b0f161c02045778aee01020ffc1ff00810806100804080e301c4020407380e60102083c1070081045608a80408227044c02041b7836e0102105c20b0081082610480408b1b163402040fb81f60102080c10100810426084804080eb01d4020458b8b1601022c7c58f0081063e0c78040831306240204187830e01020c2c185008106360c680408317062c02043df8f260f7a2e0c7930b8102363c9808c8e0f1e4c38341718f6205c23b3c7a702e11d7e3d581708ebb1ea40b847578f5e05c22dbc5b702e1193632681708b7716ec0b843d787ae05c21e8c3d102e10f3e1e7817087b70f6c0b845b98b7205c22dec5bd02e1193e3278170878f0f1c0b843cd879a05c237fc6ff02e11be637c8170846308c40b8473d8f4a05c21eac3d502e11ca63b881708e2b1dbc0b8434f8ee605c2007cdbf001d09fe1a7827e8c8311543204217864a085a0a4c011029106c62b081b08d3f1d8c34f45b181de16c2387c6691941138626084e0878b1a8c1e2405b803e016a0b1c67102c5133e267906485831a5c160465182a2194216dc35305b51c2629291d88e0b1924433460b9446182a380c11921d51b760088fb88db70d144bd400d8156003236cc91d144d1b4e04180168c731c6c38c84a50d4e293a2d9c5b302e10e1e2c4863881670d1472980b3070d06c607581f503611b4622a87ee813b02747cb46cf90fa25ca2dac39312e5066e2da8170828716440a1836d04962dcc46341438b2203f40a141819a7a30b20a1cb87118d01f604c893d00fa01042b08094817f154405f413185ea06041cd40218eaa157c3c08907114e23f459b8a97120620a448487f7106e2d647ad80eb03ea1cfc0a181ad03620bd4098802103351b26364838f002227ca364c39312f11ae61c889f28ca30c940bf43438872179456e82ab0686364205bc0b70e5111be26685290ae614021b5c74706d5070e0e1804086470c8c1f18651061611ba34fc69b10d91a2e2bc88e08cfb) (q (ReplayFast.packedGroup 6 0x270c035856313a101ae19f86590be6158420283a100da22ec42c806b0d5e1a6c0d780e301e60c843e282a71aea09b411088b68327004400b80b5040a03742078239071e27b456b80cf033a00440c9440f8b5a272a11cc2410ac208e439f8e76873f414c859829e86f70f1c1f4434396e60db41b2810d0692116a07ec3d101fa1af2092c12506f50b4e1028ad70f161e345c384810b220b1459e845d072d0b4600b80b50be61d743af86e10b7a463455a826b03410b36008820f02bd069656b832d156a1af438f415992721172093c723068d037610483e50b521e1204ec5f31f4e101444288810fee2b646ba8617059a06c2036c4c10ab21d9443a406b880a15842f98c831cf222b445b88b516c21cdc26084c3106e206c5798c7b01e601ac153839f073201b40d2817905f608ec168809d068501ae035849b08e101b616981a5073d016e2f986630d4607d45558c8b11d623dc47688f511e608ec1218ae50f9e2b4c5c488a710f2185c55884a90bce01b4207805b01ba211c0ac8845101e0e4409345e78bce35fa0bbc6ad02ed1c8e11b8c8a8e4309b43ef471f8b7a1d7a0f3c1e703ba05b21bdc26b06f513865b988be83ff0544584402395a610142708b8905361574011418983fe06240de44258a5a393217ccab10f65015e3318405094a1384387843700ae10a458388510fba07da093c2f9024e1092389c40b05351c462528ea50ddf1de438b46d78abe0b1a2efc61112d9175e3a484cb0fa10526008821102be177c2eb8148870b0e147c1838a8d93193c3ae44838f16400c34083968427400c564414984260ac42f58149090601ea35cc39112cd1aae1f48311156a16dc3ab86e1179e1bca342cab50b6e1d7a341c0651389121655a8bab0292121403d4597842614a40af45958fb2272a2bfc38f1a1215962d684fd8fb22782102c4fd09f61d5c1f283e3040a217a27ec5b7156a0f8c27dc5ab0d79127e38a864d0eb90c761a7831c891f23b45698b890f810b9613c82e485c731a417143d78cc615b457542478e2225fa011c4050cce3fac30f86171c36008c2fb86d709f6202c1234215869e0f5c10a4467800a0f340088205121609e45ce83850b2a0d44279819b028d0f061978649078110ae10683c707c90f6e1d7847e86a70d4c10582010d7a119c1f143c381f610aa1a9c3eb07ca0f4423342e98ebe0f9c2db846685b70d4c16d407585d201d21c4c3c70eb90dae2ba821106350c761e3875e816b02d436489d682871dac79240b5816a23fc0a141b58eda46fc0da907c85bf127c247831c816b02d42bf42898786095207ec9bd1f1d02d627e836b05be2a6c146832f07d60d9c1b283e303ba0f6c07e80c912f2067c04580b5072227cc31a83890aca0a247c6808c86d70d140a1c9f302860daa27ec683153223d44538597028625e40fa84fc8b2f15842cb8a768d072a646968a4885bf0b7c0a189788ccb0cbc0f5464b84120f941f583d11379176e39e85ea839f1d542468e03113e073a2e5c65d0dce2aac66286f28b8f082c1f0442d879a1b6a215c18b00810ea61d48187012d0f06118873108ee12d424842df885a0b7c50683c10d710b7e1c8842d13e628cc04c842b0b961d542ed877b000a0cb41058f2d2366008432a8a7705be171a216c5cb0eaa176c1f183e5072227cc36d8ab5065e10b48d98200885710ac2e5c6b901670f34059442b8bb61d542e589f3068a127c27391b31e5a1954541891f015a10aa273c49f0402082c23384e68bc3082c04b431d87c60f9418e890a8bb723fc35c45cb82960daa2e3c5c7167a231c5d0803906ce002c49045c7967a0db41b281190692231a2cbcb3d170e165a2d5c21319fd16a619686bc8b2f0f6c77688c6858b1e343c59003058a164a2bfc57f06960d247ac8f53118d15fe1b3836502020f6a27ec7bb14910f6e12d824b118d0b961ed8384806b0b94170803500ed111e27e8b33002e277449189c713961984211875111d623b447a8b3717122bbc42e8be11f3e1e7c37086ed0dde16742bf89d70be6111c612840513a214a4108902f0bd115fe33885719ece2d5a27ec571010613f22b8c15b17f9111e2d585a91a52123435591a7088d13f65998016863f2ad418f85b70eae171c38a875e89f312642e5910489e313c420d8b191f6d124611886bd064611e21c6c5270b6e43121a3c10906d90c1e1a58d548017002c15ec3911bfd002e1c88347068a27cc72d8359228627e42a78c5313ee435422b91b30e8e1d2c2b9857f071a002c15e83068897126c248438d80120e32183c6f90d1d0af61a483470e8e0af422583070eb913ae3a3878c89b70d541a988d2846b023c2b883d90c9a1c5421782351e3511e6118875c87fb2774303801107970e4c4bf430f970e457a180c7470e8a0f2a16fc24b225d0a760038f76850713f442d423583361d9a119c19b0c4500c60058713002a004c1fe84788013120404187c300121c7c3408721053a08d414c830d00620eac16f4031853e0a6414182331db618b40188b8485bf242c052429d8f86165a147c30f011a0a74040c0610d7900263e1859701061204040823500120a3c0a283ab0ce20a0e3328f69043a0a0a147c0830902020411a80090c960d8c39283ab02c60874499862d0cca1072141c933170908d612e83ab02a10026040864b0f861204041832f0012) (ReplayFast.packedGroup 6 0x2be057872a823b04744ed832f0656258c7d883e307d6082c51941db8aba1abc389411d8006047405a8bc112062cbc86e839312da000c05a8bc112062cbc86e85ac823b076c08e80170006013c1e541e98726091a0edc0b5023a09046458691079618a41c9879a834712fc3a891df11d504760088780815312543014091841a2bd400b40338e5216e43af402b85ce0b840548033033e01dc08e809108aa3232001c003015a00aa0ccc26d1bfe326a068c76f12e6045c88a40c5879a0c941a78be9069a252462c83e103b60c242a480d1033100ae0018325005603147d8406d81fe043c469402b80da000c10280b50056068c19281e90eb61a0c1e383e283d3159c2ef41a380da02d410280030346159c1d186830eb606fe30889ca8347159c1d186830eb605ce30885ac824b0fa41d786bd00c20a5c092817281671af41f2406d800601b405981a312fe0e440d4c51513f102b60a8832509560fac1e386bd0c1602a405686510d0e18f20d1c205000601b40599115061e29f406d80b50ede438452740b38006166c0598391094e094c12a8dfe816702cc025415983f2193423540c5879a0f8a036c3fd018a01b20a3c53f04e9031600180b3862e12ac10786bc81630c943c2402b86a6000e05a8147016233d4059802b018a08140018177085a1bea058c0c5005623941188649065e1cac23b87310756124419180b113b207e414f8f1b04b60562001c0b30056031405a8147040a038c00b8cf5000633ac8eb41718a4a42cc829820302ea2ad42a38b5a80071a8c21681a321be044452784a50ea223b44798b8910f207dc38b871d0dc20c44001836917861d1c183805f0a8e2d6c49783b507a205c2001ca3712ae08dc857861f092e186405d84090005068e51b89570ac21d4447683a1149d064e53e815d822e439a0a3c0c50056081456b878b0f1a0a34240833d09060e5c3ae876707a2057449c8193058a39bc1a48f2f08b9031610281a9028e277405a80c5005606fc67a8176828f03140d4802b040a02d456b828d13b633d435181a312c647441e6827d12f631ac27986c907161d341a888d303d2025c0a38b910a2e08dc01c90b313962e7c04f41a3851a276c3518ad71246004409189c30d061d4419f88eb11ea23cc41b88a710f2272c25484a50e221c5c0fb81f10dc212343ae876711ae0ebc2ce86f50b9e1d8c0d1839a818b06a411c89dd016a1ab406289db19ea03f48e8821519ba271207ec209002203f43a841918402178207ec8ed11e62bbc43c8265138a0d3c1e3843507c20c44196871903220ea437084db02e2041c1da40c5835208e44ee80b50d5a03f44e290a9018908e606e806c835308e40d4802b040a02d41c981bf19ea05dc137897e837f038c8e883cd037d08e60d480b5048200ac11c839323a225fc1e686ad037e33d43234239835202d4120823919ea005c351867318a609be008860684730824120832f07d216b41e686670c0e1ab432341a982d608e4015828d15ae052c67a80b50482081400b86a3071e1d4415988f711da23d4479859910362e24453887901ea03c407083f5078a186425485f70f6e09bc0f881a909160c4c16a426f8e220be2136c01113d908e606e816b872600648e840038bee000a02dc007021e24ba015c205016a00ac0b5805b0cb202cc11c817704de09b44fc426f8cb205dc1e68c6b149e02740448f9911c6133c6a0852c84db0e4411cc0b30cb205dc4bf421f8bf222f437140b3843e0cb455a86bd04020f9202dcad702d6400c3c580b5040a00ac05983970cb21e342a786910be6005c0c982c5020607d43a888eb11da23d45728b89114e451c89a87bb00b502ce11c804b15ae1e2c35b865901661e341c88fff13ce02740444239865e087e1f583e304161af20c9cb8703260d9c7a985be83270404089845c82d700ac10280b50cb205ac0c989dd02ee055c4e291d1042b0f1c1a783d318b20d340c383a9156a171a0c9c193079503f619780fc832709040c941df8ac203ac359851282d700ac036412b9abe1e2c2be821e824f0d3c1e383890ebe0f941f181df10bd03f61a783c7042a0f9c3af81df0bc101b631a91d0805702d432c80fd00da0144102802b002e1a8c0938d2d094a322c47588ed11e608dc5728b8910f2320c38e8311034209ac5fa834702ee29f41368a88824f08140158017016a1a8c32c80fd00da293c0bb8127016900ae00880b50cb203f403680510be60814385864b033a0cbc0b5817712ae28dc4fc8a1300d60cfc04481110ff609b4544842300561f6c11c869b04de22b42e2868d1f2a1d943e280bb025642bc47182c91cd509be34d84230be62b9426291ab193e1884137909a847302d432c8177047109b610285250daa37942dc872708f606e211cc0b50cb217cc86e8c8b11d623b411b8ae517122f0c30b88e307fe017c39382970a4a09ac5fa8a8882d705dc52740fd80da038c16980dc81c703f41f1828b07c901b610280b50cb201b407186a302d6272c4ee850b0fb205dc0d7c311138a08241bd41938d5a322a071c0170cb2038c4ee81770655038e008865906560e3c0bb89f880db02d432c820515ae01b438586a302d6021c4e590dd094a23ac4798c8b15ca21e411b871d06220a6414f826b00c22fd435e82d113a501b605a814b040a005c06e840f0326248c4e384d70022))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c55a8c98827b271c491800b00061c2c67a80b50d46437425288eb11ea23cc59b885d114e21e475f84a903ee1c7438b83110dc21b9406f89d1027a270c008827d1292175c4e28d990282118c22584030b1a10dc2128509160d05066a990c91da2174a09ec00306de028c4e991d11246271c06f89d1099602d400586a30006437447988791d7e12943858cf50e2e12a447a88a711d62cdc41b8171021601b4786844b12a23b1460f89c481bf002c001870b19ea129405a86a321ba23cc43c87170dca12a447a885d11da2e24569806b017e076c2028feb0476090c22087c5087e1f5c06f805881db03b40f4801101da0e3c05a800b0482081c136852904221c2c67a86a313f216042f7813d0b2e43747da8ef10b3104f674e847309fd03b605a800b000609043858cf50d464374252867311d623b447a88f3166e2e244538879226a0f146cf84a903ee100c1c78393094a0acc6a98ea51b6e1ef478685e481832ba44e58a4f13ce004405740bd8016000c05a85f5058102be1c98018813b0a9415487ea811715ac24e8470802b1d8441c839905560a8c1cd817902fa244446d91a90e3a0c54257813c8017005c05a80150d5a1dec0058003011630b433c88fd12062cdc597875107221954333832f13ce07f437e80ae8117022c4b68003016a3f9400a408b8016027419781eb02ca0d64108801113160ebc0458029013d022e00180b5002a2f0447e8b3719923e7c4fe8903105220dc3aa800b0ada0b1c49a8a0113ce460419f866d0736074417a82ab02f605f41d281570de101ae20282fc802b005c0058083002a0e443e189f8805314a41ad40158016124c123400b802e02740058015005202d400185670eaa18440358f2d072205dc33c88e5148629144f38abd1f3231cc45f406b816a000c65b8907114e23f459b85670eaa18441ac8a4301da2394349806b0146168c1598395229e18dc54b8449106501ae5b2896d02e22912014c06b0296027400a800b00060e44014804f11ca29f44fc8f990186238c082867d053900a61c881f5000602d42f986590ea223ac47b88f511e62b9459b87f7114e451c2588029146e29f44fc8103142636640608a4e8053000c0fa80b50cb21d4447a88a7096217cc4758ae5228e23b45c488f70fee2cdc479832f02960d645c3808b18222e9404f80bd07c63e640828e75046e0ebc45f83ed1b32125c167844b0051040e187900080d7027400a8003113a019e5c381030b222cf434983fb03320fdc1b680a30a0614948414021867e0ecc33682151c1500560058003016a158400a81f501d6438433b806b0d5a1d5465b8fd711062d0c5c083911212102c2d387f7036206b40338021095a1fd40c1406b816a002c001801501d64384035804f149d01ae00a8003016a002c0fa856101d619dc870814b09b219643a888ed11ea2b4c4538d7f0ba212f42ce852f00a2146452240158016158400180b5002a1d54308896d016a002c00a80030cf215843aa8611013a0156472859109c1005604e8015009625fa00ac00b013a02d400a859100220a340918b8716e627fc42183ed08ba116c22888dd00d630d200ac957146e293c2b090dd074223b2005c141013a015400a877b029a3d4c1b6824b03262cf41b3800b11f5064e1b68e412109053604e8055022e040408991708283027402a80150282000c05a8f5306da092c44e8b6520022cf4608910b1cd23f745d0845b08a2117439c85030a4a34020a0c109022e25ca076c0b50cf2000a02ac003002a1d5405a86ad013a3fbc31d86550cb2199c47e8b3700aa03b41c8814d153e09fc7a980c3148a04760a088be81db000c05a80150d5a1d5404e8fef0caa1964333863b11fa2cdc02a8f5311ca13844b6405582120404089805507222a7c13f88be80ab239446f4015813a00540c98359013e045c2c6877306021e4200ac055002a0274001804f1ea60c1c1b3405580060054027809d11ca446a00ac01500aa03b404e4015802a02745c3911a802b027402a801501db30440764015813a02d432c85f300aa1d444758ae5228e23b40ed8b8915a623cc00a8237174a03b61c88a9e802b036c6ce8dbf0226040432c85f3191603b424b86910f161c143c8862917a241f43b481b71ffa138c609801514b21f1439f82a70e42237202ac32b12fe01543c690030f1615f487c408b865e0fac1f181b503ba0f7c045819e813b027408e801703571f0c8e8411d813a03862498016813b047400180b501c202743aa8567037d027607089db138e248c001811d016a277414685f30cb208e44b191d103ea1d440e088eb11ee23d44798683166e1fdc4538d990962272c04e80c1a146112c0fc802980061d8459b8837016a1104272802916220bd426480c10bca05ec0d54239829602d4070800313b6277414685f3138e248c08e801109ae270c1d9833f1396437447588ed11e620dc59b8b89089619b470585c5042b19ec2e141f98dda1a7a078c01113850386001811d016a03843aa8567072618442a940e1823a0e4c00b80e123a200641e540e1871e000c070804f05e1038600880b50482000c0fc875111da2e245d783ef07fe322c35785f3092e23d445388f7163a23ac41b838f07260acc0ce832f0d060cdc3b08c0f23be0d0406d80f101c212f413685c313560ebc2828f3507d107e605a86670b59) (ReplayFast.packedGroup 6 0x3b7c1b34007804a0824001800b01da02d4331875111d61c2c06d803500e6001c05d8075037a153c2c7857d0026039411b8347138a136c2a040e5816a198c3a888ed17122b4c26e90b501ed01d60c580d5094e2712039c209001600a44db89c5064a11fc072893d00e6095c50c8075096d03de00180b50052198c3a888ed1712367c05f8ad301f2137c3f3840b09c903963b682db11a604248004035938e40044fe4025800602d401486630ea223ac082800b11da2e245698b37106e00943b08db11b32374405f80e5047a0e3c4b2820908fe0ebc0b0879f202600d2072c003016a198c3a888eb020a00943b08dd101ca23b45c48ad3071e2dd44b284050b59039601480b50cc6000c05f87610ea223b45c48ad311d6039407b835f1b3e137425084de804b041400580ed0206047411b838f13c20c9428d80751b0215f40c78965041211fc012893c823b02d401486630ea223b45698d9d21fa36fc5c488f7163a367c5ba8441081a0cec1b04103820a0d7c0814105871e0aca081c0b50052198c3a888ed17120fd407b80e515a6137c1c7901281db015400580b112fd03063c6857d04250156001875509b200a405a8d6b00a902f610683168113002c058402980160c940f580bd005202244e88393071e09b44b940898052022405ec0c10ada02f405a80ed058e25b2076c0c10ada02d41c883d7002e1f0c16389e68183002c07680bd048e0e44081837f01820b7c2cd85851b01040e00581a881db03b42b680bd016a0b1c28840ed817a091c0768105017a091c07580b5198e23b456984e9080a040a082c0bd048e153c08280ed872603b2082c0bd048e03ac05a8cc711da2b4c5c481051fd60e4c348879113b9041605e824702070e4c4e540ed8da6277206fc11116e60a041b640c38aaa17f43494029805202f600580a584220c5a014c029001607a405280bd0b02030627584a6814b27742c08e8b1bb21e42014c0a5005202d2052c017014a002c0a240a5802e002c06080a512c6002c05287c31f61029688a815102ca199405285ab0bfa0464082891d02ce117403b863c8183005c1ac81aa817b0c3c88a406ba3423fb47ce4055809e157c05a82c7009e0154035800b089a272c28a89e680d7157c0018755016a0e4c2ef4055809e005c05a86d700d6157c0018755016a272c844805480d7157c001875502e602d2027c017009e0f22033cd050a3a1462006c3630019013e0338017001602d45b880bd21ba23b456980c1009e255c4bf89dd00d63e9c88a81510d22446c08982e705c208ac038806307b9013e00180b521ba23b456988eb15ca1014333800b05761194027854f0d7e17cc8a384e91bfa258c0b480eb1bb604aa060c00b016a00344ee8381222902f600b8a4f00161afc4e5400d85760032033c0b500160e3c03390dd11da2b4c63f84e7153d02762ce81a680cf0e3c00b854b0726019a035c0b50cce2e2400591350045019e0058003016a25fc073862b12cd00d671280030ec2002c05a82ad21fa2dd412287c4806309dc221400d88ca067432080b109560c5c107886b0069002e00680b5001600a68248002801b0274060800b00061c2c67a80b50d460034014875111d623b40618b37171200c40ec8a7d0206284c3b082c313f21b6c13e8295075e1d0c3ce879f0dc216743e8822f215e2e92018c00300161c2c67a809d00521d444758b37146e255c06080df14fa040c5098d9902ba002c001870b19ea02d43a888f310f21a8c25287170dca12a407688f5114e3c3422585e48053002c3858cf500521d4447680c1013a02d400586a30e162e1c0ec80890946160443b87910e8a1b641cb4029816a002c351809d0006437447680c103b22e1c3858cf5094a23cc43c87170dc22e24061802900ce2cf41c885c902ae18fc608827d052a24743b48030805302d400586a3013a437447680c103b2030c37b400d813a0304005870b19ea02d4351811d042200344ab8a3700d600a453e406b80d602f411b8346801b04740608b7306fe02745c3859108a211741f6884308c2003486f411d816a002c3518003013a437447680c103b2052c03390de81db002c001870b19ea053405a40c391e621e44768b8911d62b9400580030e1633d405a86a305fd02f62478750813b293c060813d013a002c3858cf5000602d435180ed11fe25ac123892713c638cc0ab83af036a331c07589e111d623b44798761106e2b4c5c480bd230214f4688840d081625bc3e281351c390276527813d0182002c05a86a3170e054c04e8157068a2e946088237023a322c06180c90a7504765d2825b046e2e1c645811d0185055e5c389ed167a3f7477688dc813b24d45c38153009602747198ba51822096c08088be813b002c3858cf5016a1a8c001875111da2e2489a80bf11e621e425488f5114e076c56988eb166e35fc07585610e6e1cec2618d11152e18642068ec504761f1404e886882a70044871413d827a293a0a6c6eb02a504f609e80c102830e44025413d818203b65b98b870b2222fa060c0c101da277409e814111fe270a0a0c0c101da27741b791d11246271c09e800d13a2160400180b5042214a409185e9138a16745a6833121b9003600580030e1633d405a86a30ea2101447588ed05362cdc5698b890a9e34443e0861701b6083439a81c3037a00342f5859d03ca)) (q (ReplayFast.packedGroup 6 0x3600989630046003402680030a52023c3028c450782011c126806d07f6150c286856f1aba0a1c0ac404d939601342b380e319fa276a026c0031396181404780311e3610bc11889db0d4e19a407e400d8046270c4e5800d0926276c69e8f4c801b002c00189cb0c0a1d54491808f0146274c26580310ace46cc0638669138a005c368800c8063000c292810b0412080c0b78b39156a04dc13d86de804700c401182110097000c3028259064a0a7c04083e880931ca438a8d5c8047000c27789cb13b6008c69640319386000c0478605188a09642f883250b4a19fc329829f04f609dc0308b5b012e01b41fb813302de11bc29280928027004c4ee814b0061011e001808f008d00d6001804d116100c6001808f0c0a311412e862d060e39b420a836909da09dc27a828316ed00ae0018ff3060d004e009870b006a00ac0188fb1015a000c047860504ba011e3168415046900c67d780490d4e3dcc1c889e680573ec402486a7185a240c5978751072233c2014c42b1389008e00189cb0be2169433484a50525004e0018605002e052c04791d10722311412e88e51bfe3fe446e400d800631148d684db22d61d3c3bb8d5c801718340014007966e229c43c87e4800700340018007002225a2003c00d0016001c510800300260e4c4e340138aaa2cf408c85fd07d9000e003800d144200a4001800b13c6028c512801312d2149406f801d871e271a009c047001b001c011800d04da00341c78007013d003600680110045003600980230052000c05a800b071e0c9402589f9001a33d400b875111d62b9400e88f11d6609ac21081a10056148200ec0030052002c0068cf50ea223cc43c88f5114e21744758b37124e0c9400e89e70fca27bc265852502e2043c07f852111ba00c415b80531ffe3b84387404b8052000c00e80b50eaa159c0b9402b8e124392009c023001607fc4e190a9064a004c4ee8563002e00ac0258d2d1395013e292804e8097000c00b86e7004600a405189d30a4a132c491801d001602d447588f301362cdc43c8e0b1d7e021c1cf86830d22012c036402b8016008c0ff80030052028c00989dd0ac6005c4e984cb003a02d44e5817121ba129403688eb11ea25440188b3710ba229c34180531e1a0ecc0b0802a809f01b481e88d28027007401485670025012e15a824905c1008e027804b0726008c01483590006007405a87550ace1844288404f800e013c00589d10a2a012a027c04b0052002c0018055009e46940378563002d013e014800b00960074001804f0ace4694854845680ab030c4b1404f801627744df8ba48097001c00591d10a1e012659e911f0bfa0d941b6869302320af2023c39113c501161f0820107090076022804722860e4400e40478726007600e80458016139a015c029094a02d421e870f0852100c219401d8016001c068808923a1004e22b8002800f00a426c8055009e136405a800b0cc61d444768ad3000e052c009801d07e614544e3401d800e000c05a80290cc61d44479887911ea21744768ad311d62b9462d801d008a012403f90351d66015c49a401d80260dbc0038003016a00a4331875111e621e447a88a711da2b4c4758b37017e00742b081f501d635fc5b58095194a2ac439f840d152e00ac762879d077a0bdc17782f31b361c640ef86150fc500ae00180b50052198c3a888eb166e36646d880bf11e621e400587a31b36179200ec00b09ce004e003801d00260e44493401d800e052c00180b50cc61d444768ad311d6136400589fd07e6094c4e34013800e052c00180b50052198c3a888f5114e23b456988eb166e136400580bf00260074023856103ea03ac04a8ca515622a5c762879d075e012c4e18325222a05445b384a707c237fc144802a809700a400180b50cc61d444758b37017e3b143ce88f310f2002c6d783b90f46366a023c01d000e00d61c89142803b0e4c0034013800e015436340078016007400391410022001e00e8055000e25fc0258962800f007400180b50cc61d4447588310016001c02280470566248c79481510449001e00180b50052198c3a888f5114e001c2b0809511da2b4c6fe88f310f223ac59b800b017e004c6d88d990f46122c6cd861d0d421252009c00b003a000c01486130146004c4e580258c123b7c89040138052000c05a86630ea223b456980070ac237f405f801d0d6623ac572800b094a4384009837501e617cc37382192319007600180b50052198c3a888f5114e001c2b0809511da2b4c6fe86b3171223ac59b8ae505ba03d487e84e3194a1cec54b801d06de0acc76285cd0f3a36c417d894900c9007605a8663000e00a4001875111d62cdc2b088f5114e23b456980f5194a2a5c87e8c7f05ba02546fe86b31712041476285cd0f3a0ee44f34007800e015400e8023803225fa00ec011000f000c0148025228603b405a86630ea223ac59b80070ec236c46cc8dd11c162d341d98b330dca168407380030052028c005876f1246272c6ab8013816a00a4331875111ea2174476800b080a008c1148436800f0094003860f12c5001e012800b0026248c005802500260c9410489c508fe24f403080710172126400180b50052198c3a888eb166e0ebc0b088f5114e01f442e88ed17122b4c0038dbf21fa367424a87d51396101421f8b75003a0162009c6090212) (q (ReplayFast.packedGroup 6 0x271c1d7893d1f3e31c403086e103522fac14f872d11a608dc2598137091234d433a87750d1e036c1508c9316d61cfc39d8407080208843e2407b9246271c00389d1031e082403d8911165e34b400b832f19ae066449e806117d6234c09b80fb1a6901ee104818f011e01ec6968017065e335c0cc83af127a3e7c03086e117d610bc39683f901560f0a03dc55f0eaa052c47688f515de229c31d82910d4e1a7400b88010eaa2a5c104814b19ae0cbc1d7893d1f3e026437081fb1e25013601981d1010a02e4244403f800e063c0f5832503b200fc14c803708aa0b8a019c00708a6117c8e8804d0d2201ec1ec806d0c9214c400384d10c0e0cbc100807d03322d6c05d8137032e002c616838f0b5a0cdc47e890313da249c4f189e1106e20a40d9803301ea18cc66b8fe7047e0ebc20082a7184100ce22980fb031a00cc06c407d865e011a03dd1d1006b063c1928199006901b628383730cae074c605400b93a2270c4e38923138a272c2af800a809b114c003808f031e055a023c18f03320c1409a403f800e063c19281d90332107201ac007011e063c0f58150800f00fc003403381aa034c0dd816d014e01e2006c58d07a9001e0068115000e00cc2948211033e0872019c00700660034146803501de04540478047031e037c09180dd1e3605ec222807b085e12dc18682b10c9a1af404b8ac90b761d7a019c007022a14942658145001a1424026828d006a03bc0c7812301ba05ec25b807b05621af4019849f1591001e006828d022a001c2c08529042208742f7831b044e057c7da4007816600341468035022a052c00b806d000e1a4405a807d071e249c4f189ef13c2279c2d18761094a19a469681a7059e23ac47a88f30dd60edc59b88a710f2174c25487e50f7901f60c78115008e0a34077808f1cde01f41ab809b01c5001e036828d002e063c047818302fa04f40398ba100fa0e3c49389e313de279c3348d2d11d623d400388f280fb045407f8525016d01b60c78115008e0a34283852500da02d407c8579044e088c03e80e3937609dc3838303053101b608a8525031e011c047818302fa01cc5d0806d016f1fa410185c08167048c08a403583be0032018c58d0385003601f800c803b09ec0c5400d803a003408a82110b5602ca006c031146e27e41c7800c806302dc00e8031006a038c2bf801683db13f44f340e381c60452018c0b7003a0d3c1e38479006a045400b803123ae01fe4818b2f1a5a16b2018c18f022a023c104803107c23c6c0bc842f050a01fa05bc01d016d067e2d985730bd105be1a783c705d102de08a808f031e037c0f58325016e0a7c14c84cd0e52018413d82770e9e1af404b8b5b08b6035406985bb03d900fe01f8114806b04540238034803b045401f801c806b271c006401d806a278c08a8047003904f6077858d0f1d0456009813c80eb01d408a843a82b3063c0478218827b04f401191d0827b47440b8818f011e037c5c38b3d07ed015e02b8016826716e43b34035801a0d6401a860680ff063c0478183013e1a0403f83d8806b00d4006808f071e005c0c782350302279a05bc09f02b204f201ac239092600341c7803502aa03fc047864901be026c1fd832f04521d5405b8cb70ace23f44838b37114e04cc0dc845f0a7e05bc60289ee82df149409b88148267159c3aa82230a0a27bc03e85a31d1213e478c40b78e162a7a01ac32f011e192406f8229006a067c04f8299053e0b64266827700c22d6c1fb809701fe04cc05b816f0e8e13dc6b38cd68473342400642198306086404f400389e2000a11ac3ad000508be49980028457238400142298da2000a10ec5b10005086e3458002805f00bc0014027804e000a10cc2930005085e5cc8002842b46b40014213898e000a103caed000508064a3800283fb18bc00140c789da000a005c00b018d07e619c800283d7096400141e584c2000a0efc53900050776344800283b7002c3be41d986ba000a0e8c5f10005070e10d8002838319fc00141bf842e000a0dbc643000506d621880028363002c20941ad9f76000a0d4c411000503be07780028343178c001416382c6000a065c00b0195067e4318002833b224400141999ed2000a0c9caf90005063e3028002831724c4001418394ba000a047c08f000505f6335800282f7279400141798eb2000a0bbc653000505ce50b800282e32554001416984a2000a0b3c701000505968d7800282c34774001415d88b2000a0acc5450005055e667800282ab43440014151970a000a0a6ceb10005051661c8002827b32bc00141358dbe000a095d019000504763a08002821f055400141099f52000a081cea9000503f65ae800281f3361400140f79bc6000a076c00b1bbd039e337800281cb2aec00140df988a000a068c00b1675030e35a800281730efc00140b58d76000a04fc62d0005026e12680028127097c00140899626000a043c6c30005021618c800281031b34001407f882a000a03ec625000501d620d800280e7189c00140658c62000a02ec6010005015e338800280ab1b04001402384ba000a006c00d00270ccc001400d802600344ee804712fd00360068013008e008a026c003022213645b9808500ba0db4292826711a1011e0018111011e1814622825d043a1fec34c40238006023c3028c4504ba39b413b8693238d) (ReplayFast.packedGroup 6 0x23cc59b88a710f217b403c400d800e014c385800d071e4392018c00701de07940188387064a07ac0db810f05c201dc2ff81be80a7001c077801700ae0154029405f800e271c49189d11386272c2838661001a017c37384a500ce01cc45088d91e1a01e675f871b05721aa434b83151aa617940f88ea480e7001c3308923138e2cdc5fd806d800e1b9c2f684a51d7e1c6c15c86a90d2e0c5405486e880cf001c265852500a2019c0e1405f800e03bc076801700ae014e19780cf0972009a020c41f23a201040298607000e32dc48185ad165e31d2020d1d101620824085878507ca2ad419681e703c6017c0de80410b1601e2029c9dd000e272c330875111ea229c42e88ed15de23ac59b87550a0e474465b80070a4a052c26589cb0cc2248c4e3810b04120f541d3850302ea2ce42a7858b1aba0ffc02982eb152e19d421f8d7303c100e601c81208003001c32e87610dce07cc555859d11e6000443c8c2280d3011c4e1802113890196003845f028d0176077878d0f1615f407b404d9b9611f2025c16b006d004e0778055019e01cc0a18012801f001c2b6865d0eaa2ccc0f98aab057e075447686950d4a2b4c075919b001d0126186808c80531ac400340219e8a001a00ac65d0d89004e3a1874b00ba4512005c34b02020d9a003c013009a002c0148015000d007607780811321001e0778007011e063c00e817b1216012402586bd0042055c05a8ac90aea16cc0b0845b09aa15340da404b81de1d7c24f85b31591012607783c70d0a0f9a010c09b020500560058029007e077c003808301de023c0c7801702f647440918157016a00544f689c313ce36044f080f50cd21d441b58193034627ba00ac691007e001c1c789d1138e248c4e589c50cd21d4419f83b311d62cbc41b8b3700d200842038014808f41f48df857501f100fe07785870f1900861d9802100d21004354808a8067044c76f4029809a00fc01980290c0e001c00591d1071e08441e089ed0096005c2b68cf2807f181c0198029000e002c8e8838f0b5a27b42b68457092619a400b4033806600a400389d113ba15b4005801d13960f0400b86691a5a176447689c515de3b2c485816e806700a44ee800713a215b44e1800b164a240c597839112c6272c69680e08053002c019842b0782005c8e880b10052181c01ac38f0ac900a64ee8595005100ce005803323a200fc30380350926012400b403f93ba272c4e2803f0fb2038201fc20d007e0c940f5847f038205dc18583df0aee062407d80468067002c05e91d10926005c019860700931d54353807f0efd00ce2498017017a083400389d1138627744e586a70cd234b415f88f30a9e155c2b48879029e00cc78d804901f6041c469827702f101260de818715fe2ad469a89128067001c4e889cb1a5a23b457788eb166e1d5449189c7031e14242938033038a0eec55a879f1f3e06642ce86e10fd226ec46940339d8a073c1dc8f9e80170134005803300920a344fb89c3000e27b44f38d2d0cd2129447b88ed02b2019458e8ad3046e158407a8f4909c501261c7804880cb03bc0d68127018101260058033051a03bc003808f13a2276c01b8561031e05ec4e581571a5a19a4252869111ea23cc4538879009100de0779003006d012637785ce806f03bc0d6878d0afa3572019c0070016023c0c7801d006627b44fc855f23a22d6c18b803713ce3c6c0364037803a47445ad831713ce01940c78231065e11dc3958323006d00ce0c780070016023c30391d1071e27442af804900663c6c4e5806d885e08c403240498c0e001c1c789d10abe474400589cb00660124032ccfd002d01260c78231065e11dc3958049006f04cc01b4033803a2d6c025401d8c9e0072005c04d00160a3407780071f6247440ef801700ca27b449389e3138601b44f785ad140634b42a785510ac223ac47a88f3114e21e43c78691006501b64f18927000e27b41468017031e077c2d686691a5a129405f88eb11ee23cc0ac8837166e2c74073823702aa0c4418a80bb09a606d419a835513c20d843b08d9901ea082464c813080cb0a3400b818f03be001c051838f13a6272c4e889c7124619a469684a5017e23ac47a88f302b22cdc42e80e70136024c189831511a6134c0da84db138a0ecc6cc8eb9219501360c780e5170e03f4011834b02120fdc0b8403398b6168c75190351b8a00cc33484a51d4a12a40fb81c70f7900ce0ca84270dca10ca005c00b0066063c003808f033a2dcc011827b04ee027c5ad83f7049e04340cc805f0a562ad409d816c806700cc34880070a1e1bec0c7808f0046027c1ff87550c76240c4148fe701b603f2019c0230305002e003806d0066002c34891d10c0e1d5401b8017009a06042d6404d800e27444e586691fdd00de04380c30911002e026800723a2181c0c7807b001616b41c789ed13c206cc08f87d91212240c4fb8b1d10520cbc100819900fa00dc07a8065181d00de09b8b5b031e03ec69a8037012d01f646e8277026900de003808f030a06ec01b807280f7063c30391d1000e01ec2d6838f13da157c5928457120619a44148a9f01ea04e4032cb6b046e0ffc032407b8c0e1d540c7803323a20134003808f13a2272c2af807b196e46cc47e8909120619a459b8829002e1acc03e820116b6335a03ec32f03321d548d9855f1246)))) (q (q (ReplayFast.packedGroup 6 0xf2a01ec755003500de00180e10063005c00181aa800b001c00189cb13a60014018803d007e004401b815b00d100de0038661006d00fe00386e7139619844e989c70006258c01b8047138a1d8401f89d101d21c0c59981a711da23cc59781d515a621e42fc8dc11b76013444c403f81de148c2c087f309961b2c28080f90b06046a01bc923006e277201ec007000600c44e9800503ba27743aa803d0422006a01ec007000607744ee875500a2258c0f9800f0b3a188c4e84031800e274c00289cb0cc2248c01f89dd006200de00386a70eaa172c59981f3057e0c4c18a81d50a6612348994031807e277400fc755041a001c00dc3db1665001600389cb0cc2014400b8057010627743aa8005092642743a8854f0ada23b44e88aef0a46132c2368c2d0d96046c34880c916ae147c370809c800b124c00240198dc215c2002c20d01ae00144e1400d876204b40eb40038036004400d800d003e000c025801903ea03bc1e6875f0b3a05ac00389cb1d4a121c452401f800e006c001870b001a004455588ed15de007c01883fd23ae031465c83828063001c00f80030036004455588f5114e00341b88031006e0e4c4bf87d912cd00de00384a500220f3402881eb064a0f840f7820b0322175475282e504f200f42a7859d0e9a0114031851900ea14ba018c01b0022144200fc0070006006c0088aab11ea229c00683cd13ba272c4b184a509760dc44e287d903d60c941f081ef041606443dd8b4f007a153c4e8807500c5006e003800d0062077407780030cba007c027814b01ba048c2d684a51a5a23b447a88f3165e2b4c4538879020a0ae41c789e10bf201041e886bd01320184107801b0ac203d42ea81f10cb5006e00385ad13c2006c55a8d2d165e17e432e84a511e621e415c814b11d6041447a88a710ba316c028826d00b600dc4f78423073a016475b40378a4a132c8ec8155006e237200dcd2d11ea217447b8b1d003608fc6074041800e34b447a885d07e2229c4768ad311d6316c02089ef1362108c02a80531996207202ac00711ea229c42e84a50cba01044f7842300a6076a027c16b006100de1168296803f001c00680310006272c01b91d1024627140a584a51386248c0ee865d0e1634b447588f511e62cbc4188c5b10ba229c43c85f9057201541e886bd079e0264030820f009e274c0af852b073a3adc21184d9003e0166665805903621f4c55881f10891013e00389c30246271419f803701de013c4e885610b9e16743b38275141e115422f8770809f2ad44e1805b0a4a013c04d812480ab001c47a88a710ba23b456988eb15ca316c4e584a5006e248c02089d3073a3adc211801f1996014c0d885610d661062029c00711e621e447a88a710ba129432e8469156204fc38e404181de06943af83e90b3a04ba018c003001a00c48e8814b0b5a041402982090026181c1c786a70fb22784020850a80a7001c69688f510ba0fc445388ed15de23ac57284a50cba0ff42b38ed51d8e3b648d980950baa173c24a873503e2225c2f285af1e0622e2018c003001a27748e889cb1a5a23d445388ed15de129401886a70fb2475c0d7850a80830c441bd40318026159c5dd85d5138a07bc1e3847e8027001c19281eb041211fc35e806100e20a5c2ff817e8007004c00680ef002e08ac01884f30a7e08ac02a805d0006009c23a8592806300c4009c0130022004c0068017000e015c19780410e1a1bfc5ad4041800e015c19783e90e1a1be41474013800e00348e88041002e004c28886610796159c8d9875119da1d4c47a869109e6229c013859d1e7d01068e88017001a0f3402b832f07d21b740c84013800e27744e589630cc21d4447688f515de229c65c8ebd138a167418e400d800e003400986e70cba2aac47588f511e62b9459b885d114e21e4892804100a6019c2d68043800e1b9c2f684a51d7e010c38d82b90d521a5c18a86e90bca354c0e48ea480cf070c2a785ad000e2aac479887911ea229c42e865d0dce129406680430e3617542d380a10f46001c17682ef06f9014e006801302d6010600386e7155623ac59b865d15ca449447988791246272c0378963008201b40784041800e1b9c55588f310f219744e584a50e3623d445381c30a9e03342ea85a703de0284003892308fe1e8c1d782ed06f9004e0068013001a05ac07780ca80270044018400d8082003400880130c0e001c029805f8cc216b2009c013000d0106003800d0082144433083cb00a7157c22b4041800e0034009c9dd1396157c2bd400d801a0dbc009826d0d9e004e0068011008200340578052800703bc00b80570456086c001801280a7258c03780ef002e015c076822b0026050c0014041801a004402980410d9d014e003800d00221b9c32e8aab11d623b447a88f315ca2cdc577885d114e21e489285ed00a6139c2888639094a3afc189831500861a9c35486971aa6224c0664053996e0ff2020c007001a0044028801700ae0cbc0b980410a221984851875111d623b459b8aef072625fc4ba8cb700d62c9446f854f00e901060038057002e0cbc0b9805113ba272c33090a30ea2274c4758b3700d6234c0b080df0e96247a006c04123a2017c0068ba88063001c00b805700aa08ac197873308ea12e2006c00700a61b9c32e8031001a0e3c4f389e3124e1d4425288eb11ea) (ReplayFast.packedGroup 5 0x23ac47a88f30ec200ec59b885d114e21e4599816900860ebc4b540138002085450040118006003e00081410585002e0028003001627dc0d089f88017000c00b81a10585000e000800b000608540028211001e07b430d400f800e000410a80050eaa003c7a681cd1206156c500400f800e006c002400b8022002c00180010026279c4b28215001e27844f687d9222a17f4109811911b9004e0038001042a1d5420b86b88023000c00080170046015c10b812b065e05940088589005a00bc10340118092001a005c00300020d648a1800b000e0834000801f039a03f401980e48017000c0484009800e197c00081ff004a176486f4005800e00045b98023002e015c0b1822f013e05441fb811103f20d2406340038eaa00142b380030af6001a002c00100162e1c011836d06ca045c089874b1c420fdc0fe400393ce001c000802300062934068844d02c602245b987fb117d000e0018001042a2804010919f121d000e00080fd170e002c71840018012004400380030002002400980050e16084400c83d10d7a0f3c303831701ba03bc00a82cd02921e242428a0f0bba1d9a00cc007000a1c2c108831f07d10056003801d01de0144119819b0a4e2ce4227827523b200e4141814c8027000c0048001002600140528015078e00d200ac0070cba084435540058422015c00b800519ad004e00a89c3002613ec003870b13961984108805118aa0fa41888ab50b6e0e343ab827313a61b8429484230de627441bb88da8027001c4e18013064a07ac19489c50e060cfc10888eb11da20c45778125177a14a44e8401593b6084402b832f000a262a004c0030002119c8e84005865e1af425a80270e6200242ed4001800600040028015003200440188007002219743738211155623ac4798ae510f2449456a84231d923aac8aa8ea70dc619142fd83af06f209c41f4881106220abc24a4031800e27744e18047138a1d841d98446802b000c00080050032029400a80068033005c041826f002e00c402b8019000e017c3a84019865e262c1d788eb11da2cdc57780191f3d00c6003808313ba0cbc3aa898b075e111a00fc03d000d00160038001006219743a888eb000a474400382d70595001600386e71396258c7558129159e270a000c003000a00dc00f8001071e0c9a000c0070a4e0844008838f024627843b08001104e2cca00fc0050a6e00dc0028003003e07a47a68903165e34b4288401f803e077401b8005007e0f2c3aa8007108215b42da403f803e077401b80050796001c0018051000e1d5426585230cba1b9c0d388410b3a153c28f846d0d96032408d401f800600dc00281dd003e)) (q (ReplayFast.packedGroup 3 0x23cc5978ad3114e21e42fc86b3012a173c2ea82b90396196c246843901e6227c56e85af0bf6130429a8b108013002c002800100460d1c2b3800f00520022007c007001600140008023068e197413180128017000c005800f13f203bc0d0878d035a400c0328d80801f003c005c01113ce000c000821513c202b43ec800b13ed00460018011000e000455588ed15de005400b87d90159005e0008391042a259a00ac001002609940564011802e002e197800102ca000448b80fc800700440058003000e0004011814b04d20892008c0110007001c000800313f2278c4f3800b0cba008c10a80e506da1d444f0874b1bfe) (q (ReplayFast.packedGroup 2 0x8c1a382150cba293c4ab8a371426129419f800f1512108c10f800d0022437c29585610ea212fc16688f511e6222c35e88a710f2167c029809505721792008c00100460d1c5b980050e1604443fd8b6506d2238c3a3802b02ce019436c81b8801f001c25280230cba142408e90df0ac21d4447588ed11ea) (ReplayFast.packedGroup 1 0x20574005800300022e1c0a9400380060814005800100460d1c0018009000a03bc3c6900306da0d0c0888592800b001c00080ad000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443280 : (runProg 6 (evenMask 217) (s2443280,get4 s2443280 0) p2443280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h84 h92 h94 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443280 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z787 96),(R Z4053 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1723,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z315 7),Z3712,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z961,Z4140,Z961,Z961⟩,(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u71 Z1163 71),(R Z2166 u122 122),Z2843⟩,⟨⟨(R Z621 u5 5),Z3959,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1384,Z2367,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z833,Z4085,Z833,Z833⟩,Z1765,Z2573⟩,⟨⟨(R u7 Z342 7),Z3758,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z4160,Z1023,Z1023⟩,Z2026,Z2765⟩,⟨⟨Z491,Z3902,Z491,Z491⟩,(R u84 Z1215 84),(R Z2222 u123 123),Z2889⟩,⟨⟨Z653,Z3978,Z653,Z653⟩,Z1473,Z2385,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3610,Z88,Z88⟩,⟨Z882,(R Z4104 u100 100),Z882,Z882⟩,(R u37 Z1873 37),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z396 1),Z3791,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1073 u69 69),(R u57 Z2070 57),Z2790⟩,⟨⟨Z535,Z3922,Z535,Z535⟩,(R u57 Z1253 57),(R u101 Z2307 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z703 u94 94),Z4016,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u96 Z1580 96),Z2432,Z3327⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3663,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,Z4121,Z907,Z907⟩,(R u101 (R Z1904 u69 69) 101),(R u60 Z2655 60)⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,(R Z1124 u94 94),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,(R (R Z1313 u30 30) u58 58),Z2342,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z4034,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2476,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3486,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z796 96),Z4057,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1728,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z320 71),Z3718,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1000 84),Z4145,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2740 101)⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,(R u71 Z1171 71),Z2170,Z2858⟩,⟨⟨Z629,Z3964,Z629,Z629⟩,(R (R Z1391 u92 92) u123 123),Z2372,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z61,Z3566,Z61,Z61⟩,⟨(R u65 Z847 65),Z4089,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1791,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1030,Z4167,Z1030,Z1030⟩,Z2030,Z2769⟩,⟨⟨Z503,Z3906,Z503,Z503⟩,(R u96 Z1222 96),Z2262,(R Z2906 u128 128)⟩,⟨⟨Z663,Z4001,Z663,Z663⟩,(R Z1496 u94 94),Z2394,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z4108 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1880 37),Z2633⟩,⟨⟨(R u65 Z415 65),Z3806,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1083,Z2086,Z2794⟩,⟨⟨Z545,Z3926,Z545,Z545⟩,(R u121 Z1270 121),(R u101 Z2317 101),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z713 7),Z4021,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1584 96),Z2439,Z3335⟩⟩,⟨⟨⟨Z264,Z3672,Z264,Z264⟩,⟨Z915,Z4125,Z915,Z915⟩,(R u37 Z1908 37),(R u60 Z2664 60)⟩,⟨⟨Z452,Z3854,Z452,Z452⟩,(R Z1128 u94 94),(R (R Z2143 u44 44) u58 58),Z2813⟩,⟨⟨Z585,Z3946,Z585,Z585⟩,(R (R Z1338 u92 92) u122 122),Z2346,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z749 71),Z4039,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2484 u128 128),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z803 96),Z4061,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1735,Z2545⟩,⟨⟨(R u71 Z330 71),Z3733,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1008 84),Z4149,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u101 (R u71 Z1988 71) 101),Z2753⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z2869⟩,⟨⟨Z637,Z3969,Z637,Z637⟩,(R u60 (R u28 Z1404 28) 60),Z2376,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4093,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1819,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1051,Z2052,Z2773⟩,⟨⟨Z519,Z3913,Z519,Z519⟩,(R u84 Z1227 84),Z2276,(R Z2910 u128 128)⟩,⟨⟨(R Z678 u30 30),Z4007,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1565,Z2409,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z4113 u100 100),Z897,Z897⟩,(R u101 Z1890 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3822,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1100 u30 30),(R u121 Z2102 121),Z2798⟩,⟨⟨(R u28 Z554 28),Z3930,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u121 Z1277 121),Z2330,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u7 Z720 7),Z4025,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u96 Z1589 96),(R (R Z2458 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨Z287,Z3689,Z287,Z287⟩,⟨(R Z938 u20 20),Z4131,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1931,(R u84 Z2686 84)⟩,⟨⟨Z457,Z3861,Z457,Z457⟩,(R u7 Z1139 7),Z2148,Z2829⟩,⟨⟨(R Z596 u92 92),Z3950,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1342 28),Z2354,(R u121 Z3143 121)⟩,⟨⟨Z762,Z4043,Z762,Z762⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3443⟩⟩⟩,⟨⟨⟨⟨Z35,Z3527,Z35,Z35⟩,⟨(R u1 Z814 1),(R Z4080 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1757,(R Z2563 u58 58)⟩,⟨⟨Z334,Z3754,Z334,Z334⟩,⟨(R (R u84 Z1018 84) u92 92),Z4154,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2011,Z2758⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,(R (R Z1207 u20 20) u32 32),(R Z2217 u123 123),(R Z2881 u64 64)⟩,⟨⟨(R Z647 u69 69),Z3973,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u30 30),Z2380,Z3231⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,Z4100,Z869,Z869⟩,(R Z1840 u44 44),Z2600⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,Z1058,(R Z2059 u100 100),Z2783⟩,⟨⟨Z525,Z3917,Z525,Z525⟩,(R u57 Z1242 57),(R u37 Z2291 37),(R u57 Z2925 57)⟩,⟨⟨(R Z699 u94 94),Z4011,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1571,Z2420,Z3321⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3653,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),Z4117,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1896 101),(R u60 Z2649 60)⟩,⟨⟨Z436,Z3826,Z436,Z436⟩,Z1105,Z2117,Z2802⟩,⟨⟨(R Z568 u44 44),Z3936,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1288,Z2336,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z733 71),Z4029,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1595,Z2463,Z3359⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3703,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z948 84),Z4135,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨⟨Z461,Z3866,Z461,Z461⟩,(R u7 Z1148 7),Z2156,Z2834⟩,⟨⟨Z602,Z3954,Z602,Z602⟩,Z1358,Z2361,Z3155⟩,⟨⟨Z776,Z4048,Z776,Z776⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57),Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3477,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z790 96),Z4054,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3713,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z969,Z4141,Z969,Z969⟩,(R u101 Z1940 101),(R u101 Z2732 101)⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,(R u71 Z1165 71),(R Z2167 u122 122),Z2850⟩,⟨⟨(R Z625 u5 5),Z3961,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1388 u92 92),Z2368,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4086,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1773,Z2579⟩,⟨⟨(R u7 Z343 7),Z3759,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1025,Z4161,Z1025,Z1025⟩,Z2027,Z2766⟩,⟨⟨Z492,Z3903,Z492,Z492⟩,(R u96 Z1217 96),Z2250,Z2897⟩,⟨⟨Z656,Z3979,Z656,Z656⟩,Z1485,Z2388,Z3252⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z883,(R Z4105 u100 100),Z883,Z883⟩,(R u37 Z1875 37),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z2791⟩,⟨⟨Z538,Z3923,Z538,Z538⟩,(R u57 Z1254 57),(R u101 Z2310 101),(R u121 Z2939 121)⟩,⟨⟨(R Z704 u94 94),Z4017,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u96 Z1581 96),Z2434,Z3328⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3665,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z908,Z4122,Z908,Z908⟩,Z1905,(R u60 Z2658 60)⟩,⟨⟨Z447,Z3835,Z447,Z447⟩,Z1125,(R (R Z2140 u44 44) u58 58),Z2807⟩,⟨⟨Z579,Z3942,Z579,Z579⟩,Z1322,Z2343,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z745 71),Z4036,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z2479,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z798 96),Z4058,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1729,Z2537⟩,⟨⟨(R u71 Z321 71),Z3719,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1002 84),Z4146,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z479,Z3880,Z479,Z479⟩,(R u71 Z1172 71),(R (R Z2191 u44 44) u59 59),Z2859⟩,⟨⟨Z631,Z3966,Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2373,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4090,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1813 u100 100),Z2590⟩,⟨⟨(R u71 Z364 71),Z3769,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,Z2031,Z2770⟩,⟨⟨Z509,Z3907,Z509,Z509⟩,(R u96 Z1223 96),(R (R Z2270 u100 100) u124 124),(R Z2907 u128 128)⟩,⟨⟨(R Z673 u30 30),Z4004,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1497 u94 94),Z2401,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3635,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z4109 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1885 37),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3811,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R u121 Z2093 121),Z2795⟩,⟨⟨Z546,Z3927,Z546,Z546⟩,(R u121 Z1271 121),(R u101 Z2320 101),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z714 7),(R Z4022 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u96 Z1585 96),Z2444,Z3337⟩⟩,⟨⟨⟨Z267,Z3674,Z267,Z267⟩,⟨Z917,Z4128,Z917,Z917⟩,(R u37 Z1910 37),Z2674⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1129,Z2144,Z2815⟩,⟨⟨Z587,Z3947,Z587,Z587⟩,(R (R Z1339 u94 94) u122 122),Z2347,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z751 71),Z4040,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z2485 u128 128),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z804 96),Z4063,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1737,Z2551⟩,⟨⟨(R u71 Z331 71),Z3742,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1009 84),Z4151,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u101 (R u71 Z1997 71) 101),Z2754⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,Z1186,Z2198,Z2871⟩,⟨⟨Z638,Z3970,Z638,Z638⟩,(R u60 (R u28 Z1410 28) 60),Z2377,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4094,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1824,Z2594⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1053,Z2053,Z2778⟩,⟨⟨Z520,Z3914,Z520,Z520⟩,(R u96 Z1228 96),(R u37 Z2278 37),(R Z2911 u128 128)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1566,Z2411,Z3317⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z899,Z4114,Z899,Z899⟩,(R u101 Z1891 101),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z427 65),Z3823,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1101 u30 30),(R u121 Z2106 121),Z2799⟩,⟨⟨(R u28 Z558 28),Z3931,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z1279 121),Z2332,Z3105⟩,⟨⟨(R u7 Z722 7),Z4026,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1590,(R (R Z2460 u44 44) u64 64),Z3351⟩⟩,⟨⟨⟨Z290,Z3692,Z290,Z290⟩,⟨(R u84 Z944 84),Z4132,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u101 Z1932 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z458,Z3862,Z458,Z458⟩,(R u7 Z1143 7),Z2150,Z2830⟩,⟨⟨(R Z597 u92 92),Z3951,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1344 28),Z2356,(R u121 Z3144 121)⟩,⟨⟨Z765,Z4044,Z765,Z765⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),Z4081,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1758,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3755,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4156,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2022,Z2760⟩,⟨⟨Z487,Z3896,Z487,Z487⟩,(R u84 Z1209 84),(R Z2219 u123 123),(R Z2884 u64 64)⟩,⟨⟨(R Z649 u69 69),Z3974,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1470 u30 30),Z2381,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z871,Z4101,Z871,Z871⟩,(R Z1842 u44 44),Z2601⟩,⟨⟨Z387,Z3786,Z387,Z387⟩,Z1062,(R Z2060 u100 100),Z2784⟩,⟨⟨Z526,Z3919,Z526,Z526⟩,(R u57 Z1244 57),(R u37 Z2294 37),(R u57 Z2926 57)⟩,⟨⟨Z700,Z4012,Z700,Z700⟩,Z1572,Z2424,Z3322⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3656,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),Z4118,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1898 101),Z2650⟩,⟨⟨Z440,Z3828,Z440,Z440⟩,Z1106,Z2122,Z2803⟩,⟨⟨Z573,Z3937,Z573,Z573⟩,(R u28 Z1290 28),Z2339,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z736 71),Z4030,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1597,Z2465,Z3382⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3707,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z950 84),Z4136,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨Z467,Z3868,Z467,Z467⟩,(R u7 Z1149 7),Z2158,Z2837⟩,⟨⟨Z605,Z3955,Z605,Z605⟩,(R Z1367 u59 59),Z2362,Z3158⟩,⟨⟨(R Z779 u32 32),Z4049,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3479,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z794 96),Z4055,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1726,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3715,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u84 Z997 84),Z4142,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1941 101),(R u101 Z2734 101)⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,(R u71 Z1167 71),(R Z2168 u122 122),Z2855⟩,⟨⟨Z626,Z3962,Z626,Z626⟩,(R (R Z1389 u92 92) u123 123),Z2369,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4087,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1787,Z2586⟩,⟨⟨(R u7 Z344 7),Z3760,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1027,Z4163,Z1027,Z1027⟩,Z2028,Z2767⟩,⟨⟨Z493,Z3904,Z493,Z493⟩,(R u96 (R u84 Z1219 84) 96),Z2253,Z2898⟩,⟨⟨Z657,Z3999,Z657,Z657⟩,(R Z1494 u94 94),Z2389,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R Z4106 u100 100),Z884,Z884⟩,(R u37 Z1876 37),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z401 1),Z3803,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1076,(R u57 Z2076 57),Z2792⟩,⟨⟨Z540,Z3924,Z540,Z540⟩,(R u121 Z1265 121),(R u101 Z2311 101),(R u121 Z2940 121)⟩,⟨⟨Z705,Z4018,Z705,Z705⟩,(R u96 Z1582 96),Z2435,Z3331⟩⟩,⟨⟨⟨Z247,Z3666,Z247,Z247⟩,⟨Z909,Z4123,Z909,Z909⟩,(R u37 Z1906 37),Z2659⟩,⟨⟨Z450,Z3839,Z450,Z450⟩,(R Z1126 u94 94),(R (R Z2141 u44 44) u58 58),Z2808⟩,⟨⟨Z581,Z3943,Z581,Z581⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2344,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z746 71),Z4037,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z2482 u128 128),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z800 96),Z4059,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1732,Z2541⟩,⟨⟨(R u71 Z327 71),Z3722,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1003 84),Z4147,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,(R u71 Z1174 71),(R (R Z2193 u44 44) u59 59),Z2860⟩,⟨⟨Z632,Z3967,Z632,Z632⟩,(R u28 Z1397 28),Z2374,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4091,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1814 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3775,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),Z2034,Z2771⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u96 (R u84 Z1225 84) 96),(R (R Z2274 u100 100) u124 124),Z2908⟩,⟨⟨(R Z675 u30 30),(R Z4005 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1498 u94 94),Z2404,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R Z4110 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z421 65),Z3820,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1095,(R u121 Z2096 121),Z2796⟩,⟨⟨(R u28 Z549 28),Z3928,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z1274 121),Z2325,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z716 7),Z4023,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 Z1586 96),Z2450,Z3338⟩⟩,⟨⟨⟨Z284,Z3675,Z284,Z284⟩,⟨Z932,Z4129,Z932,Z932⟩,(R u37 Z1911 37),(R u84 Z2677 84)⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,(R u7 Z1135 7),Z2145,Z2817⟩,⟨⟨(R Z593 u92 92),(R Z3948 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2348,(R u121 Z3138 121)⟩,⟨⟨Z754,Z4041,Z754,Z754⟩,Z1659,(R Z2486 u128 128),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,Z4064,Z806,Z806⟩,Z1755,Z2560⟩,⟨⟨(R u71 Z332 71),Z3746,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1012 84),Z4152,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u101 (R u71 Z1999 71) 101),Z2755⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,Z1198,Z2201,Z2878⟩,⟨⟨Z641,Z3971,Z641,Z641⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2378,Z3225⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z4096,Z859,Z859⟩,Z1830,Z2595⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,Z2057,Z2780⟩,⟨⟨Z522,(R Z3915 u100 100),Z522,Z522⟩,Z1235,(R u37 Z2284 37),(R u57 Z2923 57)⟩,⟨⟨Z685,Z4009,Z685,Z685⟩,Z1568,Z2414,Z3318⟩⟩,⟨⟨⟨Z156,Z3651,Z156,Z156⟩,⟨(R u84 Z901 84),Z4115,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u101 Z1892 101),Z2647⟩,⟨⟨(R u65 Z430 65),Z3824,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1102 u30 30),(R u121 Z2109 121),Z2800⟩,⟨⟨(R u28 Z560 28),Z3932,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u121 Z1280 121),Z2333,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z725 7),Z4027,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3352⟩⟩,⟨⟨⟨Z293,Z3699,Z293,Z293⟩,⟨(R u84 Z945 84),Z4133,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 Z1933 101),Z2700⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,(R u7 Z1145 7),Z2152,Z2832⟩,⟨⟨(R Z598 u92 92),Z3952,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1347 28),Z2358,(R u121 Z3149 121)⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4083,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1760 u100 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z340 7),Z3756,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4157,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2023,Z2762⟩,⟨⟨Z488,Z3897,Z488,Z488⟩,(R u96 Z1210 96),(R Z2220 u123 123),(R Z2885 u64 64)⟩,⟨⟨(R Z651 u69 69),Z3975,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1471 u30 30),Z2382,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z873,Z4102,Z873,Z873⟩,(R Z1843 u44 44),Z2606⟩,⟨⟨(R u1 Z389 1),Z3787,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1070 u69 69),Z2064,Z2786⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,(R u57 Z1245 57),Z2299,(R u57 Z2927 57)⟩,⟨⟨(R Z701 u94 94),Z4013,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1574 u32 32),Z2427,Z3324⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3658,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z905 84),Z4119,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1899 101),(R u60 Z2652 60)⟩,⟨⟨Z441,Z3829,Z441,Z441⟩,Z1109,Z2126,Z2804⟩,⟨⟨Z574,Z3938,Z574,Z574⟩,(R u28 Z1291 28),Z2340,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z739 71),Z4032,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1598,Z2466,Z3384⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3708,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z952 84),Z4138,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1937 101),(R u37 Z2719 37)⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u71 Z1158 71),Z2161,Z2839⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,Z1379,Z2365,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z783 u32 32),Z4051,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2511,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3483,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4056,Z795,Z795⟩,Z1727,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z319 71),Z3716,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z999 84),Z4143,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1957,(R u101 Z2736 101)⟩,⟨⟨Z477,Z3878,Z477,Z477⟩,(R u71 Z1169 71),(R Z2169 u122 122),Z2856⟩,⟨⟨Z628,Z3963,Z628,Z628⟩,(R (R Z1390 u92 92) u123 123),Z2371,Z3192⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4088,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1788,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1028,Z4164,Z1028,Z1028⟩,Z2029,Z2768⟩,⟨⟨Z497,Z3905,Z497,Z497⟩,(R u84 Z1221 84),Z2256,Z2901⟩,⟨⟨Z659,Z4000,Z659,Z659⟩,(R Z1495 u94 94),Z2392,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3632,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),(R Z4107 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u37 Z1879 37),Z2627⟩,⟨⟨(R u1 Z405 1),Z3805,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1082,(R u57 Z2080 57),Z2793⟩,⟨⟨Z541,Z3925,Z541,Z541⟩,(R u121 Z1268 121),(R u101 Z2313 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z710 7),Z4020,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1583 96),Z2437,Z3333⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,⟨Z910,Z4124,Z910,Z910⟩,(R u37 Z1907 37),(R u60 Z2661 60)⟩,⟨⟨Z451,Z3840,Z451,Z451⟩,(R Z1127 u94 94),(R Z2142 u58 58),Z2811⟩,⟨⟨Z583,Z3944,Z583,Z583⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2345,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z748 71),(R Z4038 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2483,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z801 96),Z4060,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1734,Z2544⟩,⟨⟨(R u71 Z328 71),Z3724,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1006 84),Z4148,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u37 (R u7 Z1974 7) 37),Z2748⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,(R u71 Z1175 71),(R (R Z2194 u44 44) u59 59),Z2862⟩,⟨⟨Z635,(R Z3968 u100 100),Z635,Z635⟩,(R u60 (R u28 Z1398 28) 60),Z2375,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4092,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1817,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1050,Z2051,Z2772⟩,⟨⟨Z514,Z3912,Z514,Z514⟩,(R u96 (R u84 Z1226 84) 96),(R (R Z2275 u100 100) u124 124),(R Z2909 u128 128)⟩,⟨⟨(R Z677 u30 30),Z4006,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1553,Z2408,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,(R Z4112 u100 100),Z895,Z895⟩,(R u101 Z1889 101),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3821,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1098 u30 30),(R u121 Z2100 121),Z2797⟩,⟨⟨(R u28 Z552 28),Z3929,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u121 Z1276 121),Z2329,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z719 7),Z4024,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u96 Z1588 96),(R (R Z2456 u44 44) u64 64),Z3339⟩⟩,⟨⟨⟨Z286,Z3677,Z286,Z286⟩,⟨Z935,Z4130,Z935,Z935⟩,(R u37 Z1913 37),(R u84 Z2680 84)⟩,⟨⟨Z456,Z3860,Z456,Z456⟩,(R u7 Z1137 7),Z2147,Z2824⟩,⟨⟨(R Z595 u92 92),Z3949,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1341,Z2349,(R u121 Z3142 121)⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3525,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,(R Z4079 u100 100),Z811,Z811⟩,Z1756,(R Z2562 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3752,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4153,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2757⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,(R (R Z1203 u20 20) u32 32),Z2203,(R Z2880 u64 64)⟩,⟨⟨Z644,Z3972,Z644,Z644⟩,Z1447,Z2379,Z3226⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z4099,Z864,Z864⟩,(R Z1839 u44 44),Z2597⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1056,(R Z2058 u100 100),Z2781⟩,⟨⟨Z523,(R Z3916 u100 100),Z523,Z523⟩,(R u57 Z1239 57),(R u37 Z2290 37),(R u57 Z2924 57)⟩,⟨⟨Z691,Z4010,Z691,Z691⟩,Z1569,Z2418,Z3319⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨(R u84 Z902 84),Z4116,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1895 101),Z2648⟩,⟨⟨(R u65 Z431 65),Z3825,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1103,Z2112,Z2801⟩,⟨⟨(R u28 Z563 28),Z3935,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1282,Z2335,(R u57 Z3110 57)⟩,⟨⟨Z728,Z4028,Z728,Z728⟩,Z1594,Z2462,Z3353⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3701,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z947 84),Z4134,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,(R u7 Z1146 7),Z2154,Z2833⟩,⟨⟨Z599,Z3953,Z599,Z599⟩,(R u28 Z1349 28),Z2359,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4046,Z773,Z773⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z830 1),Z4084,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1761 u100 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3757,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4158,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2025,Z2764⟩,⟨⟨Z489,Z3898,Z489,Z489⟩,(R u96 (R u84 Z1213 84) 96),(R Z2221 u123 123),Z2886⟩,⟨⟨Z652,Z3976,Z652,Z652⟩,(R Z1472 u30 30),Z2383,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨Z87,Z3609,Z87,Z87⟩,⟨Z881,(R Z4103 u100 100),Z881,Z881⟩,(R Z1844 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z392 1),Z3789,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z2788⟩,⟨⟨Z531,Z3921,Z531,Z531⟩,(R u57 Z1248 57),(R u101 Z2304 101),(R u57 Z2928 57)⟩,⟨⟨(R Z702 u94 94),Z4015,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1578 u32 32),Z2430,Z3325⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3661,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),Z4120,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1901 101),Z2653⟩,⟨⟨Z444,Z3830,Z444,Z444⟩,(R Z1123 u94 94),Z2135,Z2805⟩,⟨⟨Z576,Z3939,Z576,Z576⟩,(R u28 Z1302 28),Z2341,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z740 71),Z4033,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1605,Z2472,Z3385⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3710,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z958,Z4139,Z958,Z958⟩,(R u101 Z1938 101),Z2722⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,(R u71 Z1161 71),(R Z2164 u122 122),Z2841⟩,⟨⟨(R Z620 u5 5),Z3958,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1381,Z2366,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z785,Z4052,Z785,Z785⟩,Z1712,(R u121 Z2516 121),Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443280 ok2443280)
