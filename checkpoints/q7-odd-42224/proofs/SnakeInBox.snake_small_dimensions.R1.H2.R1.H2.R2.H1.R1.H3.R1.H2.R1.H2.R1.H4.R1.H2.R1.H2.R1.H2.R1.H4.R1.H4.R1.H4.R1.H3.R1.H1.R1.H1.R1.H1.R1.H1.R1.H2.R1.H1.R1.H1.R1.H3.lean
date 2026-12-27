import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260681) (lf 286739) (lf 286739)) (node (lf 725166411895472272) (lf 12214362166) (lf 725166411895472272) (lf 725166411895472272)) (lf 6778560517) (lf 7181475939)) (node (node (lf 1302673) (lf 3424585) (lf 1302673) (lf 1302673)) (node (lf 15637717129) (lf 15436734566) (lf 15637717129) (lf 15637717129)) (lf 909391) (lf 16040960235)) (node (node (lf 99516071190661) (lf 3359091) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 119311441649815) (lf 140203773485287)) (node (node (lf 981886983952621714) (lf 102264782405656) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559979) (lf 123709890928797) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 13893058618) (lf 11476983971) (lf 11476983971)) (lf 1035941177349128326) (lf 13134568226422340206628)) (node (node (lf 11879456909) (lf 3424597) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353681) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 1794139) (lf 13577312605488242360368)) (node (node (lf 103914654638229) (lf 100066027552796) (lf 103914654638229) (lf 103914654638229)) (lf 139100905971869) (lf 69825498701915) (lf 1153060608667254972))) (node (node (node (lf 1122439) (lf 3326247) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 15301640256) (lf 99517413499043) (lf 99517413499043)) (lf 1695949) (lf 13208364209916567142438)) (node (node (lf 3422773267) (lf 3318163) (lf 3422773267) (lf 3422773267)) (node (lf 11068532859376786292748) (lf 138554572243056) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14698569875) (lf 139104396091621)) (node (node (lf 84122774184073) (lf 11543830572) (lf 84122774184073) (lf 84122774184073)) (lf 12617949348) (lf 14967070875) (lf 9445818463007429755056)) (node (node (lf 6375858207) (lf 100067101294636) (lf 6375858207) (lf 6375858207)) (lf 69823216705591) (lf 140202699612375) (lf 1153061709118554302))) (node (node (node (lf 42334217805837) (lf 3440955) (lf 42334217805837) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 15436636262) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7315628109) (lf 7584161893)) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 50029725442067) (lf 15033171975) (lf 50029725442067) (lf 50029725442067)) (lf 3691421721) (lf 68725987057693) (lf 8389615707)) (node (node (lf 18143888220177) (lf 102266661453876) (lf 18143888220177) (lf 18143888220177)) (lf 4362592305) (lf 123710025212065) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 15504023779)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 127554490237064) (lf 16913129596) (lf 127554490237064) (lf 127554490237064)) (lf 1958095) (lf 16846282987)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 999917878962176150) (lf 9372026984762366017742)) (node (node (lf 51129237069845) (lf 10201194520) (lf 51129237069845) (lf 51129237069845)) (lf 1126004373065261226) (lf 139103053717709) (lf 1711436586065690716))) (node (node (node (lf 13221568645) (lf 3195163) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 5436399625) (lf 130307497681093)) (node (node (lf 14026940553) (lf 3359063) (lf 14026940553) (lf 14026940553)) (node (lf 1053944579064430763) (lf 125359358771296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5839167571) (lf 62129722466349)) (node (node (lf 118209782161559) (lf 3539325) (lf 118209782161559) (lf 118209782161559)) (lf 1080961229026328720) (lf 6241869851) (lf 132507192107185)) (node (node (lf 121508719730829) (lf 13087506460) (lf 121508719730829) (lf 121508719730829)) (lf 1135011022429913244) (lf 69825498701855) (lf 69826438225983))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 17046683712) (lf 11611185285) (lf 11611185285)) (lf 1794255) (lf 1071984270166999238)) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (lf 95119232770189) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 88520954912905) (lf 12214919222) (lf 88520954912905) (lf 88520954912905)) (lf 103366241058964) (lf 1810525) (lf 811091)) (node (node (lf 14966595743) (lf 13087637548) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 9371954918371161129118) (lf 141304359002353))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515811) (lf 16913031292) (lf 15503515811) (lf 15503515811)) (lf 15906513101) (lf 132506789404901)) (node (node (lf 83417800140907063963435012) (lf 3441003) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 87421711769747) (lf 15435874311) (lf 87421711769747) (lf 87421711769747)) (lf 450585) (lf 68725718491165) (lf 8523833403)) (node (node (lf 53328528777233) (lf 12080242740) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 141302345474257) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (lf 1026937276964839618) (lf 15504007331)) (node (node (lf 5435957261) (lf 3440973) (lf 5435957261) (lf 5435957261)) (node (lf 32438747504683) (lf 123159530176596) (lf 32438747504683) (lf 32438747504683)) (lf 62128917192781) (lf 9224444023324234498218)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605713) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 10478164982626875817996) (lf 123155503644696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916399665325) (lf 9298167940976811344076) (lf 139105067049149))) (node (node (node (lf 11074183301) (lf 3178785) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404677) (lf 139650460008506) (lf 55528357404677) (lf 55528357404677)) (lf 1477237857080344584) (lf 1062977070778040484)) (node (node (lf 7674638256168252833928) (lf 3490135) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926672416811) (lf 139653010145376) (lf 59926672416811) (lf 59926672416811)) (lf 5839151123) (lf 68726792233005)) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405347) (lf 6107586587) (lf 141303419347121)) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 1720444884026638398))) (node (node (node (lf 9739988966106397196292) (lf 3375413) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 14228676692) (lf 15369281669) (lf 15369281669)) (lf 1925339) (lf 1071983720075411622)) (node (node (lf 945840594210685075) (lf 3375461) (lf 945840594210685075) (lf 945840594210685075)) (lf 103915728511117) (lf 1531274456545771540) (lf 130307497500845)) (node (node (lf 972865490711134356) (lf 1105984) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642742935) (lf 68725718605909) (lf 2056419)) (node (node (lf 12819095703) (lf 117659287601196) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 53332689952801) (lf 141304291885296))) (node (node (node (lf 918820095555379332) (lf 3506497) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875298467) (lf 14228774996) (lf 127005875298467) (lf 127005875298467)) (lf 13758931085) (lf 131957033582820)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 532505) (lf 123709890978005) (lf 16980599019)) (node (node (lf 87045020344130017658339344) (lf 123157382692916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1630403) (lf 9445746397716005191888) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 12482773050) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630279) (lf 59930162520101)) (node (node (lf 5436219409) (lf 3227987) (lf 5436219409) (lf 5436219409)) (node (lf 10994736874783114616866) (lf 138552693194836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 62128917192721) (lf 62129722712109)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914795126800) (lf 123159866687700) (lf 62129856913489)) (node (node (lf 121506840682651) (lf 138548666662936) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021037) (lf 9298154428528259072156) (lf 1153060609606910172))) (node (node (node (lf 73735) (lf 3326245) (lf 73735) (lf 73735)) (node (lf 10773348927598900822020) (lf 1695808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 745551) (lf 1892455)) (node (node (lf 3422724115) (lf 3277149) (lf 3422724115) (lf 3422724115)) (node (lf 59926672416781) (lf 139653278580836) (lf 59926672416781) (lf 59926672416781)) (lf 14698586323) (lf 132507057873069)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 16846135515) (lf 9445818464107210014896)) (node (node (lf 6375612447) (lf 131951865233436) (lf 6375612447) (lf 6375612447)) (lf 35738356211743) (lf 123710025195679) (lf 140204578824415))) (node (node (node (lf 684626317392527492) (lf 3506485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229436549) (lf 15033983072) (lf 125906229436549) (lf 125906229436549)) (lf 6241787981) (lf 7047274597)) (node (node (lf 46731190509587) (lf 3506533) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 121510330785989) (lf 9298240007368015970476)) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (lf 12282282134) (lf 68725987057749) (lf 3080296)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 1585320401457250336) (lf 3162371))) (node (node (node (lf 647185) (lf 3227973) (lf 647185) (lf 647185)) (node (lf 15637815463) (lf 15034081376) (lf 15637815463) (lf 15637815463)) (lf 8707854109071898083468) (lf 7449960547)) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 1540278906820018198) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 85772107743256) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104751532957909034) (lf 121510733455517) (lf 17114816731)) (node (node (lf 88521223381137) (lf 138550545711156) (lf 88521223381137) (lf 88521223381137)) (lf 5704884293) (lf 9445746397715736690848) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293449) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008894837821505688) (lf 13087719478) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (node (lf 96768164659336) (lf 16107044943) (lf 96768164659336) (lf 96768164659336)) (lf 1712335) (lf 15906726115)) (node (node (lf 117108257235077) (lf 3391859) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 122609976631495) (lf 131407411994799)) (node (node (lf 1286173) (lf 10201071640) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 139103322218701) (lf 1711436586065690716))) (node (node (node (lf 78582687194285503361908741) (lf 3277079) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (lf 5436399685) (lf 13134550210374361710628)) (node (node (lf 14026940557) (lf 3473749) (lf 14026940557) (lf 14026940557)) (node (lf 129204361715875) (lf 131955757547606) (lf 129204361715875) (lf 129204361715875)) (lf 1008921229322190992) (lf 62129722662957)) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (lf 16174686381) (lf 6376104027) (lf 13577312604388730732592)) (node (node (lf 121508719763613) (lf 102265050841116) (lf 121508719763613) (lf 121508719763613)) (lf 139100905906333) (lf 53332690034719) (lf 2089087))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 15435874368) (lf 125905692565667) (lf 125905692565667)) (lf 1679555) (lf 13208364209366475784230)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11068532857727317475340) (lf 139654083887216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8043744303020015894674) (lf 132507057823949)) (node (node (lf 119307280507029) (lf 12080021511) (lf 119307280507029) (lf 119307280507029)) (lf 12617949332) (lf 14698569883) (lf 1007715)) (node (node (lf 10805829787) (lf 102266124582956) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 140202699612319) (lf 1153061709118423230))) (node (node (node (lf 9887797112474236461060) (lf 3506491) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10847144912192639614982) (lf 16107044931) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 100344827939109294114897932) (lf 7584161893)) (node (node (lf 46731190509573) (lf 3457383) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 119311307415701) (lf 62129856929839)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (lf 450613) (lf 68725718556749) (lf 8389615675)) (node (node (lf 35736342732825) (lf 12080119860) (lf 35736342732825) (lf 35736342732825)) (lf 4362592289) (lf 141302345490649) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 117111747289221) (lf 15772459235)) (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (node (lf 127555161342088) (lf 17046683727) (lf 127555161342088) (lf 127555161342088)) (lf 1712209) (lf 16040943787)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622125) (lf 972895731106496662) (lf 8855513644349823500462)) (node (node (lf 51129237020685) (lf 13892780056) (lf 51129237020685) (lf 51129237020685)) (lf 1126004373065261210) (lf 121510330736797) (lf 208915598770268))) (node (node (node (lf 10000375941) (lf 3326235) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 7047094341) (lf 125909316706469)) (node (node (lf 11879587985) (lf 3408215) (lf 11879587985) (lf 11879587985)) (node (lf 1053944579064422562) (lf 126458870415456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 6376087635) (lf 141303419363561)) (node (node (lf 6936696433977169445004) (lf 10469629980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135011022429847708) (lf 69825364451415) (lf 1720444884832075870))) (node (node (node (lf 1140924421) (lf 3440943) (lf 1140924421) (lf 1140924421)) (node (lf 15369347237) (lf 1597519) (lf 15369347237) (lf 15369347237)) (lf 1925327) (lf 1071984270166999206)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (lf 130303739125925) (lf 46734814781461) (lf 132507057627309)) (node (node (lf 119307817394325) (lf 12482723847) (lf 119307817394325) (lf 119307817394325)) (lf 1499191) (lf 53332555817045) (lf 811059)) (node (node (lf 10671579287) (lf 11543371820) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 9371950412022486253726) (lf 141304359002337))) (node (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282355879) (lf 17046683715) (lf 12282355879) (lf 12282355879)) (lf 14027432077) (lf 15638257893)) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 102815008792731) (lf 15436144742) (lf 102815008792731) (lf 102815008792731)) (lf 4362510361) (lf 105180088500219139439820828) (lf 8255266875)) (node (node (lf 53330676293661) (lf 13893009460) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 141302345474209) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 131953610063926) (lf 3422871587) (lf 3422871587)) (lf 954875284410613892) (lf 15772442787)) (node (node (lf 3288473609) (lf 3457357) (lf 3288473609) (lf 3288473609)) (node (lf 32438613270563) (lf 125358553464916) (lf 32438613270563) (lf 32438613270563)) (lf 7584096337) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446957) (lf 119311441764505) (lf 1974385)) (node (node (lf 10478164980977407000588) (lf 125354526933016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 103916399665309) (lf 8265136760400524181660) (lf 141304224653501))) (node (node (node (lf 13221666949) (lf 3359011) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 548928) (lf 55528894275589) (lf 55528894275589)) (lf 1477237857751449608) (lf 1044961022799544484)) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 59926403964965) (lf 126459138850916) (lf 59926403964965) (lf 59926403964965)) (lf 6107586579) (lf 110016824881924623630434348)) (node (node (lf 7895918115861830975622) (lf 3506559) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 104576584825608357357961242) (lf 132507057660081)) (node (node (lf 8117414157133615890572) (lf 123155772080156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356244527) (lf 105785658223678075989245982) (lf 141304358985919))) (node (node (node (lf 9731907717) (lf 3391797) (lf 9731907717) (lf 9731907717)) (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (lf 1053962173398220994) (lf 1908841)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 130304812916909) (lf 1531270608053633044) (lf 139104127393965)) (node (node (lf 972861642219094152) (lf 1597575) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 51133398294557) (lf 2056403)) (node (node (lf 14966579351) (lf 123156845821996) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 53332555735073) (lf 141304291885280))) (node (node (node (lf 918828892453732493) (lf 3522881) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879637157) (lf 14362001487) (lf 11879637157) (lf 11879637157)) (lf 15906611405) (lf 1925227)) (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 52232641372183) (lf 110621361574202983892762670)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 1405158271735988248) (lf 139103322218715) (lf 16980599003)) (node (node (lf 88521357631641) (lf 125356405981236) (lf 88521357631641) (lf 88521357631641)) (lf 1728707) (lf 8302034753247350751392) (lf 3490053)))) (node (node (node (node (lf 4630585349) (lf 3227925) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 12482797626) (lf 11208532131) (lf 11208532131)) (lf 6912925767) (lf 57731139018789)) (node (node (lf 82209907429036952849055752) (lf 3277139) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 96218878664867) (lf 139652204838996) (lf 96218878664867) (lf 96218878664867)) (lf 101553901350691461298487312) (lf 68726792478821)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 119311374647448) (lf 62129856716849)) (node (node (lf 121506572230805) (lf 139648178307096) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021021) (lf 9298167940976408625308) (lf 1153060609606910140))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 14227767360) (lf 11611185315) (lf 11611185315)) (lf 876623) (lf 13208364209916567371846)) (node (node (lf 5570207763) (lf 3211615) (lf 5570207763) (lf 5570207763)) (node (lf 59926403915789) (lf 131956831289446) (lf 59926403915789) (lf 59926403915789)) (lf 14295916691) (lf 139104127639781)) (node (node (lf 13745439023113) (lf 10469212167) (lf 13745439023113) (lf 13745439023113)) (lf 3557072917) (lf 14832853147) (lf 8892402629997261095088)) (node (node (lf 2080595991) (lf 138548935098396) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 140202833862871) (lf 140204578824383))) (node (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 15301640259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7315529805) (lf 7584161895)) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 121510330785941) (lf 9298226494919463764140)) (node (node (lf 17044376608787) (lf 14228185172) (lf 17044376608787) (lf 17044376608787)) (lf 104465886920854) (lf 53332555767837) (lf 2056315)) (node (node (lf 35736342749213) (lf 138550008840236) (lf 35736342749213) (lf 35736342749213)) (lf 1144019321196298398) (lf 1585320401323032608) (lf 3187075))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (node (lf 15637733513) (lf 15301640271) (lf 15637733513) (lf 15637733513)) (lf 663631) (lf 8255299691)) (node (node (lf 86321931657349) (lf 3441009) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 1540282755446259734) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 94568200896536) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909018) (lf 139103053766813) (lf 17114816699)) (node (node (lf 123705863938201) (lf 139650057355316) (lf 123705863938201) (lf 123705863938201)) (lf 6778626117) (lf 9445746396616225063072) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3326217) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 12214460470) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55531042021381) (lf 7181492323)) (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (node (lf 127555161342116) (lf 16107823216) (lf 127555161342116) (lf 127555161342116)) (lf 1695943) (lf 15906726059)) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 122609976631447) (lf 140203773485231)) (node (node (lf 51129505521691) (lf 10201096216) (lf 51129505521691) (lf 51129505521691)) (lf 138001528627387) (lf 123709890863261) (lf 208915598884972))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 117660227125306) (lf 15235113123) (lf 15235113123)) (lf 4765294601) (lf 13134568226422339960868)) (node (node (lf 10805715081) (lf 3490133) (lf 10805715081) (lf 10805715081)) (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 1080978823360118928) (lf 68727060930637)) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833297) (lf 6241869907) (lf 132507192107241)) (node (node (lf 121506572181645) (lf 10469507100) (lf 121506572181645) (lf 121506572181645)) (lf 851282596235411612) (lf 69825498701911) (lf 69827243663455))) (node (node (node (lf 1368199) (lf 3326251) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 16107044928) (lf 125906229436579) (lf 125906229436579)) (lf 1794253) (lf 131407277777123)) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 11068532859376786243596) (lf 139654889193596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1744981) (lf 132507057823917)) (node (node (lf 119307817394327) (lf 12080701492) (lf 119307817394327) (lf 119307817394327)) (lf 12148048020) (lf 16846119067) (lf 1007699)) (node (node (lf 10805829783) (lf 11543248940) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 140202699579551) (lf 1153061708313116862))) (node (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 16107724912) (lf 11745419427) (lf 11745419427)) (lf 14027432133) (lf 860261)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (lf 4362526745) (lf 51132995575837) (lf 8523833451)) (node (node (lf 53328528777241) (lf 12080144436) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047604256) (lf 123710025179297) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 125907840311429) (lf 15369789603)) (node (node (lf 927837191354318982) (lf 3260747) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127555161325704) (lf 17047347326) (lf 127555161325704) (lf 127555161325704)) (lf 6510223437) (lf 15772442795)) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (lf 62125695688749) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 10477894764999764770828) (lf 116558433779736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1126003273486385306) (lf 139103053717661) (lf 141304224768189))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 1477237857751449668) (lf 130307497435301)) (node (node (lf 14027071633) (lf 3424599) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 5704933395) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 8255168603) (lf 141303419363505)) (node (node (lf 8117288054694580748428) (lf 13892812828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135011022027194524) (lf 69825364418591) (lf 1720444884832075838))) (node (node (node (lf 1677795333) (lf 3178801) (lf 1677795333) (lf 1677795333)) (node (lf 12148056197) (lf 1695939) (lf 12148056197) (lf 12148056197)) (lf 1794243) (lf 1044962122311188646)) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (lf 130304812884139) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 12483354682) (lf 119307280490633) (lf 119307280490633)) (lf 4228309015) (lf 68725987057755) (lf 679987)) (node (node (lf 12819095707) (lf 13892943916) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 1843297) (lf 141304358904033))) (node (node (node (lf 112711552966797) (lf 3408193) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 17047249022) (lf 15503581351) (lf 15503581351)) (lf 14832738501) (lf 16175145191)) (node (node (lf 83418980840614172431630340) (lf 3211631) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 7449468971) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 16107044871) (lf 120407194837147) (lf 120407194837147)) (lf 532533) (lf 105181121531399715726917660) (lf 8255135803)) (node (node (lf 53330676293657) (lf 116560312827956) (lf 53330676293657) (lf 53330676293657)) (lf 811075) (lf 141302345441489) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3490065) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 138550679928886) (lf 3422904355) (lf 3422904355)) (lf 1026932878448541828) (lf 8634112179769926238370)) (node (node (lf 5435957257) (lf 3342673) (lf 5435957257) (lf 5435957257)) (node (lf 58826892337187) (lf 126458065109076) (lf 58826892337187) (lf 58826892337187)) (lf 6510223377) (lf 62129722712165)) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (lf 62125695672337) (lf 123709622509721) (lf 62129856946257)) (node (node (lf 10478164982626875768844) (lf 126454038577176) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100906021045) (lf 9298167940976811344028) (lf 141304224522429))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 1597504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1477237857751433224) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840803) (lf 14967087323) (lf 141303419314353)) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 123710025195735) (lf 141304358887615))) (node (node (node (lf 10268778629) (lf 3424565) (lf 10268778629) (lf 10268778629)) (node (lf 125906229502117) (lf 14362894422) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 3424613) (lf 15944596496403) (lf 15944596496403)) (lf 130303739076749) (lf 1531274456545656852) (lf 9298240007368016167116)) (node (node (lf 972865490711134344) (lf 1105999) (lf 972865490711134344) (lf 972865490711134344)) (lf 12752183462) (lf 68725718605853) (lf 1859795)) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 1585320401457348688) (lf 141304291786976))) (node (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11208532105) (lf 14362992726) (lf 11208532105) (lf 11208532105)) (lf 14832738445) (lf 7449976939)) (node (node (lf 99516339626131) (lf 3342703) (lf 99516339626131) (lf 99516339626131)) (lf 91277957943850287122169894) (lf 1540282755446358086) (lf 132507192090855)) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 123709890977949) (lf 16980598971)) (node (node (lf 123705863954589) (lf 126455917625396) (lf 123705863954589) (lf 123705863954589)) (lf 1859779) (lf 9445746397716005191840) (lf 3514795)))) (node (node (node (node (lf 2483200005) (lf 3326229) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 13087752250) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 9731940489) (lf 3375445) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 132506252353741) (lf 59930565189677)) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849709) (lf 123159866687640) (lf 13577312605488510992464)) (node (node (lf 121506572230797) (lf 94568469331996) (lf 121506572230797) (lf 121506572230797)) (lf 103915996946589) (lf 1826911) (lf 1153060609606779068))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 14362001472) (lf 12148056227) (lf 12148056227)) (lf 876635) (lf 13208364209916567371814)) (node (node (lf 1812127763) (lf 3244383) (lf 1812127763) (lf 1812127763)) (node (lf 11068262641749675245580) (lf 138553901154406) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14698602707) (lf 130307900350637)) (node (node (lf 10330320810210796666888) (lf 10470088732) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 14967070931) (lf 9445818464107209818288)) (node (node (lf 6375596059) (lf 139648446742556) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 123710025162911) (lf 140203773386943))) (node (node (node (lf 24740957921293) (lf 3309881) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368103) (lf 15302418532) (lf 1368103) (lf 1368103)) (lf 5436448781) (lf 7584161895)) (node (node (lf 15944596496389) (lf 3359079) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486540) (lf 117112149942421) (lf 1957999)) (node (node (lf 32437673631771) (lf 14362001415) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 68725987057741) (lf 8523849851)) (node (node (lf 53328528793629) (lf 139649520484396) (lf 53328528793629) (lf 53328528793629)) (lf 1144019321196232862) (lf 123710025212121) (lf 3195139))) (node (node (node (lf 647215) (lf 3375433) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 15302516836) (lf 11879620745) (lf 11879620745)) (lf 647239) (lf 7449960491)) (node (node (lf 99516339658901) (lf 3457393) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 122610110881991) (lf 132507192058031)) (node (node (lf 981886983952629915) (lf 98966247473176) (lf 981886983952629915) (lf 981886983952629915)) (lf 11585104751532957843482) (lf 123709890928845) (lf 16846250171)) (node (node (lf 123705863938193) (lf 102266795671606) (lf 123705863938193) (lf 123705863938193)) (lf 6778691653) (lf 1859683) (lf 3211529))))) (node (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 1008894837687255184) (lf 13893025846) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 97926681115943859833552900) (lf 6913024035)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 1044931881714614408) (lf 16912449615) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1827023) (lf 16040943843)) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 999917878962176198) (lf 140203773452463)) (node (node (lf 15944730714125) (lf 13087473688) (lf 15944730714125) (lf 15944730714125)) (lf 855787295844155546) (lf 139103322218653) (lf 208915598884956))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 1017906985415508131) (lf 123157785346106) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 7047094343) (lf 128108474425541)) (node (node (lf 11879456905) (lf 3539285) (lf 11879456905) (lf 11879456905)) (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1728595) (lf 68727060930605)) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (lf 16174686353) (lf 8255152219) (lf 132507192107217)) (node (node (lf 121508719730837) (lf 10469531676) (lf 121508719730837) (lf 121508719730837)) (lf 1135011022429913260) (lf 53332690001951) (lf 69827243663423))) (node (node (node (lf 1630343) (lf 3457325) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 16912449600) (lf 12148121765) (lf 12148121765)) (lf 1925325) (lf 127008828350631)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 103915728511147) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 119307280507017) (lf 12214255623) (lf 119307280507017) (lf 119307280507017)) (lf 103366241058964) (lf 9224371956933029675162) (lf 1007667)) (node (node (lf 12819112095) (lf 11543273516) (lf 12819112095) (lf 12819112095)) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 1148555359906676926))) (node (node (node (lf 95118293082253) (lf 3277119) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 16912449603) (lf 12282290339) (lf 12282290339)) (lf 14832771277) (lf 925801)) (node (node (lf 46732801122309) (lf 3359083) (lf 46732801122309) (lf 46732801122309)) (lf 3288719399) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 10404369013426501148690) (lf 15301927012) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 532535) (lf 68725718556701) (lf 8523833435)) (node (node (lf 35736342732817) (lf 13087703092) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 123709890961617) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 125356540198966) (lf 3422855203) (lf 3422855203)) (lf 125908377182341) (lf 15772475619)) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (lf 7583965261) (lf 16846250155)) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446959) (lf 999917328870719638) (lf 9372026984762097385646)) (node (node (lf 10478164982626875818004) (lf 117657945423896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1126004372998013082) (lf 139103053652125) (lf 139105067180253))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 1477224662940811272) (lf 1062977070778040516)) (node (node (lf 14027202705) (lf 3473751) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 138553498501216) (lf 26941055131685) (lf 26941055131685)) (lf 6107619411) (lf 59930162339885)) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (lf 3959873587) (lf 6376087579) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 116558702215196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 105784551419033653416149022) (lf 1720444884831944766))) (node (node (node (lf 1677860873) (lf 3309873) (lf 1677860873) (lf 1677860873)) (node (lf 15369412773) (lf 14227767363) (lf 15369412773) (lf 15369412773)) (lf 1925315) (lf 1071984270166769830)) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (lf 130303739125901) (lf 1531274456545771588) (lf 139104127590573)) (node (node (lf 720660063086346376) (lf 524295) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691307031) (lf 53332555816989) (lf 1666398938913718322)) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 53332690051153) (lf 141304224686305))) (node (node (node (lf 774704907479523460) (lf 3440961) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503646887) (lf 14227767375) (lf 15503646887) (lf 15503646887)) (lf 15906480325) (lf 16175145189)) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 990910679573102740) (lf 110620845065368920025317422)) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (lf 434201) (lf 105181121517887267174711324) (lf 17114833147)) (node (node (lf 53330676293649) (lf 117659824472116) (lf 53330676293649) (lf 53330676293649)) (lf 1614019) (lf 141302345441441) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3522835) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644129827) (lf 139650191573046) (lf 6644129827) (lf 6644129827)) (lf 1026937276495052932) (lf 1876069)) (node (node (lf 5436088337) (lf 3195219) (lf 5436088337) (lf 5436088337)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 7583965201) (lf 68727060930667)) (node (node (lf 47830433718291) (lf 3539321) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446929) (lf 123709622493337) (lf 62129856946225)) (node (node (lf 103914654638235) (lf 131951596797976) (lf 103914654638235) (lf 103914654638235)) (lf 103916399599773) (lf 9298167940976811278492) (lf 139104127525053))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 647232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 647245) (lf 1062977070777794724)) (node (node (lf 1812111379) (lf 3195229) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416805) (lf 138553766936676) (lf 59926672416805) (lf 59926672416805)) (lf 14430150867) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 10200743943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840787) (lf 14832853203) (lf 9445818464107210014928)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (lf 69823350956091) (lf 140202833862875) (lf 141304358756543))) (node (node (node (lf 10268844169) (lf 3473717) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 15033172035) (lf 125905692565637) (lf 125905692565637)) (lf 5436448837) (lf 7047274597)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 6936768500368374268044) (lf 119311307530437) (lf 8855504637150434525356)) (node (node (lf 972865490711117960) (lf 1695879) (lf 972865490711117960) (lf 972865490711117960)) (lf 12752183446) (lf 53332555767885) (lf 16779067602)) (node (node (lf 8191210140627843104918) (lf 126455380754476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 1585320401457348640) (lf 141304157569248))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 15637733541) (lf 15033172047) (lf 15637733541) (lf 15637733541)) (lf 15906480269) (lf 7315742763)) (node (node (lf 117108525670547) (lf 3375473) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 11584834533905444192282) (lf 139103053766869) (lf 17114816747)) (node (node (lf 123705863954585) (lf 131953475846196) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 9445746397716005126304) (lf 3522821)))) (node (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 12482895930) (lf 15235063971) (lf 15235063971)) (lf 963883583311200390) (lf 13134568226422340206660)) (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (lf 123709085556881) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 3391869) (lf 87421443301523) (lf 87421443301523)) (lf 16174686383) (lf 123159866671256) (lf 13577312605488510992432)) (node (node (lf 121508719730843) (lf 98966515908636) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971885) (lf 53332690034775) (lf 1139548160517701820))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 15033172032) (lf 15369281699) (lf 15369281699)) (lf 12175328519692063703106) (lf 13208337187768711561254)) (node (node (lf 3422740499) (lf 3277151) (lf 3422740499) (lf 3422740499)) (node (lf 11068532859376786292772) (lf 139653412798566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14430134419) (lf 139104127639725)) (node (node (lf 88520954929301) (lf 11543085063) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 16846151899) (lf 9445818464106941382832)) (node (node (lf 6375596055) (lf 98967589650476) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 140202833862815) (lf 1153061709118554334))) (node (node (node (lf 24740957888517) (lf 3359035) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540137507) (lf 15435874371) (lf 56628540137507) (lf 56628540137507)) (lf 6241755205) (lf 860263)) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 14362402902) (lf 32437539397651) (lf 32437539397651)) (lf 4362526773) (lf 53332555702301) (lf 8389615723)) (node (node (lf 53330676293663) (lf 100067638165556) (lf 53330676293663) (lf 53330676293663)) (lf 1144019320927797406) (lf 123710025212113) (lf 3227907))) (node (node (node (lf 9961593105864873607174) (lf 3408201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637815461) (lf 15435874383) (lf 15637815461) (lf 15637815461)) (lf 778319) (lf 109412288176133265261609002)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 981886983818403986) (lf 100065759117336) (lf 981886983818403986) (lf 981886983818403986)) (lf 11585104749883086422042) (lf 139103322218709) (lf 16846119099)) (node (node (lf 123705863905425) (lf 12214337590) (lf 123705863905425) (lf 123705863905425)) (lf 5704818693) (lf 6913040483) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ac4ba8a8b0eb62f8c4de8759121624343fd87ed1202227c46987e104520d145da80d313ba134c26a823104561d243a684ab095a325c2634ac98ede25dc5368ac917c61dd43b98753067e2b44090835701a232760e6817c992b08a41a247e191a6227c64a862301c603643a486010c06000c26787df0aa61f8464dc88b087d32664868c08992f1a745724c95913e234c5b94b6f96de320a649c4a9099d32462ff861e961b17fc25484d3161a22744968900991f04a42854c8d87fa198c3124c8b86ae285a634c0cb18d132260728c8496e72dcc3114c8787fa2dda642c55b19070ff426a4c81875e0d5263fc11506ad31de3b78c7713f531f6096835898f704a41ab4c7982b20a3c1bf4c778ede31ca63ac121002d31ce1b68a4898e3099c1aa4c6f881218d2446c8b90fcb10fc3f2888c98db01b41704c6b85fa08841554c6983960602574c7510c162ba43cc4c67988a094414486310c6611bc0148412963f07dc58f4c6582520d62631c66b0509318626e841298bf1ebc5ed878698bb234c48f8c5b8c4231663a1878498af1d5c1c784b9039605ea623c577188d315649688a898a711cc342845298a3031c29d817a90cf203c4788866989f19843508c4d8eb22b743c24c4b84a20a22624c40909cd311e25c84ec988b0944207863298871bdc35b8736988312e42734c3f863e023261ec10309d5221e37d826f0c951f6e3ed8887087d131e3a784c70c3d30ee2ff8620987312643914c378eba1e1242ac32d067a21543c24c359222248a103c1cd02f1080e1018081040d30ce33a86790c3d30c60e785410b9130be25484f6985b10c404a842c98571d342694c298bfe18f2613c76906f130963a387ae984707ec51f4c219246307e48888a0982330440468c1d82d60f2c1c54c11853a3042600c29d1801306e063834298331b9438e4c178c1a18c260ac889087d2f8e1d08be298270e441c54c1187920e22167c2cf0361303e1e5808c981b0d9c4d04c0b865a0cf2604c6530eb1301e1e783d10119301652086c11489300e1e08a48980305ac0464bff853e0e325fec0ff17f7163425b84e897f305c42294bf787960d5a5fac5a50f5d2fce1b6899e97e30c6c0464bef875e0d5a5f6c3cd06ad2fae13583c906a52fa63aa84e897cf03d41a14be59272261c568834097c70d0c1a080f515a12f861d783e497bf25f41b6898297bb1dc43b9845297b72d0448e4bd98516086c1464bd784d602325eac32304960a325e9c0ef17552f46304862e979f1b3c3184bcd84822ed25e5c6090c652f261b3897e978f1b043184bc58a921e625e1c3230d921d025e0c721177f23ec5dec7ef121e1d625ddc3d506ad2ee6237846d0f312ede1378288976b0e7c1a04bb38ede1e625d8c0f106892ebe3bd838e975b1d7435687849757099c00b4ba9960218fa5d3c36714112e961b38a0c9747159c5d0c7630f0d211e16288470f09249647f8924973f290c5cecb9714812e6e1b189fe9733099c1414b978bfe195c31147f18c461fc446b4b9586c6282223bc2d705b211dc0384b93914a1d643fac7f512292e4646b88ff11452e3e3118b8d91a62e2e3f68b89921a1d625c3c2f9170b071c0464b8384ce0d623f8c33d0fe2215a5c0c7f9105d211e49288ff108d2b6e56d88d291f323e45bfc92111a52df6146828b0436096a5bdc23d06812de625c84e896ef12a42694829923620a25bac0f914392dce3a484d296e303c41a14b6f8bb62d3e5a7889e96db27141918a4496d71b3c3cd4b698ab613525b3caeb12192d9612389d494a3294400b4a1d8976034246ac91111a9253650e894d002d2d8e3e58a3e965f2cbc1f24b61968223125afc6130ead2d761e087ae96b701fc21f880b123622225acc35506b207440994b5787ee13aa5aac58d0f392d4e3b7879a919723344654b518bae247c5a7c921118d2d3625b850a96972c1447c4b49968223da5a3c0f906852cbe597892a91c324444704b458ab62d0e0f585d6968324b44954b3f922224c259ec911121d2cee304866b0c952ce631e8b3795fe242a59ac26f06aa1934327860f060e1c32599c4f7166324c4456c91111592cbe496886a965b05bc1c64b2b8b0a15d42294b298ff2216a593c4b70a0d2c963a78787120224b448e4b2381e612ec2744b218ace1e1a58fc1ff01192c76480874e963712a42b384d09633042c1a3481390f61fae03f87eb10252c5e2b085d6962b0c8c1424b1387ee134a588c6c504aa18c2587c32700ae0a2a586c4a90e9d215642a892296171fd44524b0985c20b7410e82aa960f21b4582c921123d2c0e12783449603234457fc92d11b92bf61278afb8cde0c9c14680a90e812be610f861495ef243c488886e95eb06540c7805f02be0574579c00300fe1f7448d880a95e3000c3f087de95df23fc46b48738ff221ca576c3cd07492bae490889e95d315cc2c1845295cf020404183d695cb000c21f87df1212222a571c0d306892b86228859890ab1fbc42a47e980061fac3f44adf8ec61e1256ec91f15b7248448648539242214a56cc3230e71213603f8319101224644264ad7848e0d0256ac7770ef2114a569c1fd03ea0232568c23d049a005a567c66d04de0a2a227c44f002d2b36248855f0bb52b2e2a7859f0bad2b261a0834301e2040411e8016958f25241b2c36712a10d7e1af836512f9) (ReplayFast.packedGroup 6 0xde43d68159051e1b7416e82d9034a01ac11d8d61802e048406887550ea61a426afc3971ab31df415083889a871f346a18d329a9b33d43c14d4b9742194c67a4cfb88ce11cc39e4591808601141a941998f0213146a58b9b0a9225440cc859114321d8c5d0891f124224341b789831a06290c1378cfb06360c84046812506b133ee1378c4f1482092c631459192a21e042628d4b17360dbc4c18c0f06421642629c29f002d06663c084c51a9633ec5cd802d0a9229140cc8c5314322e8448e891f06de24b44908983125624345b687591a9a0ebc6a9c9510cbe1994679ca4319e629026a6c65314921d743c08d590d8a339e3328a4098a725443c084c51a962e6c016836f13062db42c88c0f97ae0f246074591872e33ec03381f919d6349423385910a76354a0ccca4512a21e042628cfb173615240cc8a191742247c490890d06de260c6738d0f148106666a58cfb072e1dec1e68c1107120e2c6a6832500ce0a7c629819902de1644170801708ce009c6a44d438942350a6aec5ad0b562d6a0cecb2b05421df40ce82dc9063132c267419d872e0672404c5d5084613d20f8c07f03e2202448c88309ab71b1412586369ab329243e987ad0dba1ce26abc7010f812b7656e8786946315245d08d411461166622084490b31355608a81509aa733040d5486790ce01fa407c8f1101d35462d28ce09a9f08a41704c0198020b726a6c5390a760e2a6a5c441089216426a4c0b108ea019c2cc4d4786c60dbc4bf4d4584920a326a1c6f70d721cf26a0c75d0f0d34fe3be8452833b06741c64d3d8e8a1e0a265c7490996188a69dc1230a11346e487891112461e2a016cb9b0a9200b41b78a4913061d743c3891f1242243448e892d1256254451c8a350eb2194c32f86651486290413786091a3534e625484d09a6f1224242864e97af0d5c1aa812517ad34d633786369a6304840a74d1b99e6192c1d786dd0f5914de29b85350a0d343608a84f6805b34341b78b9b1a6200b44c14d0b8f8a1f0c244868906aa09bc385402d92a228e415685491a1600b42f081ff1a3500b651a8a3912a22eac2a488a90bce177468d83271a4a11d456a87c30f7e1bdc229857500ea00ac016814f06a20a0a68dcd330f8a1bfc68d808c9757015c02a8d3306ae0d540908baa9a670f4c1ea808c9153254451c8a3502ae055406981150252049451e84a909a2227449688a909ee16742fc84a1093a023456a83d30f8534c62a487cd13062914353878b123e2484486875912a228e451a86530cc2196c5208a430c1209bc67987b50c9534be24184a49a5b106c2548d2b8eb213e4694cc551215349e56e8ba09a4b015c0584ae1888e2b82691c65f1485347e3378d178d6a182c3184d0d86de152426287810b2a33ec6868d1713062e6c673c66f12a228e468f8ce7121e340448883f712462e843c58a190d260f3431b8357047e094463a4ce78cde254451c8d2307a60f54673808d01f603bc02b8bd9002d348e4a88a3919e6290c690c65f0eb1347e193831f011a34761ea8d1b824a0d5a68cc48909061cfa68bc54914823456356878b1a27247c4908d11921a343e33287589a1b1524685ca451a131a9c3c58d07923e24844868d058cce1d62681c65b0eb13406487890d12222484491889f19ff1e1c3a284ce99fb12a427c4c5d8d5a1a9c55a4b8b9716317267dc443089a164267cc029050533de3c58cf59716247a2cdc4930e4516562cd84450b2933ce335826f0c120d6c3268129083d33c63048cd6986b30d43c34cef84a218c2676c06719d6005c029824901620b5c24f82a108a533ae11d829f05ad33a614f822699cf0f541e9808d064e07e402b814f19cb0d441454ce3895e167c27a4ce18eba1eba66fc06703f206ca43cc90910f13376330875899b7243c48888fa99b3045427c47ff92121ffa66bc6fb0c913356308875699a710b427a8c5510f93346285850d097a17220a4c0a5004a052402c4c8b838e071452483671915333e3b18ccd8ac21e1a665c88f087d33261c88346998f0a9c1c74cc58aee151a661c49508652e161ac835706062e12656ccad1971330607d80ef002d32fe46b8620997b12a41fe84d31722187a65dc6050c0e2b9265cc55909a132de3a284d0996b09741ac4c9187fa3242659c39d068132c61fb86930c6932be25484d1195b229446689270f0d30863c48c2109a132ae20d863e9943099c5ac49258c761b7439e48d7924a235a413c6a10f091fe63fc88269017202c03f4ac98ede2b24650899a95931dbc5648a489953106c653c5ff0c752b263b78ca50ede29243b784c7153604141a28ac906ce285a652c36d13f5328e085834299430dc45244c9f839e060264bc87307c931de17b82a897c709bc1aa4bdd873e2b5a568c75915b630ea469c46908ce1e823c8cb6709a1131e3c8878d0ede131c55c8c770fdb093c1a047918ede29b45468bdd098e2ae43668c7711a60e843c8839f149226f43f689dc8fdf19a431847ed8ea2093c3188635068a194c33783f708ca034c56183130eb2243448787ed0fde227c4378b6916ee2ac45538ad106ce0f9450b8371075e0d5c094899a95a307640f185fb0a2a266a469c76f14da2a345ee84c715721b3463b87510f4211b41278634898f199426347fb8ab61f8624985da898f0ff463b876f14da2a345ee845512ee)) (q (ReplayFast.packedGroup 6 0x247c49689211256231c48685db0fb2122c4a88a39075e34cc1838a490fa61eb442c8758842f0b2450c8b9b042e0a3e4d2856701ca2e84494887510b6302c114829919e9085e1648a190ec60cb45cd8a371466253c3fa87591216243c48b892d122221d442f89011246216c3c387850ac6085c2a8828f01ce036c264874f19762f8c521428f8d260b2450c8763065a2e6c4a88a35005a302c1148529087e019c02b828f17a60a0a294c06b01f60a3a21fc95114722f5a147c1ad18f20b6a10bc763121e244449187870ac61e14485892d1202217c1968a371466253c1d7837b06f214a433b843f051e222c07380db099224243a787df042e000a3fac2990496339a14cc653050a09bc691428f875e1d8c1968951147228dc51982ad1216243c48b892d122221d442f892b1246216c1bc878518160a3c34986770452083416d843f00ce223c6998869149221143d682ed05311f6651c8a35175508de2ac8c0b197213543ac820d095a186c0108003046e1f6448c883485932e6c4a88a3905921fd40ff8b1f07922f5a3faca3912a21fd44d28567146a22945eb835706aa027c0528121027e099c00b8249006e0a341fb865315c334043ac48a5947e07643c083af038e0f341028a490fa602b43ae8787123a247c49689211256231c48687ad0bb61d6436e88598e32194c39f8a448feb07e460742c997360b2452287f5134a159c072885906ae0d54094826f147a290c25487911a052166522895114720f341e483cb149202343ae80570f0e313c42c47f59736254451c8a35005a0e5c607806719be33ac66042c99736254451c8a35005a0b244d2856701ca1fd451f88a506aa0d5c5eb82670242128400b80651a4922964d2856715c11fd64a88a39146a2b841aa835717ae099c094812100ae28f400b84a9049232e414688a50fea3022570c95114720f341e483cb149202343ae80570f0e2b3c48f8a4312422b564868d2085930e5c16483c9079602340338ae103621b2c35c8bf8864b24b458e42cf864a0c7404642c9859e0b2246ec29f07110b261cb88dd15c22cac03682c915a92cae1cb8c0103612b861cb806719be0b7407780fb18a52b561c3838902e234fa167c3970d961ae42298171059e0e1a46ec39705c2019c46e4a318efa0e2246ec39705c20b64636806b053a0a7c150808d002e114c0b580ef023e130406843db864202321ecc3db010e0f62444c43f0dde222448d88ec83332d04485402d805a06644e248a980aa0552421c90f0eba30d230cc0571a4a055c23a802b00e917a609783568b3314e429a87c2875311cc23a82dc833306640d4c36f130506660d48b9b03320ea44a88781098a16642cac32117ad06a65cd8199075225443c084c50b3216541b78983035207fc5eb41a9973606641d489510f0213142cc8bd717361e0426281990b2a0ea42cc8ae10a9206a42f48a190ec6186467945e992a228d40d4877b06ae0d540908267002e019469285e90bbe1f0a0d4c54914921d743c3891f124224340d48b2d148906a602b8083159e1c440d443a987520be41d7819912a21e042628599173600b45b683211a66023452483cb03a21d74518891d125a24ac417c7ad0dca290c23bc26f06b10ea60cc89a501ca1e0426285990b2a152419c8ad514320ea41b7898308ee25440ec8b1f05fe2e844948875105e216c0ca8c0b00b608a416b447795aa28643b1832d0f02066419c83a9075e269407289511466253c2628599173600b42a488a91a6629245d0891d125224b443a885f1256216c1bc837b0f5a302c147820d0cfa0bb40af8229053211dc421801915e122a656a8a190ec61524041808100ae0f7430c8a45189e2e8442cca41123e092c4908c99051918663c084c5033216545cd80570ec62694072854909422b3c3e688a91a92290c2ee85150a7228f43df865f0952106c36e84d1184222744528693125a23343a088dd10b219bc31d8c0b0c32290256ac3af033225443c084c50b3216545cd8549079a0f241e58a49011a1d743c3891d123e24b4490892b121a1eb41b78983163e1b744a88a3500ae06a452286e5148609bc14183590476092463a41a98942302405881a905aa0a320cec1290a1906660cc8b9b005a152451a8a391656067456a8d5f14321d8c1b7898319da2db256ac19d033228e451a8b2b12a22e6c0168549075e0dbc4c18b6d064234cc6078a4914321d7456a8bdb174133ce5228ced9a4e2cb20cecb9b03320dbc4c18a39146a2cac0ce8d5f143215245d0891f124224345d5cd530eb12cb64a88a39146a340c6278cf283531ce42f4873a833b07ec51c8a35165625442a483af1a8629140ce83970352069c50c876317422474496892b15aa29246998bab1a4a179c0ab4ad592a228e451a87ad0dba1b94521826f0c1e1944632841e833b0ebc0fd8a39146a2cac4a885750b0a15245968a19065a1d8c5d0891d125a217c1bc828f033a29246998ad500ce349416e85e90bbe1a043df419d9a8629142ba8a35147225445958b2d14321d8c1d7819d0d7a313c5204b2d83f61df41508c0f165a33b26a1c3af147228d459589510a921ae46a18a490eba06741cb81a9033e069c3c38a19123a0cb4496885f12560de43d6828f0dba0b6c11d82491ac106763ae8a39146a2cac4a88549033a28641968ba1123a24b442f892b06f6) (ReplayFast.packedGroup 6 0x12445264c318ed20f0c37487ac9847094c1a44c21876e299260ac6e50f55304634a86010c41303e1e287ae95e72bcc4974c0182b216742a34bf996921c7a5f8c7710d761e7a483c00b120d2f561d0879c97a7057c1bf4bcb822a0d724b3ca3912cd25560058954975f0ef41df87f297572dfc43f4b8791b6188a59fc769076e2fd24d4c9eb13512cb6340870a96570d541ac81d1163b03140994af9940e0054005801311cd2bce5bf862091f323e438f4ae9819a1d5a536c76917e929a60088009022129963b48a4a94c32fd45054a5d8bfa0fdc3114a598f562cc427a4a5587fa188a528c495091a280a526c6e1112d292e37287ac946b17fc31f49578016255a518c6c90f41280e2d085a916b517462e8872284330a4c303821892c727344ec86c70016258a4f3c0131161272625684d093530054009800b1199259e00a80130016238a481c79d0ee61e8436986bf1472259c00a8902930f1a8c646424184820d024b7c49116b5259e3ce87a10ee21dcc369800a92c7004c00a889a92bf2d043d6495b802a004c4744957802a004c4a64955802a004c45a4907802a241a444c2971111254e45f85ae92830a44579481388fa204c20e493d86261c8a49cc6330c6211bc209409b80ba125404d492d8ea613a2187c30f0d2e2d6a495c7010c1e1a42490c23b04ce0d641aa81250792023402b83210505047e0798121023e053c5f580570119247e14f8a310029246e305875692330f345d7491188e611bc276490f879a1dec1c4417380a602c208fc4bb023e05cc06849098f161e142aa85690ebe326a0bbc1770899241e00988fe920b0fbc27642a194720a840058a39053e0a84481c01311c524061cb8c1090ab1d8c42a401792de005a47ec96311f923c64b988f091d324e447448e79292239a471c95111c523364a288cc91ff256c52848c192be230245bc96b116d22d649e88b49163259c45848a592ee229244dc9411135222e3b9888a90cf00cc433445392ae114a434c95510d10fc602383f0883f121420f4421890a108244cc9571131107623e83e90839114e4a98452802b0054229400b8016114a009c01308a5005e532801691fb296400b48f194d2005a474c987002d239e501801691c728d400b48cd93ce005a460ca55002d22de5308016916b26a400b48b194ba005a452ca6d002d226e4e480169133293400b48699496005a226c44d002d0fc61f8801687e70fcc00b44438886005a1f7c3ef002d0fd61fa8016908321a4420483990d220e2415c86910552076434881c900f21a4403480590d2201203fc8c100fd000e46080029007230440147e391e21f8a400c8f1100112d648484b4907b242441e48219212208240dc9091035203648d880c912f246c60a45959236165243ac91b116d206648d8818818721d4061402390ea008a424c875109120ce48888329103244444048179242205a04dc8cd01351f9e46687e6912723344584885919a22123fbc8ff0fed224647f88fc910723fc471484b91fe220a40ac92d102914ce4968532843324b410c474f920e1d3a419c9050e9d205e481874e8cff23a433f481591ce19fa299c8b50a6512d644c84b49023226c25a480d912e12d2231c89108c51fde449846285eb212c17a421990660862061c8170185026e40a809a80ff204403f47f3901a01fa011c7f700451f9e3f9802280071f9c00147e38fc6000a450c00b18cd22262408888913f0fb465d488f87ea2ba2445c4b91989219e1f78c6090cb1f24621485f8cae30ea379c66f17a9098601e8260823b00ec08e4263807a098a25ac3eb09691bc624086f08ddf120437745b389021bca2d8c47f0b6516be23f85ae880f11fc2d8405187ce101a01cc03900a1107601f841c893711ec24d47df879a1f7a209c3ef0825016602080588947120c2514133808604ca09bc043026d04c60218130826b010c09a470b89121c2a2e4c4870b91130e1f984c288230fbc208441587de105220bc3ef082d1c2624487088e1b1224386470f89121c3a42dc3f515f118561fa86148b97121c2e545c7890e171a20fc3f1083d1c46244871088430fc42104149808205220cdc19b18a121662438c30908b197c515482f921e243448889211246227c407ccb70f0d132626487588feb203c03f47df8ef61f1a1e3c867078d1f763358bca8fb318243184677818a075a2cac7dd000514a6029828289931b944878b3f0f59129643a8864846f24b442f4217842e2e6c4a88a39046e02ac21f836f17ae260a21fc0ab170d08de11b82171736254451c836f0b2a260a164c32117e108de10b8b9b12a228e415683af05f208dc4d2856706de260c1648a190ec62e8448e892d16da0c844958d33011a2924092882e846f085c17c8b9b12a228e451a82ad005a1e041648a190ec608dc51f836f13062db41918321189e34cc0468a410fa207540e6824b0bee1294234846508d618dc0d881ad04f20b1c07780fb002e0f6e3068226846f0b2450c8763065a085c17c83af12a228e4519894f055a00b42ac8ba1123a247c4948923125a248443a89110642217c486885b114202341bc81cd046e034c0d682d1035d0b2610b82f91736254451c83cb07b5085e10b81a885331d2c310428f825a0d5a10bc2c914322e6c10b828f03b21d8c4a88a390f02308c0fd81f903e615640468ba1123a))) (q (q (ReplayFast.packedGroup 6 0xf4c1aa4e9981a63252013c285004e0a2a74bc6870ead3a5619080531a893a4e3aa84ec9af735ec27c4e918d4e30da0e5c0cb03953a3e137864b06aa0d640e88df29c3f1b9435086551c3e1c7c1d788f706aa2bfc12e8e6a9d1b17fc57f875d16b61fcc34d86eb102a20f43218e8b84220982744c3bd0dda1eb2743c251051936f60f5855b1b79387e3ae86a11c3d3a1611e824d11493a0e1e08a6c9d030e4c1a14e7f8eea0e541c54d8393420e846c14e7d849a0d226c1c9a117ce0d041a1823d1b052f1e1278bc696a30f8c5a84e7b8dba193a736ce6d125d39e651d8313139d39de521831313ad39d627484e701f20fba739c041008a0a2a738c5ff0caa18826decdbd0bad39a62d28c55168230bc1a68bf486bf0d7c4bf436b873a0d221b0c36b06c227fa1b5c36b1cd139be24484870f7d39b65828bac9cd717fc32a863c86c3278c1b089829cd30d7c4ef41cb839604ca733c27106b1257e3ae86e5186e2d2c48e83e112bd0a6614c833c814f0a1405382889ccb1144345838d019605ea731c047083d39862d28e5f83d61d7472ec56116a133363ae8ccc9cb71824128823f07e2193272cc42b0bb536ee1e683aa92ab26b44aa4b4f969e175252cc41b0b4a36ec3a1874914b1395e3ba877f1ac9395617f8303044d35a63bc8d689ca709141a04e51996e1e0a727c75f0d361e12726c4d31c971d2430f4e498a9e16842eb4e4789261752722c2210505390e1b68a189aeb18046ba4e418252144c5a64cbf997e2eb271fc6651c230ff42b38ae08aab15547084e3d8a921e8271dc54f0b42175271cc12502a938de0ab81c502a538d61fe84d29c6719b466b4e31845a2bc25e8c66917a138be0728c869c5b1bd4307864a9c57006c0284cf18cd233c2714ce010f09389e37d87bf03aa1f02712cd7b09e905b60b685469c47122c39f4e21966e190269ecb0515d634f4267469f8ebe1a7c3c24e1f8caa292a70ec6a1186d386e4e186ad14510c5e0418058861f0c5c352830e9c3322ec2034e178e9618fa5b0c7af16c2175a5fccbf90f59292e52586e517f1385607f84ee97b72f6c6704bab8c3e2eac2164e138a9a38463b087869c1f1574706c6a50f15382e3c3878508c2153464d4e0987fa334a703c5a70b3e2d6a702c8831145380e08a83589b1716746c54e018e86187a6ffc6a70f1537f61de8dfb877e2d6a6fcc3f709d91a5e34b875f0f0937de37486e116b532b6254855919592d465a887869beb009401882889be71ed418383dc9be32c143c54def84ba19026f6c48d16b536f66de88c69bd702d408e4de9829e045467e4de78cba106c2194de5904204726f1c6550dca329a654c6e5195137863a18d4c9bbf04141a24ddd8f3a1cbc3cf4dad9b5a13ea6edc60d0c6618c436684129bb3292c3a1863a8e371c6c4b787650f5933462868cd103aa17a2599c35506b20ebc08a8b330f61375e24985d8969f2d3c2674dcf8eca373a6eac4a909e9374e216863b10fb2bfc43e4dd1896e139a6e7c76716b5373607e83429b971d2431d4dc98c1e1d5a6e3c57709d125be24c896e9b8b2bfc31d4dc38e821cdc17d8710919f325c4674dc18d461c7a6dfc7730aee1e726decaeb09a136ee31d88e511c2224c49884f50e8a36225b7c49301be07942ad8b6e9b73187c6dbcb91099d36d60e485ca94ab17fc52a4db3896e1d5a6d8c2850512029c02c4daf88da18da6d6c89311c936ae126823d129936a6126844e9b17362c3df42578486095c2274da78c1219326d2c6091b41368e5648d609b4319bc5e34d9f86261a9c1f28b070f090bf617e8221054d30fe1938c3e9b3b0ff42ff841b197a2ddc44e88a315fe212c31d87150859366e1238391068104c60e281309b33139c6cbc4e91b2b00cc20a4333895e12c4572433186620ccc2ca4d93820a33226c8c75509d5363e3d58b490e39363638287c0969730dc5a5871e9b171b7431d4d898b4a1eaa6c3c61f0e92133a6c2c60d1621360e4d0810711cd19e633c83249b03248c60f84ce9aff12b42694817866e12b440b4d7d8c02187a6bdc7490c7d35e637b87770f7d35de240847d0bfa182431d8a7e9aeb326c3018af0927724ec4d38b5a9ae71844138864a9ae30f043d6488d8956133a2b5c88d0ad535be23d847f0ba935b61f583e7099d35ae23d84810e39259653d8a5b12ca2d6a6b4c4bd0ead359e30686349acb2a2400a800b002623c26b1c59d0f5d241e538890692b71dcc3b8898b0016256a6b0c6c10f31357e3b8877312cd279e6a189e69aa7259c3638a449a931b243698d3e9a871b043668d3f950a00540058013002d279e55a8a7d0d8e005400589e69a4f27dc36089f29a47097431e49039206271263fcc7f09ed256e4c587710ee6256a679c1e90bb5124639184910932202a676c32d06f515b60dc84d118ea15b2673c0f5020e23a266fc3a1134933162d185d696c72d8c5244cc199762b0c3e78ab099771f2c3e48aac997311ec240872088af116422b84d499330e7c1d0899c991b0fcc1fa875698f311ec23f85d898eb134422f84d28adb1f9445c856c98db115c2ed4c678cf21eaa630c4ab02c6154c0dc853298a70ebc5254c5187d60f9c2694c4394ee1f3c5414c3b94921f245224c358d9e1e7a0dcc4ab0a4613420dbc1b703721eba607c48108fe1eaa526c7690b52303a248c7230e3e) (ReplayFast.packedGroup 6 0x3ae279ec1ef0fd53ae65428a8d0cde19b453e8a811a4224345828f370892112c243844109121b2c3ef8a21199e1e143c389550d5a15644e68eb914e13ce62e6878105962a1424184890f461f4c794873c9e5b19bc53e4f298ca619bc1918a7d1e26273268cc22906912ea62ff841b17523242365c4490896121c22084890ec61d744ab87df15190b2e54282cb0d8a29f42248d490d963cd44f58d11160a1a4c6cd8adf14410b2e51c8f2f150a0b2c68c8a39139a1a4c224844b1e522a244f387931e5a0d9c503826f1a422a02796ca39121a2dfc1b38a0704de3ce442f8a809e5328e439786930892112c243844109121e0436d8f29121a2c1461b8785151a1d8c4ab87df1e6d3ca651c824f090a1d6432f836715023b245034d1994722a141658f2914fa19bc68c827306da0dc41b389eb1316281c1338f2d06893ca622584410c2e1b6c7978f4104ba121424386530cda09dc5408f29140e099c1a280d31e7a226407c8ec114e2381453a4f419a3209cc79d808b01120d041a2839507ba0d9c503826706ae3cfe06288991e7b04041664f3786ce281a60dc0f111310b2e542844b08820b2c36d8a391836093c7974c1b8896110436d8a390cde3cd44f5828906ce281c1ac834502820b32165ca850596306c795808b01123cdc79dc76f0f9239ba79cc229045e0d044f54ad18cae2b4279bc3dd06a93cce5c6862098373ccc79a89eb068208f460d4f3586da28e2799c3951e5e28e260dca390eea0db44f5838d0682093460d889885971124045844b0596352415482a70efe28e2765c39506811dfe1b68ecb13d50b2e542808b0896110416582a70db6002410e8225147219bc1b6837113d6262c1a281050efd3cc65de8923186d3cbe1b689ea9dcf24345bf8c90859b0dc44c542cb950a3b9c16682cb053e28e41b6837113d6262c1a48f2d81e2040444c4f2b940e3ca61b38a389e4b19b4791c26f1a6d3c7e08388989dcf2a24045844b05560aa411082250d8a29f47738a8114421d8c3498f0d8cae3132773c48509121942738c23f04761b5a47cc31311f133ae5598ee7155123e63518ed50caa23e23bfc4130c650e1e7588edb01190b7e16a828485933c7c738406d8efe0e5c007829f00da0e1c675843f04760b2416f816b1e490e1e1cb829f00da3c8c1c3477f872e1dfc14f806d002a3c8c786402d805a28ea793c27106a93c9623981b0923f1df43bd870c85ab0bec386406d8efe0e5c03682d5123d33a61348ce89e4705ac164c00f059233aa790c2290c4131be56d885e92032b6c73843df8eea2d52121c2430da231ba16ac29f001e1dfc1cb806d00ce005460386131e1a1df40e6890107be395418382d50d2129865308a0c97ff1e6c239879c8eff0e5c0b8877f17fd272606b89c88ecf1d9c2d087ab0e2a175278fc6e511f13c7625384d09e371cfc23487389e3315646a64f178cca3c561fe8e4c9e2733d45d64f118f5e0bcc3d548f380fe23ca787c24d11cd3a963568ea49e1b1df41c64f0b853a0b5a69dc4bf1a753c26355855d0f153c1e2b38cae9e0b3ac41aa822705fe0f72740c0fd1d0133a6308823b19d13c0e442842c8d971b2c35c8d649e031d543174eff95923bf62bb87988e3711ec38d456d98a215b208fc00d023d24860078920901315643ae8787123a315425485a51246307c2678927119620222b6c47f0ad93ad61f38eb494a311fc5284df7890237da4b7c47b12dd381e23f8e069abb11fc6ae4c618eda3182501c47f140539963be8e649bb700246ed433387d60cca6cec65d1b3924ee4d5893a813707a404d4b85808a2e12645c0a51915396e3358e5a9943003c6504ca98caa32a210cc335043114a619085289923196464847ef8c121fba409c03f1025258e6a4896297a31b045e84ce781fa339a6a4c6bf1a91350e35d8d4292571ddc49549579442255a72bc77d1cad108602384209c0b17fc254841b07fa18fc70284d29df7106c25485ff0cb20ff431188d111b231544428b0b09f210c4269811500923be606981529def040477ac24d06893bce71b81369917322c1024ef183d61f82777c4930cba10b2776c4010466188a775c8c3080d3ba676889ee9dcf3b4454f4ee58cba106c6e5cc5515fe372c27c4ee186de3b82771c26f1b4d14a612485289dc30dc44f14da78cd6369a76fc7710d761e6a76ec54919052c4e2fe8749162618ca5acc04516b13b6e13583c906a93b661cd879e9daf348c1aa4ed5845e1a8c7384ed386de0da44ef4ed18cba1b9452c4ecf81be3212766c61104d2192a765c39516f528d632c8a34994300446504ec984de193c3968284902b0a5c40a4ec7882a13b2762c4bf025a0d641ab80d104d607341ee4d639ac6143a761c75d0f593b0625f812d0a1d295632c8a549d7f12540f785da9d7b12542ec4cab8cb217fc6554e0b9c9e382a75dc24d021a0d1275cc39d19453ade24a84349d6b0fec2008ae49d6716945fa874509e93ac61ac81d106a90d860ea850e86bf0d841af89829d5f00cc2094ea587fa3a92756c77b079a1f02755c4f911261d3a33fc6df052e19fa754c4c30ead3a9e44988d89d4b1e244918c1f11aa361a20fccd70df6107c27e87be9d4712ec1a28ea1847a09341f94cff95d62c1467f4e9f89d613a42368414808b010c02283589d3b042c1a24329850a029c1944e9b84d6)) (q (ReplayFast.packedGroup 6 0x1e6a7a7ca39159d38562c68e149e9b1cdc7a5c0af0e713d267318cf09e8f1b3c31a4f458ef230d2138c2710c993d0e0468a210bd13d060228a2113d53cfe48d8c349e7707e40ab4f398b8e1f1a79bc0551152054c21f8031050539ee20c8e7a9e6b03bc4714f2f9cc61942791c66d0df6193a75cc7010c1e1942006c00d000a22da737c6bb0c69395e3bb891a9c3f18243ab4c3f8b1230fa1a9c6670cca2ad2102c3cd06a5066e262819b04093656135808c9acb1de461a86329aa712fc3ab4d338026005a668c00b002600544604c3f8026002c00a88fc986b103c2048453002600541f74c1b8c1a1d5a603c0c5021d2f861388b5897af1dec3ab4b85874630d259aca450d6e354a023c043008e142a2e2ca210f861f042e286ff01192c7e12e8ad3875e0d6a546c69317652a2637d864a950316244b34a798eaa136431a468f918616c21c3c68f044d0216042838680db02140364a71810a334251cc085187d002e042800a80270214009411f810a047a490c085124100560428014887f021421f4a21810a34ca503c085180d27ae0428bd6859f021416749cd810a2e12447c085111d26b60428b1e9317021459a408d810a02324aac08515a5226672d8c62889719ac22543df87360f7a3bfc4e7006613a2242c4e709d22ee46ca445995de187a225c6091cb622846d84449815202bc14544418a7e1d5a166c5d708b21762102ca991376162c2bc8d64833716342bb858912a9021610280851a09022e30a875681130e643cf408594723cd44f580851e6e0b3454482050e26112c2208bdd0112288472b83950f3e0d0412786d68113081451c82cd15122f744e68313122e21cc4858b4106ea022460d8a8d0ede39bc3e58a7903d607b44d683a7131502161668a891e6a27ac51c891710e6242c5a0844908820214538819b090a0d9c5038089151a39bc3e587950b262dec1a1810701ea2262044ca211472081404580890f4630841ee8be31501121651082051472242c5a082cd1512022c044876f098e0f746108a8106ce2f8c503419b9472121415682cd15120e542208e5701160224225877f06860a9c0cd838c810b0b345448205147211042c6857f135a29e40f58e1f010a395c1ca8be0810b0b3454482050116021422584411442306c1848313139a0e7c1238b0905b201c400482aa9c3f0b34544858d135a28e42bf8a7903d6081470f8a2118360c4c5ee89cc98370b345448c1b07c9387e1668a890f1e1e5c2c689ad147215fc53c81eb040a2f866cd89cd1d720c4c5f04cf388363bba60dc3af076e306c5464499893233ca69bc4a914fb03942684957849a120a421c763189d20de67a8ba08fbf210c3ac46cb8d42198478c44898eba313a166c2cd1471121e0018837046912166cd89cc859b3cdc79782050892112c243844109120b344ab87df151a366c24289cd068a0c4c353824f14fa2eb470f89231502235469b4485840a12143298f230d951216797848509123ce4540826f0ca20d643088f3e9e730814797844b0892110416689571b36273435383130912121c3ef8a8d16971b945a54f2b86261a9c5a54f29977a24c2365c65d15010b363c08f2f06ea1b2c1668a7c9e4b33d45d142cd859a093c1a28341020203f407883ab1132099c306822706b20b1c0a082828d971b2c62782049e272cf466e4d37890a12241378d370ca2194c2fe8c950c41373620d84f48d4b0e746e645698d4a15a43c54e118d4e1e1260dc48709121dbc3e34b2f965e2992542c4bb07e529d625485a51b79120e0808348874f0e846e642cb822a13ea13ec24f1b410816102898b06e228e2102ce111512122424182cb150a081439b873b074e1f3451c8a8d04fa145c244848305962a1439d8441064627341b3836d140e27ac7928a810cbe3c4c53e824f068a18dc080841284fb28e4242848704fa29d428681291e6d09f65448a8d0eba28e4224844b08820d9c1b68a0713d6306c4aa827d01a604147838a7084fb09f40a98121068a09347944c1b83f603f40ab827d84fa0d121d3ce110912120c1658a85040a1cdc39d8f2b090e122460d87d30fbe3ce419183a69e730c8c1d580fd068a093411e827311323cb6090835898373cd460d89ea9e5308f444c4e118912120c1658a85040a1cdc39d87c90f9e28e4708836d06e227ac4c58c1b86820d0c5bd824d1835384653c8309151a28e4224808b0112112c220836706da0dc450389eb13160e541d08a2107ba25541db81eb07ca21ac5a08b3f18f629d2102c2cb150a022c0448483091228e47088a89040a1f3c39e836706da0dc450389eb131609fc79d8345068203c4080839511323c7e1ee8c709d73022c044844b07120e2c153819b043a0d1a102ca851e5a28e47088a8906da27ac53c86530892112c220836706e2281c4c58759121a2bac10280d301fa04144aa8c8514e10816044808506860d141d0823d049a0a041028f389c8b0e541a14e1194723cbc51c8f371d722a1453c87810ca60b2c2248085089611043378a7d1e3e2a347948f13139a091c1a28e4512aa38445388105021a03e402c807111320a0c11082da9c8b091c04280fd01ea041c1ce80591132391416c4f1f85962a14045844b0906121c24487cd0fbe1cf4737827f064609e43a882a906b20d141a08227018a3c7c1d54f399a62226275cca391e72) (q (ReplayFast.packedGroup 6 0x2d045758d6309a2133c06983fd160629021b0c00d1b520d8402181290242050c53e4f358cae33d2739c23d049a23fa694c345168708f412688c094fb14641a2823d048e093412788c112e629f42d2875916862fbe4658914903b0e541a18b7b01e204044604361801a0d8419c8da902721464262810506860d14114823d048e0934127897314fa34a45f7847f0b42169452989d111822a7c4d880b3097628740f581590eb2245c4868b8116fe2e5c42f83f707f6100434e84ed1996152440e80ed031d34a655089d715661d64485890d16822c1459f8bad14560e5455e4bef9b5200341b08519020a0d1412789730eb200341b08519020a0d14127890b18aa2bfc5a08bef1f8a0ebc1db835b144a28a45fbc25d19552fbe0068361121614640828343072a2fbc5a08c5519c239cc5524a7d874e3a047c0875892e7197c3328ab286c336a42898b83008a0d5c210814706c216742878ec11d420fcc4a5c10106890d861d78361152a26bc32f8759149e2564537890b1f562d042b087af15321da47cc8a2286c30d844db81eb0ab62d843ae8769157a3e6451543618e5e0d82422cb3d1a410d863d787b10ed212044b98f99134621144a58a1b06c125ce3d8848119c2299c4b889bb0cbe0d862ad8fab0eb1051e07e8360801b36a400689e3148625440a3859d0b4a28f40948513170628ec210850f1d82197c25383f30eb23edc48689a515d629f20a3c00d1b52290c4b981150252051c51e4973801a278c6d48a4312e628f432f841b0e5e1d644858b1f98aa2bfc27a87450e921ebc58f863e92e7144c51d8da91486197c3ac890b121a2d045758bef12e52d5602a80fb1ea925ce6d484210f5e358c3b48a1912e6269453ec55b14f925ce0228beb18f60f2c0468b831f7e3edc79a400d9b52003408a81291f660db44fa89ef028f197c20d87591a5213ea006c1471f5e36a47de85191f8e1cc45aa80ff1f7e2fac1ab83af07960234007897319c20034397c65f1e51051e6d48bf70252050c0a281470a321cc43978dfb9f662d566fd8f748e633f0c7ba472f8b1a1dd41cd8b551f4e1e7c0d787d50d921b1c35b87310e5e05c40058b7c97ef3ebc5fb8fc78b4a3ef47c54bf79b523dd47d78bf71f7a37ee1b68dfa9c4b106c32f8e249bf7250c4f289e9133e27bc20d865f03d63ca43ac8a591216245437586ed18aa232c7598ce31d7a0b346fd4b43920a22d42a48b4297ef3ebc7de851901fe3efc5fb8fc386da3f0a7e2c7af0ed239cc5124fc393c227bc7e0c65f1e522cfa739c41b1d6524161f9890497ef16345f5877507362d545fb879f0faa0234398872f1ce53efe02b81f9029d3ef62898fbb86da27b27dcc80913f13d560a781f383e63d527dbc0fb06c13ed60f58bf29f6716947c54d958b2236541ad4dbd9b7a2fca7d7c4c51b523ebc7d980d30a3204a41ab83af08423dd432f8759121624345a08aeb1ac63ed42684d63894e1d146b14fb3898a1464094835904ce09746d4842110b23ebc7be8055029e07644e6808f013e3dd432f87591216243448a8aff15d6232c7d98fb58ab62fca7d9c5d70bb616742d085a9091a143c25384cf07ee108c1fe80370c7e190412886050dda25927d7c4c50a3204a47d78fb181de03ec1ac82671ef93ebe262851908420d827bac36d13e90d86094804506ae0d647ba885904ce0c0c0a7805500ae0fcc1b0808c9b6f17fc1fe8db70c453e661ca83430682050c1ac821b1f313eb624685d49ea31dd47a84fab922a232c75f890b1682175c2ea87af0f62077c24686ed1b9d3ea6411811c9f4f1e7c3ce86c10fa93e9601d803f09f53e2e1b689ee9b533e2c022826f06b20d5475881290242050c0a38f4f1f463cbc183870d1f4a08f46d44fa584de0d640a183449f47184477a83f49f430fd47cfc3071e5d3e76078810111c539760f58e5c9c470c247114f99808a3e0e1ca8775068603c40808c8c9f03242c4868b41160a3e0c7c08bad153e3e3659f8a289f1709bc7c58a49147e3e347c4cf8912163e6269bc55b1a6d3e2651e85a504de3e227cdc66517253e663ac8da79cc619946d38a409f173e2c7cbc36d13e13e5646587e09f27242c3ac4f139cc6375c6d388c91e2627ca7c8c52911993e2e137836d13f63e344f785a51f153e3e07d88cc9f1b09bc6324f8b9cc6369c4f986650eb2242c7c4cc55168232043a28d0d9a1a0d627c3c5a518aa380c6174c8184de32045fa4ebd83d23af27c2c1db03ce1fca4aec03b007e33f44ae4f7b88da3dea7c1caa5167e28ba7c0c9d1167e270a7bfc90b16822cfa7bec36d119920c61fe8b7f15d620c46414f7b97a21b0420980350fdd2cc62d28a6d166230ba7bcc26f06b23ac40a38f4e85ab1934327860f05a93dd60a28f749eef03bc07d88c0835705bc0d54f7583f2273242cc4bf025a034442c8ec09ee70d141268e9e935315e42c589a89ee309bc308823d1e0909c6308827097f7042c5fd4be180222f827b7c0f9021a32327b6c4211c813dae024814e9ed310c461680389ecf19b43274f658b123d6600580151eb13d8e3bb8779002930f62078c3c9aaf1ddc6ab4f6180aa3a7a7afc26f06b53d7627580291d3d2b663368ad89eb71de42e087be979f092c5e74bfd8a262ff27acc01311d13d5e0a88157024e015c0464f5583f202327a9c00b002600544584f518732) (ReplayFast.packedGroup 6 0x1d644498ac29663010454289fb001a36b47428ab106c226f42ad8fc5154e12a459880d3020213444528aeb04ce243460482889663010454289fb001a2cc21b0c9fb12ee0d2c09c818301fa0e9c7e18ac5154e1564675805500ae02d4074cabf04de02141ac8f7106c102d6254865f08361d64485890d18aa2bac27c84f509a2133c0df80b5003e37ac0748819103d33ae07e8b319b5a3ef2542c04118e51cc60948fc30a12034c78e43618242229213dca711b5a3202020c731001a0d84020805500ae29c413d8fcf04de27ac1ac8eb1010a04840468f711f4129c602a8041020a0d1411e824f150a3a7a4c5c90b16822992449cf95122909ee1b080570e62003413d80f10242224a13dc00d06c2108453880490e6209ec4c58aab15222a74554865708360ff43ac84311096244a4c5c05700aa01044c585a5166237ec54a4b3193d60ebc7e988b704ce2e0c0428115166228aa4c5c05511822e0c0a08d2884f70154020824f068a0d040a08e3906b20fd413d893886c31cc40068dad19020d84022826f1d623d3c1aa8dad1e763f3c640898b15222a7464e8aa9155a0a0c66e843f121a055c57580d3190d262e1378eb11e9e3f3c731898b0ca60d6408a83551b5a3cec6408ceb1f0e3e4a675ca8f16862a7c1418759087e24340ab8aeb01a603f464289b0990304140a983451dee010c11e8ea107de13aa5a7c24f0cde26a61a2810112710d86210800d0e6236b4538836115562a4454e865f08361d644858c5519fa04547cb815286c300342108a71008a1cc46d68361135233ac64085a51fa62a5455d84a907fa124c5a7855b0ab226dc1d38abc99032a8432b85ff190126a61278345068204044d48e3984ce31c43068f050702089a1b0cdad06c22ccc1468bd9049a093c5a188b71fae22c26d6c0f10242054a599ca39064e04944e68e3886c3194c337836115662a8454a85a507fa1d64485890d18aa2bac6178b77022a3be21b0c66f0ca62ccc2ff8c810b4a0d8478980d301e23e2408a81251b5a28e472f4f8986b22e0c12e8e0511fd3c4e71b8153147204540908dad1cbf097414182291df639ca1b0c101049a38dc0a98a39022a0d841414c81951e0ff43ac890d15d62dfc3118229190226c45718c84990303f47ea8d2896673f4c54f49a991823e6445b4893939a0542398cb1f001a3e24599800d0e6201147ee8e5f1f7203fc7f0811504de3e2c2d28f8712161d641b6865313f21d746408933112613dc27d84a708321934274860f13511cc65998f130e62397e7c585a506da267c72f89f88e632ccc789800d008a3ee47f081251fc6015c3984fe39fc2049407f815703f21cc60468edb0e613f8607f81511f7e27327dccf8b06da3ee44f64b33801a2ccc7c4c9511fc209bc7ee8f889fc3290c7898fd314793e7e08188e29bf7197c20d8dfa9e2700347e24c1d8bae2fbe5f7875896672ccc7898c1c9f0f169462a8b4109ee1d146404f3b84de19ac72d8bb69e2700340228fdd1f1616941b6899f03d609bc1ac8eb106aa0484789805500ae233404686111f3d3c4e1378eb11e9e3c4c4fb4af787ca2bdc66e4b33801a30740228fdd04de2ccc07f858d17d23cbc7588355060e023402b8f3a966709bc1b689ef13da3e1c2d284a912161d645998fdf8cca27ca599c26f16761b745994fdd84de04a45388c7d1ebe2e0c79b83f091f31b9447c4fd38cbe3f4a7edccef082618ba7ecc41b09f52cde59b8758983b3074006842114e20db44fa89ef1faf195c7e9c41b0b4a37ee7e98758983b3074006842114e237ea7eac12101de054a60ecc1d06da27ca7e9c2cb12153076006842114e23f4c2108a710e620e6c60e4fd386da3ba44fa4c1d8cde3b6c3ba8045183a023451c805703f22f64146815504a204846464fd18c161a421b0c25d1b590b2e62a82cb06c136b6655841b1b5929c60948a70950315dc5404fcf82523f0c5388e671f9b03c408083f09f97150c2614fc98722276a7e3c4a90f231e443ac42cd859a2b2c5ad4fc5825210845384fc382523ece0a98151014a27327d5c5a509ed36a624585da828f0fdc777400d801a36a45248147157e3eac7d989fa9f7b3a141a24fb799ea1e1a7d9caa715622a2c53585190cbe106c08283450452091c12789dd157217fc3ac890b121a315457f8b7f19c632ac31d862310be0bc41fd86a30d3a225c7d7c8ed0de13eae0068c729f4f12c405a84f8994b08ec141831b064202320a3cabf156204a42898b831536108432f8759122a232c6528147137a2d142ce8ec1114a3a144a54ee99dd227da7ccced1002d33ae6758ab49f032fac42cc35707960114046400d801a3e0442c8121028632741a24f9782022e0c47e4859801a36a442c8f80993b08f412688fc90b32aac210865f10b22a7428c841b020a0d0c1a28229047a091c126824f13a623f45548a1d0eb2242c4868aff16fe2c1451a8b97175a09741fb8aaf06b60e9c1ca8c47193921665c1885901e2040447e485990b23bd447e4f81801a2c7e7cb8a3e94fb165441d826086c32d0458f400d801a0d8453e812102860d147aac23d1ac709344714a7d86c236a4521800d14fa28f42d28a3d0a32197c20d872f020a1d641a2890b049e315457f8a4109ea28d43a2825d15a61eba53ecda91486144c1ab8a3b08420ebc0a3865f134a1d642ad890b121a))))) (q (q (q (ReplayFast.packedGroup 6 0xc640f58cb312f10c662ac875d126e26144c48d41123a24a44938b4110e6232c3d6831907c92f966d4873c96130dc44be43a9875211d467d8301161121ae126823d002d10be7588a390505107621784350cbe107238cc6c10cde1cea15cc371001a39bc4be899106ce25fc7628f1312f2156c15c83af076e0d5c4c080c5072a2f9215cc0d317ba25ec7bd83a1072a0cfc4bc898103d629d43b4898f16c2167415c899706260f94435886f10e22d0459e88cb0f5a1d6438c85da857325e40698f8713260ae44ca866d04de37d463e81109f0f1b043f7866f0c6e00cc08884211d813dee069834116f6093c78e8ce7132625e40f58a75131e31f413789950573195c3ac8917121a21cc5c08b7f07ca065415c885e9d8b39141a1834513020e8478e8769076e25e40f5855b16c21694762898e9e3b08f412688e89e270e845bd8ce69cdf00346f6c36d03512256177863c8da71b4c4b34805900a22526ecc58f0af6259a5a8c77507362d426e3c2b903192f466b08f7b17a12e9602e818c94c31b4c3cf446188be11821b5c0fd06d5011e080825906910036023800d141b285c1b38a4889072dec5b88e85090622924c5ca0d06ce28fa499c6e515fe2d046ec492f993a0d222cbcbb111f90b365b888fc830b182c7374047808e28fc0068ba4808f00344c58a6113fe371c0c28a47008e28f408282cd1aa20f0450c8e81068a26941278ccd1a262902166c92f12621cbc5828b3d148630dc3ac86930ca619942cb8a40830b262c6e38a611a3204144a88ea3001a27fc66f8e45073e28644e283c1065e06147ca8c8109d228f42a4858912ce19cc2d28769129e28cc51b8a6d126a24cc5b084a5119607740f4837b184e17540b182911bd906163b4894f146628dc2898a3d0b4a29b449a8933094a232c1bd8c271d7a05740b18291052e0b345ad81851f59371e53089e3001a2e6a640c4b91b8d29864c5800d1e263e1c0238367142a282c3ae85a51cba268474080e914c224bc498872f160a2cf45088c370eb21a4c3298665141e165e12787d8808f041428984b709d613a47c4846d008e068c2cb85351f3d011e25b84eb06922d1c5bd824d008e0fba538c10514e2320425d8f729e270db44c5800d1e3a3e1c1b38f129f2b041425b84e90aee3e247ca8f9f9a763e5e5388c809f2b07242e44f73868a093c7b94f89820a29c40ab4f139e26041425b84e90a92397c4fe87691b0607ac0748b610b3a34ec6f58dde9f0f003479ec36d06ce277a78ec00d13160db428983671e27277c5058e5f0b4a360c4fe81eb167e24cc498872f11962cf45088dd714262f1c6878a0e978f19b45e34ef99b2e37424c5c98b147600345d3498b9316003477c89ff148e15641b18d4113c6248c59e87590cca199c32f8a41148a392c5214ef986ce3be2787c36714153be61b68ddb0ab235044918b3d13be1d6433286670cbe283c5098a111c9718245a74ddb86ce28526bfc3631a32278a653c9f7127b198c351849312792f1e3048bc694a3195c65343198bb60bac18c498b94a2262c6b1c3671475320e5bd8b7111fe39cc241498b990629446bf89e31a320e7c4c589c49a332dec5b8895711c5262e68c8cdf072a156c50c83c1065e262c52083fd0cca1d64485890d046e2bac5bf8831184e133c1598e4a9317093c58180f10202238c3068ddb1b42194c3358a450eb2262c5214d198fda34646888a409a332bac6b189a50ab61fb45208665190a034c68c88309ac72dec07e8be71ac60d226bfc36714a11d3e585874e919f233c3f040db81b635fa74fc48108fe1ec2641c36314a300344ff8a0914a23a7c4ef8c8317ba2702641ce5f01d2360c0f5855b13fa1da45b085a51416167477c8a0f19060f944378f0b967a343a641cd3b1bd6156c0f58a051402251c18583111dee239c1a2820901a62bd44168c1f19053be672f80e91b0607ac4fe876916c21694505859d049e3be41f2886b10de21c45a08b3d11961eb43ac85db0e32284c6d0860d1a763bdc4734ef986120c4c50986c10cde368431b828d0c1a34ec01488e69d3f00346aa4a51801a29444e08d5517ba277a6d2c31b1e15294600689ff1402251c6aa89df1b0607ac2ad8e5f01d227f43b48b611b4a283c33283fd0eb2242c48b890d122a2d044398b7f11961eb41f28c330bb60c2c5284da59b0607ac1278e9f07ca21bc4388b3d11961d643f0865f142636945084e9f849e0c241898a130cde0a340a683449cbf0e545bd8e451dee03c44734deb847a3c3a6aac36d13fd34a60798f9e99d716947234c3f871230fc1c64c979bee373c3d64c8b83b20f92639c89d099d28c61d18a3098bf25bc2ed4c3f839a05ea611ce4507120d040788101043a239a604c10118452d463ce8bff0f3615ec427c6b7120d1c6e3ae8b510eba317a18cc09900fe1c6c4278318966315dc61f4a858312133a4bbc1df1e7900be017841488c3118431248938452188a22cc8a30e861162074c3bb076e27f2020ce9f006a13aa006c041001a03a413d873198e627ea074c04101d22a6a1b0c3af192d03a60208a49156225dc0068a8513f60d844de81eb0ab6224c02a8057191603a432f87591216243448a8c5515d6232c2eb859d0e622a9c254841b09a233f40698d5491270104558800d150a0d844de855b149207ac4fd8dad1d0a2cc45db86530cda) (ReplayFast.packedGroup 6 0x243448a8c55168221cc5bf8b05110a3a7c67087ad1d122c842ce86eb099225742c881fb01fa20a4254841b09f202d408a8563029e0124218843307ce0ff46ae83bd0622025c1f24829953e0ff45cb8bad04520dac4e84591936a269c4d883fd1922106c2d585ad0d5630b474644c98a2a06721f1c75d03550ef64da86a513a90c5e1f483ed0c750a562548dcc804f1e8c1b6897d052a26645ee897b077a26541378355004e265c2648993049e19ac59d83070651009e1378eb106b20d54022866d1e9e0f8c51c8b1d004e391418b83dc89931a8c33083fd0eb224345758b7f1c9a3a644c343bd852a26641b6897d05720ef44cb87cf0992264c12785318d82223c6d044c9852a26641b6897d17ba25ec02d865707fa1d64485890d046e2bac5bf8b97192208a41598da9068a309c0698c2a877b0db44be899917ba25ec02d865b077a264c1278da91e5229921dec3130d46292c16487691c450a561b6897d00b61d7414a899504de01141ac8eb1022a0ef44cb866d14720f8c142898f049e091c4c9897b175a247462a8b4119fa39ec3d643bd84de1d74333875912162d043d686dd16760a9e6278992852b0db44be805b052a265c1de82a687c73ac463e8a391e3a0a121dec6390eba1e8c32f84210eb2242c4868b41160a33843c3859d0ace3b044bc8f1d06820d141ce8ce712f638e45d68992854f263c3ae8989130a24dc1a58dfb0cbe106c2d585ad0eb2242c486891518aa2d04582888519fa1eb474487870f0a1bac2b18693112e357440f8c2d023a0fdc1fe80b313263c7469a42958eba016c0d5c65b099105862a8878680b70eec02d816100b60ebc0608355075e31ec7c5825d04de0db40d542158cb238120d5c9f51bf6197c20d87a91c421d620b0c36d13bd03a61b689e081830db44be405b87760ebc02d80c101d225fc50a83950eea308a060c05b10da0ab41db83af057203040b081ab16e236ac5b88591068600c407e823d11e2113c22687751cfe0e240bd8087054d06ae1d78591076e0cfc0d58dab02420d6c13a826b1f1106ae19f8591072a08f41268f9511e105864c089991c8a0e543ba8e7f00620e24063821d11d1030602d83b701820d041d783b702c20d1477b80f118e225320b0c395068a04040788c7111e103064c08ecb1331016e43683e107760ae43ae8531105203a44a38a0514020304114824f1bd6283c05980f1175a1ab449488471092016c15f816113420e4c0fd81aa82c31d741df83bd0ace017c030805d175e2bc43018295042a2d6c2558b2481830f8c1a283bb140228144a3875d077e0ef415c85cd01a603f408080f11342239c2b382090f0e2474494892316822e0460f8195031e34e402f806100ba2ebc3f58af1118612b40b080c116b616bc6338b24905314c467d882906862dc407e895f16f63e1a414c53119f621b41a48ae301fa20a267dc5310eba0edc1d78f7b19f5235e46b885e9f2b04841ad8beb04ea3e264d6814e9ef70d5c1aa81210436093c7bd8f87072636aa7c3c24d11693dee2b3878712462cf43ac835504de25ca67dc5310f0221b41568cfb07563b1607e834499f714c4436839315c60d14414c3af0b22040407888b504ce0d5c092814105060a2451c865310512b8e298834512bf1d742b387871246307c1d780d3020203c469c8357025231c44604829875e22d44dc8f270d4e257c4db45318eba21b41dd83b7075e13144c0897f19f60e4c4bc85670f0e248c46a85310452093c4c986ad1d8914c63ae83b7130213144368cfb072625e42b387871246307c4948b8115c6262449b83e3077e0ef41db8195031e0174405882909a214c4256816699f70edc4c083bb12fe0ebc67d83409d8b217c5f1899499f70d5c1a18355018a00c467d811090db0edc4368ec5182e3c1c517839f13853c1e1ca8fc89d8b25ec5ee899890db0eec1db886d1cb23b14074839113813b161db83af1d8a270c123834501e21644080894d04ce0d5c092814119493b161d78391072626743ae835702423b144c883449d8b04a44e880d31e0d39664c0839112f521b64368c17868229d65b88991848e08f4126889a90db0edc4c08d9b12f520b6114834085730ae43d1800d0e370dc44c8461b848a305a15cc7a31cde003458483711ef61c6c15c87a3001a266411487a306ce36a44bf87691d8a2f740698f1312f625e40f5855b14ea2d844c7859d0c360f94436886f10e22bac59e88cb16d239643ac461b92f2156c0f580d30452131415a8313032a265c4168f87183e2cf44c98b690c361d627bdc71b05721e8c00683b71c4708a46d4cd9f1d960dc44c04d9f86e2266238dc7a3001a39bc584837105721e8c006855904520d146a080d31246307c59e84d50eb20fdc329861b132618cc304871a9967091c65942b98f46131415c4cfb87260d0c1a0821b19cd1f4e3628740863312fc096850885730ae4737800d16120c641d783bb06e226644bf85591a82248c59e83550eb209bc38dc65f13290c661b883190fa600344cc875d0ab20d9c4048d4112fe263c48e89291246249c5a08873167a232c3d687590dba194c38d81eb12f233ec1c98d9f067e339c71c8d731326195c4ca4d9f868a3c7425f8c7d025a0344135835702d20f7267dcf7b06851c6e6cf83e50bb6388c4cb431986e200344cc897b0ab21c6c2d085a9048e)) (q (ReplayFast.packedGroup 6 0x292e00580151919233e2ad81eb119d28466c189de93eb397c4ef48f18cd623c24d4c26f0ea2319479740dd873e29d45da402381ba008a4b4c23f1c71257e32c8db68cff1a6433f494d9d3e325a011c40100450b2632a82c8885f011421743ed87da35d2002c0051e6d02160228084928f19645d4467f8ed619fa4a2c66d1d91223e1ca888e87bf0f7c5a84921800a2d52007c00f1949090e306824290db03f443644718afe2cc2017c471005d23c63048bce9127015c141488f94ea3b2a40fcbdd12f9010e021812f0119205e4ed82471e0e33a41a48813820203c447847d9863602323d2c66b0fb11c5e7408d9b133914c672c897c890f1b247a843e38d0618521ecc9d1196626c21b5c41b18aa33644b441e7907a09820ebc5ad0fe505fe1f383ed0c3d05a646185ae809b0dc4013402380be08c40268023170d04ae1db8b2e824f04ac0b480d0816b099c14240979bea36c2013c05b004e025c5e48f3d06ce13140f3820f1c96283c0f3820f0cda28045028947158e0ae43d1866507fa1d64485890d046e2d045758b7f160a02d46ed87cf1cbe360c1ec89fd03061da43d687af07c61b742ce88930d261ce47878a390a2a34ec0fb812703ae14242a1817e816b1d745d680b483cf13145008a05128e18e43338759121a2c141b58ddb1cbe360c4fe81e7141e093c33586091351079e333875912162d043b487ad18622454442890d16fe2bac48b8873046e0ff444983e30e2e1c541f2842d036e079c40943e38c3e39343a58749150a0dea1b5c75d1d2202d659089c10d4a268204bc02700b6025c07480b51e7903a61b38a10816b03a405a82b9041e093c1f18ddb06ce0daa1f1c7cf0a610dae3ae865f0eb224345828b211d8a2682107c367142502d605a8ddb06ce251c5028a01141e397c6c1865f0eb217fc4fe890b121a1da440b8b4115d62dfc3d68a5519221bac1148bdd068a2704069822b04621abc6308ae4816b0d9c3ae8a0f0cbe1d6405a890d13822c14123836b16422682074c3e31bb60d9c72f89fd0ed206aa05acbad0d5a248c46a8c90812f2f24013c05b004e025c05a826f06da251424380e9025231f47af8e671e6e2332074c48704de0db44a282b91f16398c2548ee313e60ff43328759121624345758b7f190e034c107876901d23b6c04289ad00ae055a107cb4113ca250c3d6820f0dba3d9c4fb448784de0db44f2894512860ae428a8f8b1cc612a47718f7913e60d4c4fb83fd0eb2242c4868aeb16fe321c10787430ed2187c07486a306b202144df81210a522484466420f96821eb436e8f2f0bfa0c9430f862301721a8c107801d090d0b2e1898dc0816b0db404b89f5128a009c02d82b90cbe10843ac890b121a2c1405a82cb12be3e2a165cb4118aa0ae4262841b12660b2c67e89f70f5a045436e8b8312d227cc337881f133e2c843d2481f83f621b40a840b58cbe1d644858b4118aa0db404b802700b60ae426285151f16106c49982cb19fa27dc3d681150dba25a44f9866f016a1e964fc87cf1a4e223a05ac0970572009c28a8f8b1bf616ac32f87591216106c165890d160a0db44f489e506962c844cf80b503f625342b1881e85971d0c57f87a50595223e39b888f19de18bc24e841292d32bfc65a8a3492bf04a46478359170612fc1f9826b135a22a240fc097004e0d2c02d8c5516820b2c67e87ad0b5a04543758b83029e225c02a881f1efa02cc08e494d82863ec2436c0ef1f1d025e013805b012e21b248fc6510c9610643298d2a90db0ae43d1886d0b22093c3f68ef71cc60d140788ee31c7222da436c2b90f4613142c88e6310da2534137804506aa0d64758812112523cbc32683070cda0f74386891f08a23aa24a6c96914fe297c5598aa1157a0ff433283a70eb226dc486889395d62dfc449486d85721644731875d10da09bc0228359024224a4797864d0dba194c79487ac92531d443088ef7191921b63ae8ab315420ff433284a90eb221b448689b7160a2eb435289d6912712a45bb84cf01a6038c06c85650aa60d146ba889290db159c6c08b20908f093c765481d903a2892414c23d11e1164628a81291f8616445c18fcc8adb159420184ce8993079c4144097812e18e4013805b0572108432f87591216245c486891518aa2bfc5a0887315d622142c8895d0992093c1a28ef701a603c443684a91bf6106c2d585ad108e31d46288e9f057217343d68e890dd62d6c2b681e707ca0264049843290db093c552881d118228943068a651b422a8a2c8c51502523f0c64780451706040407883f28993197c3ac890b15fe31541a5895d0b2237ec20d84c9108f1d0c3d2c7a50c7513262d685ab083612a432f87591216315427c8b411d3e2454442890d16fe2bac48b8873057217343d68e890dd6106c2548ef709920d1406988470ad9132632f8229047a295452d88b10166132408e48478952034c0788c8718ea22c455b8965179a079c4ea882986220f922c8c65f0eb2242c62a895d16823a7c4868b7f122e21cc552881d153e294c1d38bdd144a17fc1fe8b97192226c44e88769102e08c411582b71d122bc47c283e48993207c41188970fea0fe4616409780b6009c1f1875d098a025c1278ef7068a03f4078865f0eb224345828b21137222d43068b4e812f18e4210875d0672009c1a5805b0572197c3ac890b122e) (ReplayFast.packedGroup 6 0x1dd41b189ff1b6621443cc87cf16c6291433086a31daa188452187431ae6399c79386dd075e2fe40a0830917b12146349885f1486136e7318270878706a44f1425b9722278c018825a821f0f0c5248b9113c6136c520810f148a00c40698229129e28dc0d480f311c60d8c104823b043a087c4ff89c509be243c5c18a4314320454094832d147a0cf420d885110ae315457784f910be2e7c25884af0d3a3ad21e1c4db1482043c5228b9113c600c411487a3035203cc00688e30a2e08ec4e2836313fe328c3d1800d01a6254452386ad10aa28641e18bad11ae290a1e1c66d16623c9a176c3c306f20bb43d64c538cda2a2226dcb9113c600c426d410f9722278c018810f0476096a087cb9113c600c408784db847e096e47180f30351043e4e28d331722278c018822904b6004410d821d043e043c52086a30e26034c1b189ff18a6290c5f18e671d6204a479783071aca28646f983dd10aa1eec66a8a4709b61e726b2c90f1cca1c32629c36313fe217c46888db11aa2d045948923067a1d1c19687851432291c48787751492314c1c44d339722278c07f81a899af1dd43ce46db888a114436d4ca3948a1f3c2bf87a10f3a1dcc59a4b9181f23d525afcb91190d0b2635182c88f631eac3d882e91b9d221e2b08fb68fa7099c007462b8cde1f4a26fc66d110d068e5208a47138a28643568ade833f3bcc0a940358216067c02280351d4613b201ac04502160d140cf8035048a18ac56384bb09bd00d60858345006a0d0c1c9819f005e1054222846503463d9a26fc4ed1cae3d143ab41f39c9e1a7c4ea419f833e042c0228ea2833f162c2bc85490306067c72b8dc503361d6c7db8653049e35920cfc10b0af2162c6518f8503e60d140cf84df1be107ce0f98cd71a662d7c6e24f8582163bd2699c8b70cae22c266bc7771ec6002c7a98657116d07ce32981f30026371400580151ea61d441f8866119ae34ca651c10b194637c41a24e1b8f0e1e2c3b18e1a9be3042c0204ca38b1a042c2a48ca307260e7426f8df1068a067c4144df19f6e1d8c3ac89c3145224343568df09ef71a1c3df419f821612ec27684eb1ef604b450e819f06853dee08583430b02042c0cf8a1d024214726e4c1c5026525565cb8a2883e71ddc6e441a382160d0c74d8045068a065c0d181f312aa3a8c126823d09d2241450e812d0a3914fe3bc85468117171c29f845101153d9e0d68c6906ae0d640228a2104e609d40584f379e6e060479f8f3d800e105279bc4bb09720602794c24f0cde0a3256ecadd1a053c8e0ff800c9d93106c32f863e929b123c24b894c88bf117c30f48f3890223cc3784ec587d20fac27c4e998d861d02746c6a115253a2e12581848fb3029c3ec82849d1309bc7914e8184ee31f2718c23f050935963a88d648b871ab4117885e846708cc718416d8b8605b2266c5570a9613346524d4987ee014a4b1cd4912c61adc4ec4e7f897a1704284405380a6092401b4b1395fe2bac589863e9cf714f42e54e759d8205e26a1c4210a1d279e6a189e70d6e2ad272fc1c707ad39360df84069c970f341aa4e398f96171a702ce051a71388e489889105953886363858f176516663e0879d0b3238365ff879b0d023712702c0d306850c0634583010e1537162298dc49bd712ac2684dc58026292a0c7c55b031d37060e785410b8d36de34586871232033c5eb4d338eee1de40058f631a6536ae5f1870a8d63158c3584d838d160bf2358c6b10f1535d62b1840319fd34d62b18e0c82c31d840b04c0f981e1d745434ca587da188a53ac3350526309a3bec247068d075e3be8ca480b7009c4c6805b135e075c7dd89458742320a0ebc02700b626bc4c681d7139e1a947dd41d7804e34d202dc027131a016c15c894503ae2a4a2c8c39f1905075e4ac8a6f0f460d9c1b68a0913da2f742c88ef7139e2a3c641839514461da46ba8a951a1e242c48b8b4110e629d43d78e89099220f40eb4d7588ee3dc409088fe928b2a4c54c8d35139e1d745278a6f06ce0db450489ed0b22122454b8d0f121624345828c371c9e155434986ab199621045a087ad0dba2a3c1238a091cc6251454a8a751b36288a4a2c94515b129d65a08aff1d1229d4655833504c134d654c8a931a57344c5d6488d8aa22232693cc91056e295215cc7a3001a0ae44c64cfb809a2a4a677c98118f6289202dc3bb075e016c4c68a93141231ec5f18a8f152a17fc32b841b1bf61d643d48dc51215339e3ba83950f3d33963aa8611179d32fe65f899f072e26fa65fc39307222672612c76902ba16a4612837a996b0c4c0954cb396563252270c3951c8a13843ce4ca58d0a0e32542c7530ee21dcc5424c978efa246a04ec09d0359319e1178b5498570e4c58c4c23821a03e447e4bf78c0a18ea5e6cbcd09d12f3e3bf8e74979b139c3bf80f707dd2ea61c98ca2970f2bfc5fb4b558d5a32fa5a8c02f082a11bc16d4b4f8f46099c78240898eea0222571c40f15c52cc61e583c9147226b4046805719ca0552597c129164b11dc2104ae3820613ba563c03507dd1f8e3f18fa88c4f139c3138756950b30d42734a7f805e06b253ac23715fe2d041bc8cab1d123a2a52fc04d13d9296e123834494a7043407c88e884b3040412c834490530934414403f807e00f431f468d8d56187a112c68d044a1852067c0cf1f95))) (q (q (ReplayFast.packedGroup 6 0x22a3f7c7ef01152ede5db808a98c7389c0454bd799e2022a495c92b01152e6666a808a959f318c045426d84da022a134c26901151bf637e808a8e0f1c1c04547018e02022a37ac6f501151c0e381808a8c231844045426f84de022a336c66d011519ae335808a8e1718e438546518ca2022a327c64f0115192e325808a8c9b193404546498c92022a384c6390e111bee37d808a8e1f18e438746478c8e022a322c6450115216e31c885a8c2b18e430a460f8c1e022a304c60901151c4631c87108ce318e433844218c7210824a4cacf011519a6334808a88b31164267446b8aa237aa1b2c46b1a5d01161b280451291290e02688fe8117022c5214b5f8ec638425aec3070e212c1e3508d1b19b92bde2ac8ba0957f015c7a047b1892638ec67585a50abe176475e81dd1bee1ec43904abd8ac233da55dc24b1e8d2ace11f8b98955737dc3d8871e954301547434a9584ce38c24ebc4b70a2613a2074ccff118d022e7ba808b01d2290a4dbc7c9176526b63b0854d0f0526563b48b5c92e7159c752496b96be261a467c10d069108963568e288117290c1b88995119e022c5558225025214542dd84210a1908965218371132a233c0458aab12d63a6c7a089ad00ae089445bc0f11a6108964b5808b1556290c1128a9506e226544678e9b135a3bdc7a08aa112e61f2c6c688b7068a224c1338b8301a6050c05780a70bf6194c2a48fc692e7290c1b88995119e25cc5218abd044a2a541b88995119e022c55589b70ace35cc559877b079a2fb41c88c7b022a04844eb8aa109522aec69c80d31b1a0d1255dc89d183e315449184f71bfe167455d87cd0f852ace6b983ab14860dc44ca88cf1e823bdc123808100ae2ec43e988b694571f4c1d548cf957e290c112804d152908960458aab044a265428b827a844b0dc452140cb8d260fdc312408b9486173404587a3001a2bda045ca430b9a25ac55f80cb044a2b2457b83a701162a547a0808100ae233c00880f1024236b47c18519097e0344210817d0a82143a467cf4100ae3bdc1d389b71b1a22dc638826711260ebc2178309119e2aea045c5cd020a0d144b58f411eda3a8c581823d01021d5c0458f7b0c2908965218af7044a26dc4b9c0fd1b9e0d12112cabd0ac20894114824f048e2acc4eb86ad0f16248c46a89731ac908965d88a43157a07ac2b08f410102015c0c182251456252c45b4a2b98e2224c3e983af079a0c241f28b071c3508967a0805701021fb477b8bb1116e31c43e98dba819728ac54a8a431bb2032c68a8344819700d41278247047a093445b8b4709760eac5f68bd70196089448c4dd9948628ac54a896b0ede34541a18b031d460d1477a8e450f2a1d5c276823d06e20fd430a899502422874223845117763cda68ac10515ef0dc44ca4a2b94860dc44ca8d7314562af41cf83a70f923bdc4db8abb1cee2bdc5d888b718e20ebc4674af783d60dc44ca8d8d049e04845598357075e2bda515ca4306e226547a080571ae617343c085590fae0c9c7948ab3145634544eb4a2b9e522acc2ac8391145620de33288369ae7290c1b88d731329373e07e8d71047a093445b4c25878a30926c6cef7047a22da6b9c34106862dc40188b7b116d224e13388931e8135c60908fbf1e812f662738d67030a12e45ec46638d42198c30f4d659bc21882358c69f0d62058464d4c9f8a82327a6a8c32d0ed20c92091c4bf0246142a699c5611bfd25063b4837b184e05740af894099b339b46a8468d896212bc1998eb50d192c066558b0110bd328e18983e5177a21ba62bc0f91ee52fe63bb8e970f8104c609f80c502612fde3bb8d8c97b31b3422946d38da627125cfc36913fd114e22980150016004c1f783f309cd2cc66408dc495e7129c66c835894971da46b846d18da21af44b3469b938a0e741a181070d35254637d8eac8da71afc36944fd89fa398a487c6f10c79215e4d286b71bb120ae62a8856818f031c1c548258726269234dcbe71ca6238a22ec9a508570d045f38f5488530d045c88342831f183449c41678ebe1a6c3c140bd83ca159c06f8a371466203c4558825118e176c58b842b114e307c5c08923031e06545d18ccd02c21e1c0de845d0e8a1d7c6658897105622ec0b385b1017a04f421484f88857037c2b384d503ca203c46385db121a10ac3ac480f95d62c1440748d78552089a42bc5a509f521565a38f1c804f009c4c64853878a0dec0de87ae90a3163476c44db82be2bc21d6c5771ec90e063c5855d19350dae36f8bf684b73a4c31a421b830a35a431a86cd149508161c082ff0549043e0878b9113c608a412d823f043608ec10e821f06d6136c0d4865313c629044e2801101a603fc28b83ad074a1dd41028a4910a20d8c19e89ff0e8e1d2c6d98853148621545c68ed490ab15fc52287cf0f32121425c8b3490a7194c3368f271e5e29141d786dd0d462bcc3d6485190a63442102c775040a2e6a26dcb9104b6087c10e823b0436004426d810e8e9b0dbc4f1436b9722096c10f821d0476086c008810f06d6173426dc9e306de0d8c4c189ff01fe00341d2877b040b08141e68c5686d72e444f1825b047e290410f823b021e034c114885111a2236c5948363067a27fc1b7874d065a260c50c80ff075a1dd46d98a3d09b60dac5214851947e278c52089c5078603fc1d683a50afe) (ReplayFast.packedGroup 6 0xdc44c4836704f628126b5c04d146d35a61b38345140a11dc0908ad29ab70d9c5024d078ae63272555c57f0f3929de4658a7694fb35ac55546558caa2e32176c76905d9214e3b48852807b00f453e47d78f92388206ec2ad01b917363378d5a8a33173428c451f8b9a147a2c9c5cd0b2514762e6851c8fab17343ea45f98b9a1f5a251c5cd0945080e2e682028b9317342e445c78b9a171a006c5f9001917ce2f9800c8bef17dc00645f58bea00322f8c5f1001917ee2fd800c83ff07fc00641f583ea00320fbc1f7001916d62da800c8aeb15d400645738ae600322f5c5eb001915c62b8800c8bcb179400645118a2200322f7c5ef0019145628a800c8bcf179c006449f893e0032250c4a1001917b62f6800c8bc3178400645df8bbe00322dec5bd001916fe2df800c8b7316e400645b78b6e00322ddc5bb0019127624e800c8afb15f400645858b0a00322c1c58300191f363e6800c8b03160400641fb83f600320fec1fd0019161e2c3800c8bbb177400645e38bc6003228bc517001915fe2bf800c8f9f1f3c00647cb8f960032664c4731b5d32ee3e487cf1cdd327600a8013001621a2635c24b0f49319e1b8898898a7199c5df8d6a984719941fe842d17cf221448a8758963f23ec3338bbc952315646b74a778a9235ba51fc4a91c11289e240847d08f617fc32c83fd1ba527c63a4871a93670db451b498b809a29ba38dc47d090218ea1c0ce79152d0c6e727838085fb216c6b4400d8e3600344d982fd0d4a2c7a131c32106360232006c71b04c6262c17e8a3f001a0db44f882471e82020419080570fa60a3453b865315221d642b3890d1f6e203c3b180d31992289a0f3c5ff0cba0dac51a863b19360bc40f34287814602a416d8c6b050d2f863498ade966704845f64ab198d60b6a557c4ff0a8d0bf617e871a955b18441348c52955308f41a24a9d989e2a263a18f3294ef308c1a249d38ec6313248cc7631a0e3842396cb7f1e410bf617e898a8b2f144c53842fd801a39b44f8859706b20d54510812105fa098c4e98057193a10bc0538aad0ca633d4708459785fa39b44f8826313a609bc133859715521ab4786459784b2093c2cb472b81fa0eaa17ece6d13e2098c3c0875b0ec6003451383cd17da392c63d8121024a0bf448c8dc10f861f1c3eb872b0e5a1bfc0468c9d14af015c14642fd85fa360c2288f3892c3159c67b492f8cae17fc63348fd9cc6387a45fc2f30de122f630683f48dc719a43048a88880f1bec3e042f59b662f82166c5131f850ae637d87be84c7262c73689f104c6093c554871b059a327419f8aaf073e274c51f812108ee195c006876f1e820d641ab805704e609dc1d7814f03b202b46518aad197621943a0885b0d8e1d5c260801284c739b44f88aaf0e360b341cf89d3072a289c09c8be7136628fc4b08a5714ee2ec41a28ef701a6041447e8a9105720824558898b0696099c7a08c711706224c0478057014e0ebc08a812902860c245998653153a2ab425487591216245c4868b3d18aa21cc5758c2f19fa0f946308c7503b6101c45e88bb117e20f444b87f50836098c14b86e305e90b3673689f116f62dc4166892e97cf2abc73689f107423c4c5f3892e9d4719b4327471b8e3628fa750c60d04f90b3673689f102020b3274bcb8d0c49081e10387c29d271dc430786f50d2133e60228cf8913309bc6b984bb11313a3e6f78f929d1b08fc0c2494194ea2502744cb8d0c3d3a1e2108e409cef1dbc7334e6d86da28fa733c6fb0cda39963e087bf0e723d340ea8a0705f228841eb4def95fe1b9432d841b126737bc4994e5b824a0232719c0db01ce0fb2718c10513ad330e20d8cfd1d4e3242027c04f198535ee62a8aff1af530fe5b8801680db004414f806d187d2b1e6388016808b0114563421b808a086a3ecc0450fb12f360228bcc99cb01146724bcf808a2f3a494c045125138b60228ea2966701145994df1808a37c2482c045120937ae0228dea9c5301147c14dc3808a3d0a66bc0451ead32360228dc28b8b01142e24b5d808a3dba569c0451d41107e022841e84af011412b4a39808a28e20bbc04502ed0fbe02283ee87eb01141fa444d808a11321f9c04507e5110e0228442887f011421f4a21808a2882503c045140d27ae02289ea859f0114167408d808a0232521ce8d152d254622788e288a70114646444f808a0dc447487a3001a110c226844f08a6290a238c39519ad114e2e6851708e2114a499c41b0cbe1b94772811515a624ca326c66d04de193231cc63916b90c0631c8300811725440454e279c66022a3d2c7a50115137e26f808a98a7314c0454a899512022a596c6391659350e31c8d429c3f3a240454ce599ca022a40bc817011537fe766808a935326a4045491f923e022a1f1c63907c524a6494808a97c72f8c0454df79dc6022a478c8f101151f763ee808a97a32f440454bc7978e022a16ac2d5011537c67bc808a9b4f369c0454deb9f46022a6f0cf3b01153766733808a9b9f3dc40454be197c2022a59dcb3b01152b6656c808a9b873d3c0454dbb9ebe022a6abcd570115363675c808a9ae7387c0454d319e92022a138c271011511de23b808a9a373cbc0454d159e4e022a44cc8990115112e225808a99d333a40454cff9d1e022a678ce5b0115107e20f808a99d718e46e14cd59c5a)) (q (ReplayFast.packedGroup 6 0x1e94206865308fe1d640d5890b075e37bc6388a3d051e110a240cb9513d911f623e834488ff286452289ff078206aa23ec75108f61b3431a803308821dbc1a0847d14760dc41b3898d141203c44b483ee88fb1d4423d86cd0c6a00cc56487750eb6013450c8da10f4a29140d583af078227fc6388357018a110a23dcac90ee61dc423544418ee21dcc61a8ac90ea61d44220862f0c66311436686c10f1e39c400984ed089e043a220c7710ee630d45648751088218d4366846b802600540058950888319bc33587710ee62b24128823f04ee093c23584410b12004c2278a8088d71dc42358ee1075911ae3b88773186a1d4c2768ded119a25f406283591da511063b88773186a2b243a98a8509da145c28980f31f32230221dc729147d10e629e844087ff150c2a2875687b303f41ff823901ea041c1ec88e2886f19bc6c243ff81fa08e407e8371020e03d447483d9873a090211cc97b03c70dc44e2411181fa0e7434d809186e225ea031c0d30012183412784c5127219ac6818913112224345828aeb122e212421086670412004430b811100f6203c2b380630e2e26944d1804d0ec626f43c286931ace0fdc5bb84d307b2129c2dd85150a0d018e03c869718a211ac69a8ccb1072201c19c86a70f0a1d1426989a507fe0c4c11c82c50e46024403140e98ec6221a03ec24f16c901ee2ac882f0eb101e623d847f00f201ec03e8437087210ec0f18a8709ea29bc50f89b313d211f42ac8a770baa194c32b88c712ca2bac582824f01d20fdc31b8693068a034c728447d943e11f423f84f514de12045398dd518aa242c6904481890216ec545898b146d120651b8a1f136627a421d807900fa10dc21c807b09ea29bc51389650cbe108424081e3150e11f423d83710eb22624485890d122a14540ce8aff160a2214286871b08662a0c3a1804914f61fb459085f502ae069c4d5498b89ea262a541c9b313d2141c25f8ad294f704c41a240e983c62a1c27a8a6f0ab203a45484a1f943e29ec27a8c2314dd29de0f18a8709ea29bc5f78a90947f16fc3e24a1f936627a430484f5146e0dc44c48a059dee19ac127893890fb093c5d8448190fa26cc4f484f514de10ec21c843700fa01ec03c8c2312ca2814541824f0901281627a8a6f0f9a35ac54544818cce120243ec1e3150e13d4537843b087210dc03e807b00f22a4446288c916822cf43ac8c23181e341432f896515162a0c30484df1ab628da434c609049e19ac31844f588fa11ec4348a7b136619944f4875909ea24541fb8f0289eb078c543887d08fe11f423d87591216245462a88cb0baa15242b089ab021613b425384b709ea29ca43eca3f146d21a64348a830cce26cc4f4824f0903120423e847b0eb2242c48a891315fe22144488d77085a32c438e48698cde26cc4f4824f090211f423d8345021a041407c809710d2097411182690c66197c32083f710fa10b24f8c24f1a2d24ee57f890b1a1d23de25b8ef891e312742be85f08c8717d405685f083c728dc32188f703c62a0c62188f10afe24ec4c58a8b139716ec6bc48f18c8628dc47b88f10b762a2c4c58a37139627c2478c64303c6310c4e588f711e226cc4f485f50be202b4210850d038a281425b8bfb09d204141004a058c86078c5418c4311e228dc21d8439086e01f403d807914de289c4b2898b1b45272e51b864311ee1454633493b8c86160c68341e391e228dc32188f7136627a4240847b0e26196c0f18a8b0ede1f2c2dd87c30f7e0c1c596879b073e272c1898bc083c728dc32188f7136627a40268a6f096e15fc2888bcf16f628dc21d807900fa01ec21b843911e226cc4f4864311ee0134537851117f624ec2bf84b709d204144c481e3073e0e544e58cb5143d190e51b88f711e226cc4f4843b087210dc03e807b00f211fc240847d06ce0dc450289891d0e04a41d38c6517063bdc537893b04ba21a40268b45097e131c462875715fe17f43214a3f93e2145c63349f1936635bc4f448f791e229cc32f8f9308fe315457f89f11b9923c64d989e9178e2a2c47b8a830f921dbc37d87bf14ee2624478843b00f201f403d843708720e8449d8a37147e16ec0f58c79177e231251fc9b313d22f1c54588f715061f243b786fb0f7e318c53b898908fa11ec5398d3114f6199451f8a6f020a2f44253874918a60fdc5d586930f323bfc2e3857e98a7311c27585c70a2d2f464d989e914ee26245398bc7151623dc5418d3114f6199451f8a6f020a1f243b786fb0f7e318c51b847f08fa11ec66983f7188e171c28b857f1ad213a251fc47f08fa11ec51f48f794ee26244d989e911e228dc1cf89cb0626199c65c88f7177f31541b38a0508fe11f4137847718ca045427d8a7294ef0dc451b48f1978e2a2c3b788f114ee2ffc3cd879d0d2615dc64e86b71b1d29de5e38a8b0ede1f243e58a830cce314c3ac8693122a29dc3cf48f1978e2a2c21d8439086e01f403d807914de308c4b28bd10f9228dc54188f10cce2efc65c4bd1887601e403e8437087201ec5378c2312ca2f1c545876f17a21e6a611c47d08f6308a5e8c69317a2363e6298a82978f2f1c687890b16823a7c1d78be3140a0eec51b4bc7887610e421b807d00f601e44b289b313d2093c5e387a515061a4c4d989e908fe120423d86671b1e1da47658a1e91e30c4c47889ca9adf) (q (ReplayFast.packedGroup 6 0x93c262806304b2063c452406390fa018c12c88a480c719bc56184c50906093c004860d068a03f40318ac5108e0e7c5248367142e099c11382ff088e104c7464933849e377a093c12101de3efc093808c8f4b15fc3cc472b8dca2bfc499451f88ee04846f0438194721cf2103c125029d05367dd8047829a081c51d804706e20e044c68b030e56320a1c0c7a5029a0e0451d89cf008e2a6454b86a70a3e196c5a58a9b06ce0dc4504898d17da3a6c75681291b6e1c2a023ca3b075228ec0a68207174e093c5d88047072a2c0c12c88ff04ce0f6c17f89e9888e104c0c242ff98ee0aa41418083010e0bfc0a08d94920f07f404648458af62f52023ce5316e2011c47f47a59ac6282451d87a51536081c1b8898d049e19bc7a0832713d114de32f85368f4b28ec10387a506e22634127866f04b22ec430d88fe8f4b147c10386930d822a6461b85c5908a248a28fc207114209bc54142078f4a081c51d837106ce263402d8a09153611d623b812911f9119e2b98583120d0bf617c8bf6840f28ec5d38a77151e2a4c0a689cf040e1ab479a8bad0f0a1e2c54d875b0ec6288c1e68ead1c96287c6c1856107120e4c4d74207947629dc54784211526195c3d28a99147e2a6c56485c505fa0e841ca89af040e1e642a4851f0a6e35e4760890708ce11d41b8898d064e39cc1a2819d0296349229bc59d0b7607ac60e451f8ae614d425e85370a1e04a428f4207909e1e5c2e084bd0a8e3b0410342fd8f4a0d043cd884f0d6e0bf253bca3b150628fc54d8a930bfe1e941b8898d1e820c9c02b8a77150f097449d8ec8950b160c3cc4a7786b20a0c0908e7294df08c4200862294872cdc764495998322d2453247a58f4a05344e78a3b07022a5c549836706e228244c6805b17c62a6c3f78f408f4b2a5c549814d139e28ec1c08a3715360dc44c68367141228843d287ef9a0617fc33086a3121624344898aff16fe224442f861f0e4608a42118a350ce2097405347a586ce2824330847704de048409489291a36343c36e8e228b23057c0b188c687530dc44c6414d92b2293c6cd8a230fde1a4c0a68a99073e1e843cd87710ee615240dd8ac9120e2a4c2c78583135e0ea454b8a6f0d2a16444c681e50eb2242c48a8b4111962934618876718bd0ea60a68a99073e1fbc349879b0f421dc43b989071b360ea20a6ca3b029a1fbc34987a5029a0954541446d8dfa1bec1ee4255848e09bc3368b14829b2b5c0a68a97073a26bc6cd8a2315061d8c3f7869306e2091c32f8255110e263424e84a11e822a6c02d85cd04b2104a12ac65f06462634315873d1526016c36e85ff15363d0453b805712160a0c57f8d22829b0e744d78d9b14462a0c3b187ef0d261c4c5378a4304aa0dc41a2898d020203c447f826707b6359c1638413156611b4232814d0292221c2fd4a839ac628223d2c7a51485141e2dd850691a70e7c5a947ef9b36288c4698a990ec61fbc51d4a779a421bec56c47ef8fde1e144918b3d06ce2824681824704de3ac41318acf19ba2a4a537c6610cb62a4c3d2c2470f491fbe5378a970fde366c51188d313a62a623f7c6651526095432f87ee91a729bc1cf879b03761dc43b98a93120e234c53b86530cc22f0c54b4a77873e29bc3cd8ac90f421dc43b989070b06163c4d7847503762a4c2a48d9b144625645278591131a29dc54b83a986460ea253bc1e50eb2242c486891512262d045bf88cb1122293461885db1c9225bc2488c110612353a537ca6f17ba2a62539c6210bfa1d5a537cd9b144629bc3628a971ac62824539825514762c0c56b82d3051a2a5401288ff06e203c44c64a738ec61e144918b3d1a0619aa36ac44508a21b52537cd9b14462a4c3b18d130f0928fe51b8a3a859f0b3c39e47ab83321eaa51bc37100b5289e0dd8d60909f1b1c42748a18c12093c33588a11271287e2dd87c293d32afc14649b38e821ed439d49ab8b7e1ef451c873e931723bc37749898ae6160c23546b38a82172222dc45b0d6521e643c871a92ef30ac4fe496586da284238ccce51b6518be4eb8b23033d11061fb8e00881b2bc438b41bb881a110411f81ba8883094420641bb8ee21dcc564846b088611040dd840d049e278c139c36309ea27fa0ddc4410ee21dcc564846b088606ec206876f0eb61d4412789e306c60dbc4ff898302420d641ab827304ee0ebc31c862f0356119438c8a4492a3020c388873c88832b24206844106da0c6e1278a5e80f301e418d41e780f2079a4a0c0791281242603c8e328f6301e43d8468d80f21a32358c0790d61133603c84cc918f01e4572489f80f2329244bc0791bf9213603c884c87db01e41f6483980f225da1e3c079078d07c603c81f0905f01e4705480b80f23ad2199c0790665124603c8490900f01e45d747f580f22d6a2b5c0790ad51f6e03c87da8fcb01e43f247f380f2225a3f5c07919951f8e03c87ea8f1f01e43fa472980f2202a03fc07900fd1c6e03c8c9a8e2f01e43f9430f80f20c3a34dc0791211151603c889e8a8701e457a449f8102127c2fb85fb0a2a172a29ec5bd0bed143624e85fa89eb37dc137847f98fa398a23ec26f167506ee3b987710d9a004c005801515921104483804d11c500ee01d81bb0fc5103623e8441159210340268fba881b1d446d08ac90ee61dc43ba875b12ce291436686350c62) (ReplayFast.packedGroup 6 0x4040294a8f8476326a1d3cb7d16862a8c3368a91153e194c3ac890d16fe332c66c83a7151e29541148cb0874f2a4454f8b7d16862a8c3368ccb1e5a33644608c19074d33661588f2d147a2fac64d43a79dea0e9a665c6530eb224345bf8a3d04ce09dc6588a8f18320d147c54cb1856228f46488a550d5a08bc55289ef0ede2ec41a28ccb08a52d0e5488b7d0e2619c46588a3d1cc60ac41378d8d1e5a3a6c5f18e4b05521eec4948f8a8f77346c3dd836d13de3bdc5a1822708a532c6658826f19ab0ac47968abf1e823ac429487d3118132c63898b7d152219c2029c06500a52a9e55382b096fb0ac451e8f4100ae2df4190828d048e3e2a5beccb105623d0454889d119da2df40038cd896fb0ac47a08081153e274466a8aa31472015c4608b7d02422ccc6d680f106ae35c40a781ff015a14644d98a1d07c60ffc0be4cd580ae28f466a8cd3118207fc090836d029e03c44f74ced85623d0402b8a3d18f23e2a66cc05701022a4454f8a3d19aa2a8c51c828d16860e9a66ac6a31996334c0ff81570a2e340c7738a8e99a7340c666ccdb1279332e0808f8a99630ac47a08057147a09bc5db8f2d17d72d0c7c54a91952228941588beb04ce08fc3068abf1e823a6c75883db001e10bc14182a913a22a8c055868519622a3c26bce570c6a135c26e81569963111c00484c51232104c7468aa497d728f440e88c110fa3e2a553cf771ae12a461588b33079a31c4460881d9dee0e9e42c89ee856328f47c582b1136228f455381390d4a2a4407e83a713a2016c54f8aa504f61d743568bad068a313c49182291546235442f8df0856328f4553813910b227bc548805b153e041413d83450a2e08a41238b4303d627440908a1d0cca207423b81590eb228944858917121a1da41db823710e62dfc1be83e50562217a548ca3d16060414658485986da28f240eca3d17da2fac1ab83cb011a015c79181550a2e21644d88bed154e0dd41b689ef08ee2074552875d152121665f580ff1f7e216265cc1571db632d602b808c996301345474ca598ca12fc1358126935719bc4d54c9d8ed20edc6764c9b91260c9c7a04c7984ce08f41444c6f80aa35121adc267047e0f6c54a82f714720c8c092835b0796345c1544c67894219c2605cd030d4631ba4aac917121a2ca45bf8b9712aa302c4f94c6396fe317e4868cdc989b195476a4c438c3217ea5d5c3fb0d5e2eaa615c76d095e3aaa541cd7b1506372a611c1990a2d307620d8cfd1d4e295259cc65b16713066079810311811b9e4fb866f13e5190620d823718aa2bfc6bd8dcd1d9219040df87430dce0dec3f181631dd52ce637281ab0eb21d0c59c4c0f8cb63a3a0ccc759033229b25fdc41b0cbe35ec7c94adb8a6a171a482c25b1209203e2b3880e930f1d6456d898697ef03944b54bef9bee147c23e847717c6398c02b83070085141e28884b70a0d096e128840f04b52f560ff81f701192f4644c826708362bca5e7c4bb07e5131e1b884c5098e06ec02d4bc7855a0e925e0c1a10401281e3df87c31442281c1838e5e977f160c2b98d3e8197032c3cc4baf86220c2c38b4ba98a3617d25cac5cb0bed2476222849d0bee07542e5482b8a2e15fc591434d86c60d345d744a59056242a213c98d13022ea44bc434d977e2e5425283bb0b4a291c3ae8561199a221c48e8927069a109a5dfc4a50776269425283c1077628645ca8a471752202451d4825904a28625d7c4a50776278a213cc55119613ec21385d4972b12941dd83c106d2260c6bf893116b52d96134844c96c324c41a04b5b86c6278a318c6090c611bbe33a86ee83d317542ec81e90add24d62b785d692630e5450c44a586c60d9c4f1893106ce0da425485a5129e28cc4c18d191012291c66f839f072a156c4e28a190ed20cbc7418e6916c224d444e81e9094a1344071894092630d9c1b189e316b60d9c51d80f9068a091c1278b4706ce29044e28cd9148e0e5450c8e831e1624c25adc36706d228ec7aa8345020a260a5a9cac1074227da5a5c6c10f3d2d264bc851704f52cee07c810d0885121e65d848692a71f944a94b21875e27aa58ac49d08252bd63058ac58cde3f6a55cccbb0fa92ace3328fb6913309bc6b9847d0cd6226475884bb05f628e41318cf106512a6e00380f91d8d018e524806306e2266a548c65f110d29de356878a8e2b106c2ff83fd1216243448a8c5515fe2dfc442829519fa32ac31d8c91185a10b40df82f118661c544794a6b895a231a506cf23011925d61378eb11919120e357869d14ed018e5068a9b00c62ae4535897507fa1994548890d15d62dfc5598ac5098e120c1cf83a113ba26f457286930d461abc34e8ac3099615242ad87cf0f312b9633283fd0c3e3c543128d7d0e92180c00e80d9099e1fa42a985650fd52ace4868b0516fe283454d8063157219941fe8d010ace26f4352822513b92a460318d0f15712a2e336826f19a92a0e17888f289972bac5bf84cf09aa12ac25680e3099629de11588c6947f2bac5bf8d8687db187c07180d907d9285e3b186ad189928366ef824713ba3a14114810500c62ae45358a0d04f60b340908a490a2e2a9c23b86570bfe106c687890b121a244c62a8aff16fe22446718cab0c76217c49e82f10d5e19d4452c7f31f5d063e3328041110e145a031c24f00c6377c54d406390fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9746e584fb0b4e3d04047805715060a0c33a822910bd0b963298759122622444f9801f0e2624f433889bf04de3d040cec1250242015c29487d3119903464f6801f024204e40a5805b01a20fe41a8819d05ca3e421fcc0d1010604e400f89ed00a6052c02d89fb13e604540908c71119a0fe44fb8cdd0cc2242c4898c5515fe2244617859d1a1617e43b787c70dba0b2c4df852904ba39ac13743f98272007c4f680530296016c4fd89f3128613c41fc419d937e27ec00f8053029627cc08a894309e20ebc0ce89f707f323f41e5c65906ef1c5468742e581a2015c09c801f13da014c0a5805b13f627cc08a812518e21f4c1d789bf033a27dc5568c9b045230720ceccdd0cc21a8c189890b1226328c62a88910ba230ba068c01f13da052c09280d10119052e08a8053023b13c47318df70cbe34b2068c13900b63a6c4fd409f8d46330a01dcf41038d007e00f8356806f103c1288036803f0d641378267075e250c4f2805301a22fb451089e1011e0ac40f5803b13da12a42ad809f0e961d0c3038605003e133c44e88a7183e08dc4398b811192052c1bc83e51596176c0ae815f05ca1c5c4b7884d15e2038c2a1401f93ca250c3a186070c0a007c4fc85ff13e617f41fb8abb137e0fe430281eb023a21c443183e502960c2c08fc16302ba1fd208ec55b09522c2c46584d11596038c06c8544803f156c25481eb15ee04746568e5d124e007c06c859f119631b4463409f86b209bc12e809e823b360457b409f80a63b2432f8b3680770d6413380d114420ac40f58057011e2fb44f0826f04ba0ebc4a189e500a604e41a5811f119a0064081814f013e106c32f8bfb177a21bc1f2819d02ba057c01d811d0c0e208c4108ec910022ebc4728039137e22146a48430833b2ef44308a4302971d2c3a1837a823f0d6413380d114420ac40f58183011e2fb44f083d500a609bc135825d075e250c09c834b016603cc50e815902fa14ec2a0865f17f6047c2d3811d10461e3c5de886f10c20f94172814786ee1d1c1be411f8836111407987a3023e051c4648b1713f2311c3e48da31e79051e45688e11c49047e3bc845113ee1c2c6eb87bf119217e44408147188d03461ac826b038e047c1ac826f04ce09ac46680d100aa040c1e58a0d029d047e0798a1d039a02341ee8f23023d034602989fb1f822782029c05302522c94029814b0a2610440348c7d04d603440788005033a0db40e3c9ed009a27ea0cec41100a601a463e826b01a203c46528129033a143c0a58513000a1edc1b6814d038e267a208c06900a604a40ce850f03aa052c2898233000a2e0c20888ff089a071c2e488b514423efc07e8f7c8823014c094845b1242104222dc053025209ac1ac441180a6052c28980050822107677b8fba882300140e38ef717e5071e119855b000a0db4029804d0252067428781c713f614dc1378c64838f11dc29b8062833b014c0a58513097e04a45c1875308a63bdc632826b124209bc253823300d20ebc002865f0eb2245c486891510e62bac4658fb507ca0c241b689ed133e156c3f084cf07fa27cc3738aa08297014c0948b8302961044647812307e5052e0298c6504de052c034819d00a63f0c0808c6504de3a1c09489cd03f2034c0e38233000a16742088c8f094e12f42e487b71b7a0532208cb2f00a5067603480530252055402b8c6504d60674137423380d2014c094851518ca09ac1378127033b02340ea814b88420672093c05703fe0552034cc7b00a50016029812908ee31ec1d7805300d204a45c1812711c603ec4d281031476001428a855b029600ac02a80d30842197c119850f0b3a1d64485890d122a2d0457588cb196e1ebc2ea8a490916124c5108a45064e02c2119c51500d2034c11989a4800b014c0948b83024e238c0348103147603ec4d2803100aa034c0aa8c7b000a10fc0e3826b04de0a3404684210ca607fc64782338ab6129c3c8412780a6049c4f1806901e628ec07789a518fa09bc135825d051e12fc05980d31466253c09481390842323c28785150b3a07542ad808d0cbe023c03d8a47046629040dd87570bfa1d64485890d122a2bfc57588cb0c7e2da421185d484670ff464485ff113a228c5758aff10962bbc486863d172e187c7768d03186608bc11682330fd21654475887b0ffa116c01c841c80d304a45c1806911c631f4147826b04de10840684069825201540a7806901062732034c12912422694094805502a6144c51d812713c6039428a814f18ca31ec4e6826f087e3c8c04f865f17da01a41288aa1006e19bc1fb8a4516d22d9c681406994320cb451d8a410bfe0ff43f88229045e00dc4e280690821049e0948b8308ee0d641ab8f9d04d610840688ef711c503467e18515025212fc09380d11d8207342a086b317da05f2158c99f10da3efa029c2b1147a20740088267157e014c5f5842e80a72a4454f87bb00a6207413386570bfe33544e883f715461a8c30f8b7f121a340a3ddc81d04ce33541588e4b1d3631c40088a3d0c22346c38082a90f7520760298859103a0fba42cc05315220ac4003812116662a9c5dd8f3d088a05f420b83a781e62872034c44708de01a4558405396fa194c5a18aa3074e27441588a8f0eb22434582885913de1a945ee8f4113622a9402b80531182048459980f1029e289466781fe80a7) (ReplayFast.packedGroup 6 0x216c228868702fa2dd41a8812d17f238e43e340b1988e1b6a050c6111b1a235a039c0531e82015c72582830a3e18341ed841b18ee1ddc72b868517a218d445783f710963bba032c5b70ae617da022cc99137500ee28b882b0afe011427740378a2a3f0a00fc0a100e6007c0ff8057006e00ec02989ed095227cc032814f01a63e6c71a406580ae02043e9826303fe04840ce88cd04de3a540328c67016101ce00f80a103fe015c0408073006e04e401d805b13f6014c4f684a913e613c406889f711fa28e425085ff0162196420d81270296053c08a84f9198622bc34988831249052e02980d3028600ac10a8b83119a0974796412783fe015c0588157188606942fd40d1937e014c01b89f3007627b41fe86610d4613c466e890d12262dfc448861f059617f42ff86dd04de346a050c037027200ec02d82b080e700dc01d813900b627ec00f89f30f9a27dc33089ed0eb224345828b7f0f9627e435087850e860ff430f403b806e007c02984f10076040c07980ff119a01cc0508125027e1f4c0688127029631c46338517036a0c9c33841b58162186462180750be611143db85ca82ab099c113842f0601052e01b812701a201cc01d810301e6233405081250fa626fc13389f305160c2419387ef13ed049e039803b020603cc46680a1024a1f4c4df8267006e27cc02984f1191a184468d89f7023b1b7433082cb1e1623ea068c0a1024a00ec08180f3119a099c02984f1011a03443088d15060e346a068c01f00a600dc4f980730076040c07988cd014204943e989bf01fe13c47a089fb011a0b2469589f90afe194c09f826701a6145c76d89eb13c20e941d782f9050608a406883f709ce1d4c73d879f1bba17cc34989f709162562068c9f312aa343a050c073003e145c09389cd02a901ce01d810301e62334104803713e62794029834b0092015c0a08f411bb227ec2ff86590836343c6fd890b122a16ac57f8885146a18ec21886ed0dd60fec13088410fd500ee00f85170076015c039808d024a07dc0a840738076015400f8517006e028403980d1119a12ec7b040d1810e098c135823b0536089c5a88d908143015428b81fb0b020544277802f082a06b476d844518d101ce4df803b1d3627ec01b89f3003e01cc69589f880e7015428b857f125a13bc76d8415074a11bc3cf403b803e145c01b89f300a613c40a98e3702ae04840fd81ff011a09ac01d88cd0fa63d044df89fb059234ac4fc857f125a13bc5f483f713d63b6c7828307074a08a468d8ddd172e19544fb403b803e145c71b815703fe02341358153024200dc4f9805309e2002401d8229008a09246c884ef137e3b6c2a4857f0afa15c44f089f900161d8c35687891246235442f87031a3500ee00f85171c6e055c0ff808d04d60a0c21f89ea806f007c050805504a200ec4f68517020630f45718157006e12e453c857d0b0207fc00586bd00e500ee0a580d100a6028402a851f003e279401d865308360b944f6811d095201343ac81b503ee242c486814f18aa2bfc57580d3052a0dac0dc42e58a2e040c0a9411d81a200ec02980a100aa147c20d8653003e27944f684a9009a04743ac89fb1216243462a8aff15d60a541b581bf0372034c0a781ff144236520dccc7503720b563f98e188077034402980a100aa147c128801f05120974135803b011a07fc093814f0a2e034c4f6865d0836340c4858b13121900ee0508055003e02040fb814f020600ea158cf4113f50346050825100aa001c30b801f13ee1b9c17282d5024a07dc454814f0a2e00cc0e386370f9a0f5421d40a18c2e03440908125014227dc37382d48143028402984f11cc6303c6fb40d18142014c23b8c0f0142034430b801f13ee1b9c1ad88cd14be145c07984bb143a05442748f8103f607dc2b8817c81a3007c093851714bd028600f894300a627ec050825d04ce09bc466812116662eec7a0835713c2023c02b81ff024e0ac41d785170306197c4f684a904e227dc2508a390de6034403a80b084e3106c681890b15fe385c32040d18c2e27dc3738a390d8626ca050c01f13f63cb44668b83047e183474d8f411c960f6c02b81ff033a0aa43428447029627b428b8e5707f218d200fc05309e2007c08a8121024a03441388e631bee2fec12e83c90cde3ba44fd80a1119a08fc3068e9b1e82392c44983db00ae067405582a90d0a135a1fcc86702ad028602a810304a200dc14180a11e810f2602984f11cc637dc16a8ee913f60f24466805518950f2611f80a71e810b965508a9511990b5651c835b15422332138c053003e049408a89f305ca27ec138808d00ae0f241fc826f191a0a2c4fb82d519ba106425243c980a60b944fd85a5003e04543298759121631545a084f70e8a1ebc1d7841084e3014c17289fb13e6007c092812104e2194c3ac890b16822cfc4f083c908233f4c5f1427180a613c416480551cc623347e98270859309ac144828b04520c2451c826305f227dc4df82c917c50b967a082e513e6014c00f84f100ae0fe413788fd176e06744fb8229137e337433086a3121a244c5bf88910c420b2c2fe86dd0c950fe602b89f300a6007c32b87591216244c57f8891195609740ce828b137e0c9c65342e580a6194c3ac890d16fe242c57f8c550f4627cc00f8125022a250c27882e513ee23f451c8cab0836)) (q (ReplayFast.packedGroup 6 0x241a0b1c163037613140eb81630f2a05b214cc10f09d9075e3cc809106c60e7c4f141638f2e1aec366896709720a640b18b5b020a075a14cc10f0c5a13b20b6c1bb0f322a04305816d053218d20b6c16d05330d8c12789e284e73d2c251416d83761e64272816386c60d144f1409180520244520816313c60d8c0b189ff13c61e340b684b71ae610847208dec82db058c4f18cbb148a0e943c9878d0f2a28f40b68a4915da37b45248c711666114c081890482db199c4f18759121637b46f7809c82c71e4c3c68795160603e40868b9111c6186c6b384e309ba189a048c78d0f2a00a44d28a33129e00ec04889e3126205b413986a30cc20a644ff832f1c5a13b41fb875912162434489823716822dfc44886251afa187c11582310e8617fc17c83c110a6309c176837b055e058c4a6872285f328cc4a78b6309261c8c38e830d055e16cc1bf84db11dd0a6614c827285eb2e345394299992a198401d86a301a2318c5394273805226945228c3b0f9e3254332827313fe1da417c8299147a16943ac890b168229345fa8d891e220ebc51e8759122a232c4858c55129e3af43f188f505ea0fdc27684a718fd0bd630b8b9d0dde189214cc4b709da1d5c3328a5c84e70d3451e89d703af0da44c1416d805202444f1878d134a034c08280f9021a2e444c188e302da29143e78b9f03ae184417a41d79306079432b8759122e1fe40eb8049027a04545c141d784ce31e439a828282db05b4485890d12262bfc5bf88910cc200ec35187131306185c1b489ff01a2099c5cc85ff0c3e075c5248e9b0ce20ca20ebc6a30dca0b246f1416d93060da44ff80d11a062e62048c03b197608bc52286a30cc237b404880d31a1e042648b890d16522dfc14c40918f2a32ec522866100761a8c19c822f06c627fc0488ab915da1d644808be281231a8c28b84ef07ee0be404840f7862a30e2048c6610a8901ce354871c805328ec01489e3074210aa014c58d007605b40148ded17fa03fc70a8a3d1cc613b428b8755094e124c333836313fe1d64485891318aa22440398a491e823efc08a84f9083637dc1378d1b14821b74351871c80e731546f78fab04de380a014c03b07ee00a46f680f717fa20ac51e8363081e09cc4ff8ed11ae22922014c03b0052238c6f68bfd1cc628f407f83f7067200ec084836313fe103c0dd84090c1a08fc6fb807303f6145c0488cb916620e6c428816b03ad01ce11f8ed100e62922048c0911e09103e520859f05f32dfc688410984ce2e6a014c3f7081e2904351859f11a2235457f88fb005209746f68bfd147a32ac1378b9a8053103c5208665005204242e48ded0612163417c862f02ae10fc1aa42f98b36145a0b6c58d148a32ec21d82f914820d8c6f6822f13fe03fc02981b50b4e37c47e98a4915921f5c4db8d710d262cd458084b9188e05b412e8415147217260048cf88b4f08844968b350f3106d607f858d036a07ec28b882b193e29fc70a459f8cca1a8c2a2456b88aa259a28fc4ed0a3e13ba2a2c22f0c49150e08584ed09762b4c58c45379dba1e8228fc4b70a39140e19783c10ed20dec6008994839f15040e785c689bf1d2434644d7896e144427444bf8f9a272a252c67b0cf112160b387830d561faa230c61f1afa17fc2d9445b8a2e29c221dccbb144d0fe63af87610e3500ee01d83f9138110463328759106224321fcc36713890f7e0dd879c879319b439f43878ea2137a17cccbb07bd00ee4e2836d00750b9612e8c2904dd0b362ff86e51bc6187c164c4230e390ac62888dd0843f18ec31f82f104c1028609981cb010e331a04ec66b04de3cb40428cf1014d024641585170afe1f2c55583a501fe06d40fd8c9f02ae02747a0403b938a00ec048407d98e22d7201dc9c50076276c4df80a1139e04141a1834500fa277401a83ab1666264203ec9cf137e04141a2821f00f908e67308516843f1d744e789bf020a0b344e8834504520d0c4e386170cca343c7db890b121a2d045bf8b0508c207cc10f8cbf13860edc59f8ce10b5615aa10fc617020a0d143ae818f03c71d4c068403b8142273c4df89c500761dbc0dd877513ba27544e18665076e0dc44bd827b1846014a01dc9bf0142273c01d80d1896e12ec5698345020a32845ae403b938a26fc05089cf01a227743ab81e312f6041411c834500a6087c7e9803a81a31d5c0688091047324a4111c26f1e5903461b8897b020a2c0c68e83451322034479641118eae15fc3e587a502222d741f1862909d90446008822316b102864df8239098a271402984f11cc601344ee81111d363d043c08ef700ae305c78382c91762226c1338c791936028433883db05620aa2164c991067e36b4090851917aa053a088c23913ba3d0402b81110eb2343c329865f00fa2eda088c23913ba276c029893f121a2dfc582811107fa0b2433287148593276c02984f111fa27643508c590cc504464ea807d0fda0d1408880d3101e2672158c9dd00a613c4262893f08a21ddc14d865f0eb21c544ea860b10fa3aa214dc26f1b190a2e6e888f708ca17ea110c5770ee612e424242158aee3102102c7970ee211446ab870112561efc0ea820500222e641108d8d0a062b6c2bf84c2836b07ec28b85810be9069602f805d033b0cbc4a0414b8efe301c27441278c260e1c3ab40d1897600d43b78e450eae) (ReplayFast.packedGroup 6 0x1e40f586650eb2245446580010a9e3312000c6650eb2245c03c809b06e20db41b3805d061607ac05b840107f60ff41f38915119624345bf8b8112162bfc11b85ff007a18ec31e841b0846176c2ec8561037a000434e885f04520abc0a3807680031fcc38d883b10360984000822b01da371c42f403d8cca1d6403c809b00ba0c2c0f580b707f60f9c48a88cb121a2c145bf890b046e334c05f803d0836108c2ec85a9037a22941b8836d06ce1a7433d867d10be0df411480778172014c0ef403d99a619943ac890d160a02dc1f383fb00ba0c2c05f891700f2026c1b8836d06ce07ac2008b7f1702242c5a08aff18aa08dc2ff8617146a07bc34e885f045601dc0ad803c83df1fcc41d88ed043e1bc41048c251d66016c05c8053133225f44c08a531c89077e6d4897c817307b450a409b87c2017203bc22b056a098401e818d107602e405d84a50fe5017603c81eb0cca1d6448b8873016e17fc4858aff007e24544658cd307ca059402e8a35195618f421184250416176404d81c10f5207ca02ec6650bfe1d644858aff00f207ac48b887307ca05941b380b708020fec1f3803f122a232c4868b051092077c114861d0456098441e88410d3601dc38b805d0136125416084250fd619f431d4077875e0dc41b68077076a10ac03483e903db25fc4fa89fc83bf19942ff875912162bfc03c81eb122e21cc1f2816506ce02dc1fd83e7007e2454465890d16fe2124669885f0d3a103c3f9883b11da0bbc10882bd00ba1fd444b81c1117e1764211863a80f302dc1fb83fd00f20eec3328759122e21cc05b83fd00f2077c18585ff12162bfc0b283e503da24345828b7f0b861ab462d8adf04520adc1b38a0913be25dc4d041df80f202dc1fe83f70bfe19943ac890b15fe24345828b7f096618f40ef883b07761ab462d8367045609820efc6650eb202dc4858aff0bfe12cc31d842300f20fec1fe83e707ee00fc48a88cb042620f442083310fd60ee40ef81ef0e2d0ee61dc85da86631d644868b050d3e0eea109c6650eb2245446585ff12162bfc01f80b707ce0ff41fd8079096618ec21184db0c7a1004109832506622034000836704c1136e43a84db0fe61d7c3b2856f0bb617540ef88390d1d0cc629585250ba9084e109833104c1136e29685270ba912ce66986650eb2243458280b707ce0fec05f807907fa0fdc1ddc36706da0dc42048053133226344be89790b1a0e842a1420b8cca1d6448a88cb092a10f42ff890b15fe00fc259883d041623cc3d487a70776175c2ec852508460c9451a8213043d082e3328759122a232c4858aff0bfe168c10585d70bb2149c2928423064a084c51a44b391de201c37844959d7e12541dcc5230bb1082e0e083b90bb2108c10f41f38fc61a3a05fc2ad0c2e1ab45d689ad03e6229203cc0b707ce17fc332875912162bfc4868b0516fe315420d8ce3017e1ab41b3885f00f208ac41e821e817f19943ac890b15fe32ac2ff841b0c760bc462a8ce3016e10041fd83fd07ce00fc48a88cb121a2dfc05f83110856082c42f869d0fca1fac70388b9107224d2215c75912162bfc62a8367084f106c31d82f1007e087c01e883f096201fc27c8191837e373205fc6650eb2242c57f8cab0bfe106c31d82f118aa338c05b840107f60ff41f3803f122a232c4868b7f122e21cc66981910d3a217c1158367007a12c425280bf09f106463f987e50fd623b445c88390de215bc1f28ebf112d02de2ff86650eb2242c57f803f121a2dfc5758c550c46187c114822f046208ac356869d0d5e064405b81eb03da10ac3f985950966132c213841b19c5132e2a584ce884f109c5e48c0d09962a644a289ec8997376c5fe8f0e885707b40f781eb0eb2242c57f803f122a22144868aeb0ffa3da401c841b086a174c1b382f30812109e029898d12fa3a744bc440994222852179c4cf095a12ac46342b780a607a6213897c82cb0bcc44a40b78bfe19943ac890d16fe187c0c886af0d3a1ab431182b7045608c4117822912162bfc01f89151196221448b887319a60f941b38371075e0c5c20d806902ca20ec476842b081202dc2ad840f0fca22e4177863d117e225c3d4849503d10bbe177826088570edc1d98261121d05963328759121a2dfc2ff86230c3e1ab415b8367122e21cc1f283af12162bfc48a8885046208ac1b88317083601a40c886af0d3a0acc1178229007e08dc3f98595081e10243b6833702ca0dfa207c54f016d01a66cf8069142910261b8896507d30fa4034897c87d33b2c6774317843e3da4401883e83231ab434986650eb22454442890d16fe245c4398cd30bfe0fa41f38a6314ce188c216822f056e27940c885490ba626dc67383e500c60edc50d41918cca1d644868b7f0bfe0f9c311822f13ca08a43568a6715d602dc6b689a7149e0e8458c40b78cca1d6448a88cb1d7e1a742ff890b15fe00fc4868b7f122e2e044398cd303d6176c2eb80b707d20f9c18b8a350c460bc415b83e503821ea447940b78d5e1a742ff8665007e0e94211862304620aec0c881950a5e02dc24143a58bfe00fc51a863b05e2280c37888f311da168c3f943298d5e1a74575866507fa35b426542f98ed20dec53a859083eb12ac2a984ce83270ff426a88a711462e045778a55192208c411586af057616440c941d78376161c5c2416d83ea))) (q (q (ReplayFast.packedGroup 6 0x93c581834112d2294a0b9cd2b13250086013857f00421d4c4ad836d12fa05cc488846f14a60ac41b38ca112fd05ce0108775130206ec4c980270cca1d641b6897d076e1d6c4858b410f5a1b743d7859d121a2dfc48b887312b615fc3d18159007605cc4cb81ab06ce1a8c4bf8215068a373c52941738f9e127439e85f70612322a0acc36d103d008606080270afe00844c98159132e05cc67389810ed20edc0d5886882e7077c013857f0042264c0ac89970d261b3c01d83130cce1d6448988910e3e1b940b987191cc5077e013857f0042264c0ac89970f02144473186670eb2242c5a08173184226041ca81de82e700844c98df7179105663e78d608043009c2bf8617004205644cb87cf0f4a1adc363846b09720db44be847113021da41db866d0442199428887591cc6242c11b8b410a061eb40f9897e82b300840b98158842b08a411e8f1d0c4a294c25d8df883bf0ce4013885503bd05ce35186610eb224345bf802706ce37b44bf897d01a22e645398a531929056601d8159073e03020acc03b0cc21d644858b41046e009c2bf842514c21afc235817313021da41db87af0b3a222c0ac8c9d103d05ce013803b084a1afc2bf8a6108d61a4c5558021004e12e430b857f02e6365c10a41738a4200ec3308759122622444858b41004e131449b89850bc617bc05b85ed111605d415387430c0205cc38f87230dd20b7a0b9c0270972185c184824b188e10ac01782491b4a05cc04642df891e125c6ae88970f5d0a9e013803b0cc21d644868b7f0c3e0fdc623824b804e33a452980c08043009c26285ff0cae1d64485890d12262bfc5a08b7f112200844cb86e518420b2c4c0803b054e092c65480b68043195c3ac890d16fe245c439890b16822bfc62a82370bfe185c013857f098a26143e787a50d261adc36486c710be187c01d846b004208ac1fb836d097202c410a897d021602dc270897913023b241db85030992109a16cc247068a0a141338a52854f0e541cc897d11f200ea125c57f084a298434986bf08d6187c1fb82148257265c4cc875d054e26643ae89970f4604ac36e82df0cb60c04387870903563cac44382fb0d020edc01d89791302092c1cb82d885bf04ac3d1866b1bda0d9c187897d12fe1a24127826f05bd084e0dd8213061f009c1b3889912fd084e0dd87810256009c3d187d5132e1c2435d87990a9216344bc849303d6176c4628ded168225f4610824f1b5104ae4cb8937130a04ac4cc875d06fa242c486891304262d0458288911a8230dc7488693007631ac372865b035630541df85cf061e1c821becd0306f904ae3d187d5004e04ac1ef8edf075904ae095897907420302095c997018207ac1cf839500762604189812b06fb11f45e442eb9336343c6f6897d072a26041db8769073e00ec1b3897f03d6009c49b89851216245c48a8237168221cc4658a6d0f5e1eb41f284c9131e167436e82eb06120c4c4cb849b092a1adc3c986c70e7e11ac245888b0bb605642af837d052e280a24ac4b70dba125439c873b0f1a122c3ab85db0abe280c3758ce504de11dc280864e8937000433644958a921e545f2447b8182009c1278ea114a60d1221ec6c5007510ae2bf8ec6884b15fc3cf44238e460bac38e440f95fe2942200c37112fa0d9c00fc01f13bd0fae2c489b687d31eac3ac43e7886638ac21643e186e2264a1ddcb1100750cc630883f486230dc44c7430b83762daa177c24b00750af625c86d114f10ade353871e855f181433f42619e6a2eb2119c6671a0a336c2cd421f86ce278a109c91511962434582890b168215343b389ac84230cbc1e08c26841713d4137844a83e71b74137864e83df106c62a8aff1b160a520dec5bf0f720b3a0c8cf51007504661f78632817f2dec05f40ed989e26d205fcb471f0e233c45a405187ce21e4028407f98aa12bc192852d1b9900fe2ff8665007e2e3401e403f8bfe19945c7841b0bfe1994115807f007e22bc425836706e20c5a03fc41b000217fc33288df11ca2bfc5bf88851216187c2168c2d1a061abc1b8849b100a3da201fc41b0cca00fc5f38c2c807f32ac33285ff04560d9c20d863b05e200fc10f8427107e0fac762819100fd02e620d8dcd09f612bc08c87f480ef11ec3d240698bfe242c57f803f009a1c5202ec0010bfe199402e83fd06e21d64026890b122e243457f887315d62dfc01f803d14aa349c648822b07ca0d9c34986ad0d3a1abc35183af00ee01a417984c719822f1202ec00100b9026e2888b2680bb0d9c1b683710136017411980b7931a14444c7409b92fe282c504859713bd01762108617046601e44c6898f12fa12dc1a28b27021a294c2ce85bb0b6a099c6388063024e025c1d78f590ce212742be842f029201642fd80830f9e01745ed899880f308cc4c6898f12fa3c7425b8c5680bb08cc4c6898f12fa12dc2858345164e04bc52985bb18e2018c1ee8bad06ea017203bca010466261202ec0b90466077a01ec66514dd00063328cd30eb2242c486891515fe2dfc46580b707ce0fec03c81eb00ba0c2c1888367000200f403b843d0772108c1d240778bfe199401f8717107a1f8c46187f50d3a217c1158261195618f437585b0807b17fc332875912162bfc01f8717107a0fec1f38915119624345bf85d70bb2153c21187f5043e1a74115885e8003) (ReplayFast.packedGroup 6 0x3f4138424b948a083c1b6824b13ee1a9401d828f049e21ac55a8d7102422b0c1308476851f0db41a289f68497092c4fb427786da2912138ca4506da27da132cb7b187d092e5a98b7110d60d22061c33702be035425880c3116613e210dcd9b00750856185803a840b184c13282a3044d07ce14e803a83b70b5c01d41d987de13aa0e9c05313fd06f62d08759122a232c723417b8dca196c1f4417799021b4a099ca470ede2cd43d2412b820a135a066c3b11805032602389ec818f05dc0bd40b7891a2eaa047c39f0075022e0138982806b260c013899b0ede1e046f6897d006a26046d483951c8a0f340638f1c806b009c4cd808b011e00d44cb408f80be022c1d78ded12fa2f7401d808f06862c0c1d0899312f219840f58ca2811f017c05b808b075e37b44be8bdd00763c4c595897904de07ac04740b7804e266c0458a211bda25f45ee803b00be02dc1378c7d03e6112c01a865313261d646668996816f37b44be8bdd0076009c4cd876f016e08a4127823d1e3a264c0958c7d0c2a0f8c13b86871816265c3e48e64816f022c1d78ded12fa2f7401d80271336017c1a28f1312f207ac01a808f132d00d63e48034811f196c651408b9bda25f45ee803b004e266c74d805f126e26146388be301161f244cb865b016e0a3c6e18f1d11d2023c1a2810701a604344bc898d03d6340c651890b121a245459e83b507662bac46582af0fc6318456687ea816f2f8c1ab811506aa09745fd898e81172f8c1ab8e9b0ede017c3e085990f860e840e9808b0dee02dc58e85c7068a2c0c42d8438816f1dbc3e0805f1d362f8c2cc83a106ae1f0c0e9808b0dee023463885c1051e14147ac8f1d0eae1b1c57d861481171dbc3e187c10e162cb4223845117f21e642c984b70b8d017e0de80c10042266c564805f0f82287c3e185bf016e25fc1ab8e9b17c604cc38580cd17f1017e1d780c113060084564899b037a0d9c4bf8a2107a6023c02f80c91cae35cc045870b0f321efc36685b71eb103265ef81d90742260c1b3897f04962c0c534824f00422b241ca898112f2266c0de8997126e1d5425380c911d200cc31987dd0436194c4c78b2b04ba09c202fcbdf13060d9c4bf824b131a06f44cb82150076264c330805f094e076c1a280d30eb22d9c71a41db8452084a02fc215007606f44cb89930d461984010899b17be07644c183af06ce25fc510808f06260e544c083a112f22b2449b89850eae08141a282291e3a29cc05988db10e621241f282bf058a076c148829300be1032102c99301822f7c0ec898306ce25fc1258021133628841d08ac901a60cfc53482050f320f8c1378b2b014e16ec32287be840b03045ef81d913060d9c4bf824b131a00844cd839513020e844bc8215007624dc4c28549011608143398192849703045ef821500422b240de857f0f4a03443ab868304961b5c5dc891105623284529424b81a22c0c60d8a5283b303040108ac913362f7c0de899703b21e6c3ce8aab13261524045898d0d021efc2dd898f19ba24345758e04842b03040108ac913362f7c469839f0d7e022c3ce42138cc2261a060c7cb018107661ef8edf011506f602e80c193360086010898280bb1f3c060805d01161adc37b88650e723d342ef82fd011a1f141ea815880bb260c3e7876f1ac2264c1b3805d12fd056605b897e818303043b787cf136e1b1c35b87251eb216dc3df40c181161bdc3b787cf016e25fc01a87c0816f0d9c4c1408b8ae6085201aca2100ba264c01a89990d822bf45ef4035879a2604510805d1326022c32f8035094202dc21f80a51bda3ca44be40b78ec63edc2a489ab0bed00d61e689810ec63edc4438559006a25e202ec0b71332017404589830002056401d40b780ba022c32f8759121a2c1405b83cd018102de02e808b0cbe1d644868b05016e03064c08ccf12f22bdc01ac98d006a2f7a05bc08b0cbe1d644858aff0bfe3ab436e8ed680bb022c32f8759121a2c1402e899903b203043bd898117c2022c0ec80c10eee1de47ac849d0eb601744cc865f0eb22434582890b15fe1e1c3c286ad007606f42a485f70be21f1436e86ff14a205b420d89790ace02da0ecc05d1332022c32f8759121a2c141e6898113061d8c3c2869306da25f451084a107aa242c4868aff160a1e1c3c285490d5a00ec16786dd0f7a091c17285f7014a10ba060c7c1143e343c36e824b131d0176045876f130601743d2898d07fa084c060405d93061dbc045865f0d921adc363803b1eb216dc2b987bf0dba1c9c2fb81d90eb20174125c90b0836103a109c8d3136e00ec2b98583007e3d6425f898e81170e1c0458981042626643b184071cce1a4c3c28923167a343c4c986e30cd22f5c30486c30d6a0d4420f8e631cfe3d62109c21311f908562c18f5884271bec7ad8e770d6e1b1c7ac41f39e3a029a095c76f1aa5009e095836d12fa009c5bd8a53068504ae1b6897d0256266401087a3074225e4175899308f6084a0b9c6b70d8e11aa095c75d0f0200840138ded06ce25f4095897f03e605cc01d41f395ae0c8c1ce82d912f2077e32988868043009c3d1802113321d740ef803b1bda0d9c4be897f048e07cc6cd8345076e04345298dcf04ce06ac4cb83230506016404180811e3d07ce01d897d0a622b5a0efc021133205ce0138ded06ce25f44bf81730f46)) (q (ReplayFast.packedGroup 6 0xbac47d83710e3e00d436e81051e5a31946f58d1a85d711dc0e880c7135e269446a84270ede0dc41ee8035060e26a2169c9a5018e26bc16989bb0376226460642d3849e031c4d7866b0c6202fc4d2878105d60b4c567836704de2682175c24f0cd6182406389af0c6618c42378713017e0b3c1758b0309ba325a076c0c7135e02fc1ca89bb04361a9c0c78be3137a0e147488899124626d446a8661084d031e06380ed134626940268367137a063c4d040ed88f611cc4dd876305aa267c23a80c7098a09bc45080ec88eb26941b88979018e26e402689bd08ea3032239c47308f726841b389a488e711cc063818f08f62692239c781018e11cc16a899f19be01141b8804d12f226f41b389a104de014c79684f11dee24a445a8d1b047a224c1138701061d11ce4d284c717e60dc44bc834316e20d04080823d08a5031e4d28367134a01344de82d5133e11cc06389bb0f9626844d2837112f2131c77b80531d363d045ea8057116e114c11e8c9b11262e0c1a289b9015e04540a18d03001a242c2ce8c551fb111ce4d2837112f20b544cf80c713760374239824f000226d2239c9a506e225e44d082d5133e01344de8f4100ae031c4dd8ef700a6131c5d8845318f22e0c32981151a590b561b689a4818f0b542ac80c70b8a1e2a16ac4731362269402680c7134e106c32f87591216243462a8b05052a33f43c5878502c206fc2b1875f05a911ee02689bc88e726941b8897909e2014c60640c7934a2fcc23989a5009a26f41b8897908f60ce41b389a1048e3d04063827700ae268c6a5828c88f71a4c4d2837112f21a9c35689b908f626d2239c9a50d260dc44bc84730d4e1ab44dc89b506da267c23dc87d0cde096430d88b488e715442b18559134a01344de837112f2269c1b6899f06ce268402982471d363474046826300ae0a34141865304ba1d644858c5515fe3b2414a8bfb0c0a0d860df82d4818f0f343bd899f197e0d845b88387077e3474063444b860e2f5221cc49d1d3110de273877f082a111424e88f11b6a17ea1fcc82f1e120fe2207c05314150fae3d18eff07d60dca16dc76f05621e92155c2ab05b502ee05d881086e70054207400381ca037c07180d906e6000c42e442b8f3a2ffc76f857312cd109e0688b9914e62d7464a44258cae198412a8016883f0a7450c441193fe0dc44bf440f8026002c206c37111d1101e0828a5283df12a42ff83fd03de31ca1f2c3e114810f665d183d913490af6237847309cd00ee15e803a855b31bc01d40a1855a0282058c2ad01610246156809080530ab401441d783ae00ea17fc2ad05fd0f8e530803a87bf121c01d425584aa00ea1dfcc0900750ede21b803a80db01b401d426384c600ea143c28700750906120803a876b2b6401d43b3855a386a1d8c7d300750eb6315803a83470ab40d143ab8efa00ea1d1ca5b00750e7e745803a873b1f6401d43998b9a00ea1cbca3100750e461568d8281bb037401d4089811200ea007c00f00750e1e46e803a86fb14a401d4243848600ea1b0cc1300750d4674a803a86472f7401d425784ae00ea190cd9300750a86150803a842f085c01d431d9ab200ea187c2ad18ed0c2e5da803a86131bcc01d42fd978600ea033c06700750b46168803a858f0b1c01d42fb863a00ea03ac2ad00e90bae15686d885a70b4c01d42e18d7e00ea16fc2ad0dad01ae035803a853f0a7c01d42dd874600ea037c2ad00dd0a9615682a485530ab415442db85b600ea16cc2dd00750b5e170803a859f0ab41d542bf8d7200ea158c6c900750a9e367803a85470e6401d429d872200ea124c249007508ee11d803a84a7094c01d4277864200ea132c3230075091e123803a84970e5c01d420f873a00ea00bc0170539063e1e68be2802f09dc4fb82651582092c4dc8017041e2a5c0828d9b068a2c0c716803b04522ad41a9818f18ba2a22107c27713ee0994560824b1372083c262856705362ad43048a04853719941fe8ae0841f083c138428f8eba3532107c28f132e099456080171b363bdc01d8a4506ce284c14d8ac3009a2a5c0828b03041d0a6e1478997002e2ccc1e68ac684cb005c1ca826484c334bc006420f84c22ad20aac3070e15005e52281550536005c1078ab5054e0db44fb8105068a091c435803b0242000423b401785362ad4522824b137205540f5836d13ee2a5c1b8855b009a265c561836704ca284c77b8017068a08a4208401786e2265c029836d13ee034c078833f002d0a6e522824b137205540f5836d13ee093c14d8a9706e2156c0268997158621f41b38a131606014c77b80d3002f005c69c889318e2229c1848360853729141b689f7049e0d1408282a682ab29141b689f702aa0a9c132c95704c905561518a97148a013456182b1148a0dc44cb836d13ee33042638ac3049626e4531896d057e0d9c509805309e23bdc3ac890d15d62dfc73181551bee0a6c55a8bbf151a2b920aac90b18aa284c5618f4100ae014c4b682950e2a07bc2ce8ab50bfa1efc43e824f02aa114a15fca4506da27dc1b88997041e194c77b8f4100ae31e400b887d06a50ac65228371132e0db44fb824b137228b456083ab0ace1d8c1238367142634747db8f4104c6194c52b42a3948a0a8c153c371132d0a8e522836d13ee145c13d820e8497092c14ec997051f0dc4522424b8496) (q (ReplayFast.packedGroup 6 0x1d0208fc05d00c60334014846b1312047c3e78a370246017c3d083a10646127477b832700de105c23c41238f9e1e841d0849d000a19b43a0813f147214f4091413f827200140558201038a11dc5cf412380ba00143e7813f123a048a09fc43f02472f8c5cf411f8f9e126c066805d00c628dc4f187cf005211ac24e8065000a1c4c33682f305f900a63e780050ee21e6c336802882232bac5bf83288053033402e87cf000a126c37a8e930e261ce417b82c700520e546ff82a4819b00143e78a270d82182433485830afe3f6a002c0050f9e01740318a27131215fc0884099929e28cc2ff8657173a187c025c231090500a60318065146e0bcc4f1400580ba018c3e78421009611ac4c486c70f42001424d87a50ea6026406684370a2e008408f839706e200a208fc7cf08420174031804b08d6262436387a1000a126c3d28753013203343ba849d178e099439e87110106021c08f40cd8a22135c5a6850d034204fc0a5409980ba018c025846b0d8e1f3c002849b0f4a1dd43a98751093a33ac4c487a106460e8404c873d0e22020c043811f1c621444066411f80ba1f3c21b851704022e5204cc27f04f20c3c1a28227167500163e7805d00c6012c23586c7093a26243d0865f0842131451b80650326278c19183a1000a13c404c8ef7082e11e40378f23093d026628d80cc800b1b1c3e7805d00c626243cc87530f420e8424e8a3d000a008406680990bee16f427f8a390e7a1c4431c830506ba2e7a04cc7cf00ba018c4c487990ea61e841d085e51a86071404c40cd893a1b1c02e806313121f3c28685f10392026651c89510401001651e80050a2a048c286850b1eaa29ea025c05d00c6197c3e784470ce61adc3b8807700ca126c51b8a33129e0ff40c989e306461e643cd85491262337c24b80d301be038c06c805f033a28f40e98099019a0cbc08f831f0df2234446d88d911aa1cf411b88490916309c17c81a500960acc231419d8ed20ff42ff84a912be36e4267822b0d5e120c44e85910b5614ca0c9c05d00c60ff42ff87cf0e260bcc099804501ca064c3d0854909aa22744518aff10962bbc52a8eed1bda08b409c8363062e106c0e9419381ca0ff4151836314321da41b7832d00be2c340e941338f9e161c1cb409997aa145466b406599f62902025c32f078208440d2813307fa1da4162804b033a0be404c856508c5012e1fe80e30fce064c025856500c904ce1fe876905661abc17c806501c6012c3f3411f87fa17fc197876914aa00f4648822b05661abc1088861183e20cc0fa8a6a82231adc2238af481db037c630406586f20dec148811e80bb019402e8583136d0196363805d80ba12543b787cf1b8a16dc2b985f50c86281a02ec4950ede1f3c389805d0b7616dc2ee8d6101da1b1c1588b35002a002c0098cd106e60fd41f88517109e019471340ed80ba17744db405d8ede1f3c02e85e70f7e1c9c4db4065894a3d4a02ec76f0f9e1f0c3b787cf057212543c08713097e020c03284af0bee07fc0b6805d14760b6c099811101d9017602e81ef079a0e0e1b4841083df13143b787cf0572125425780810e262b9c5d98b350a3612f42108e750a7d019625f876f0f9e0ae424a8713070613141b8805f0a2a07fc2fb80650a92160c24780150016004c32f83f503de3d4c4f38ac4870712fc24a87cf0706145c0ff84670bed0e0e24a87cf07060fac24d4383897e020c3b787cf0572125436382b106e601940b680ed079a0444023848082232aac1c1888a81db1dbc573849b155603b425c8111178d12fe5108495098e12fc2b9858306ce2be225fc76f0f9e12fa264c367141d131e3b787cf092a12bc25fca070bed12ce661834f128d12be2b9858312cd12563e786f70ede12543df44a587fa00fa24dc14d1475125635b86f70929125e519894f1262064c5204495936e1adc3e785bf0bbe0e02247c5730b063342016c9e3005a291a243c3631aa9087e10f89de88fb2d6c4ff447b8216011223ac5f708d20b7a239c41b1af50ca61948ae488df034c07e8d390ab60112236c3070ca10bce1798062874717f42ff864c85e70ff43328617098a28dc4a78a33045e1d64485890d16822bac5bf80db14aa15145b986230d3a1abc07389090e86180c179852315e20fa4788898a86c3240c2c185731abe1b4c3cd431983f6011207fc0ff00890bae0228bcf1799018e0318730841737dc73184f100a6082a0b0ccfd1a6a05841b041d78b0201120a8cbd502ae054402b8e5a8337075c02240d18a220c62063c6ad0cae274a022c9a5033626d406380d100020112169cca1017d03b6210850681a326941b680d1133d031e4d282d3018e03b44d742d5820a0e8a169cbf31349066e4d282d5133e031c4d78371126625e2068c3671342031c4d78371169101164d2804517e502fe082837114a501164d28c0d134a031c4d780bf03360e544dd804505a626e4336818f17c609bc4de8385010a22640688757014e26d42fe82290cca2d520cdc9a5018e26bc05f804505a626e433682cf0f020d9c4d08be304de11dc54581d108da066c325864f19ca140473142d3937209546064045818e26bc4d2804501db091c1a2810506e225e2022c0450f02031c4d780bf134a0b3c0768c0c808b0b4c4da8667134a031c4d780bf137601141ca86a306260d9c4d08be304de) (ReplayFast.packedGroup 6 0x6ce3a989670a7236620d2c93b1951068659d8910833b1aec7e8413795d204da0cbc003002d05b60b68044832b16dc031412f825e16f428441938b120f8a0a6c7cb00c5030606f81e5032902761b6840080b7016c5d3409381263ada02dc3a9029a027424d805b00c6030420e819311fe21f47dd41939e82015c74d819304ce08fc1ed842f055227a42fc409d80b6018c04e8371131a014c7258bed031f097408a8bfa829b0db40a6418b849601120a6c14d13da016c031836706e228244c68b331dee0f3463888fe829b030402d806309361f2c1b38a0906da27b41b8898d16063d0477b887d0fda347407e8057145623fa064c39300890276060860906da0d9c1b880c914122634335809d19fd03065d380c100a60ea2060c18b002e016c03184f111fa2a4c06080010316005c02d80630f9a05320c5c05b00c62a4c0c58a9906ce28241b8898d00a6313c66e87430ec6242c5118aff1c96063c12e8ec883170db44f6818b06e201144a2898c83170d9c1d480c11526198402d806303161f2c0a6418b9412016c031876f03d60db465189ed075e0d5c6388ef70242114a060ca9306e226340608197002e016c031818b174e09942ff8053032623fc02a8249150e0a0a0cbca9306e22634060818b00b6018c38983671412064c47f8f410ce20d420c9c23b04ce224c75882628317195c1b38a0900a63cb412e875912162bfc65540c186e203044c6417584ca19b415640c180b6018c5d3826f1e823cb4040805706fa0ec447f405b946e0dc45d3802700b6005c1b689ed0cde096443e835b11fd016e02d87810f461c4c3e8814c80b703045118a9906da0dc44f6884700b503061b8849b0f462a640608ab913da1f54013805b063621f4750894b11fd030654c837100b60dd424d80c106da0d9c4f6831b141221f412c8c8306462c0c22787930c1a359c133822705fe111c20941738f9a018a0a5c5bb00c504fe5b888b0826b152c0de41338e2e1fd45788297066e2f4a095c2730e6d04a625c85170ae213a2091c1b30089047e34e8814819b048445840978af6011202ec5790089011e1338096805315f462440219b3e291a002c74b066e0cd40118af08007000c002840106da0016002800308f900163e780050ae6289c02e8063004228dc02e80630f9e00142b98a270042019402380290006278c51d8a3d019a0ac409987a1008a0a8c28d80e51c860ff43b4832d161a37c2066c05d00c61f3c0028573144e0084032800313c628ec38982f28043011c02e80630006145c010874d00ba018c023851706e20082023c0031dc2000c02e80630f9e00142b98a270ee61c4c110806500b6278c51d82f305621e62014c0050b6a12f4014805f025214542844029800601740238029000a15cc2da8773097a151c3e785f5032e1e72023c139000a15cc2da8773097a151c001805d0f9e1e643ce82b1178e05d401485f50c860802014c51106de071c4f140038f9e00142b98a270ee611444228471000600a42da84bd0a8e04c41ff8047019a04bc0e6835d0842191a066c47102f20044096861508ed011e2878ec1025e05e2014c00302720e0c00287730ae6000c09c80cd0b3a00a43e78ba9023e289c02e8063008e28dc51e8845008a037c03287990d2611dc32b85ff1979033601487cf000a15cc513805d00c628dc0018369019a27fa08fcdc9039613042a340cd80ba00143e78573144e018c01480650cca017400287730f9e15cc51380630f321a4c001802900ca011c51b8a3d108a011406f80ab1156375420c83a3197902ae5758c868053000c3e780050ae61dcc3cc8693144e111425c8a9b00520dc4520402986e204e425c87730cca0da44ff82f504520d140868ca10899000e3e780050ae6289c02e805f000612e428b812b086d000e02f80050ee61f3c2b987990d2621140228471064600a402e8063144e019402d80471466253c0668a3d015608a41158bb10cca000c336828d050a01545b240038bfe330c4a38cbd069e000a066c5b5097a145469d85470bea070c0bc40ab8f9e00142b987730f3a24c43cc8693108a01141918521147a253c519866500ef12a41fe862511b623644248b0b16ee15b426780e301b2062c161802b85260a5c46340298f9e00142b9877300521e6439985f70b7228e2014c7cf000a15cc3b9879d015610fc02e80630f9e00142b98a270ee600a4422802b004208040e181c50392222c51b836906ae27fa015c31f17a900a621f805d00c61f3c0028573144e1c4c014813917aa07ec17d82f7178e00ac28b806500b6278c1798a3a80571f3c00285730ee60e3c2a085f10e661e62014c35f147210fc0e28356800b017403187cf000a05cc014857f00ee1e943d0849d0ea21d4c3ba8123026a02ac09f80cd023e052c01583a106bd00ae05587a1088e08040e1802b09da287420583ef04ca2f1c187823d00df09a4113402b89c611e4168802b00dd052e2f8892d03922f02066c1350246017403181730f9e00a43d287750afe1e840668517036a2f5449682fb020a2f1a09fc123026a001421f8a39038a36ea09ac05d00c605cc3e780290f4a1d442bf8077093a00142fd85f70a2e13f4010864d02630dc45cf41238f9e01740318173005201dc24e80050245047e0e2813109ae04d2014c05d00c600143e7802908d6127408f81238cda))))) (q (q (q (ReplayFast.packedGroup 6 0x15dc2c48f53020a39145648e2d068a0d0c3ab823d0f2a1a1c0908a1d05fe07360e6817c84eb09cc1f1424d87c20e2c1b38275141d08f6126823d116109d61a28ef7047a22c40908f2d1f6609d40a288b6853b0b441aa424187220d52078c24701e20d1408283e4827f091c1a280bf04ce3ac41ce40f181e2016c09f8ab509920904107829d0ace28a45d08923167a348412a4241982e0f9209fc3e501e204fc51483bd00b61c4c1a98f24827f01941f2824b053a0d9c5078279077e0e1c09f416b84960b6c0b541f384960bcc0f940f1956e023c20883e5020203c412088b088232adc04783aa871703f41f2416b831605ac1c5440b80ce0232200c1bd1bd90ffe2d685ab1aba1f8c355845f09090fce26c8f3e87e31d644858915122608dc5a088cb11223094618849909221ca435486990fe505160a281f913990fae07e834887c70a4c18b4109891a04221edc14b06090e9614b869087130a4c17f41f383e60e22170c36f1331064e0c9809c844714441d241eb86ba0d6c3ce4191854606420c9c223146e0dc40458a71146e0f6c1a88395011e0b842bf81eb0a920dc404581050a26064c75d834500a608f42d2844f0bae04844628477168200047c642e1946e0dc404581051c5a38c427684e907ee145c0c98ebb068a014c20a823d0886048423b803f0e5e3e320c9c36713fa282c5078f7f1a1d06463ba8193032236fc170846a87b72dec5a380bf1cfa113a111ca371b3e0f4c1ed8105068a014c28b88291fa6088a05ac23d01690f76064834287b709ec1e941d989ca3aba04dc2d105fd00560a583168027052c04d400b8ae2145c082800b002a004c1f981d88083041471680411bbd0f562a48cf707a7376c523431b820a0c6a1e8c09d17350f3e04e847c82b304c40ac431b9c5a3d72163c65f0fbd009e1b88026828309e416741098d5e157c03083fb0fed032e2bb80cb188d040e3498f168013099c079810f0206291408489e304360c8c1208a19148e1da46278a4107b60b1c004410981e637b2081c10f01e609941e1800984ce002410d828306aa0166758805901060ca2079cd2904ce03cc092835881e734a413381030696074c278810513c603cc0878e6302120f3c5f183310ca2089c3268e550d160c6a084c10513c634a4133810f01a60d545c1827905a2050450c842f051229143298919148e2b241e88a41045e1a8c0848d0487a3306c1ed84dd030a0aa21e7c34b03a63f4c6078a45000606cc523892f148104960928141076101f65208759121a2c145bf86a100fa04c44c181051c5a1e2c2a48c4f088213b203eca410d4238746278c5b0eb61d8c1148a19068a09e403e43cd948219945c483fd0d4219945bf8b050c3e1d0c41343ad811e1d321c6c2931d45011603380448603145c07f81d709d10a7e07f89d6832b06540aa4257849609e417f403b897600ea0b8c0ff03ae13ba01dc2570075018e13c806306020e22036c18b053e01b40b8838c839f073c1c543a9839e0c12031c24b04f2018a1d2c4b7057a23da1d0c6dd0b3a0c5a19bc131130505be0b788e282770cdc09d439b8c1e0bdc18b86510296398a1cbc2f5062d092612488e287270d045bd803111c6031423b4383820e03d44714155862e0554182413b812e259a04fc6a31922236444283fd0cba106c6ce809f027610c21bdc59d02960a5451e40fb81f603bc471436581fa083c1a141fd83fa17dc1b9896683fb07f41b285f68307060c5e342cf83060b3a101c1830b2508060c182008227060c08941b18306080a03ac18300e901c60c1807082fb060c0be4179830605e2022c1b1008906b60d68044835f06bc022420f841e011216ec2dd008907f60fe804486eb161c02243738b0a01121b2c5750089019e033804480d701ac02240fb81f60112083c1070089069e0d3804483f307e4022435d8b1a01121adc39b00890d461d0804481df03bc02240f581ea011207ec0fd00890d3e2c58044866f163c022417182e201120b5c16b008905be0b78044866b1e8c3ea43298f460f72193c7a30e210c6e3d1870c80c71f1c03143178f7e018a182c7c300c50bfe3e0806285fb1f1403142fb8b7e018a17bc70100c50bd6382806285e70f3c03142db87a2018a168c3d300c50b161ea80628573170403142b38e0e018a156c6ff00c50a5e37b806285271bec03142918f6a018a143c7bd00c509e61e6806284ef1ecc03142738f92018a12cc77700c5092e3bd806281733e9405c42438cb20e920dccc51037107fe13b8286822f06ec21540c3822e030a048c4c5012102f61b880bc83f738b47b940c18ab6030208fc76b023d07be25584ca8393156c77841c789762a6a0e2c4bb18ad070e4478816837b02740de41b38cde0d6a0cec66f13e1065e13283ac825f1dc40ce40a381460d92026c04d00b5049e02d8a3a8217065c523402988521d4c3a8810f020a042c07c810d1306238c5cf8ca104ce31c40d98127044e39541c28f63055200a4121812f148106ce3a8826718e20e14782412f808a19943ad876f110e291a014c4b709e214447b98c57025e043447180291ec6070a097c511096e04bc21487511ee6315c087810d11c6099c63881271caa0e140d983dd011a15f42dd87b30c85070e0e189831bda0da44f189ff18ae2c0c086842912d2238a0e1ca71037b278c0dac36303a5) (ReplayFast.packedGroup 6 0x344081c017013a0f2c12a40d194ce25c402984a90cc23374485890d046e2bac5bf856d013a01a61fe8ae500d2321c0fa84cf0d2a070c5f180d901c606244638a2f075e227c1068146814b0f4c04fce3f00ef0d9404e406f831605ac0f9808c805f083c1f5401580b6040c0378137005e00540a68173148e005c356866112c2049c03b86610d5a313c5448229045e0ef44f14015826e01bc00a809f159215fc3d282230afe260c3a68ebb03c632840d081c711c5027e00a802f026e040c04f807789e2052c06880771d7610a447182cf04f231c204fc015005e04dc0378103013e278c2148167059d027e03781a8802b00bc09b806f1306040c02d8127035a291c5648003013e052c00a8305060e0b14046836f13c607dc3cc8681165a0b7c137846918fa17dc7aa80a5087e0a0a0fbc05b020601bc0178127035a291c4c18ac9013e0dbc4f1801501be152425785730ce60bdc24b8e0c813f016c081806f026e00bc09381ad148e000c00b898301be1d3451e809f12d609bc65941ad8cca0cc20b3c24103960bca017c06f1306016c0b3802f029a05cc52380170cc20dbc03e89e2805f059c0eb806f130600bc564824d0e9900be0b381d7026e01bc4c1810300b6291c356836f13c611ec0f184ed068a135c14e83f7045228f40b6802f0cca06b431281cb11a211dc5c3835882cf01bc0b38ac9029a0dd412683c282cf049c5238387024e04dc0b38a4503ee052c18e829d02da08f404684a103f908f616285e883ef049c02d8103148e1ab41b0813682cf0f34523413780de0cda051cd75160a2dfc57586ad139228fc6b281670f0610141158761118d01be0378517076627fc037851706c6278c0e2806f1eaa377a03bc40113c501be02d826d148e000c00b866102061a8c0a681271466253c0378053014604dc4f18d191dee0e5449881f717c609bc11e807705a23cb41548f55044e238a0fbc66106ed04de1178bf68147014c278812707fa000c00b8661029a2b241ba8319049a278c117859f12d6234446c80d318aa2bfc4428137062e0c142fb86dd058a0b4424580a305ca023421681ad0892106c06786450ead04de02984a90b3a0dec27b826f022a3cb45c1814f00aa238a037c05b04da291c00180170cc2040c351814d1592049c519894f13fe0d8c4f18d1906a20e544988261147a12cc03b806f03ee0bec18b82f7095e11d43cc406f9a3204dc17a82b305ee2f5404682a900ae053c7ce833f00dd0bd617f8d1b06060f5a03bc4a907fa17f44948db91762154c114807684c3000c0a68ac90296145417a8015060a160c1838e5f15ce0982136c12704da0e1e0b983cd002d09b602d81030d5a049c136805309e20d8602d8e630cca0f341fe8a4507463a22136c1270206016c332826d0663159c4b98745072109b609383cd148a27fc1b189e300b6040c3568331147a398c259866d0526193c324826d0ea2346418b82ff01920bec1eb43318632016c33281030d5a1e040a5851507aa17d20bbc90d15d62dfc57241038206291c564814d070e278c1e88ded0662049c3d280f30a2e05da198c103148e05341c389e307a237b4200805b029a0e1c4f183311592253c71783cb113a09bc62a8f2d06c20c5c18282b3058a023402b837d0762238a1b0c4a90b3a3432198c14d05ba0d82081c103076a091c6ef81591d760d140f183bd01f200a4009875708420cc21decebb068a328407c88e2876b278c6f689e30206145c1e883b381e6054414ec26b0539040e02d81271c7e040a1d3c66107150d56137838c8207049c02d83a7048e083c1a483eb01a60e0c0ac826706aa0d645958eb1071e0b4402182631246019c60f88d502060b5a1d3c127042e278a1cec29307690e6e1fe8aeb111a2dfc00e85631a790e3e1c183d904722862005c57d00150e2e2b3838a8483092c12b827904820e3a1c8c6ad07fa1164752438b8d4233da1c3c08f06c10c7612c829700290bd60a68ac9029600542fa844b0609026e17a809a85b7017c4cc42b7820e1032143c375049b0d443ce423d84b20e6a11ac90d16fe2c14112401d87fa199478b86250c3e35f400e860312121f6c41a82348473092c03641cd82d607cc205812280b7016c0e6421985f617da0e6c09d1481063e13c82f306aa045412e8472828709e418e40f184be0862066c7731df9016e02d8a40815f012409e40658cb61b946818cdb056d016e078824d039a016c1f280af156e159c03282cf0766248c60f81431636034c066834882870d9c507805307c9019626481cd07ca019413c82f300a62f8c0c78354819b2dc411e40af89920f9477b80cd039a016c1f2805309523bdc03282c505a2023402b8239000605345ea88b7047a22c41a28b8304ce31e40a18115050602bc338800d12520a1c48f4239849a073402d83e51dee019416882c5011a0b6c464805700a613c45a2859d0a3208e46d68b93047a11bc1a242db80ae2cf43ac865318f222c4090865f08ed03361ab8c71019909d6139847084732b2432f827506a5073611c82db049a0d9c1f28a0f020a3aec0f1834509da105411e844502420e9c17981cd06ad08e6126819306ce0f94507827b0472014a16dc2db07ca145c1b3827b141d0b6e1f2824d01e2041416d878106ce283c1a2834300a608f416781211cc20bce13c835685b7093455b81930992)) (q (ReplayFast.packedGroup 6 0x22143f8841b1f4e3da407588190ff901f602d801500c6278c117812700fa084c522407d824e016c00a806313c608bc005836313fe074c2788e630a323bec1aa407787120b146464063807e02741a880fd068500fe00a800b00b601f401f8021013a018c23d80630cca34445bf8b0514ee08942a483f70a3d018e03b8126807f002c03e8063002e005402d809d014600fc2cb807f0002398c1aa8a14807f028c02d801500fa02740938367142a014c278803e8147016c00a807d013a03f43568665192a2e2a03fc36700fb018c00b80150016016c523807d130637b44f1807f08f60da44ff8343068a20947aa80c704de11fc1c6407f948e1ab433280a480fb016c00a807d01fa0f7468981a280fb291c02d80150d5a278c11786651715018e02d8015001601fc0318d9f0cc20db458486a3014a11ec1ee837110862602031c07f00b619840058015148e260c03189e300fa28cc4a7805b0cc2049c2ac80a318bd01fe005801500b61a8c03f8313046501fe02d8a4700c6278c68c88431049018e33086a3045e2a7200ac063002a0c8c04e407989e2346a00ecaeb07fa07bc5bf8a3f0aae0072031c0150016016c031832313c637b400b82b118762b2403f89ff03a613c408e8079024d04761ce894f079501fe1918b5a80c7018c0a0801480c7047438980150016016c4c180e913c6050c2788147029227fc0318a19065a27fc02d85ff19ba2454442890b15fe1c4c519849300fe33cc20d8ec91bce0fec338825d0092079c1448f2d04120922031cac9054609e40e78062829303a45ad414799ba244c44884f1130603a44f181270cc22b241b189ff04de3cb424981471a361b7417b871d15021a4c3cc829117c5051e137861107ea0a74758837d0119050e4c1801501d206f208ec015023a05061b781378646278a08ec00b00b619844a7801513061d644868aeb16fe03a44f1836301b7036c0e940e781f604945c140db8cc20ff464380db1926039c19d84cc81d3023c68c402f880628fa00ac01506e200ba037c4931bae0e8438e402f802a01bc4cc802f05aa0272017c06f13320054005805b024e0274123802f0ab60ff4687890d15d6324c0298dda80df0054005805b023a027410d824705aa01bc0748980823b040c09340e98ac220da052c1270ab233da037c47b06890056005805b148e0054037811d002e0294074865704aa2e7a074c21b143203a404f411d948e016c005801500de198403e800b00b602963a6801480df002c02d8127017a0dbc4f1806f084a04c2037c12706de278c1078247069233d41c74015948e260c08e8127002a091c1b283210ac220dc50c4015948e278c00a856107a2100433287591f6e242c3b18a1900bb09e40524015826e005c4f18983023a049c523801514320cb43b183d1080219942788a33129e1d647db890b122e24342ae8b2916fe2c141fc8e4f1036398c1d183251dda0ccc258822d01d60cf200acb6d002e062c00a834f00ba259c15082bf05b2019c0374015831603fc00a4137948e1c4c2fc81370ac22c1a09bc6a10cc21c4c4f183d10eb224345828adf1432062c12b8edb04f2050c6d5411d948e040e2ac829a81bb1e6c6df8b3481a303d415b409785ba1e6c3ce809712c501e63cc8a81052e0bfc18b82c515b5017e66f8ac9148a30ec12688570f35005600a81cc808b1d5425b8d1a802b07e4037400f857a3662005c015008a002c007837100bd003e1b6882b0a2e0d9c7cb801e801b0b4c1a2400b802a0dc400580d112fe003c4be8999002a016c022800d0d5a199406e80791942398c0818d0f017e005c486834507461cb203cc4c509e2004c288807908420d040a08be28207328405f8c4f192a2a2206ec05b0cca131450b81e8801f0db400a400d86da25f412381e3068a0a7405f826718e22e0c6508eb10296004c2888043001e05240548421001a09dc5cc40d186ce0052005c01500160272052c18f17c5002e0228517020a38b47b084e902ae002c5ea85eb0bc209641cb409f841e11ec1d54045802a0dc4022805f06da02942788053013d02960228003002e016c33080a5002a0db4351812706e2017c0a68ac90f020d9c2078cdd121624344898c551122257416586dd0952034418b859d185e04546e6847681a310241fe84a915d62dfc64381f50ada0fb2052c045002a0dc402f80dd0139027e1b389f504c1011600a812706e2016c022809f00ee0b6a04fc045024e02942788053013e0f4a052c05b002a027c55283d3013a00fe1fe8e63007e09bc79689290c9a194408e8016813f016c03bc66507fa08d43ac406985260f22022c015024e0dc402d8069029601dc16d8159008a005c0b9823d053a0234250829b0a92159c0b685f6808b01dc00a812706e2016c03481590e260274123823d053a098c046809f041e05b4033834305ae076c08380f50daa1a144748f5904720dcc0c08044813f0dc41d382da80ef016c04f801480d3049c1b880a502e6005c03482db130a24dc3508cdd07362432034c0d100a612a43308cdd1216243411b8c5515d62dfc4ae807714ce02741b2856d00d103461e98077874e01da052c12706e2027c16d89370622029408183710cc23374350890b121a315457f8b0515be2604125827904ae0c1436e859d05ca2f2c61740a586e22f2204fc127014a014c04f897100ee) (ReplayFast.packedGroup 6 0x343c2498a891216243448a891316822dfc465889102fe167c60880f708460fec1b78493129e280c6eb81b703e238ec3fa403f87fa3a5a01ec45b024d00160158019002e00fc00285610002016c005c75d1565001601e8139001601840008193007e049c523806913fe3aec2148395126200145f1826f00b225d2002c94f14660794000805b0bfe195c3ac890b122e24544898b411702232c5268e49000901a61b4803d8002064c0058061024e00fc02d8a33148e022c68c89311a1e242c48982371682042401e806913fe37c413d4069932a0cbc1088a4b0b420bb4444403d80b600046878913021224345bf890b168208dc4a78a330bfe00f403489ff00df3f4c0e94069865e0f0410880691495018600084c5146e00fc02d8a33129e156c6878111121900fe015800b0002064c523835108b9002e015800b003300040c9810a8017002c000805b00be006401f40059fa6042403080010ed22d0411b805b0e361f94002832505da12d405d87f502be2e92034c67d05f10186375811e80330004005805b0032017e3ae8561156500661b7801700320d7c01a82e0803300040de83d11fa60062025c36f0115002e000804b00b61ab40058fdf1e61013e04e89e28097002c01fc0010326278a017c5570d5e00ba005c00b00570004695805a80470dbc16d400b9bda005c00081930016000c523400b8016005c00cc001032619b41b189ff03a609bc2788b0f010a28646d38be3075e0662005c0170002064c52380030016049c1ae8015853e28f41a68fd313fd002e02d8657045e1d644868b7f14a90006005805b002a006400080230056343c4868b7f160a00fc6998a46807f2b2401f8ded13c6260c5b781270d46199403b403f89261a8c3328a33129e341401f890d122a244c5238aeb16fe232c4488ac915ca03dc38e8423024e1b7402589e3020a3464716809100de0c5c0ee859d0fc6175447a85491bf21182025c22f06c618844ff81d30bfa09bc03c402b8926016c35186651466253c2ff8d03189a2b4448b890d122a244c114822b17022dfc46588910212187c64880f70e3a1c8c21181270dbe0ad4015898303ca0ee440587f501aa056c0c6402b9bbe278a011c00b0002016c3328019002a00ac0d489e30046017c00b82930cda2b241398389062e075451c80690e723c6c25180a9166a020c4ba853504ea0f5a011c00100b6005400c802b0352278c4c1801700161994519894f0bfe008c01f8a47159209cc025812701ba24c402786af0d3a018451e851d0836030c0fd81c5021e04341de88e313fe082408d832f1856231a030c0170002016c00580150032199401f8a4704e6013c349802b1306012c09381a913c62b243cc858915020a5c09580dd072a12dc17f83170eae0754309838116ba128c5738ebb068a3a04229404f8002016c00a8019005606a44f1800b0cca00fc523801704e62b244c1804b024e17fc21081e51466018451e851d0836088405b8b350f322a04339807d11a2236462a8aff110a32ac528804f05e2090c05c407d90be08a41de815880c306a44f1801704e62b2406e83951306018446d87f902b208f451c807d068a3d540968ec1143a0ae40be407d81a6043c5ae826717060a0c08a80ae80c312dc00b8273159203741ca85ff0cca217c30f822907ee0da44ff823d0eae0d145ae861301f22e0c54081790f3237445578b34809717fc76783fd114e228c5c08aef14aa187c15d80c08057005c005800100b6199400c8015007e291c564827300560e243368293062e075451c80690e723c6c2518b3500ae14d44a489ff15ce0d8c13a89e28057005c005800100b6006400a8ac904e600ac09380dd009604141ca8e2d0b2e018434987990b122a0414b812b1dee0d1420a8f5504fe0a0439e84a3010202b462988b715ce0bf2030c1050cca2e3464a885e8097278c0c1836313fe3a1c13c83a9048100ae000894f00320054005805b00fa346401583cb03a500ae4988a3300b6253c2ad811110fe237c1fe85ff0cca0cbc01586af0d3a125c07180d900c2012c04c88c701e22342030c4ab03ea1db43a7402b87fa156c2ff8c911b72234446d88d911aa1d1425584ad046e21245858c8501c60184015837f06f201fc0c3815d02ca08ac160809302650186030848d08c501fe161818706fd01f64a783cb037901de213815880bf291c01fc6ad1579000600a800b00b6000458f893c8003002c00c801500b6005c000805f007e199455e802080bf005c03180018016016c04e801500be000403e80770d5a0f4a03ec97517c60a741628cb480ef016c00580150032027402f83d30cca2af202fcac904e600043368293071237fc18b8e2903aa28e40348f1b0946015c03b8ae6807f1ab40104019807e01f403f89e306a2017c00c8983002a016c051836913fe0e4c1a140a38cc21a8c2ff8d03121a2dfc416862080ff00640d4807d803200fc031c371006a2f2200cc03f00c600641a88d188033018c02d803f002a278c117807d06ba03fc14f8a3d003229141a986a319ba0f44485890d122631545bf88911daa167c310826f07ee17f468d84ed0dba0b24579401980c600fc03e835d053e28f44f18015098a03fc02d822f02722b24389827303d61e6450c8b350d8e0cb40588b7907ee105473180190cca0d8c06589ff11a223641d18df118aa))) (q (q (ReplayFast.packedGroup 6 0xa9c00040f1842a0002002c00507cd03ae21d800081d3306c00040e783660002028c00500a1038e0b1800081c306ec00040db9696000206cc19d0001035e12d800081ab241400040cb90fa0002063c8a10001030e1db800081832a8400040bb9d42000205cccc9000102de33580008163182400040af97b20002056cb03000102ae0cb800081532bf400040a587320002051cae30001027e49c8000813306140004093986a0002048cf010001022613e8000810f2fc40004085800a3012040ca27000101fe48d800080fb0c2400040798d76000203bc633000101be11f800080db0944000406b848a0002034c6cd0001019e31a800080bf18dc000405b8c1a000201ec60b000100d61dd8000805f10f400040238cde000200fc6c1000100761278000801f003c00cc20b0001003e10f8131001e000408286090cd63114127887d15520462007c0010c1219ac622824f1b6209a420383448017286448c8a44800b185c000c00114660012000c001003e003c0338192800b0064093802f001e0004005834b00de00bc005800513c6253c1a5800f0002007c00e80231432074c3b4826f09e216947318da70eb20fa4485891512261b745a088cb11223a8c3d88a44803b000400f800f00b6017c00e4005800a0b52005c4870015008e007800500d20002005c02f001e00044f189ff069a28f471885490002001402d800b004500be0178035007901a61ef8335032100d61b78035001e000400f806780be016a01ecd47005f006401e8126803f0064093800f000a000400f878105ba0d740c98903066a32ec09b401f803e0db400f8001005e0d2c007806700de37b2033c06700020074017834b04de01a40e984f11b4e3cc2034cded003d019e00f836d003a016c350801f067209c4000800f005e019c6f68fd30379019e002826504de19b46f68175050a3cb411d88e2803f019c017834b0032049c002806905aa007a034c067004e0002033c019024e001404f89e2805f0004098808b090e00141b2804e803b00040c98a468033003c2628019003a000400c84c5146e00140178a4706463b82017c0190002131451b8005005e019c1a5800100b6003c3308759121a2dfc57584c5146e253c06d808a806b00d44cc4067803200042628a37000a121c017c02301150066000875d098a003c02d86cb005d003e0078019024d01061298107068d0066000800f146e001403489e3042e01a4000800f146e278c00c805b000a042c523837505ba37b41e884010632010427884a919ba28644858769168235442fe85ff04de039c68d81230dba019c59087ac80830b743ba806d01f60102034c019000a01861238045841e0d0200cc00f024e000451b805b003238fc085403f8ace278c0de80e5195d006600c800f024e016c0008a37000a198401f83390716008a01fc0010032003c093805b146e278c0de80e519ba02ac48640198002003c51b83c3001e000451b800500320c8c5234019801e049c71f805a801f006401f805b001e1224000400f800200140c9802306720f440008193148e15fc0028517001e022402d805301e606940a884e9125a09bc041808713d61e946f98044801f001436984b9001d00f64f1803d02b1010609181af00d605ba00cc03f0a2e0064020809c8033018401f8517000a005c13280190cda11f4123831b0519006602d80010cca01844ff894f007e145c00c875d0bfe01a451e8d0f0836242c4868aff16fe32ac31d825f0dd601dc4f181c5020a0c6c0cf407786563bb426f832480d300fc28b84f114e206f2030c03f000a0b5400b8019013a016c02984f11cc60e8c28b80f302a20b8c13580610cda1bf432740618002016c6878915110a24345828b7f12162bfc62a8665129e28cc28b875d083637ec31d8af30dd60ffc5ab8c2c807f0564000808b1bda013c1b8803d800a091c1a280f91d76000400488e2807302fc471402f803a040c02d401d824e000451b801d000a00ae09b8a468047291c07489e2803b005c000805b146e0d8c687890d15d60074002800100b6291c04583ad056232ec0708536803b016c687890d15d632241fe8017000a253c00e8693148e074c65d82dd1c7a324a00ec05b0cca2dfc002817f0039001601580230002064c002871306a6016c3518a47005e00f43ac890b121a2d045bf8039024e15fc01f806117c611dc137842708520ebc0e887510eb61e343ba8cdf0f5a0ca436e80830ca2346c100850105150186000805b000a1c4c1a98193005e1a8c0118a47007a056201fc913112224345bf890b15fe0014000871306a6016c35182cc8073000402d80050e260d4c0c986a30046291c4a78a33007e00e4114805986a20d0201ec94f1466346466f803d007305dc3ac402f804600040c9894f146600bc0938429000a000438983530926016c3518d0f1226224438e86e1084603dc48a88cb12162d0411b8193129e28cc523802319be24c40848e3b184a280c53e40238002064c01189e2805f0014000871306a6124c02d86a31a1e244c448871d0dc203dc48a8885121a2dfc575803f026a00bc1fe8f17045608c438d88c7086a1ffc06b803880470164011836300b2016c002822f042600040c9800500b6291c09389ff01e6074c2bf851702a213c40d28be904d6398c2368be280b3016c0028001045e064c38983530d46) (ReplayFast.packedGroup 6 0x238c03780af0252024c102808702a2038a002c00913c6003400780090002145c5238a33000a0f3c0a8801b1a06047c14e401b801e00240008517079e0544523865f04e2008c073831f0182238c591829d0a921f7a002c009000204a428b830103ae05c425d80a301260fbc037820502a20f3a000c00900420274004800f0002196c00284c513c6291c24980e11a0a242c48a8c5515fe22142008363079e106c6f38cf3004e03cc671836b07ee006c028806f00da311c22a8bcf01f21d5a013c009001e124c0028a47098a27fc0e980f30836379c6798ce306d60fdc00d8051188e02642b54001813a0024007802704e200144f18a4701d632ec011865f0002021409985890256014c36e8a58804f09c404e800513c6291c65d8026804b0084004400580120014010c1050159004e4f1800d86c603cc4ff4005801a0274007849313c628cc6818915110a2434582865b098a1a5c7078e130fb6100443b8004801b0024138800d009e0d8c04e89ff01ce34a2006c09d001e003400b89e30046197c3ac890b121a245458288850026333c50c80158802063c1e74013801e002432f8013147a106c1b189ff01ce063c50c8ba115be1524349803901ae0bac06a83f7028a04847b584308027002427881b4801b027400780090eba197c3ef88870a920052005c139001300d40098127001a002c00480630042009400e8159068202b41b8803b059e159c12582f304f234240628c71132e05cc06c83db014100ee00681590012009414e801d068202b4005806300420dc406880c91706328413389810086029c48c8022806b003c0098127004a02b4069800b00c60084014c65f00f5004e0068025003a05641a080ad0016018c0f180bf08f631c40748385059d00360078025003a0d04107800b00c600841b88e59005200340938ba31246307c2b38763015a034c01a84d4801b003c012801d02b2002c004800d0842004a014c00f0016018c010802506e200741a08e590ec6083c05680d30ac2333c4918c1f0052049c5b4803595ba0fdc05289968053002c0318021004a0dc400e8159068239643b1820f03be04fa012c09d001700244c180250e2637b409889e3015a007401480d30682049c01d8041001604b452380e116c601a409789671d5e0262005c0251bda278c4c18131001200a40938041015a034c00e834100761c4c01a80c90016291a020c00f003a0d0432d820f0646107c7928a468077003c32d807b0eb2291c48a8351119607943fd403596c602da012c983001229146f681310046278c056801d068200d4014803b000605cc01282cf049609e4179824107b6072a012c07d014a02ac0128b148077260c0988ded13c600240148127148a008c01a829d003a02b40d8803b017a291c00f80810176017c05480b90066023410188e3058a14d429d8676806b00741a080d9015a010401a403b987602f4523403981220a6402f4001948a038461d801f01ba020406680e31502000414b809b0132095c08b821d0549009e0708081150200ec03f400981160dc40078047148a196c372894f1466022c01380091dc2007401c812700b6037c68180211216245c4868913167a2d043fc8aeb112201cc0988ecb14321da40768c3114ca0f141578c150fea1fcc18a81e1117603d439085af012a1cac279813c8073022c7708131005302b40f18039005203a2004c08b06e2003c0238a45004e022c09b8009024e037c681890d15d6016401080e101ee023c3cf804b01e101660078d03121a037c4074009826202b4004803880970cd42a4898909aa0fdc081402781160dc409a801d008e005c013808b0096049c02d80590041016e007865b0eb22434582890b1682253c372875d021a019408e8ec316be0fa408883150b5a0da41e3404b88f602b2013c027009601844f14047808e009c38980830216049c02d85670245016e09a80d90e26008c00e808b006a04c40568341008302c4064805b04ce02d41878226806b00d410780408107003c02380830042007c0138127011604d4389801d0046036402f83f701b6037c5b48aeb15a9036e07083510276036a041c047024e04d4045801d017a04c405683410162032402d8b4e805f003c3898023005e029413280ab0e7211940414047826a1c4c045801d004604c40568047007104de02589e2826b3b8404540838946020c193413381c21c4c07189e319760372097c00f08a20652096c5671a11048e163800e803300646ea411f801e242c6f7800f0eba1b94485890d16822c147618c150aaa1a5c2b481c112a5047600786a70eba01940d5817b051e0c3418a81c10a461f8c0b44111801e0b9c1748b38821b003c32d875d0d4e3c6203bc5590fbd001620d8004806300c4089407388ae01ca020c07700b601041fa40f98ea200f46e2406781a60cfc03384d281eb156c09a83f0818f0fdc04c40199c9a33f2007c019001d02de070828680d303840348a84816303441c1407781ea0eaa007c3cf02b202dc058801d00ee003c06380cb04d23bdc1f7406787ee019a007c0f9090e003a07cc111003203e2071c0e313fd008e011801681f3351c0074039821a03e401c400187e6000201dc03b0001046e45e80008233066c0004117825e0002088cbef0001043e68f80008213045c000410788720002081c39f000103fe177800081ef)) (q (ReplayFast.packedGroup 5 0x156092800880a703f4004400f82aa003a028cf250009013e002846f001101360e480048097014c0044037806e0022024c1b90009002e00581ec808f3e74004404381960022020cef7001100fe58d8004807b06ac007403b9a32002201cc00f052a0012000c001013d00d6157800e806733f4002403198c20012017cc75000900b62ad8004805312a400240278dbe003a012c1010011007e26880048027000426140118cb6003a006c41b001d001e2b38004800700044f180030e26001c070800d002210041e784f1002600540a6810900d204bc0c180f90eae033c1204015981e003a009c00f01c21c4c1ba8c0f029a01a43cc812f00f2259a008c001001e001400489e30006196c681890b121a245462a8aeb110a10041e784f11a6e146420d849319fa10cc08a8049170603ec0a9400d801e00040048005000e03844f1800301ee03fc006811901ca10041e78c0f0836053403487990a9212bc69c80990136227420981d917aa315402a8de8801b003c00280ff000e03dc07089e30006340c4868aeb080234dc16e879f0a9204ec0638c92800f003c0028003148e278c5198007001a1004681890b121a3154582841b052a1a5c0b0400d801e000c4f18401181e0f3a003ca47000e003c00289e300061564681890d160a2e8450c890b0cb60052003c005001e000c523865b00ed000e00480070026038400b801f013a278c65d879b01d600340088023079e0484001802505e6060a001c00f00120f3c0298013002e3f4c001402581c2007c3cd835b027600f414b83a50e720c7c15240078026005c04e89e319760034008800707be038404b801f0006008c05280ff04ca02ac0878bb90e7207fc01782ad00e20aaa009c09d0025006e000804c8027003c0048a4713c600340598007002e008c00d83cf0242014c32f8013004205cc14e835717aa0b1451c808d020e015c2508d25029e01d40774021801e0014005841b0696291c5198dfb0eb216b4485890d18aa2c1467e8de50d61006e0028009148e003400883cf0242014c40482f3053a0d5c50c82c50ec6023401f805703f203ec0a74013842e0012006c001002e003400980e1003e02744f180eb19761e6c0d38113006200cc011805e802702740028001001e00241e78013148e00b400680170046039c07d88e30ace00c40198df50182197c3ef805f04d628e40b9873317aa0862009c005001e291c00680d30051003604e83cf002e0034004802301ce238c02a80c1063e28e45ea8206801b002400083cf002e008c02980e709e2238c02a80c11472146471b4005824e0006012809d0012001400980090002145c2bf882b0146) (q (ReplayFast.packedGroup 4 0x12003c003000a02b4025800b00a6034c00e8341000200440048a47059e001c01f805d1139002e0008003009e2d9c68240078006002c02980070fbd002e0018005008200241a2803700d628f447180b30041001600480030672010c00f87810046005c00c801b06ce2804204800b005a00ac069802511ce003c5058029000a3412016c01f00060ce400c83670f02102401180171a0a2454465804c803300b400c8003003e00ec1a8801d16c228cc01180170022002401580d3008e003c51e80290eb20016485890d167a31545758035005e00c43f988bb001a0012007c14d00d2008c070801d0296003c0748867013100b6001801d003e2d844ff8023002e0f043b4803c8033000c00f803b06a2008c00b801101c200b43ac890d15d600ac0698019008d00ae05680028047010c020811b0111007e00483d30002007c00180530159007e0038d088003000c00e80430046010408d80008033007c25380e88013000c123830b0032005c0018247008a00ac05680d31a0a243402b8008805700ac1b38019002e00440018247008a086c1e9805113f900ae00c80170022000c123804504360ce401580511431006600c80028013002402a8b828033010c06180a500820fba001c09d0005001600c800480b3019c0024057901e0012004c8130011) (ReplayFast.packedGroup 2 0xc004800500820004008800700360c4c021801d015a0d04025811b01a600a4682890b121a244c62a8aeb1122016402786930e3e009c0068039009206fc019400780021c4c00180050082010c056804b11c613c4005800701c2003c0a680e9025e004a007c001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h28 h30 h36 h44 h58 h59 h60 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z805 u96 96),Z4036,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u36 Z1728 36),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z320 71),Z3654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1012 84),Z4123,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2729 101)⟩,⟨⟨Z480,Z3833,Z480,Z480⟩,(R u71 Z1171 71),Z2205,Z2843⟩,⟨⟨(R Z651 u69 69),Z3944,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1475,Z2368,Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4055,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1814 u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3710,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,Z4142,Z1058,Z1058⟩,Z2057,Z2764⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,(R u84 Z1220 84),Z2276,(R Z2884 u64 64)⟩,⟨⟨Z690,Z3963,Z690,Z690⟩,Z1545,Z2385,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,(R Z4073 u96 96),Z895,Z895⟩,(R u101 Z1889 101),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z404 1),Z3756,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1100 u30 30),Z4163,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u121 Z2109 121),Z2790⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2317 101),Z2911⟩,⟨⟨(R u7 Z725 7),Z4000,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1566,Z2420,(R Z3259 u123 123)⟩⟩,⟨⟨⟨Z267,Z3593,Z267,Z267⟩,⟨(R Z938 u20 20),Z4094,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u37 Z1913 37),(R u60 Z2658 60)⟩,⟨⟨Z456,Z3787,Z456,Z456⟩,Z1128,Z2156,Z2808⟩,⟨⟨Z606,Z3925,Z606,Z606⟩,(R u28 Z1397 28),Z2345,(R u57 Z3111 57)⟩,⟨⟨Z769,Z4018,Z769,Z769⟩,(R u28 Z1611 28),Z2465,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4041,Z811,Z811⟩,Z1755,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z331 71),Z3663,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4129,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 (R u71 Z2000 71) 101),(R u101 Z2740 101)⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,Z1182,(R Z2219 u123 123),Z2853⟩,⟨⟨Z659,Z3949,Z659,Z659⟩,(R Z1495 u89 89),Z2372,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z4059,Z864,Z864⟩,(R u36 Z1825 36),Z2573⟩,⟨⟨(R u71 Z367 71),Z3716,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1073 u69 69),Z4147,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2067 57),Z2769⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,(R Z1232 u96 96),(R u37 Z2285 37),Z2889⟩,⟨⟨Z698,Z3967,Z698,Z698⟩,(R Z1549 u96 96),Z2392,Z3231⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨(R u84 Z902 84),(R Z4078 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1895 101),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3760,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1108,Z2124,Z2794⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,(R (R Z1340 u92 92) u122 122),Z2329,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z740 71),Z4004,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2432,Z3292⟩⟩,⟨⟨⟨Z289,Z3613,Z289,Z289⟩,⟨(R u84 Z947 84),Z4100,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1934 101),Z2674⟩,⟨⟨Z461,Z3805,Z461,Z461⟩,(R u7 Z1137 7),(R Z2166 u122 122),Z2815⟩,⟨⟨Z626,Z3929,Z626,Z626⟩,(R u60 (R u28 Z1404 28) 60),Z2349,(R u57 Z3118 57)⟩,⟨⟨Z773,Z4023,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2475,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4045,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1759 u100 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z338 7),Z3674,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1025,Z4133,Z1025,Z1025⟩,Z2025,Z2748⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,Z1196,Z2250,Z2858⟩,⟨⟨(R Z676 u30 30),Z3953,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1531,Z2376,Z3194⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3469,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z4064,Z883,Z883⟩,(R (R u36 Z1842 36) u44 44),(R Z2589 u122 122)⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,⟨Z1080,Z4152,Z1080,Z1080⟩,(R u57 Z2080 57),Z2773⟩,⟨⟨Z540,Z3883,Z540,Z540⟩,(R u57 Z1250 57),(R u37 Z2294 37),Z2900⟩,⟨⟨Z702,Z3972,Z702,Z702⟩,Z1554,Z2406,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3563,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),Z4086,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1901 101),(R Z2646 u123 123)⟩,⟨⟨(R Z436 u89 89),Z3775,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1116,(R (R Z2140 u44 44) u58 58),Z2798⟩,⟨⟨(R Z595 u92 92),(R Z3910 u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1384,Z2335,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z748 71),Z4009,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,Z2444,(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3618,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z958,Z4115,Z958,Z958⟩,(R u101 Z1938 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,(R u7 Z1148 7),Z2170,Z2830⟩,⟨⟨Z635,Z3935,Z635,Z635⟩,(R u60 (R u28 Z1413 28) 60),Z2356,(R u121 Z3136 121)⟩,⟨⟨Z779,Z4027,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),Z2482,Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z833,(R Z4050 u96 96),Z833,Z833⟩,Z1765,Z2548⟩,⟨⟨(R u7 Z344 7),Z3701,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1046 u5 5),Z4138,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2031,Z2757⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,(R Z1205 u20 20),(R (R Z2270 u100 100) u124 124),Z2865⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1535,Z2380,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3496,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),(R Z4069 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u37 Z1879 37),Z2594⟩,⟨⟨(R u1 Z395 1),Z3746,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1092,Z4157,Z1092,Z1092⟩,(R u121 Z2096 121),Z2783⟩,⟨⟨Z546,Z3896,Z546,Z546⟩,Z1288,(R u101 Z2310 101),Z2907⟩,⟨⟨(R u7 Z714 7),Z3976,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1559,Z2412,Z3251⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3569,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z910,Z4090,Z910,Z910⟩,(R u37 Z1907 37),(R u36 Z2650 36)⟩,⟨⟨Z447,Z3782,Z447,Z447⟩,Z1124,Z2148,Z2803⟩,⟨⟨Z599,Z3921,Z599,Z599⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2341,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z758,Z4013,Z758,Z758⟩,(R Z1601 u96 96),(R (R Z2460 u44 44) u64 64),Z3317⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3635,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1003 84),Z4119,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1957,(R u37 Z2712 37)⟩,⟨⟨Z476,Z3827,Z476,Z476⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u59 59),Z2836⟩,⟨⟨(R Z646 u69 69),Z3939,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1469 u30 30),Z2362,(R u121 Z3143 121)⟩,⟨⟨Z795,Z4032,Z795,Z795⟩,(R u36 Z1723 36),Z2486,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3357,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z807 u96 96),Z4037,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1729,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z321 71),Z3656,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4124,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2732 101)⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,(R u71 Z1172 71),Z2207,Z2845⟩,⟨⟨Z652,(R Z3945 u96 96),Z652,Z652⟩,Z1476,Z2369,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z61,Z3427,Z61,Z61⟩,⟨(R u65 Z853 65),Z4056,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u36 Z1819 36),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z364 71),Z3712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1062,Z4143,Z1062,Z1062⟩,(R Z2059 u100 100),Z2766⟩,⟨⟨Z523,Z3876,Z523,Z523⟩,(R u84 Z1221 84),(R u37 Z2278 37),(R Z2885 u64 64)⟩,⟨⟨Z694,Z3964,Z694,Z694⟩,Z1546,Z2386,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R Z4074 u96 96),Z897,Z897⟩,(R u101 Z1890 101),(R Z2620 u59 59)⟩,⟨⟨Z410,Z3757,Z410,Z410⟩,⟨(R Z1101 u30 30),Z4164,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2112,Z2791⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2320 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z733 71),Z4001,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1568,Z2424,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3595,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z941 u20 20),Z4095,(R Z941 u20 20),(R Z941 u20 20)⟩,Z1931,(R u36 Z2659 36)⟩,⟨⟨Z458,Z3789,Z458,Z458⟩,Z1129,Z2158,Z2810⟩,⟨⟨Z609,Z3926,Z609,Z609⟩,(R u60 (R u28 Z1398 28) 60),Z2346,(R u57 Z3112 57)⟩,⟨⟨Z770,(R Z4019 u96 96),Z770,Z770⟩,(R u28 Z1612 28),Z2467,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4042,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1756,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z332 71),Z3665,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4130,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2011,(R u101 Z2742 101)⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,Z1184,(R Z2220 u123 123),Z2855⟩,⟨⟨Z670,Z3950,Z670,Z670⟩,(R Z1496 u89 89),Z2373,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,Z4060,Z871,Z871⟩,(R u36 Z1830 36),Z2577⟩,⟨⟨(R u71 Z368 71),Z3718,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1075 u69 69),Z4148,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨Z531,Z3880,Z531,Z531⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z2890⟩,⟨⟨Z699,Z3969,Z699,Z699⟩,(R Z1550 u96 96),Z2394,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3539,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u84 Z903 84),Z4083,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1896 101),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3762,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1109,Z2126,Z2795⟩,⟨⟨Z585,Z3907,Z585,Z585⟩,Z1341,Z2330,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z742 71),Z4006,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2434,Z3293⟩⟩,⟨⟨⟨Z290,Z3614,Z290,Z290⟩,⟨(R u84 Z948 84),Z4101,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1935 101),(R u84 Z2677 84)⟩,⟨⟨Z462,Z3813,Z462,Z462⟩,(R u7 Z1139 7),(R Z2167 u122 122),Z2817⟩,⟨⟨Z628,Z3930,Z628,Z628⟩,(R u28 Z1406 28),Z2351,(R u57 Z3123 57)⟩,⟨⟨Z774,Z4024,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2477,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z4046,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z1760 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z340 7),Z3675,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1028,Z4134,Z1028,Z1028⟩,(R u36 Z2028 36),Z2753⟩,⟨⟨Z491,Z3862,Z491,Z491⟩,Z1197,Z2253,Z2859⟩,⟨⟨(R Z677 u30 30),Z3954,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1532,Z2377,Z3199⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3477,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,(R Z4065 u96 96),Z884,Z884⟩,(R (R u36 Z1843 36) u44 44),(R Z2591 u122 122)⟩,⟨⟨Z387,Z3724,Z387,Z387⟩,⟨Z1083,Z4153,Z1083,Z1083⟩,(R u57 Z2083 57),Z2777⟩,⟨⟨Z541,Z3885,Z541,Z541⟩,(R u57 Z1251 57),Z2299,Z2901⟩,⟨⟨Z704,Z3973,Z704,Z704⟩,Z1555,Z2408,Z3241⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3564,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z907,Z4087,Z907,Z907⟩,(R u101 (R Z1904 u69 69) 101),Z2647⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,Z1117,(R (R Z2141 u44 44) u58 58),Z2799⟩,⟨⟨(R Z596 u92 92),Z3914,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1388 u89 89) u92 92),Z2336,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z749 71),Z4010,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,Z2450,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3619,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z997 84),Z4116,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 Z1939 101),Z2700⟩,⟨⟨Z470,Z3824,Z470,Z470⟩,(R u7 Z1149 7),Z2188,Z2832⟩,⟨⟨Z637,Z3936,Z637,Z637⟩,(R u28 (R Z1415 u20 20) 28),Z2358,(R u121 Z3137 121)⟩,⟨⟨Z785,Z4028,Z785,Z785⟩,(R u101 (R u65 Z1703 65) 101),Z2483,Z3336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4051,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z1773 36),Z2557⟩,⟨⟨Z360,Z3703,Z360,Z360⟩,⟨Z1050,Z4139,Z1050,Z1050⟩,Z2035,Z2758⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u84 Z1209 84),(R (R Z2273 u100 100) u124 124),Z2869⟩,⟨⟨Z685,Z3959,Z685,Z685⟩,Z1536,Z2381,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R Z4070 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1880 37),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z396 1),Z3752,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1095,Z4158,Z1095,Z1095⟩,(R u121 Z2100 121),Z2784⟩,⟨⟨Z548,Z3897,Z548,Z548⟩,(R u28 Z1302 28),(R u101 Z2311 101),Z2908⟩,⟨⟨(R u7 Z716 7),Z3978,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1560,Z2414,Z3252⟩⟩,⟨⟨⟨Z247,Z3570,Z247,Z247⟩,⟨Z915,Z4091,Z915,Z915⟩,(R u37 Z1908 37),(R u60 Z2652 60)⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,Z1125,Z2150,Z2804⟩,⟨⟨Z600,Z3922,Z600,Z600⟩,(R (R Z1392 u92 92) u123 123),Z2342,Z3105⟩,⟨⟨Z761,Z4015,Z761,Z761⟩,(R Z1602 u96 96),(R (R Z2461 u44 44) u64 64),Z3318⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1006 84),Z4120,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u37 (R u7 Z1962 7) 37),(R u37 Z2714 37)⟩,⟨⟨Z477,Z3828,Z477,Z477⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u59 59),Z2837⟩,⟨⟨(R Z647 u69 69),Z3941,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1470 u30 30),Z2365,(R u121 Z3144 121)⟩,⟨⟨Z797,Z4033,Z797,Z797⟩,(R u36 Z1724 36),Z2487,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z808 u96 96),Z4039,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1732,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z322 71),Z3658,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4125,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z482,Z3837,Z482,Z482⟩,(R u71 Z1174 71),Z2209,Z2847⟩,⟨⟨Z656,Z3946,Z656,Z656⟩,Z1477,Z2370,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4057,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z1822 36),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3713,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1070 u69 69),Z4145,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2060 u100 100),Z2767⟩,⟨⟨Z525,Z3877,Z525,Z525⟩,Z1224,(R u37 Z2281 37),Z2886⟩,⟨⟨Z696,(R Z3965 u96 96),Z696,Z696⟩,(R Z1547 u96 96),Z2388,Z3225⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3525,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R Z4075 u96 96),Z899,Z899⟩,(R u101 Z1891 101),Z2621⟩,⟨⟨(R u65 Z415 65),Z3758,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1102 u30 30),Z4167,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2117,Z2792⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2322 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z736 71),(R Z4002 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1569,Z2427,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z285,Z3596,Z285,Z285⟩,⟨(R u84 Z944 84),Z4096,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u101 Z1932 101),(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,(R u7 Z1132 7),Z2161,Z2811⟩,⟨⟨Z618,Z3927,Z618,Z618⟩,(R u28 Z1400 28),Z2347,(R u57 Z3116 57)⟩,⟨⟨Z771,Z4020,Z771,Z771⟩,(R (R Z1630 u30 30) u64 64),Z2468,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4043,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1757,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3666,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4131,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u36 Z2022 36),(R u101 Z2745 101)⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,Z1186,(R Z2221 u123 123),Z2856⟩,⟨⟨(R Z673 u30 30),Z3951,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1498 u89 89),Z2374,Z3188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z4061,Z873,Z873⟩,(R (R u36 Z1839 36) u44 44),Z2586⟩,⟨⟨(R u71 Z369 71),Z3719,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z4149,Z1076,Z1076⟩,(R u57 Z2074 57),Z2771⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,(R u57 Z1242 57),(R u37 Z2290 37),Z2894⟩,⟨⟨Z700,Z3970,Z700,Z700⟩,(R Z1552 u96 96),Z2401,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3545,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z904 84),Z4084,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1898 101),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z428 65),Z3763,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1111,Z2135,Z2796⟩,⟨⟨Z587,Z3908,Z587,Z587⟩,(R u28 Z1347 28),Z2332,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z745 71),Z4007,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2435,Z3298⟩⟩,⟨⟨⟨Z293,Z3615,Z293,Z293⟩,⟨(R u84 Z950 84),Z4102,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1936 101),(R u84 Z2680 84)⟩,⟨⟨Z464,Z3820,Z464,Z464⟩,(R u7 Z1145 7),(R Z2168 u122 122),Z2824⟩,⟨⟨Z629,Z3931,Z629,Z629⟩,(R u60 (R u28 Z1407 28) 60),Z2353,(R u57 Z3124 57)⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,(R u37 (R u1 Z1678 1) 37),Z2478,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3397,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),Z4048,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1761 u100 100),Z2537⟩,⟨⟨(R u7 Z341 7),Z3696,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1030,Z4135,Z1030,Z1030⟩,(R u36 Z2029 36),Z2754⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,Z1198,Z2256,Z2862⟩,⟨⟨(R Z678 u30 30),Z3955,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1533,Z2378,Z3200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z4066 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R u36 Z1844 36) u44 44),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1088,Z4154,Z1088,Z1088⟩,Z2086,Z2780⟩,⟨⟨Z544,Z3886,Z544,Z544⟩,(R u57 Z1253 57),(R u101 Z2304 101),Z2903⟩,⟨⟨Z705,Z3974,Z705,Z705⟩,Z1556,Z2409,Z3246⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3566,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z908,Z4088,Z908,Z908⟩,Z1905,Z2648⟩,⟨⟨Z441,Z3778,Z441,Z441⟩,Z1121,(R (R Z2143 u44 44) u58 58),Z2800⟩,⟨⟨(R Z597 u92 92),Z3919,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2339,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z751 71),Z4011,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,(R (R Z2456 u44 44) u64 64),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3620,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z999 84),Z4117,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨Z472,Z3825,Z472,Z472⟩,Z1151,(R (R Z2191 u44 44) u59 59),Z2833⟩,⟨⟨Z641,Z3937,Z641,Z641⟩,Z1447,Z2359,(R u121 Z3138 121)⟩,⟨⟨Z788,Z4029,Z788,Z788⟩,(R u101 (R u65 Z1704 65) 101),Z2484,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3420,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4052,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1791,Z2560⟩,⟨⟨(R u71 Z361 71),Z3707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,Z4140,Z1051,Z1051⟩,Z2051,Z2760⟩,⟨⟨Z514,Z3873,Z514,Z514⟩,Z1212,(R (R Z2274 u100 100) u124 124),(R Z2880 u64 64)⟩,⟨⟨Z687,Z3961,Z687,Z687⟩,Z1543,Z2382,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),(R Z4071 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1885 37),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3753,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1097 u30 30),Z4160,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u121 Z2102 121),Z2786⟩,⟨⟨(R Z568 u44 44),Z3898,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2313 101),Z2909⟩,⟨⟨(R u7 Z720 7),Z3979,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1562,Z2415,Z3257⟩⟩,⟨⟨⟨Z261,Z3586,Z261,Z261⟩,⟨Z917,Z4092,Z917,Z917⟩,(R u37 Z1909 37),(R u36 Z2653 36)⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,Z1126,Z2152,Z2806⟩,⟨⟨Z602,Z3923,Z602,Z602⟩,(R (R Z1393 u89 89) u123 123),Z2343,(R u57 Z3106 57)⟩,⟨⟨Z762,Z4016,Z762,Z762⟩,(R Z1603 u96 96),Z2462,Z3319⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3652,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),Z4121,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2716 37)⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,(R u71 Z1167 71),Z2201,Z2839⟩,⟨⟨(R Z649 u69 69),Z3942,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1471 u30 30),Z2366,(R u121 Z3149 121)⟩,⟨⟨Z799,Z4034,Z799,Z799⟩,(R u36 Z1726 36),Z2488,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u96 96),Z4040,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1737,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3661,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z4128,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 (R u71 Z1999 71) 101),(R u101 Z2738 101)⟩,⟨⟨Z483,Z3840,Z483,Z483⟩,(R u71 Z1175 71),(R Z2217 u123 123),Z2850⟩,⟨⟨Z657,Z3947,Z657,Z657⟩,(R Z1494 u89 89),Z2371,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z859 u89 89),Z4058,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u36 Z1824 36),Z2570⟩,⟨⟨(R u71 Z366 71),Z3715,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u69 69),Z4146,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2064,Z2768⟩,⟨⟨Z526,Z3878,Z526,Z526⟩,(R u84 Z1227 84),(R u37 Z2284 37),Z2888⟩,⟨⟨Z697,Z3966,Z697,Z697⟩,(R Z1548 u96 96),Z2389,Z3226⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3531,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z4077 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u101 Z1892 101),Z2636⟩,⟨⟨(R u65 Z418 65),Z3759,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1104,Z2122,Z2793⟩,⟨⟨Z581,Z3905,Z581,Z581⟩,(R (R Z1339 u89 89) u122 122),Z2325,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z739 71),Z4003,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1574,Z2430,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z287,Z3610,Z287,Z287⟩,⟨(R u84 Z945 84),Z4099,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 Z1933 101),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨Z460,Z3801,Z460,Z460⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z2813⟩,⟨⟨(R Z625 u5 5),Z3928,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u60 (R u28 Z1401 28) 60),Z2348,(R u57 Z3117 57)⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),Z4044,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1758,(R u121 Z2525 121)⟩,⟨⟨Z334,Z3670,Z334,Z334⟩,⟨Z1023,Z4132,Z1023,Z1023⟩,(R u36 Z2023 36),(R u101 Z2746 101)⟩,⟨⟨Z487,Z3860,Z487,Z487⟩,Z1191,(R Z2222 u123 123),Z2857⟩,⟨⟨(R Z675 u30 30),Z3952,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1499 u89 89),Z2375,Z3192⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z4063,Z882,Z882⟩,(R (R u36 Z1840 36) u44 44),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z370 71),Z3721,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z4151,Z1077,Z1077⟩,(R u57 Z2076 57),Z2772⟩,⟨⟨Z538,Z3882,Z538,Z538⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z2896⟩,⟨⟨Z701,Z3971,Z701,Z701⟩,Z1553,Z2404,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3550,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z905 84),Z4085,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1899 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z431 65),Z3764,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1112,(R (R Z2138 u44 44) u58 58),Z2797⟩,⟨⟨(R Z593 u92 92),(R Z3909 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1349 28),Z2333,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z746 71),Z4008,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,Z2437,Z3304⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3616,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z952 84),Z4114,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1937 101),(R u84 Z2686 84)⟩,⟨⟨Z467,Z3821,Z467,Z467⟩,(R u7 Z1146 7),(R Z2169 u122 122),Z2829⟩,⟨⟨Z631,Z3932,Z631,Z631⟩,(R u60 (R u28 Z1410 28) 60),Z2354,(R u121 Z3132 121)⟩,⟨⟨Z778,Z4026,Z778,Z778⟩,(R u101 (R u65 Z1692 65) 101),Z2480,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3410,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z830 1),Z4049,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1762 u100 100),Z2541⟩,⟨⟨(R u7 Z343 7),Z3699,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1032,Z4136,Z1032,Z1032⟩,(R u36 Z2030 36),Z2755⟩,⟨⟨Z497,Z3864,Z497,Z497⟩,Z1202,Z2262,Z2863⟩,⟨⟨Z681,Z3956,Z681,Z681⟩,Z1534,Z2379,Z3204⟩⟩,⟨⟨⟨Z87,Z3495,Z87,Z87⟩,⟨(R Z887 u20 20),(R Z4068 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u37 Z1873 37),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z392 1),Z3743,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1089,Z4156,Z1089,Z1089⟩,(R u121 Z2093 121),Z2781⟩,⟨⟨Z545,Z3895,Z545,Z545⟩,(R u57 Z1254 57),(R u101 Z2307 101),Z2906⟩,⟨⟨(R u7 Z713 7),Z3975,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1557,Z2411,Z3247⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3568,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,Z4089,Z909,Z909⟩,(R u37 Z1906 37),(R u60 Z2649 60)⟩,⟨⟨Z444,Z3780,Z444,Z444⟩,Z1123,Z2145,Z2802⟩,⟨⟨(R Z598 u92 92),Z3920,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2340,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z754,Z4012,Z754,Z754⟩,(R Z1600 u96 96),(R (R Z2458 u44 44) u64 64),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3632,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1000 84),Z4118,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 Z1941 101),(R u37 Z2710 37)⟩,⟨⟨Z473,Z3826,Z473,Z473⟩,(R u71 Z1158 71),(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨Z644,Z3938,Z644,Z644⟩,(R Z1468 u30 30),Z2361,(R u121 Z3142 121)⟩,⟨⟨Z791,Z4030,Z791,Z791⟩,Z1712,Z2485,Z3338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4054,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1813 u100 100),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,Z4141,Z1054,Z1054⟩,Z2052,Z2762⟩,⟨⟨Z520,Z3874,Z520,Z520⟩,(R u84 Z1215 84),(R (R Z2275 u100 100) u124 124),(R Z2881 u64 64)⟩,⟨⟨Z688,Z3962,Z688,Z688⟩,Z1544,Z2383,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),(R Z4072 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z401 1),Z3754,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1098 u30 30),Z4161,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2106 121),Z2788⟩,⟨⟨Z573,Z3901,Z573,Z573⟩,Z1331,(R u101 Z2316 101),Z2910⟩,⟨⟨(R u7 Z723 7),Z3999,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1563,Z2418,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z264,Z3589,Z264,Z264⟩,⟨Z932,Z4093,Z932,Z932⟩,(R u37 Z1910 37),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,Z1127,Z2154,Z2807⟩,⟨⟨Z605,Z3924,Z605,Z605⟩,(R u28 Z1395 28),Z2344,(R u57 Z3110 57)⟩,⟨⟨Z768,Z4017,Z768,Z768⟩,(R Z1604 u96 96),Z2463,Z3321⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3653,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u84 Z1009 84),Z4122,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 (R u7 Z1973 7) 37),Z2722⟩,⟨⟨Z479,Z3830,Z479,Z479⟩,(R u71 Z1169 71),Z2203,Z2841⟩,⟨⟨(R Z650 u69 69),Z3943,(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1472 u30 30),Z2367,(R u121 Z3150 121)⟩,⟨⟨Z802,(R Z4035 u96 96),Z802,Z802⟩,(R u36 Z1727 36),(R u57 Z2490 57),Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
