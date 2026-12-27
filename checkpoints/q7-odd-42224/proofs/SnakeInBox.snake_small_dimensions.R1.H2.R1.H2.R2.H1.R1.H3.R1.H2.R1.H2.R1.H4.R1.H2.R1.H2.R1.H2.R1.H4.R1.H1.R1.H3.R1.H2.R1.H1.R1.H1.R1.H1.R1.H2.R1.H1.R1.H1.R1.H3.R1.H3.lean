import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362992726) (lf 155653) (lf 155653)) (lf 1342130966965370923) (lf 123709085524113) (lf 8389607516)) (node (lf 5436088337) (lf 3557187619) (lf 68725718605909) (lf 3178801)) (node (lf 972865490711134344) (lf 140200686117051) (lf 123709622460577) (lf 15033171975)) (node (lf 1008911880453079192) (lf 43985364615176) (lf 62129856929839) (lf 116560312827956))) (node (node (node (lf 188423) (lf 139652204838996) (lf 188423) (lf 188423)) (lf 1433647) (lf 46734747664404) (lf 572024230804963390)) (node (lf 1677893651) (lf 105015642742935) (lf 123709890928845) (lf 3195211)) (node (lf 50579279872012) (lf 1581121) (lf 7248314404) (lf 10201096216)) (node (lf 29139809902627) (lf 1794253) (lf 8855513644349823500462) (lf 15436529766))) (node (node (lf 79791760605864921497911300) (lf 16040452267) (lf 122060287959190) (lf 3326211)) (node (lf 117110136316053) (lf 105015911211163) (lf 69825364418591) (lf 3211631)) (node (lf 14966595743) (lf 106115489988768) (lf 1925227) (lf 11274838056)) (node (lf 56628003282983) (lf 14027432133) (lf 1085498367919587536) (lf 12885450816))) (node (node (lf 253959) (lf 106114751783085) (lf 1008925627771322520) (lf 3326223)) (node (lf 1253401) (lf 864795044787683500) (lf 1843297) (lf 1490951)) (node (lf 6509830169) (lf 56630687899719) (lf 68727060930637) (lf 13423181896)) (node (lf 26940786647049) (lf 1695943) (lf 8523800679) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 8855378520966094717072) (lf 16980476092)) (node (lf 11879456905) (lf 11289668610479358230546) (lf 68725987057749) (lf 3195187)) (node (lf 6107389979) (lf 140200686117039) (lf 1013431976714698912) (lf 16107044871)) (node (lf 2617548835) (lf 128107668971721) (lf 69826438291503) (lf 131953475846196))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 990910679573102740) (lf 17114710238)) (node (lf 5704425491) (lf 12282282134) (lf 1008927827197329612) (lf 3342667)) (node (lf 2214846487) (lf 4362584096) (lf 64878098825254) (lf 116558433779736)) (node (lf 3557105701) (lf 1925339) (lf 62129856946257) (lf 105565599039546))) (node (node (lf 110512261243017) (lf 8781505959783715651750) (lf 119311441764553) (lf 3227913)) (node (lf 1237015) (lf 103366643761306) (lf 123710025195735) (lf 3342703)) (node (lf 12819095703) (lf 1613893) (lf 16040960235) (lf 116559507521576)) (node (lf 127004935774371) (lf 15906480325) (lf 1085498367650955440) (lf 116561118134336))) (node (node (lf 1695889) (lf 132504104607919) (lf 6241869851) (lf 3326231)) (node (lf 17593863946248) (lf 35738356244527) (lf 53332555735073) (lf 12885426183)) (node (lf 35736342700049) (lf 127008023060679) (lf 132507057873069) (lf 15033794656)) (node (lf 26391030824968) (lf 53331750395977) (lf 8389615723) (lf 13422420040)))) (node (node (node (node (lf 2483101701) (lf 16913129596) (lf 2483101701) (lf 2483101701)) (lf 103915728511141) (lf 6107619411) (lf 139104060407996)) (node (lf 14027202705) (lf 3557179412) (lf 8389402717) (lf 3178821)) (node (lf 14631026843) (lf 140200551866551) (lf 1892515) (lf 17046683655)) (node (lf 225203073663139875) (lf 8560262138234951729288) (lf 140203907735787) (lf 12886392896))) (node (node (node (lf 22541129293829) (lf 138553498501216) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 1761367) (lf 140203706269886)) (node (lf 5704458261) (lf 67624193450011) (lf 1135030266232471756) (lf 3342673)) (node (lf 4228112411) (lf 106115691421873) (lf 1071984270166769830) (lf 131951596797976)) (node (lf 95119098552483) (lf 7315529805) (lf 62129789829200) (lf 13893058618))) (node (node (lf 1155085) (lf 62126769446959) (lf 119311441666201) (lf 3195149)) (node (lf 10256524826167014998022) (lf 139101174472891) (lf 123710025162911) (lf 10200743943)) (node (lf 2214846489) (lf 5704884293) (lf 16040943787) (lf 131952670539816)) (node (lf 127005875298467) (lf 15906480269) (lf 974899) (lf 131954281152576))) (node (node (lf 927837191354318982) (lf 106114751766673) (lf 14967087323) (lf 3227941)) (node (lf 119307280507029) (lf 69823350956063) (lf 53332488618016) (lf 13422362631)) (node (lf 106113677910169) (lf 1646665) (lf 132507057627309) (lf 17047060606)) (node (lf 792726454291169416) (lf 62128917192721) (lf 8523833435) (lf 123158724870216)))) (node (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486564) (lf 46734814781461) (lf 69827243532351)) (node (lf 5570207763) (lf 12617949348) (lf 8389369933) (lf 3227975)) (node (lf 17593931038732) (lf 140200551833759) (lf 884804) (lf 98966247473176)) (node (lf 11476983971) (lf 876621) (lf 140203907735727) (lf 1695926))) (node (node (node (lf 40134926016521) (lf 139653412798566) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 531472590289027094) (lf 3227907)) (node (lf 3556941829) (lf 549473243359428634) (lf 69825498701911) (lf 3318163)) (node (lf 6375858207) (lf 106115624304816) (lf 132506789159081) (lf 98967321215016)) (node (lf 94569275629730) (lf 5167947789) (lf 132507192107241) (lf 126456320278586))) (node (node (lf 13691617421) (lf 62126769446929) (lf 123709622395033) (lf 3211535)) (node (lf 118209782161559) (lf 106115557138605) (lf 140202699579551) (lf 1409031)) (node (lf 53328528793625) (lf 13691846853) (lf 68727060930667) (lf 1491116)) (node (lf 1384489) (lf 647239) (lf 67078128812082) (lf 1695811))) (node (node (lf 2214731785) (lf 132504104607913) (lf 1810525) (lf 3309863)) (node (lf 720660063086346376) (lf 11732696719070832476190) (lf 123710025179345) (lf 14227767303)) (node (lf 123705863905425) (lf 44535120437257) (lf 1135039063399170220) (lf 12080144436)) (node (lf 1044931881915957384) (lf 132506252353741) (lf 2072701) (lf 139651399532616))))) (node (node (node (node (node (lf 548869) (lf 15033172047) (lf 548869) (lf 548869)) (lf 96218878664867) (lf 132505178546321) (lf 68727664902236)) (node (lf 5436219409) (lf 3557187603) (lf 6241869909) (lf 3244337)) (node (lf 972865490711117960) (lf 106115691372719) (lf 1013431976714764496) (lf 15033491552)) (node (lf 1008911880453079184) (lf 110514274869385) (lf 69826572574823) (lf 117659824472116))) (node (node (node (lf 319495) (lf 123159664394326) (lf 319495) (lf 319495)) (lf 3288719403) (lf 50583239688212) (lf 572024230268092478)) (node (lf 29138736029715) (lf 104465886920854) (lf 139103322218709) (lf 3244363)) (node (lf 50579682525196) (lf 35738356162593) (lf 1892455) (lf 109961363914776)) (node (lf 2751766563) (lf 1925325) (lf 9372026984762365821102) (lf 16107618416))) (node (node (lf 92919001391241) (lf 12819226791) (lf 118761685827734) (lf 3350935)) (node (lf 12080840853) (lf 104466222637226) (lf 105784551419033653416149022) (lf 3244399)) (node (lf 10671579287) (lf 565315) (lf 7449976939) (lf 109962437656616)) (node (lf 10846892702916925472774) (lf 14832771277) (lf 1085498367919587504) (lf 109964048269376))) (node (node (lf 9961593105864873607174) (lf 132503030849709) (lf 1794139) (lf 3211543)) (node (lf 144128933447761928) (lf 1135012671898730668) (lf 53332690051153) (lf 1491079)) (node (lf 4362346513) (lf 98530627489893313900199942) (lf 8389501005) (lf 1695916)) (node (lf 26391030841380) (lf 1827023) (lf 8523800663) (lf 16107044931)))) (node (node (node (node (lf 1327238) (lf 16107044943) (lf 1327238) (lf 1327238)) (lf 129205167038635) (lf 5839167571) (lf 16980345020)) (node (lf 14026940553) (lf 1482805) (lf 6510321749) (lf 3244351)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 1013431976446263456) (lf 16107233392)) (node (lf 2885984291) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 138550545711156))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 120960776315028) (lf 17114710206)) (node (lf 46732801122323) (lf 104465886920854) (lf 1135030266232520916) (lf 3178833)) (node (lf 4228128799) (lf 35738289045536) (lf 531485236082032678) (lf 117657945423896)) (node (lf 2751766533) (lf 128657491869900) (lf 62129856946225) (lf 12482797626))) (node (node (lf 756688309946753158) (lf 1450033) (lf 119311441764505) (lf 3293449)) (node (lf 17044108140563) (lf 104466155389082) (lf 140202833862875) (lf 3252619)) (node (lf 14966579351) (lf 5167980613) (lf 1941739) (lf 117659019165736)) (node (lf 100617059377319) (lf 13758931085) (lf 1085497268139327664) (lf 117660629778496))) (node (node (lf 1433759) (lf 106114751766697) (lf 8255168603) (lf 3195163)) (node (lf 17593863929864) (lf 35738356244511) (lf 53332622934096) (lf 12886007872)) (node (lf 53328528744465) (lf 963883583378350214) (lf 139104127639725) (lf 15436447846)) (node (lf 97318121824393) (lf 62128917192781) (lf 8389615707) (lf 13893173320)))) (node (node (node (node (lf 4630585349) (lf 17046683727) (lf 4630585349) (lf 4630585349)) (lf 130304007577765) (lf 5839151123) (lf 2089087)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 68725718556749) (lf 3195205)) (node (lf 2214813717) (lf 140200551866543) (lf 1925283) (lf 17046757502)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 132507192090799) (lf 1491011))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 52232641372183) (lf 3162371)) (node (lf 29138736029701) (lf 279255615845777434) (lf 1826911) (lf 3211615)) (node (lf 6375596059) (lf 106115691421857) (lf 132506789404873) (lf 138548666662936)) (node (lf 99517145063587) (lf 5436448781) (lf 62129789829168) (lf 116560715481146))) (node (node (lf 1207006482650996740) (lf 35737416572945) (lf 123709622493385) (lf 3244301)) (node (lf 10256777031044682629126) (lf 103916399665325) (lf 140202833862815) (lf 10201653272)) (node (lf 4362346527) (lf 5704818693) (lf 1925291) (lf 138549740404776)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 1007699) (lf 138551351017536))) (node (node (lf 1187857) (lf 132504104607917) (lf 14832853147) (lf 3211559)) (node (lf 88520954929289) (lf 69823216705583) (lf 123710025212121) (lf 13422878792)) (node (lf 123705863954585) (lf 44535120453701) (lf 139104127393965) (lf 12215287860)) (node (lf 1044931881915957412) (lf 101553310987325458780586000) (lf 8523833403) (lf 126457259802696)))) (node (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 8707655931444491223180) (lf 51132995510293) (lf 69826438225983)) (node (lf 1812127763) (lf 12617949332) (lf 123709890978005) (lf 3260743)) (node (lf 414348759649124364) (lf 7084410014100092207262) (lf 884772) (lf 12215058456)) (node (lf 1368227) (lf 876611) (lf 140203773485287) (lf 14228570196))) (node (node (node (lf 40134926082057) (lf 138554572243056) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 531476438915268630) (lf 3252619)) (node (lf 5704425477) (lf 549471593488007194) (lf 53332690001951) (lf 3342687)) (node (lf 10805829787) (lf 106115624304800) (lf 131957033582792) (lf 12215189544)) (node (lf 98967590576290) (lf 7315628109) (lf 132507192107217) (lf 131953878499386))) (node (node (lf 139271) (lf 11215908654132681310224) (lf 1008925627905638600) (lf 3244303)) (node (lf 118209782210711) (lf 139101174472885) (lf 8265145767599913156766) (lf 1409159)) (node (lf 53330676293663) (lf 14228717765) (lf 8389501035) (lf 12483657786)) (node (lf 26940786663461) (lf 778319) (lf 1040503) (lf 14227767363))) (node (node (lf 3288473609) (lf 132503030800529) (lf 53332555817045) (lf 3326247)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 123710025113761) (lf 14228185172)) (node (lf 123708011454617) (lf 43985364631620) (lf 1957999) (lf 109963242962996)) (node (lf 1044931881915941000) (lf 123709085556881) (lf 68727732019293) (lf 14227767375))))) (node (node (node (node (node (lf 548899) (lf 15034081376) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 132506252353681) (lf 8389492828)) (node (lf 10805715085) (lf 3959840803) (lf 8389369947) (lf 3309873)) (node (lf 1269787) (lf 106115691372703) (lf 8302034753247350751392) (lf 15435874311)) (node (lf 1008911880453030032) (lf 114912455614601) (lf 69826572574767) (lf 123157382692916))) (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 3288719399) (lf 121510330671253) (lf 572022031244836926)) (node (lf 46730922074131) (lf 12752183462) (lf 139103322218701) (lf 3260747)) (node (lf 1302559) (lf 35738289045536) (lf 64878568857670) (lf 10201194520)) (node (lf 3557072931) (lf 1794255) (lf 9372022478413690945710) (lf 16912924796))) (node (node (lf 110511187435657) (lf 16040452263) (lf 122060220711062) (lf 3178761)) (node (lf 14228324501) (lf 104466222637210) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 12819095707) (lf 581699) (lf 7449960491) (lf 11274936360)) (node (lf 10847144907794593103878) (lf 15906513101) (lf 8892402629997261095088) (lf 12885549120))) (node (node (lf 1302673) (lf 106114751783081) (lf 6376104027) (lf 3227927)) (node (lf 17593863946260) (lf 1135012671898681516) (lf 53332690051105) (lf 12482723847)) (node (lf 6509830161) (lf 98531217785703672605851654) (lf 13429788193594314408012) (lf 14228488276)) (node (lf 22542538801160) (lf 1958095) (lf 7986798679) (lf 16912449603)))) (node (node (node (node (lf 872488965) (lf 16107823216) (lf 872488965) (lf 872488965)) (lf 1053937981860438178) (lf 6107603027) (lf 139104060407996)) (node (lf 11879587985) (lf 29140480991253) (lf 68725987057741) (lf 3277119)) (node (lf 120409073901723) (lf 105015911309487) (lf 1013430876934635680) (lf 16912449543)) (node (lf 3422855203) (lf 7969930299079227113608) (lf 110621361578709332567638062) (lf 139650057355316))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 118761551593620) (lf 17114579134)) (node (lf 1677893637) (lf 104465886920854) (lf 1135030266232520908) (lf 3211601)) (node (lf 6375612447) (lf 35738289045536) (lf 131407277777063) (lf 123155503644696)) (node (lf 3557072901) (lf 5436448837) (lf 62129856716849) (lf 109963645616186))) (node (node (lf 900803498022609030) (lf 35737416622121) (lf 123709622509769) (lf 3326217)) (node (lf 47830433718291) (lf 106115557187765) (lf 123710025195679) (lf 3187075)) (node (lf 14966841503) (lf 5704851525) (lf 15906726059) (lf 123156577386536)) (node (lf 127005875314855) (lf 15906611405) (lf 1007735) (lf 123158187999296))) (node (node (lf 1695903) (lf 97318390276241) (lf 6376087579) (lf 3244315)) (node (lf 88520954929301) (lf 69823350956091) (lf 53332622934048) (lf 548871)) (node (lf 53330676293657) (lf 1035941177416278150) (lf 139104396091597) (lf 16107536496)) (node (lf 128104447402121) (lf 62128917192777) (lf 8389615675) (lf 116561655005256)))) (node (node (node (node (lf 1409392645) (lf 17047347326) (lf 1409392645) (lf 1409392645)) (lf 130304812884133) (lf 1744981) (lf 69827243663455)) (node (lf 1543675923) (lf 3557064724) (lf 6241820749) (lf 3227973)) (node (lf 6241345557) (lf 140200551866527) (lf 15705358498) (lf 92369177608216)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 140203907735783) (lf 13423263816))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 11879702699) (lf 531476438915366982) (lf 3187075)) (node (lf 46730922074117) (lf 549473243359494186) (lf 53332690034775) (lf 3244383)) (node (lf 4228112407) (lf 106115557105825) (lf 132506789404841) (lf 139648178307096)) (node (lf 99517413499043) (lf 6241755205) (lf 62129789599792) (lf 117660227125306))) (node (node (lf 112711552868493) (lf 62126769446953) (lf 123709622493337) (lf 3326221)) (node (lf 100615985504407) (lf 139100906021045) (lf 140202699612375) (lf 11274616839)) (node (lf 6509830175) (lf 97926090784102505085681668) (lf 1941613) (lf 139649252048936)) (node (lf 8486285992611741450374) (lf 1695823) (lf 1007667) (lf 139650862661696))) (node (node (lf 1140957193) (lf 132503030833297) (lf 14967070875) (lf 3227943)) (node (lf 119307280507017) (lf 69823216705567) (lf 123710025212113) (lf 1695751)) (node (lf 123708011454623) (lf 40136939708425) (lf 1135039063399415980) (lf 102266661453876)) (node (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 8255266875) (lf 131954818023496)))) (node (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 50583239802948) (lf 572024230805094494)) (node (lf 3422740499) (lf 12148048020) (lf 139103322218715) (lf 3342663)) (node (lf 50579682574356) (lf 9371810785588751483038) (lf 557092) (lf 102264782405656)) (node (lf 1400995) (lf 12175328519692063703106) (lf 140203773485231) (lf 14362787926))) (node (node (node (lf 79790579942186610048679940) (lf 139654083887216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 122060287959238) (lf 3285391)) (node (lf 5704687637) (lf 4501284809600976371738) (lf 69825498701855) (lf 3244397)) (node (lf 10805829783) (lf 869299194305052832) (lf 131957033582760) (lf 102265856147496)) (node (lf 1368103) (lf 6241755149) (lf 132507192107185) (lf 138550948364346))) (node (node (lf 253969) (lf 11216124826914795094032) (lf 977398781112287384) (lf 3260687)) (node (lf 819742003801809030) (lf 139101174472877) (lf 9371954918371161129118) (lf 12080021511)) (node (lf 2214797329) (lf 14228750533) (lf 8389533805) (lf 12886310976)) (node (lf 22542605918217) (lf 909391) (lf 974951) (lf 14362001475))) (node (node (lf 5435957257) (lf 132504104607889) (lf 68725987057755) (lf 3309867)) (node (lf 972865490711134356) (lf 106115691405487) (lf 123709890961617) (lf 14362001415)) (node (lf 123708011454609) (lf 40136872591368) (lf 62129856929895) (lf 12080242740)) (node (lf 1400875) (lf 132505178579089) (lf 68727664902236) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 8265082710607389065360) (lf 16980476124)) (node (lf 10805715081) (lf 3959840787) (lf 53332555767885) (lf 3326257)) (node (lf 3959644179) (lf 140200686117047) (lf 1013431976714764448) (lf 15436144742)) (node (lf 1335331) (lf 128106595147913) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 120960776315076) (lf 140203773386943)) (node (lf 3556941843) (lf 12752183446) (lf 139103053717709) (lf 3293515)) (node (lf 2214846491) (lf 4362584112) (lf 64878568857638) (lf 13892780056)) (node (lf 29139809902597) (lf 1925327) (lf 1974385) (lf 17047142526))) (node (node (lf 110512261177481) (lf 16040583343) (lf 123709622509781) (lf 3211529)) (node (lf 14228553877) (lf 855787295844155546) (lf 105785658223678075989245982) (lf 3309935)) (node (lf 14966579355) (lf 680003) (lf 549499634927362090) (lf 13892911144)) (node (lf 100616656707747) (lf 14832738501) (lf 1085498367919390896) (lf 13893107776))) (node (node (lf 1433745) (lf 132503030849705) (lf 6241869907) (lf 3277079)) (node (lf 13745371906056) (lf 1564735) (lf 53332689952801) (lf 12483354682)) (node (lf 6510092321) (lf 98531217821735768159698950) (lf 139104396091627) (lf 14362706006)) (node (lf 26391030841352) (lf 1712209) (lf 8523849851) (lf 17046683715)))) (node (node (node (node (lf 1409359877) (lf 16912449615) (lf 1409359877) (lf 1409359877)) (lf 1053944579064422562) (lf 5704933395) (lf 139104060407996)) (node (lf 14027071633) (lf 3557179428) (lf 6510321741) (lf 3350935)) (node (lf 12483543195) (lf 105015911309471) (lf 1925351) (lf 16912539772)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 110621361574202983892762670) (lf 12483739706))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 120960574849172) (lf 140203706269886)) (node (lf 3556974613) (lf 1531963) (lf 1135028616763703500) (lf 3244369)) (node (lf 2080595991) (lf 4362469408) (lf 15503777959) (lf 126454038577176)) (node (lf 10773132748219717271556) (lf 6241787981) (lf 62129722499121) (lf 12482895930))) (node (node (lf 900812294115631238) (lf 62125695688745) (lf 123709622509721) (lf 3178765)) (node (lf 47830836387863) (lf 106115557187757) (lf 140202833862871) (lf 3219847)) (node (lf 1318945) (lf 4899512325) (lf 1958123) (lf 126455112319016)) (node (lf 100617059360931) (lf 14832738445) (lf 974931) (lf 126456722931776))) (node (node (lf 1695919) (lf 132503030833321) (lf 4501428942933745877018) (lf 3277083)) (node (lf 84122774184073) (lf 69823350956079) (lf 53332622835744) (lf 1105987)) (node (lf 53330676293649) (lf 1035945575865442438) (lf 139104396091565) (lf 16912842876)) (node (lf 128104447385737) (lf 53331750363153) (lf 8523833451) (lf 117661166649416)))) (node (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (lf 6936768500368374268044) (lf 51132995624981) (lf 69827243663423)) (node (lf 1812111379) (lf 103366241058964) (lf 8389369941) (lf 3211591)) (node (lf 6241394709) (lf 140200551833775) (lf 7315431461) (lf 11543969816)) (node (lf 1351843) (lf 745549) (lf 132507192058031) (lf 1491023))) (node (node (node (lf 40133852274697) (lf 138553901154406) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 531476438915366934) (lf 3195139)) (node (lf 46732801155093) (lf 549473243359494170) (lf 69825498701915) (lf 3277151)) (node (lf 6375596055) (lf 869299194305052832) (lf 128108608430249) (lf 11544100904)) (node (lf 99517413531813) (lf 7315497029) (lf 62129655382064) (lf 123157785346106))) (node (node (lf 13691388045) (lf 62125695639569) (lf 119311307448473) (lf 3162383)) (node (lf 118208171548823) (lf 139100906021037) (lf 140202699612319) (lf 11275395112)) (node (lf 35736342749209) (lf 117111747322053) (lf 7584194667) (lf 12081004596)) (node (lf 8486322024707295297670) (lf 663631) (lf 679987) (lf 13422362691))) (node (node (lf 3288473613) (lf 106114751733905) (lf 122060556427418) (lf 3260711)) (node (lf 88520954912905) (lf 11732417495893935505438) (lf 123710025212065) (lf 1695879)) (node (lf 106113677861009) (lf 44535120453641) (lf 1080994218401956012) (lf 105565196386356)) (node (lf 1044928033423917192) (lf 101553901350691461298487312) (lf 8255135803) (lf 138551887888456)))) (node (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 8707709976289488437388) (lf 50583239802900) (lf 572024230805094462)) (node (lf 1220629) (lf 103366241058964) (lf 139103053766869) (lf 3162443)) (node (lf 50579682574348) (lf 9371806279240076607646) (lf 7248314404) (lf 105563317338136)) (node (lf 1351717) (lf 1695949) (lf 140203773452463) (lf 15033876576))) (node (node (node (lf 79791760533807327459983364) (lf 139654889193596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 999917878962077846) (lf 3293443)) (node (lf 46732801122309) (lf 105016045559963) (lf 69825364451415) (lf 3309933)) (node (lf 12819112095) (lf 106115624206496) (lf 128108541313192) (lf 105564391079976)) (node (lf 56627600613411) (lf 7315496973) (lf 132507192074449) (lf 139650460008506))) (node (node (lf 385041) (lf 97318524526761) (lf 1008925627905540248) (lf 3293455)) (node (lf 963857191877664902) (lf 139100905971885) (lf 9371950412022486253726) (lf 12080701492)) (node (lf 4362346521) (lf 1630279) (lf 7584194637) (lf 1409091)) (node (lf 26940786663433) (lf 1712335) (lf 974935) (lf 15033172035))) (node (node (lf 3288604689) (lf 3959857203) (lf 6510321755) (lf 3326251)) (node (lf 972861642219094152) (lf 106115691405471) (lf 123709890896033) (lf 14362402902)) (node (lf 864779649745617040) (lf 43985364631560) (lf 69826572574827) (lf 13893009460)) (node (lf 1342130966160039970) (lf 132506252353737) (lf 8389607532) (lf 14362001487))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2812520c91d147f1c1c0054a3d869a286251dc047145e0a9251cc5c90b960f342a483aa946f11c421e49938bb6264a51ac0c9086d0f1e1e383c3071528ce1738a3181920aaa517c305060601c2516c4cf087928ae05e89ac91a709dc4694a23889e288a514c2a103e1289e47182a4944b0c5c18c80709447133c4ad4a2181b2040250fc0430125287618c8a0e94370f941ef85c8943318042e9841c942f0d7c50ac40b0871284e1538029001512c601781e4895712c41d084aa94230a940e58071141f03541534a0d839a0aaa505c0d9141307341544a078ba20a42502c5e70c01280e064844094031b9c03849ff92860a424fec0c913f712cc22049f98aa208324fbc1b1040e085a4fac27b13e7011c0fc49f1854207e225ac411096a10d24f7c5e70c4118ce3668633000d1a56365869493db032421c46498d9619224f5c56d0c0d27a6135833881ef021c07b804c93cf02f44dfc9bf052127962f689e389221802354c6a9073927862a485c893bf0b4c14f49dd837a0ab24edc1a903d1276624f847693af0fbc1bf48db85520a9c12188da93ab1c4c47a49d383960a924e8c09f01d5273e05b80ea939b032407249cb80920e424e4c489083d271e2e9841e938b0d3428c49c387da0e024e0c293137f175c20f49bd89661112450c1c7114126ee1b085288d0309c4130807084b7096c34080629373058427846598cb2018a4dbc3610a4926d6060829a9367018c35586cd0cad26c60e682a4935f059c19749ad8816107a4d5c0b1132d26a61f684f08d471a8c1ce49a781b2110a4d2c16d01c9268e05e89a18916266a4cfc255065d26761a688cc93370d34211499985ce0a924cbc161132b00ec07549938bba20e24c8c0d9054d263e05b8420931b03cc0f8498b8a72172a352c1c7054918f61ce863d0d4926260de8528930f00ec073488782e6221a4c2c0d90551260e24f842e930302dc14a497f85f60b124bec473022125ee0bb8277067d25e6166829892ef018c17c89758cba1b1434649738aba17fa4b8c08d00e125be2c885670b8125b606a807092d7132c314496982f614324b3c14f0651099e133807092cb14440054963860e23ea134c27d04d201c24b0c3090c55257e2b683aa92bb1014285495b81b211024acc36908791a7e046823b00e118d631a869f0739255e2c184b90c452556367863692a709641f885b6830b179c2ff4181830201940c249518a8614624a7c40b086d25361be807d06f5189614885d70841188e31285cd0c45252e2f982b4929317442ea862090db21b414f4947840e0b0a4a2c5870c39250e2ea860092630814498494188f210ba49fc24303f124f62c185b092771554307493986d2111249bc1b7018a0a7a49ac6a1073924ce16982c492630c34161492f86260c5403848f9899e18b2470c42b0f0119a622b88f88c8719a41ce86430d510bf617e88e0925b12e4310488391060b0a495c313058524a60e5830d0545249e03d832e91271b4c449492585ce0a9a491c3ff08b21432490c205058d247e184830b00e124760fc819303f5246e17d82a69233081c10c48c98ade232248bc2dd0c1524561e3835c92270b7c488c1b5053d243e0da88ba921b0b7c308c56f0c21242e0cd800a921309bc2b785ca920f06dc13781fa920b0c64153490387920f1c3034901839a07da47fc1b7117523f62cc807091f7165431548f988b2114440c88cd10451a6e362869a91ef144429d48f590960a72479c369088523c624b88ef8bda1802476c5d30c0122960fc81fb00562292475c307054d23a60fc88a503f5239e0e381f091cb0c1c31548e3838e002a1e8c21704320f4402b48e185fe01c246bc1cb11ad237e0e382a291bb08e446dc13f00e123660e382a891af0c0c15148d5818e03e2469c26500e106ee0fd81f9032606ea468c1b30531233e1c9839107820d72466c40b0841232e2b7860891930b74304466b8d9e19aa385c70b0015231e375884a918b11e421548c3918609ac13787d091871d7413c876c91831b7c00546db8db6002a45fc48b084513362668476917b0b6414c48bb85be0a6245cc3ff072522de1ff850c916b1bac00548b38de6212a458c6e7001522be16d860a915b09e42e446778d8a19da455c147022122a61e38358914f065c14c48a58326002a451c063073a196436786a091430a94154814901bd227e1a4842c913b128c215489b8182226616d829a912f122c44ac16709d9224e4258298912312e4276488f82be0cba446c5550c11222e183862c9113125c300488782f201c2322c0630082195c3668644910b06f42934883840e002a440c69d0cc3018c321866090ff1244276487d82ea05f4038487b8692108243cc27f10ef06a4147487584fe0a42107c21f043a0654107487382da0ca2438c4050a1121be0af832890db06d4005486b82ce0ca2434c10f08ed219e433860905be1d8231dc00700c618dc36786588c73001c31d863890cf15bc3b0486584fe0a3a431c49f094e0eaa430c06500ce0c6a42fc09f053d2176003839d0c721b2c351485b8946181a42cc2db0c11215e2f685fe90ab101413d85c88c83001c321864090a7018c12e86818cae1b343404851836e14fa427c1b7053121362cc862a909706cc00548498a6a07340fc4847869a1072422c1950015210e1f5848f09e1210623f84b509d9) (ReplayFast.packedGroup 6 0x55c1758328972f0934174832696f72e1459c8b7a972b1acc2614b938be604b45a480e49723055c5c7c13701c92e362068465083d2de61438b78971712e40694b7f969a2dfa5c4c40d08f612dc237495592aa034a5a4c5f3026e2d22096c12b025a18825bdcb7b0cb12e1e1ee83db0c392e161a385d8970717cc25e8b48961b16dc2d983eb16192e062f982f30b0a187a5bfcb7f0bae0a14143842106a618da5bfcb7d16ef2d3c5bb851c96fb068c0d58b7b8c6e2de620785d896ef0d4432f4b758e8e0eaa5b9c7390c160b7c39b4b718abe1a8a5b7c2ed0c412db61768b1896d706b428e4b69869a10825b3c2dd16852d96182826896c7092c5ad834096c30b9c30f4b5f8ede2d760da893496b70b643b74b59837a0a925abc2ed064d2d562c185e10c392d4e1f384ee96a313bc2d68622969f155c28d4b4d881a11ec20f44e78b6a139c3114b4b8afe155c2d94b4985ea18825a3c0b1091604742768105096611da5a2c2ed10dd2d0e1a0833b060a1a025a0c1bd14612cfe3e383aa967b181c59dc555166d2ce6010801f01cd2cde0d4851a93fb27f40724b3585de0bc431f4b3387ea18d43554adb95b6182c16d875c9663064c0dc4b2f8be60bb44964b2d84aa223a595c77f07552ca62a485a0964f0a94154814901bd2c961a6838096471e641d5493b9276146a590c0b1163f122c20f4b1d8486075258dc5f312592c662f98b0a962f22ec3b44b1586921472589c47b090e1aa2588ca8110c92c3e16f8716961b15fc32f492d8bc624b2585c5e10b06187a584c63f0d120d92583c1a9160b0d3428e4b0385ba1842580c4b7097a228a57fc03502d603aa57ec03b03d1257e3b1895f0ed92bee207841e95f302bc1484af7906e144449a4af58a8a018c363858a95e706d414c4af18e5e2bbe28886fe95db243c3854aeb921e1b5a574c3eb11452b9e003867d03fd2b960cf829895c709541964ae18a221a6256fc19f10bd2b7648788b093fb27f42764adb85be182a56cc2e70c592b5e1ec888106cd2b56248816702392b4e3ef88030e0218ea568c2510ab2228a567c5e713de0ca41938601025a1194261807f0cc21aea566c26d04be2a22565c1b1038e0aa415280d5061a01c4021826d03e12b2617d82cf066e283c3404ac784d60cda562c3110595024e022840301252b0e14082830c7107b60f682a4899b176c4c981d10d990436086849b09992b0630285ff090a12642f486a2957f081c36b4abd840a081c3478070957718e42b186a294731c0c00549358e1e002a37fc6d300151bbe371800a8daf1bec00546cf8dfe002a366c71300151b2e36b800a8d731bcc00546a78dee0eaa34cc02d00151a4e377800a86df0f841b7436b87c20daa1b6c3e106d91a3e37b800a86cf0f641b3436587b20d921b1c3d906c50d9e1a2836686cb0d141b24363868a0d8a343c68f0d0d19fe347867e8cf71a3c33d46558d1e1952326c68f0c990e7635c839c80c71ae403140078d72001a325c6b90c9519d636586748ce31b2c33846658d961992344c6cb0d310a2636782888cbf1b3c49a46378d9e18da32dc6cf0d25194636786508caf1b3432b439d8d4e0e72144c6890511018e32f80628caf195c031463f8cb6018a003c63f000d286e50d8a388d430f743504645803e19124fac53913e9071601181c48387008c0e140d1804203422c6c3dd0b190fd61eb83f48b170f742c5458f87ba163a263c3db098d130e1ed84c2898b0f6c262435586860d52020c01f008100fe00f803e807b007c01e4367804a0d9a1b2c02506c90d8e012836287e70f5c1f943f787ae0fda069c02101a52ae618886308d3f0f9434f404f804e013a025c02700950136013804c88130f7c204440787be101a06fc02901bd037601480dc83ab00ac0ea45a187ca16820ebc02b03ad13761f184dc8b470f942d144df87c6137a26dc3e309b516961f285a493f309044fc40f7804e03da555c3e307be2aaa533c91f09a618bc5338508956f10040384ab5938e1802559c307067d272e1b489ca8cbb19740314955800e25543314ab189121802557c61f0b66093c30e85b30272095c362c6c505ed2ab605b88748c6f18dc0034aab8a0a2012554c34d06f908261048218954f15ec2934aa5896618c246ec08d11b92a8e2ed841714092a8643a87a8953f132c316441784fe0a4420b85ed153b09fc2ec4a77892e29da131c27504c601c254dc20505852a66375819700152a5e24488ee8d83100428246a1873a162c35086cf0d812a56259843c9527036c1534a9188e218b2547c3cd079e087246ac029004e2352546c6eb144d2a2e06c843e951301c4543c02900560a8a500c7b114012a162f689729507179c3014a8183521c5253fc0b705210f0e1e183cd0b8d29f605b89c094f715243154a7988f229de05e89fe94eb085c2aa819f0a3529ce18082c294e3130425f88a294df106420e4a6d8af6170a535c59b0c5529a605e829094cf0f9c2bd85b494cb0f8c1ef850a94c702f443a49758b06149a362c97500c51976362865c94c3176c3d34a5f88e60b1252ec5df0f39296e3db87bf09721ed252cc5710b8d295e16783010679295629985950b91294e515879c94a316442b485c6949f247c03882610679293601783929497102c20e4a4984160b0a523c55d0c09106620c851c948b11e43024a4388f2)) (q (ReplayFast.packedGroup 6 0xae2262c7250e42197c359872d172e1b44451807304a60cbc193807905ce0bb40f38735098a06f438d87270da60ab40648bab0e5621c406d88fc981b0bac60683288df7017c6038c11150a1bec16c87648df7207437d87fd09d21e6a233c4670bb13046603805f0f922e645ad8b970bda17fc30086f90ff60eec3ed855b090a228a607c2310452078a606c127056d302e11486a0980f017c2f68c070c0130262c88628980f125c02f4bbf977e1472602c59510e12ffe0d4829497fb228c0ab82f106512fee12682ef064d2f560da88b0976b2f543204bb38466228a5d7caf30dfd2e361a981ab0a392dfe2448a0496fb068431b4b7b8ab617fa5b9c39d0d7d2d96206841c96c71c043ef88a296b7094c5a4c169065d2c962bf861e95b70f5c1ed84ea94cf0d1c1a1841c94ab2ce45ce88a290f7027c43d405f80be1cf43a487150ea62ab45b94a4f85da0ca2475c57d0a49049612c832e80bf2b6c399881f0f7a049402f8bfb0fa61c3c40887a516b613a61a08b650675017e399881f107613a42ed85f300be0bd45a48b83025a188441880e90966130401d8507105211343fb405f8bb62e042f9880f11d61e2c05b827f0526017c0d381a116f523ae05887d316b6203c38685db1702017c32e86b70cb217cc3e988eb171a0b9c19d48eb8bb62e04407805f0fca2dfa274c733103e02c440f87330fa623ac399881f09d22fec5b187d289d3207c399883b107e13a45fd883110761f4c38788110ede0b645278271067a0c1c3d24a4f94ce293a274cb4d107e13a43e9412595b6207c09280b10e6509260b4863e824b2b6c40f8c050e661ef45e98b7d024a2e44175815717fa2ffc4ca80e501d6092c41f87f7019e04bc0f081df049220a44ca851d06a229542778831164a133c2844a558fee169c1f383f514aa1abc41b8689175b0d8c29442498e1e20442ee883714aa100c124807096fb2b6c39987bd168a2b6c40f8733180a1c3440787bd0b4e2ed45d78831107e2f4c5928509099e20a44668353172e2df2592c3e707fe1fdc01d8b2496fb203c3f2870d0cc218fc32c8c0116fa2c143fb83ff0a1212cc267882908162eb44a74baf97a605b44d2899501d600cc5d7824d17652ed638788110b9e176c2ef85dd174a20fc41487a5106e16545da899502da20c4438c4cf10e228943174bb5907e16544148bd30b4e203c3868629099e20c40b68b4d176930163998b2d1075300e01981ab03d130062e985f50bee2e9435448eb816205445ff80e511d620fa15ec1e90312079a124c70f102217442e685db0bba0af441f87a5106e07f4512859903a609225ffc5db17252ff6175815706592fd60b6832e976705b45d941c5838a079a5bec1a317ea2df25fdcaad0f152fe605280cb01c913a627481e3037a1e942c0c307054913a640787e50e1a06ac0d18bf70b6e0fc440787e50e1a16cc2db83eb0b02103c052841f09d20394475c7a5019223aa5fbc55f0aae145c3548641081e02942104bf5850e18e24d9c9b307e52fce40883aa95b72b6c3d987290c162fa45f8c78117db09fc57c4be985be1d925f3c4b30c412c463fe83aa95b72b6c38e860b161e2c4438c4adb95b6182c5f28bdf0ee92f9616f875a97bf06a44c04adb97be2b6a5f1cb3f0ada1f425efcbdf0c162ab45a28bec97bf182c16d82df168a1d720aec03502ba03aa5d0c56f0ae62d1e40683aa95b72b6c5a38ba10c0d2eae2ef894e97432ab43c4856f0ead2d1e303860b05be0b6c5a3875d05be21bc17387710eda1da42b3862d0996257a5a3c2db17421f443e385670ada05845a34ba185be05b43b687630ace15b45a3cb4707552b6e5ef80b10bb617cc5c38b8100be2ce45c986590cc21aec56d8be3171a0b9c1768be70c1a15545f28ba104960cf256dc5db0be62e1c5c98b391702017c33086bb0cb22f8c5c682ed15b52e365ce8b870c42187c5c684c30afe102c5d54ba1967219645ce85f30b6e16cc5de857f1742197a5f1c5db17022e4c2f98b8700be2e745bf4bdf97be182c5568be90f1a2f8c3034bef81920a9a5f1caad17c62fb63bb8beb85ba1d5a5f4cb9b17cf2f9416e8aad0ead2f96556877697c7155412a8aad0b6e1e141f3850909962f863ab85730ad62caa5efc60b05b60b7c596875c97bb09543ae4bdb8346146a0acc15917b304d40724bd785020a0c0d38bd693bb0b9c4ee4bd78c722cd25eac18711612f4e01a816901d52f460b284f0961b16dc58683f10cb12f3e0c982a4979b09fc15b4bcb84aa0c9a2c0c6370c7219642c086a29793061c45a4bc7807607925e2c47b09d92f0e17688729783008400f80e8977f067c14f4bbd875e0eb42114bb5976a195c32e86ab0d6e0fd426384ee9777093c117823303c6145c2d94bb98d5219045dbc2850bb12ed61268bb385d20cb25d8c3d707b613ba5d7c16d169a2e7432b86590cba18fc35586b70cce2ec45d28baf0bea197a5d8c40b081e034a5d7cb4d173a2e941fa84ef098e2eb62ec80cd050a18e25d5cba50cbd2ea61f5848709d52e9620f83b50841017e2ed803501d6020403f805f173a2ce40f385b503d2160c0c48ba50bae0a1c21081c5174f007431b8672974b06245ce85f316fa19cc0e24ba3886614925d0c40d0212120c5c6846e973f2e342614b9d868e0d0c2104b7f967219642f985db16fd2e6e0b6899e9733) (ReplayFast.packedGroup 6 0x6a439e81ad034a067c23486e50f561ebc0b38329065e33ec38e804902ce0cbc1258329044e177437287af19fe07ec0f881bd0a4e14e43dd85830b5a25dc09c84ee99ff012467ec24b04b21eec29c81fa99f7089c0b380af02b203ac03d8cae99f301ec4bb4cf581aa0402677c14f065d310e081813d01fd28b60e681f9020603fc09e826692831ec43738cef0f1e07340fc88dd02051a1623483710dca1eac147829505020a0c05c86330d22105428e851b076e0d52329cb15084d11a634284690dca1eac14782950a3a0a04141809f017a02bc05c83490c721ecc38e86e50f5e194c3db816706522504500c22709e213b404181390c7d1a1623489af0f6e0a3c14a851d013e02f405783490f661c74329c455085211e425189430f7911a63d686e703520694500852306da33b43d98469135e1edc2ee86e50f5e0cbc193815302be058c38e84550f1e269c3da83610a4a14a411981c30cea18fa2bec56f10b511a667687b30bba06b40d286e50f561ebc234809f014e02bc00386370e3a1a1433c857d010601ec1c0837f06920d843da844b085915f62ee8a3319da1ecc0d681a503521b943d587af0cb233940a98cf305e204e43df8c7903861edc2948a2d188511a651981ad034a06a414882831586001c31b86530cda1a0c33c81c30a4e33d41a58cf70cb2339402981530afa046409184690d4533de02e816300ee04640918469021533d628c85ab19ca020c03d838099e71774194815302c628cc31f863919e32b0c6734a33845208942934a0183521cf40d681a5033e1b943d587af0f7233cc1258a01014e18dc519832902a6058c32c82510f7614d43c781cd03e528ce3dc8cf10e79280637287ab05222b0c3c781cd14021c740af80e514660ca2500c78f039a1b943d78cef05ce0aa40f8832901aa010c0a981631402088431f4cf383521cf41938cf185ce33be4d8878e99db02f4675c34d0c49282e2ef87b514161e3a674c1a5035a2b0c31b8ce7814e0a42672c1a904b9338e0d2863899c302f44ce4cd98b2a336266fc44908793376085811a99b701ec03e85b68d3f0c1c19d833919561a7a66cc4cf0c51335e2ca8629029a18aa66ac07d00f213ba669c0b11359334613785c293931a8c0c4863891db122447689c8999f06941474ad184b215845684ccd86c210ea650c4791941332e2ae8518999311c450d4cc78ab6068c42e4cc5814a02d431b4cc385ce0c9a660c47d0c0932fe2ae8cbd8912181265dc5830f7532e623e8cb78bd6180265ac6010bfe0eec23e86a298d3094c6344cb38a3a027c0cf829c99630a5414780b3158532be32c863f0c6e2b0c0518290995b157459b4cab827a0a9a654c55b0d45329e0d481e2994b0bbc651c2f1114532861a4842e993f0d842f285289937156464d4c9d84a22b444518c9b8bd217fa2c2c5850afe228a64cc54110b9325e0b0887e992b027c14e452b837a14aa649c09f13f9324604a80d0991f0d841bf4c8d882619940684c8b88820aa4121814d063931d62f08c749913178c643c583136d321604f842a990712e425d8976990315740c24c7f81820a7263ec3490a3131ee0e882ac98f30fb427740dd8886037421e4c778ae6183a06ec14b01b931d62c1852498e70cb4311892d02b605bc2c2857f0be2228c5868ae9077613aa458c1c7116131c615282e70c452f565ea875a98df03042154c658bde3192636c40b086931ae177825106592dc62ab8b7098d305bc1974c678b062c2c31185ef160131962f888a298c700bc12581f098c3127c2154c5f8be21872574c3f115d131765ac852698b715bc62cc2df0c1108ee2e585c10476169262bc0af132d315624f860a98a70f343054c518352313e0578294989b11e43054add95ba1d6a625c2770681312612385a0988f02f414a4c458ad60eaa621c3610f69218e304860b0ad61ec44314c4182c2039261fc4a30c1522a6454842a9207240c1ac4c3d8f1e17b43d24c3b82b60ca261cc0c701fd30de04f814f020530d62e7840b081e14a431b8c338d2e0d8a618c1ad052530be4a3893484cf09ec1334c2d836e0b4c14c437786ee16d2615c14b01bd30a61b186890d45309e0d4851c9103149c29281c111020d8a612c1890a4d308e1ac8426956f141c28684d3156d308624d84cb0a0d307e01980ad01d525b651782a5054e074c4b64c1d8822104c42e4c1b819e033431d465b86aa196c3234a5984ea0ff452c4c198182277a516c4551459305e2ce862a982b0b9c5ac4c13836a1b5a608c5e309721872603c27305b20d02602c1b514712fc60af8994976b17842d981db0a4d2d8e0da870a871314241c485069547125c50248fd8aaa17fa438c2e70c5d1b4e4018b62824f049c37287b300be1c7436985d310e217ec20f8a1900361ebc3d585eb0bd20edc35480a5176921c6093805f0f661bee24b86048da7049c3d9888900bd19fe2078420882f164c2e3412780be17b4093867f0da61ca439086d10e4a1c9c38c827f10ea0a3c47785ff015602fc0d084890902124c20b86390e5a2a8c2ef85dd0d461cd438d872b0e5e156460287308cff049c6038bf0898b156c451412780be1bec09387270da61c5c16c8b430e3507fe094813709d9049e394871f0bda18042498481091217fc54287310ab62e5c39287210d5219fc26282eb181a0ca414281ff024e))) (q (q (ReplayFast.packedGroup 6 0x8326edc19d058537661f283e30c5220526ebcd5f1ae201c26eac7550e9e1d442c185b29ba706a43c34dd194f21f226e7c1d1054937362f187829b970b9c4a34dc994ce02ac31b44e789ce0cb253aca750439371e3a881a90f1137163c482550e71370e3a68255105d37062f3892c988b15cc6224dbf8f122c2c3c34c5398a618224ebc5cd0bfd00e601c89d69b7b127c2538b229b770cbc1948295051e094c59a8db981722b0a680c0b7186234041494db7816e107a6dac0a515f536ce12b824f160136c61e0842895972b2c2924daf8b2218ba6d6c621046618726d5c0630d8d36a601d87949b4f11e4300454d8a9a0b0a6d2c09501d1368e32e866701a536862b1848d0c092afe55f82c29b3f179c5bd81850c02158c23e88a29b3b00ac4b24d9b834e068431c4d9988422b7c28e4d978ae215a45f94d95893e181a6c2c56f0ee130d61a38c34985302c46c24acb868a30a22bcc009159515d62ba83a30af131ce25c8c7297730d0c5dc4aaf970e2aba64ec259193916b61eb85ac94032ec45004a2d8a6a28b26b1c3431ac535862f18d6099070f6c641458587ba1612574c3d715d1306e0108c1a94e30f6c5384b0187b62c026c9c5e50a4930a61ed8c288c670d0c3194c1d868e307246dc02b11b5228600488a099570c646554b898be22e2256bc02515ad257e5d0895e899b13345304ba18ad62e826c8c76307550dbe3d883aa805b00b41b7436d805a0db26c7c327065e0ba40b7863e9b17103420786411b1536360cc81d49b171a743548d8986c623aa6c3c25503c5361624b841e9b0711c426f4d81813e03fa6bfc56b0c1135f61f6837a96fb0a4414780b916f935ee0da86cc9af30b543054b6b869e2daa2d7c815075516b62d785ac9aeb23443664a3b947609dc1328d74985312e425b8c289477073429b8a3a97d715745f5878a952b2a542774d778aaa16c2680c1a51a010dae016836a9aeb28bc54980709ae70bec1524d7183960c341524c158a4e30544ab49e985ba27a26b7c0b1134135b6015800a9ad706cc51f43ef87de05bc2784d6987de13ba6b3cb7b1969359617386a50dfd358e1a5834f10b9358625c892d0ba610d26afc2a902920a926aec14d0889356e2f3861c9ab30c4431548e391c60aa2615c2a7185618b26abc8d1126935563158629029a136a6a9c4910c0922a6454842c805700a401582a89aa30b9c3524d4f83960c5c1524d4d8d4a230268fcd1f055134be15288e38056238a06fc13d01bd28ee6978a3a9a97063c0e14d498bc20bbc2c4861e9a8f122c2764d45918e0a626a1c2991a8306cc3674d3f83661b6a69ec1b30d9934ee16a82c49a730a640d986ee9a6f06cc3854d3585ce348669082a49a6706cc51c438f871e0f241ae4c71897234cc2c181bd18e134ce2c185e30a4d28ee51d81f89a631a1c3544d2f804e00ac0fc4d2d88da042a695c2fb067134a60d98934909b0c244264d27897a1882692c5e112e9348e0e386ce9a43071c49a4d1f838e23022d2c5490b4934761ae838a9a3701240fd4047808e07ea2d6cae90b5a151a31dc16f06460ad40c582230c7534660a180de913b111c44e4d1783a20aa268ac04f0201344e24b89ac9a2307cc04481f69a1f02f405787289a1b179c4f14d0b8ff220844d1878c92e30d842f18524827704ec4b84d098a6e0da429846a78d4e002a683c3e507c618a245bc453116d08262b482089a0b271c2fe4d0383520a0c051829296f717a45bd4d018a2e2fdc206842099ff11fc25b84ec99fb067c67dc527037a07c2431c3ed09d51b9e2aa851888d331f421340c788d21ef44318479018e1b9c3d44cf784ee09945178071055703541554863818e1ea44f387b308d21ef43ad82dd10c533ce06c844b088511a623487b709221b943d587af0c0a18044a185eb0ab60a3c4ff81a5035a029c55d4cb7892202bc4ff4ab7869a125c50c44698dca1eac3d784690f7a2b340d281ad156e0a4405386391582158c2ad86a31933121465b4ab78baa250c5618ab6959b0a5414780a70172175414089430c722ade2ff8485093232a2234c4690e3a031c3d480af052a06940d6875b05ba218c3d989170f621b943d587af08f2129424e841f08460eac207840d06a232624b0c47f096e13aa4a0c59111c91a4644f851c8c6718cc34883549163157428d4469818e1ea40bd84688dcf245c3ad44698f621b9c3c78b670eb5038e2cf8960818f038c3d980c70f721a143db80bd08d20dc437287ab0f5e0a54148819f035206940d6828315861cf4566878f0c6e191c4f3847911621c740af80eb065e01ec02048b185ce1ec437386e50f5e012422c8cfd166a1efc508806702f22ada063c0e30f6602f40638bff0e79031e07187b3017a031c38e815f06521e3c17381cd139a0ab2063c469009214dc07187b305161a143db8459018e2502342c48b13cd038e2348685033e06a439e88b10f7214dc071871d009224043c740e38d0a06a439e88b10f72057c194832f04960b9c05784690a6e067c3c781cd055a07d4064802f01c522c6342875b03521cf40d681a5033e11a41b886e50f561ebc2ee8cfb0f6e2b34458871d015e057c148832f05062b0c51986370cda191c67b8041195e04d40714acd99e60c9a458c04908a61ec437382e70f1e22c40f8825f159a221c67a4cfd82c633f41974cfb8d0a) (ReplayFast.packedGroup 6 0x25b628d892f83521cda48fc4f108ca131a481ca01065101a60348dd691bb01a451d48d380d2234a46dc069188904ee034813a910f01a467b487d80d228b240ac06916852046034896c84cf01a413344e980d213a2404c06916cd1a0603486808af301a42bc43ab80d20eaa402c069159120060348a2e8ffb01a446e47d980d228923e3c069125d1ec6034891e8f3301a4508477f80d22a22131c06904c51d8e03488da84d301a4134474780d2221a393c06910f90bf603482fc80e301a403846f590721a9e28886cc8d1f297c3534619834a2aea2d6c0b713490f9648184268117022c04881f887c7144437743df8192246a1eac5110e150ebe2888a38874b13b41d784ee873f1994069420d869a263a034cdf100d101be16b860e80db0d846c94069873e1dfc1d2820d0f3237643d887c700d201bc036861316da0c743478808841b08346168762873f01a41d287c70e8e20443ec86f507c60f941ea83df05ce1c9c3d8839f08f2128c4028167065e09443b182d70c5e205417882c309e213b467f81fd0c3216b21d3c2d70c110e7e39387b10e8e20441cf8ca90c1d0e7e39387b100d21d1c40885a7074e0e7c2bb87eb85ae182a393c3df05ce0e9470387c687c30d846be43df87aa0e943e3874710220ca40a7815f02ce1c9c402845509462aaa1eac74710221ff41ea876305ae298c3d843d58ffa0e943e383df10020f841738e01102a0bbc178879913221c9c05b80690fb21bd41ea818d94fe26042eb818d0842007465786f784b22d221f0c3df10021ff453187b10f320f8405b8d0687c301a41f283e30f322ae440a83a50f8e0c9c1488e0f0baa187c2d5851887bf1ff453187b1074a1f1c70183df0ec60834193824b0dce1bda1efce11074a1f1c0348327065209641288349016e1c9c05580bf041a1f6437a83e107aa0f7c1a687eb00920e3422c880502b6196431f86371586333a708c40b14c61ec42108e0f874a1f1c03487d90dea0f541f183e505220a5419383290f3217540c68283003a09641288ab90c7218fc09688149c071ff45318e030f6138360b781249c070b9c7014e0785da380440a4de183160aca1d2c3a51bb12f461f88bd0874b381c1738069074a1ec458c8de0874b0e94703ce070f31382e16882c49c0f01a470088150d1e20246fac58318b9377e02488a89a0f377c39347479a0e1e62106c20d0e8d379e1b0843493af15744eb420d8f320834683cde712e601a25b0c3510a3129962b084990c091a3e34782a4874b0bec3cc420d8f32381c3e38811041a0b743b1420d96c21c9c4088d07102a01a410687b10b4e0e941d3839f14ca201470588750efe0a6414d8df5018212a42bb860e9c17176c03487d90dea0f841ea809f05361dfc13f80bd014e02e414787fd034233cc31b880117022e0c32c84b91bc70fc40b284ee94cb381c3e383df07c629940bd8455089e14243fe880108f2102c20f809f017a0a6c3bf4b619022341c40a85db041a1ec40708de30efe0a6c04f815d16c2201430584a301892d862f980690fb21bd45c1816119fe039442180c90b0a2d841534de3841a2fb43d8420d9c0e1f1c408806f074e0bec16882c3041a381c3e3881105f60b446f14e098972253a703c8111c0e0e9c1d2839f05ce380440a82ed06de38247014db99b720a52704c3a7074a0e7c1768ca906dd381e5e580689c07378c3b14e0187c60f94318468f83a21a3a6f9c4b9112d37961f6848b09d532a616b876296af032421d480d833e2c12034c0691bca20341ef83e50b8101a66f98069102232a41ef8de507ca20342e3824b074a0e9c1cf8d07102a2d5c1b7885b0ffa380423c860905aa279c3bf4e0187be37941f2880d1c06171a654c0691be632a43b14de3928e1a3a654c8111bc61dfc1d383a5073e37c44028d07102a38041b782d71951381604188a29c031f6437a83d504fe2e0c432887505da17cc15b8019064e0ca404b863a9bc7204416f8ca99bca1822262c2d5053501a66f980690efe131465481ad01720a52654ce01102a06141dd87d90dea378c1488ac319321f641ea8ca89bc7380440a818519320eec3ec86f507aa378c1478ac31951378e1dd87d90dea0f542ad80a71b3f069442e44c59bc61802034c7991b3e37cc4068df11bca01a41cf84c50e8e14e43f58e050ec606dc14e8ab70ffa030402680570d1e07c40cc821a9c0b09bc3b144c59bce18047008815098a125c3fe44c597f6379c2ff8601077611e440287d90dea0f5470282531c0e0bc464c84c49c0f18041dd87d90dea0f54310861f159e150c5384e0587be0f8c197814f0a0a115444787269c070f7c1f1824b065e053c2844e019bca20341ef83e307ca171c3178dff8496330a6cfcdf307c60f946cf88150c6237f6173886a9bf7122451e4d9f9be6379440683df07ca171c125876304de1d1c3ec86f507aa0cbc5fd816f02b6367a55ec2790b8d1bde37b806d00d21a3c55e81b1043137e60db82969bef0b443044df5836a1a3a6f9c7c7101a0f7c6f283e50b8e09cc3b14ddf87c20f8c6ef4de58ec620342aa83a5174237946cb4df18bb637626f7c34d0a4129960bd8a649bdb066c0ea4deb835207926f4c2ed10d5379e1d283a707c60e7c1f285ed0bce0dbc55c88149bcb17fc6f1c5e71bb1378640485110d1d377e06c84449bbb0b54468420d833a)) (q (ReplayFast.packedGroup 6 0x342639c7cd08961a143e44a9d8be62a72222c36d08892ece7248bb301b203246ce8c730f1a1c443f388130eaa20e4415868519ce26bc4108253049a115c3fc8e3d06c218fc25d843a98e72ecc06c80c91b3a31cc3a7874b10aa12e422b8ccd0e8531ce5d980d9019236746398bb301b238b47204c738f0e1e0c25c843b17560d843c084570ef52ece7248d9d17661e3438887e710261d5441c81670d0a339c71e832f06522084129824d0896115c31f882b0ff212ec09a8ccc8333066472d4bb39cba3674639874f0e8a1d0436a874b10aa059c25c84570e8635a44b88e37065221041d28587176531ce72e8d9d01c2397c22b8e41097239a463982f105de38b43bc877d0f0e1dec4b883611ad2059c2c384b50cc20e943544e2d897239a463982f101c2059c67389af1762094c59a8e4d0cca0d14068843a98e712e4716892d1ac2188c2f785f107b231cc0b38e6c9c831e0c37e87ff0fba059c67389af065238f47204e698042009421d4e639ad2393272fce6f0972397c3c087fb0df21f6c0b3832f1c6e094c7264e5f9cc639bc72f8df11c6639a4738c6850f0d39a625c8bab05ae255c17389471cb5255e1ec8345081612e44ab892d0c4617bc2f885891cd239b2737c7830d0a205a736c3d9065a0e94732824d06c21a82735c73d165e1d2a734c15b02de399a0d0c7830dfa1ffc40b88250f6a17cc4328b83149e21d43108d490341399e632865d174a199c6484e65865a0e9427782531665381e0138e0698e709546394adb95b60bc425c89ad175613b4648816f0cca2cd26f6c2a7048637b272ec44b1cba398639c86850e9139762258e5d1cbe398416b8e638eca1a143ab4e619bfa06626aecd5d0639066615681990585397e43582ed0eea1a143d94e5d88a2112c46086d7160e1ae272dc2ad058608f40ea4a0d941a0a6a72cc2df0ee1395e25c8baa9c1334344148e09103d395668b8d6c9563179c6e08ab1102d39462458a2a946b1f2c25c81cd146926664cc8328946b39442e98a350551394e3fe81f09ca307344cc892c9c9f0734024853703f2092c4cc832686e70dcc4a84e4d99ce38f47258dad0c7d35a60b28d689c97339c2ea85d305222df421b8663192139263c2883310061f7c380874d1c8f2fec722cce71c7a390e71f832f065239061298b349c7f054c0b1863e9c7b366c66c4ce78506339a71dc0bd17fd38e627683a508f6197a71bc2f1187538d664880d1013a0a42719c4b918d92c261ec8b089c5b0d146b087dc9be300840128a150df9373614180d09b931e34686878a9b7334343a94d7b8eae0ca416b82ed0ee933666dc828e98f72d0c24589a114de02a405d81a30c712d0e31f8b35049a0cb2577c49f1c592bae4148b2f0f792ae63b38b2f0eb506860b784e5034e06846e4865894df0d34537899a94d3056c2764a5d80ca04fc02780f8941b0b7c3b44a0795d6207a44ec1cd0552357c07a8e1690ab1d2c6f987488d4f36b4350861c8c77293c193887510ca02ac05f863a8ba335ec3b843e581c637343c640e38bba038c6f88a070e5e1e845a183e381b2236451f40e38d4e038c1f18a5d19b21e8c1f185d107ca29a43cd43e587c61a9c52e8a070e362ae439d8a0d01c6113c2e683e512e61e921f1c3e3039a21544c286a701c6215466c8a070e62281c2e6889d12e61cca44ec0e310aa0a2c2e8889d1203343c148485587c6038c35385df140e1cac42a8901104d288e1838a0b92f6383a42ac5950a6a215470749018bbe17344808973105124062ef85d1120229a440b49018d4e038c2ef83e3140e1cac71b83111416240422a83e487c7038c55c86a70bbe281c38a8a230e95038e07183e2807b0df44a6803c941b11441b480490a6e272c287839307822c8c26a843c81c71a9c55c85df15de283418380e3150e388419f888713221d2a506caef1c6603645048a0c95c31a646794a0d8d4e283418882e71c662bbc55c873f0e8a1d0436a874d0e7a2b8471a8748941b2bbc71980d91572283463d86ca9c672bbc55c86a70bbe17342e887cb0dfa1ffc3ee88230e9638dc17383110f6a240471987ee9203012429b8901033e219271bc5df157226c43a54e358b9a174414880bf01560c9c194863b051d38ce14882b7064e0ca41478b6b1c63025c31d4e2f928e1bfa570cae119e538b62538e2b8a1e0eaa714c441096610ac713c47909d9133606c84cd05511a9e2ed86a6910f07344434e25860e2642711c0d9088614bc1544e2182ee05c40384e1f87ce0e0248dc0d91235334629a8cd095df281c5774e1d8de21f5c3f48ce30c7d386e70887689c33181c6ca8db09c2f099c4244e158b8202442e14e1380e21f645494e118ad60eaa707c02b0fb21e620e9c02b0fb20a9415381d301aa01c231dc15b0c75381e02280709817150c6054e038f9e144445a4e01875e20b26f8c5dd0bbe20926ecc57b1ab1375e017837c9b63129c1d54d7d8716341e1ab83aa99ef15cc2b5851907560d244c14ccf839601c2654c60f094e311624f85ae97c736c42864b678b220eaa4acc44d12b12276061889c969307445934b4395721774564c74f0a221b2a55cc5d110ed2aae3e8856717c5281e0578a0695131f64316862b09b21664038469f91ca00ac34f4a3b826a03a2517c2e7065128b61138cae944b15bc3b44a11894e2cfa1f2c4a307c9) (ReplayFast.packedGroup 6 0x1dfe44b8816896b11141f480391b3a116c060829d036606dc3b584b509721b3a25ac44507d212d473b82e705da0a8c3da8d610f5912d622283e908b6030414d82d5124a27bc3fb8e5f10510fa66ce844b08a20a9c1b689bd05ce12d440d87ed0fb61be43fd83e90922188440f85f31ada1eca25ac4b50c42179c2f988371ada1ee225ac6210c4617cc1ee877f1ada1eb437287ab09691dfe31183dd13de1f9438687f7096b122c1f444459b3a12d43bf84b309721f2c06c845108891dfe25a8d9d0f9e1dfc06480d90f962b443e48457199a1f0a568cbab0f95277621a85d30c42240e4ee85288eff12d401c864391b222d231dc587182112d631d803903b236743bf8643096a032401480d91c0a0f6c25b84bd097220a441286fd0fba179c2ff8a0509ca0cbc1948d4915a20b9c481892980e61e62481c4bd07b6214a321c45108ae205c40d87fb0df21f6c40f84b90bce2814246847d1ab62d546a48e37030a15ec2c3881d0aaa228c29c816f16a6170225ac77f0c7600e46ce8d5d096a12e44148a0509ca249419444b583b203843218e05096a343441b44b581c212d46398e37194638d43328929013e0a442ea85d718222e1c21a858706c232d43fb46439cfa240c7318c7315d638dc0c28a050bce356c71a83bb08fa2e1c2c386428eff18ec01c8d9d1c8a032401480d901aa03d43bf8457102e206c25c84370ba62d5440e853904ce247436b477f83b239fc70283db097220943c186fd02ce26bc125832905ce186c67e8b3500e61dfc3b382d7126133f63ee86fd19fa3362702ce050e0a201c3f98167065e38dc1948d6918f20bbc4294e0598e6328c73484370876174c20883d90c4218746a4816705e2161c19784ef074a3812651c7ef02ce35a471b832905de328a73fce7d14b60f6c25c87830dfa1f747184e7d920639f431082ed0f5a33343da4e7d8ba617cc73dc4370f692516177808318ca25144514e3184fe0a44147801904fe0bb42f982b7149e38c41934d61837a26ea651c3a517621bf4632866119fe18742c386a8896b1b743bc877d0ef61e0c1b0816712e2161c2c48d61096a35a41d28ca292532494494489588f22252494c92912ce03e2494c929004e010c038830f11be1ae472f86ce9cef18842f987ad1cbe1ed2731c775165e1e0a72fc3611ac138b61b0837c9abb112c46c86d697532dfc414463b80723574716802901aa367422880c90c76395c412463b98e637c45d483db09721e0c72f863b0f69397e25c87670af21b3a5d4cba900e22eac6b881d50f692ea60398c731be22eac3ff8e5f104e160c5aa8ba90c4617bc2f88ca49cbf012429c8267123a1b3a716c8e3007132ee29c8cbb0972296c5b68826999f2a1c66782a2997714e431086230be632ea5d9c5d3176536e630a85269abb00e420a845b16df036447149038f7207562f98b6e82cb1c4c005890f0ee100e66ce816510721d543ea88330e22240c0ea88210896115c060829b10561fe41b080391cb220fc0b389e5135e21fc194824d190507560b287550faa20cc388890303aa20ac2058a6d107e059c4f2887f17d30ca4197822704a6320a536c48b083e027c72c829a83ab05943ea8e49106505966ce81d50f9e1f3439f890302ca1f24225845701821f2c3e1829b14da1ea416a8dc894db25c42c484b906c21ba43e280e1170610d421d8039082638b20b2cd9d03aa1f34481816516fe1f4a0b2c6e90f821f14070848b14da1f2c25c840b175613b4275841f083a07fc648816502260eb433186671712197c32e85ef1b5929b606c84511ada0aa4153836d048635720eacbe91b3a20b448181d51b7220c472f881908ae030414d829d0fe20d840c285550ed221441088c89105e29b42924e5f9b72370655188309b7328e458bc90f0ed107565f4874d1b3a1c0440189031046036415482a704860b9c5fd81d5159e064c58b883097d32fa44818dc10e92112c060874b05362cbc39e82d51b7137065f48e5f16fe1d4a5f4c9031b3a37045f48e63097210c46398e6917f638dc73b80c10536059c43f8e798ede0b4c5754e779036207c3fd8d5b140a161c246847d18d2228a731cd9d120637045f48e631ceb34344144e6381b2112c153881f05ce28144f784e506512fa65f484311ce6398c14d4e738182397636b890f0ec92fa66b68e5d08962fa47394dc19b3a397c73a84b9086203847198df1175603244928dc112ae20da73ace5f16fe39244144e7381b20aa4153824303aa39b60c982989cbf240c6f98e5e9cc70b7c16a8ab89cbf35b47248e5d9bd21ed2724c0d91c8b37f41534d6d85aa0a6c14c80f10552064c6b64b1d85522c741534d8d96fe20da11ec2c3054a08f46c64bb3937a1882481cbb312061f543e68dc99a1a1f4a481cbb31b3a240c3c28833105a200c3ef87010e9a20c42f38d491c89240e5d98d9d1b92392438887e70eaa20fc0b38491135e339c71e89029c9336e43428e5b08ae112c63980e11c8239741ee8e49100d397625c8e691c6e343425c8e630fed396e686881e9c9b199471a4e4992e21fa2639c345068e1f7425c84348c7717cc176827f0c750fa61f784ed09d61884311815b07d216246324bb39b3a03845d987770f8a1ba43ea87cd0f9e31cc3e584b91ca21f2422b87c306c225c46b4843b086a16242e98413125a04d4716c65d0cce)))) (q (q (q (ReplayFast.packedGroup 6 0x14be38287e1100e391c3c344c581a200e421880d908861a6428883830f0d03d607a84c50e9612e401c889501ea2154262c0f501a21d3c01c816706520b9c29740f5898a00e407a895715722bac5bf8a0508f210ac55882ed0f65131601c80f512ae131461c48e185a61dba07ac0d102ce00e407a8431097213b4734889718e62ec423c8e4711c103d60b383830f06036407a8e290f010e0e0b3832905ce0e0c29787ff0dfa1f74723452f81b20ab429784428f8b1fec37c87db1c8d0e0e38287e1100e391a068c03901a2200c3ef87010e9a1f343e283830f6e391c3c280c11472206447889bc870700e406887cd0f8a027c3a683830f0a030451c8819128a26b424b89bd962e20c24a2c7011006148c41180d9163a0a9c41882e70bce352456747c58e9a1c043ef880312ae208c3e287b70be60bb472387851a92188430f8a0d064e12fc26085871062094c50284990da51f163a683830f0a1da4348c2d305350e0e38087df1006391a0d3cce71c7906865fd8e4281a3068439f80d1013e2ea43e583830eee069c5504383813e03043e482f7891626b2068c1a10e7e1f043e2803905ee1ea44ab87cb01a21f241c1829d0c77067c34843838f5221e43bb40d1897217cc0708b8317563044064858716f203f4068814f1c72198a17bc1a105ee13146e442f783421cfc01c89570f96069e3bb82af0dd21f043e280e105ed06860d381a100720e0c04f80c10c76251473589bd199925163da88750f0518ee06c8c8b054d0e0e0d381a10a4600e41c18b1e834f068431d80c10a4625146788e75034e2b6a678c0d91bda0aa24a2cba919e2350c3a287410daa25126a1c63b013e06840608167137a0ca4460875705ce0b5c4a34cf18d9e059c3b382d71b960ca25d4c0d9055200ac485463b8072255c31d8ba90e962b6e3a986d50e821d1456d4ba98072255c5d48c3985360b4c73a84b902ce21fc3b74ba98072255c0d3cc731c8212e473481a70f161df456d463b8072255c31d87450e821b544a2874a8c7700e426289571c8212e47348c7302ce2ec44a241a19752068461c8d4683432ea461c8d5b01c235742918e6b034218ec666cb2f0ee930e601c80d90886036434c819b05512ea661c8039199a2ea46a14ccd81b2110c154835f131130e601c8523163a33c461c8ccd1ce61e0261cc0390a462c7461c8d5d9be633f6367890f0ecd30e601c8523163a33f442a80e10c76390258ec0d908862c7415482a706da073c0c9830f1c0e30e46a0c2d5053133c601c8cf11a81351e6a38d5b902e2cbc3d94d4796fe2baa6a0c9571a82350e3fd86f90fb6205c56d881e9a83255c5d4cdf3175133c601c8cf11a8200e46a1895715730a6c16f8ab89a8700e43ba8b2f12ae1e0a6a0c4c50f02255c67ecdf30f0533c601c8957199b0a2c3428e6f0ff61be43ed894492af0364345c0ff01fa021c3b142f78972339c71e868b199a36b44968c1105ee161c0aa8cff12ad333625c85d30bde17c472584370d46123c0ff4cbb876e18ca5e2c875018d0e0e06c8382963f059c52787af0dca1eac4a287b48707110c1b68441085610b4238838309ba050407d4895912a10aa4a2c16709720cbc71b832909de0e94420894495b7179c25c8a05091a11f46a48d5b1c6e161c451816f065e27ee04184ee937b059c1948295052217541418b87135e094c0ed8529004a0d146cd8b3492af0e9435141a782ce0ca419782531a1a203c3f2870d1b762cd40d38cf11c7919a6129863e8c7738cc1ec84b9175639a42188c730816255c17882ef15b619a4243847b13b63354733863b114519a617882531c9a2cd20d0c1a105da1ed207ac9fb112d01de25b8bc4807301dc01c8669105620cc07a878d163e115c410840b137a00e403b80f513aa1e3258fc45b124b03044ea40f580ee1f544198d9d007219a44158839163e208422b87f9120620e441084570ff20d8406480d501ea10e42eb8529037a249438981f103ee099c29d490386c2059c48183289947104c04a843896a706242944b1f80ee296e34288328cdb06c40f8825f04da01c2334c0d911b21b321f4c1cb03e101de01c83e900ee19b407886688cdb0fa422280388cd334cc14e407787d21f3438087df1006367441680390f0a111406480d901aa03d44118a5b08ae20645d584bf098202f4673887505220a5433485d5050200746a4863915a619b471f810b065e01dc08c4ad18af228e252dc8230f0a1c0c3f883610872364c2eb85830a5220bc0de826703e224960cf828e91eb15e43b4452b85ce186c29582a2918f339c14a828f017217541408d490a52211e31b86730385111646c8a3887d300e422283e9108e03c4463829c908f0fa46ce87cf0072211c3e584b911ea115c3e4840b124a26f604f8b1e924b115c3e48049097203e40a78d4691eb1f2c3e1836113b9211e6ce844b08a20a9c3e4836d0f860b9c2458bb3108d0fa6222803907d200a407888f48eff06cc36b44b59a820a721f4c445007236741f484b508ae1dfc4128925165e1ee2492c4b9103624946c6477f8072012422b8d9d07d200b43bf84b9102e26f452d82ed1976059c24582ed0be62db430f832b09e2209c2bd824b07ce0e3c2e249bd88ae205c24589bd140a20a24dec2d51a851dfe22b89bd0efe2cbc44b87b2937b249444b8e5a924b0b5446888970dad) (ReplayFast.packedGroup 6 0x42e003810b02ce0ca457580268217001c0854afb8cb218fc6748cd88217059c3cb87930dc2339c194832f1c620bc41778cff189a13c4041865d0cae19bc327810b023a047c05c8aed8766014a575c2d70eb12b6e125832694d312f45344acf82de0cb4565c08309e12b2605f8c309543234436b467f815619fa536c3dd07b6188a52dc1b10ddd28d647f877294230b5469c4703800e1c0c3cf49fb8ace0eaa462cc0505311c0e00387030f21218e25c886285931f942f38b84828b0b0c0a282c88e0728444ad89fb0e06001c3d2877301822312508c00712b627ec3818773018210b41a4875905be2efa463c3b1118d27ee003873b000e1b843c987971c8d27b62c28c650c3d275631186210be216124e4c0ab15f526ee3b5890f147d2666576876c828b051408849678ace257a4adc00712b61e4248cc1b51231256e003879b0d0a1dcc55187a510d6240e173802711cf0b5447348e9896e14741a6835111d2187c585858711c523a62f786151595239e3ac89470ddd238e28d851d06a2231e5b98564911b223428d46eb8c42188c2e985ef0be216242c18e6502b61baa381c0070e061e7a454c49f1b611c0e0038791000e1cec00387030896059c37087930f2e1e7425c8b2f0f1e391c276887f0ee611e46bc87a490ab243c00547038e06190a425c25302c60cb2381c0070f22001c39d80070dc21e4c3cb879b02ce122c44b84bd09721e74228879507de31ea375c16f0cc2319458984eb075a1072321c0070f3d14861a88a4b07761482222c07f13f50ebe28e8039869a1d82013c2ed0f1d001e00384450faa20cc0b38027039a2662013c0070faa00e4013844500521e3441981670c860124197824b075e027c14a86cd033e239a1d7c0490e26310c3b883af0d99190e41c80290f1a059c3fc836d19e620ac1b0832905ce190c04f82910d9a175c4f688de8c8700a43c6816706520d8467389af0fce1c4448180c90872175c2158291051e14a423c80b9031218e45004445804e001c22280c1053620cc3b882df05a620fc4f287be888b001c3c680070eaa11143ea4387852a0e1c14744459066204c3f3871102ce0cbc4cf8c69049a20f43b88329034e280431f847909220bac41f87bf0ade01ba1c3c51d0a360a04141801b197503461c3836c804f001c410800701a200e4419848b142220ac2058027013e107a013c007004e1e344ea80d081eb1b343df85790ee1034600387d50072009c3c688330eaa1c440b388970966256c415840b14da20fc4f28be8804f296c003c03901a2001c01380298c8600a2013c0270f9a034401c86eb004e1f3406880390f9e03d402487c306da2a8442a40f58072034401387cf0f9a284401687cb09722ae43e1870318e21f42013c00701a200e407a80270c8625942224643809226f2222c03901a203d4024836d134e00bc0038445105a20643f8882306c22aa2222c049088a12e46f9881b15721fb2222c6cf11b203bc25a40f5800e034401c80291b3a03d207fc09f133900a606080ff053a00a442540f5888a00e4068800700562844016870301ea20bc4168d330b06149c5b681bd0f6e07c4034826d0ed103d632184b901ea225c40d40f5915203d440e48a989722eac06488e28e0714e44674643805a0dc43ff86fd0fba209440b84b5013e059c24588cf0d9e108c29c8187083e13c41d683531b16209a222c36d007203444d38643105a20643f8882306c2285406484448c8700e4068836d134e00ac00387030c8612e4454881b0fe6379441a48a9954231c43fa477f84ce09ec06a876319e91c0e381882510361fcc25c834d175623340648d808e07190c25c8703112e1fb2381c77f01aa1c0a3bfcd6105511c0e13389bb037a07c40cf8b050efd190e40b87ef069a14740cf8c95134114ae15480ef11510ebe0e3866c800f190c1d786430f0a001c41887cd0e0603440ec8039030a2a8c40c852b118e0354474855d105d14ae41687010fbe200c3f8836d0a5633cc41140078c861e1441687cd0e061c043ef880301a2076401c80071032289c411852b0fe2231c06a88e9105e2db43db8769074e23d616b85730ad6182c24f83aa918f012407f809f147221d447a452b99ce0d8455c88c7097e14ac017837d06fe0eb400e85250a52161c4e4452b95720d8429580c90872364c2eb861b052230dc194452b8a56259c0804a2781b22364570400799ce02f44f38291052a125424185d50bae0a046a48421003a190400386a90cf2161c0e1852691eb23d43db48c5918a2812321c0d10072289c32186eb942228d2321c0d10f9e2dbc3e584b915721f0c37586430192035421b88e90ba62d543e84ab986c22512474c04911d12ac629c8788944f0344015816706520b9c51348e98a72099c4744aa186c212e44a24a1181b2269c506c8d90d3127762ea828e937b0304454494596ae277244ac35f18e921564d387ca8d1f0b5c3ab40f58b063052068c0d101ea3674416452f893e2842262c60f1492251c253868e870704d421b40f581ea034470140f581ea034456440f581ea034401c8383018214bc2628e231c120324722452f8a5e21547118cfd1caa12e459780c9129e1eca42acde90f7114be6ce881b163a225c25c8824898b363440d4383898a034401c852f070623040b38a2f1b9d0e0e1c184b91cd231cc0b38bb11c8d)) (q (ReplayFast.packedGroup 6 0x362e2b783a6951f1c6447f871682af055c547495b864e0ca412c825112b5361e33a81c29b0330b43b64d7b8e6e0b5c1d38d5d0ad6182c6b6c49d16e91a3e16a868e9ac3236c3b04d5d894a31da6adc5731645351e16a86090c16314c2b38d43893a0eaa69fc49d165509260ab8248838b0af40e24d398b560c9a699c3430a3133f601d81e699e300745614bd796b629fc5eb8980936709546c381e9038200d401d89b299d302d414c4ccd96c60a62662ca3f036a1daa20dc41b052932ce5b1876c977314e41338047039607ca023c53904ce011c038477f894a181a0ddc459009214e41ff89090efe06ea083c5f30816187c31085190afe12fc1a8835317720a1c08382b6928b00b445c467786c2102c2ec8cb30a52352414086670cee070a30ac615128932ce20589450bb228542608dcc995f11643a380fd020603547034b73996623321c4c5f30a462834016870f0fee1ef422c8049117220ec2c189750c4606f42598389020605e4034438988b201243878415013e271c467893508f206cc1c48e531a41283606c8a0d16e52f96291800f005a2f9447f876108b2012445c8c8b96161db263dc49506a210725f2c523005a1fdc22c804911722c2c41d4b8b810601ec1bf4b73889e269a5abc0ff16ad185630a852481ff203407f829c96af20a447f8766917314e445c4b51868a14925a1c40b1bcd2c7e2408600961f2ae41b0861b1b252a3638e8a8d0e652b3e16a8c3893ab23845f287bc92a702d414e467d92a61c7205ac0b5021706dc69f40b5816a1cda007c61306421054085800f0f0a19f44ea8768951f05a432c49d585be370233ec00f1472003c3b48613064210540858af30f09003e1908613000e1054085800f16fe1e2c33e82ed0eea1a3c17382ed0eea01de3ab89471181003e4358b7f001e184c190800705da0b9c0cf89d500ee1cf43de8a6991fe1d6a03bcd4100ee1d4a4eac2ed05ce067c4ea87bd11761d6a4eac19f1a821ccc4ea8bef0f4927560b680e903c20cba470c2d511c1254e169871691d31d4c173807691272d7c14c46eb8042368a007c6130642105400746cb8d4a1b6a05ac1b50d9500ce05a80328cfb21cc38c40779a421e92007c00700ee19f458f848b02da2f04007467d800e01dc4398b1e87330ec42784077800e01dc1cc867c84030b54100420f951e0f3c1e18241041d19f63b482df018a0a6a100c201058510662e9842087330e6420c439f9abe099c0f84399891605b45e0800f0651080614c802b1089003e0b684f1001e020c197400f82da13b425c84f1176236d453382ef05e20bb459a80630cb2199433e80d3134a03a41978cc5001e214c1cf81df07320eb4100841d0bae0642007c16d133e003a1cfc6610d62214c01d83f480ef1064085878502da35ec0858785083205b403b839f0efa1de436e86eb0f1231ac5c5889305ce0bb41788775058607f400784790c1e15544a98b56801f0bc40b68c6b09da13c46da89a909720fc459a866501a603a4072800f0c89224e196825916a11bae085878508320e7c0b685a70162122c45f80eb002619321cfc41902161e140b6877d0dba02c4245815d1be603946da8a69073e2d0a20cc00702161c6439684190e2a21ac176871d05aa224a20cc00702161c644a484188d430b0c0ce86fe883323a4003872d0832122c04f8b4d0da21c8439285f90846107c2e9861f14de1bac1a8851b181e150c35048e9800e042c38c88e905ce0bb438e82d513aa0a7a546c2d513ab0b0c0ca86fe91d3001c39686d10e421c942fc8b0515e21bae47486ea8833042c003872d0e3225245878c4d0831252617382ed0e3a139e16a8d3b0c12182c62984730a9a0eaa20cc6d10e422b3c20c8b4d083e108c2e9835116e510665678a690da21c8420c8b4f083a0d444ea84b716021614273420d845e149a085c949041a042c0d4873f0f220b9c5464c718ae62cfa631c48b1381252608587c90f9a122c08580070f9229f438f420d8216001c3e68c630f921c7c05b86e90f8231c4148894909ca06a41064c71800e1c7c05b89be8c9b108c27880eb00fa2ef41bc83f500821934358420d81ca08340754c638216001c38f87cd18c61f225b9c61f16e61882631c0b70dd21f0453e82930baa175c1408283129224b44c784bd09ca273c072801312a930e66908752806700cc07544e784a2139a55fcabf0ec930de34a8354977f182c6298bbe982b06a43a64be98ad6082c10c4bbf94be12a25d4c35108452e2e24383eb09e12d46635832d13da12f45a84b73897a16125abcc65114616142a34b1f96fe1cca085c00702161cb440187df0e02206405b8291052a175c4c7801d1586057c194832f01d601ec59a464781d6318c196410b800e042c2d68e370d0a1ca43fd816d10e60cbc1778647015e0a440758281163b01ec0088cae8c8f05b4147829519620a0414180b3166a18dc03d84450cc62e2c074420d8bae0a04141820d131e0d4c31b86470cc6010402e8b8b19a92c5e2f884b70c4116b61a383430fb6263c390410b80421be42d686d0800f001c08587a6962702642ec4aeb833e277a334c32f034e19a24adc15315f507260d881c903e9190e2b689fa8217190c0038791000e042c68687a48217042c4ad870315d600a2085c00702161dca575c10b12b61c0c003844b0ee61e745088b2f0f1d) (ReplayFast.packedGroup 6 0xbc417782ed0eea03ec2ed80b71672038420a85ad14fe04840c6401781f6057c00b8328825f04bc04d86ea802f03ec05885db173a057c5e08c6b05e2005c0c68291024317545c3401780fa1df417882e701f6057c5e08c6b016228d419782590cb21a3c32882c5020a005c090407d80fa03ec5e28a35065b2d140ccca690e7901f603e8a3505aa176c07d800f178a038420a8db1019235ec50489370eb1033e4688a1280fb03ec0588a35033201f447f8d790ed611e44e38b0a80fb033c21880fb0bb636c406480b1173a057c0758bc118d6003c2708a3505ce0bc469d8105054e1e5c3d08583024216d403e83be82430bc42ed80fb01622e740af8bc118d6003c27082590241066607d8db1019202c45ce815f178231ac51a82d5178a1cec3a2874f0b060664173832d1616188c5c88ba6819f03ec0588a35019e23fc6bc876708f226b2067c0fb1b622f143a580cf0bb603ec0588b9d02be2f046358a3505aa2f142d386130e8a1d2c3a789ad0b0611e43078ba30aaa2d546ea8259174d2f1659680fa946b169c0abc5db02ad03ee2ed80fa820f381c1c640fb820e169c07d81570f2e0c9c12a873b0eb228d408385a701f61e4c370895a9423081c0a242bd94221dca083ccf10b4e0af407d8327020e256605e8bc4820f29b42d38157001e365c47f87750be6187c3108dbf0b5612cc4e286dd0ef6041c4ac87829b2f1d6c5b6876b0a221b6a678c5a7057a03ec19385a702ae169c12a873d0e6e2ecc5318dc4976702d445d48cf8092233a4e5c537139527b653689ec87730d0c1dc48cf8052233a1cfc02b073d231e2e78bb287af0f5c4634a5d82922972034c02b00d1049e0ec81268cdb17346dc4009801219b25f1c4a117c5272e22889ca97d30b5c5f44b438bca2d0a584c02516112466169891897fb0b6c4684bbd85b237e25d2c56f1b2d2d861e5835888df0d0c28e42bd82ae03ec15e8bbd001e105453683270652092c12c8251029e054c237828b017a235414a8291033e1754585861f0b562d8416b8931174a2ff4382830f039a01c4648c04303e12e96699895a96c31b643af8afa88df0764347846f0eae2d84252849d174a2caa5b0c60f0dba1de453685550ae615ac595846316c227b2643c55f16c12ef60ab8a6d064e2e7c12a874108de256c6e242bd97961c54193832904b209440a98717057a23fc38c4ba5841605124a4c0ab11cf0a0c14840fb85da055c07d878f11ce28443b98cd90dc21e4c3cb82f105de2bea473c6e10f261e5c176878f05ce1cec72388e70ee503ee07d894905ce2e944c88bfd19b20b9c4d880bd052217545c3828103b20bbc59a8675038602f45de83b9119a25d44124bbd868a14a46cc4ba5817a0a442ea8b87173e33645464b9f803e008c36a825503cd2a3605e829505e20bbc0d4874115f5252666c82f105de0af636887250e422bea07dc2ed02ae03ec15e8a690ee90af617682e7057a26444d886650f061e1c66c877d0dba0bc4177800f09c22a341918948951b195c3558583190e16cc2da83b107e5252636e82f105de1df432c865105ce2a1c007875705ae24c41628105002e027c6578b0f0ef5005e20588cd174a046400b80528ccb0764237c5f91b450af6546871881f70bb40ab80fb15ba1dd207dc2e702ae08046e2897d05ce11bc100877d0dba0bc41778b350cea199432482010e721b743bc800f065e053c3ab82d701f60af4205877d0dba1de44d68ba509062d2c45140fb858a041439c877d0dba1de42708783089e03640cc8523038a00bc07d809f02410af605d80a9022e324431c8a4b142a0af41ba803e88df252438c43bf8cba1adc5d38b9f0c3a11bc2c28495177a046c1df85b68243197435b8ba7173e18742378585092a0484211446f881a120c2374a8d8bf22a346a04cd984b225f60b1832e8d83012416b8931058a1d1c67a811100e225f423a86c087733364678829082430ee40904ba78ba62e9a0c6c0b703192e9e5d28c6482af055c551883b07122e9c4374db182be02c40724ba785ce2e9c3d24ba382be02c45d180e4974f26c46fa883687132a8c41d815707121e2c386880f174e1f944ad438995461e940ab8aa310761ccc5d3800f15ee28346d8861f105218541b083889b631c3c2c18965106d2e9e39987e50e1a076417382ed0f7a1e944c88829136220dc6d8878b0b060bbc05e8ba69b6307646d1c8e119d1367612f80709b3326c43f04ba788160a4414a82810506149c0e18ba70841364e0ec8952865b05a412c832c9b1b032450a4d398bce187c69c85fe8cfb19f438c4bfd8da226446f84799950e1e620abc15715462d063a983778e1a203c3f28e4682af2a8c3a9883b165a2a8c3a9883b02ae1ccc5e582550e1a0b9c17782f10f4a0a9c152832f019203640de882903ce2eac50a80790c360ddc58449b3968203a22f8c9d1053d055e6c68bfd001e13843a9870d0fca203c41d82550b062e344ba8b4b0b6a16cc0e081bf0762364c2f886a30cbe2fdc31c815717f226ca6c9c3b116162d5417889b30a2e2fdc206846508392ff62f38c810ea21c2440587e31a92179c2ff8a0516b62dec2b1848117f936366c687a519021e8a6c6c5230a7a003c551875310761ccc3c582550b0625d45b685b5037a1ef41f388e11b1a26144144d8d98ea0d7c2058c890fee11641c583491b31))) (q (q (ReplayFast.packedGroup 6 0xb540af80b106520b9c69d8105189a0472019c2d5002e232c384880b0ea22d6c5fd815f01620ca401982e705e234ec32c81050ca2046408e83bd00a506ee46587ba831b063428e8cc70a31048605e83b90c4903fe090872901fe18540dd81db0e921d941c4879b0e921fec37c87db0f02256c40e85db064e0ca40a7816302a6235442982250452187c31185d50be619b414880c71036027c1df438985be2a820edc7db0df21fec40f81db0f020ca45668a05022e27c20edc765071220743a484190f3628340ed44198a72241a0edc389103a179c3ed87fb0bfe28142aa85630ab612140ed86a88713176c69c41db8cf6176c30f857b102e1d243f68cd11036076c61687b283b735244678c9f050a070a0ddc1210fb61be43fd80ff1c8e1e043b281bb103e0b7c5e581da86ef0eb428c41db919620720ddc84b0bce17fc5bd832917f632642b18153114506863c383690f050486090861518d6005c3d186110eb2316c3b9418d89022d92090c18d024203fc30a83770342005c2ed80bd188e0a441938329129233ac0d685d502c6054c33b861f045238720d0c1a103b61ce436f838903761dea1c4c32706520d3436e8a6d0bb6005c0a7816302a61b043c1844f01b2214c07e8229013e106430f41db802e076c33b886683b72ecc3558a0d0e6d068600b83890cee1b7453684e10bb61dec19381db049a0d344258017065206840a986890d820d9c1bd837d0cae07841d88dee8d830d344ce81171495076e0ec85230a7e076a1c4c0170cee0e24433834d0d821b6436486ab086203645368329029e068434483671bae0402364c44f0d551b0640688ba8d570d345b987668713005c1c4867787fe116419383290496053c491850b093a12cc311857b12ce171a1c4c52303b2176c29f8867064e076e12589c5160a15540ed8aa70b850dde07f80170242063453683770f120e2400b87510f121c2453680bd064e0ca4567829102c6054c72785d50d5620d21c4c7090fc6391a1bbc01713310636090818d0e321c9430a418d802e1cc462d87168243063430a812112b20ddc3648aa315ed04862ed8389024202f46758aa30fee1c3c40787e50e1a116472387530cee14e446d412182420dde551878a8243176c1c481210d922a8c3878753106e14d444e88db136103fe07f82e706ee1e6c39482ed0f6608043c087db0df21fec17782f10c2a1b0440e87c50fb61be43fd87290fda391c3a4899115f626c440b816310360cbc1b08b8a8d83336457d40ff86ee185407f89030ee6184600b87a3017a33ac3ca83ff0f261b843cb8e470e7614e4484875881ff0ddc17682e70c2a2d0407f8b0f0c2a0b9c1768377168203fc379801705ce184405e86c10cee0a540d4892f05ae15bc5248d5d1ada1832360c4590fc61c244058e470ea21db454386c08c230b9c17680ff002e18443c446f385ce0bbc1788615159e2f9405e8ceb052a1fa43eb86f10de606a457d89290e852f9617386118eae1a3c3088d5d149234fa308c7570d1e1842567c017159e33b43c440ff84022f9407f8201002e1eec54389910c260ffc22c8c0b08f2129424e89ad06de027c2b38caf00d6164c26f85c70a16092c6774c0b802e08043dd890d0eb503fe07f87ac9683005c1bb82ed0c2a1c743988d470e321c9668780170e6233ac39183ff0e4a1c843688e470e2a14e4484871686ef0ddc30ac5db0c260c84003800f0e510486364812086ef302c1bb861505ce2d043cd881f0f02179c2ff855d103a1f1633b87c50e912d0663585db07120b9c551878b0cee2d02587c0c70ee9106e0d4841b184d241e02489068c2b0634394437799e2302c17385db06ee1ca43fd86f90fb61fb43c08e470e9226444d88817161e206a1bbcc0b031a0b9c55187f70f160ddc3a98991136220a430a88369a970a3428e4b958e820d0c6134b87970e197c5ca86a69817302c678c79b18d72a8c3d24c0b85da302c3d9876518270b4c609829898170bb417386c90242302c3dc89b10e79302e5518da297cb1c744c887b4978b0b4c4a34bb79152182a0a2c3a90aa605125d3c197147d2e8e6838426972312cc71346d38ac61b4a501ca0301c92d8601b837e96af37743854acf8fda005c3fa4a6998a618243058567093e2caa51ac185140a0eec2328c0a8d572c2c6a488528caf195c35583f6928b00ac4a24a09837a34924f8c1a5035a27c2222c44510a527c6148818516f632641418aba928b228400549378ac632921acc2510491086e5b083590792086a471c25312f9236e187830d04ce1d1c038804313e2040233bc459009226444d889448c2b0d8407186150ced233e15a8c9f1a92352a1eac3d5106921f646d860e877f22740e6887d008601a2090caa3101e1c343f285db002e0efc3de82ed0be62e5c42583290342054c03186c702420a141438b8d0c711b262ed8389001e063436488e30a46176c2f38753141a00b441488cf0fee0d8430a48cf88b214e446748e3926e2a8c3a987bd05da238a49bcaa30ea6238c1738acf1aad238e2ed800f141a2d5c5f248d1804a008c29446c98d9217cc2f383bf0f791b262ed8017170e22243f2870d03422e341df87bd05da2de430f86390b0e2edc0d1840d11c50efe3b788e116ba0a620c6caa30e65048630f858b0a8a252a07dc67b0d9101f62b18518802f03ec437801700fa) (ReplayFast.packedGroup 6 0x2bc4378291065e0bc41778281052a2c740754a0d85de0bc440387e10e0a02bc0af8afb124f249c07548e78f8a32c21accb3506520d6419340a38146239a4fdc0490a6e07da1e5c3cb06b927e60718a9c92970d0419c817705f9013e027880102020354134833e8a8b05dc1a044138bb22dac15bc413082230746b1807c812f08b400c894b056e187c2a2818b012e2b9a4becc9b193229944518c9d12f90b1e32b82c693e3038c2ef878293bf273c3ae49dd8b2a35624e7c56b18e1269665d851c8c2f185c2ec4993833e277c3ae496b8bd2156c2fe496785861bcc315495f85da10ee2f385db13de187c19381850b5628d217ac4b9087504ce17a82b7026618824acc96b18922a7a49bc2dd0e2d24a664c83270652054c64e490b8aba241a116c2f3056a08b430f490793ba17fa346c61d0c46089c632465d838e002217cc16d09da04e45d88bc10cba1a3430085ed05f1240e0b68491140a2fd41138bc113ca325c2788bb10272020c4bb48f9814203aa470c5db080a2f9c28548db8bce238c64c89370bfd23561ca838d0a6600b23bec77d09b5088e2f682b5181a0c9c1118852919f05e47108006915704ac51d41958192065244ec3b50a31219e1ee8dab0b19204e0ce865705950ee61dc8ac48e1f0b5c387480f85ae0e9c305849f17412036188879a901734446ce81f28fff31f44c147fb8d4617ac65a47c5835a338a3d7cba112be159c3b6477d875214520b2c165107d089611283268117165429a826701161722389c4031315005e0af80168b3f01c43ec859f0c55005e00b83288e1f0c443bf4487890e2ea237ec27f0f1d19162a583aa895304fc18d43db81c61dca1c4c0b719d504be0d18636819f11e44a1405f86220a9200bc01700be033c218871301c21e9c4858b26819f017c00b80cf0f1a204c388815f0951033e00b805f019e20cc20a82e7071220fc38787bf02da0f6c09786fd0eaa26c44c980b10c891bf64cf8d851079191617582e902da017c00b87e710261c4419789a501d601ec33086eb18022de2097c01700be10541738389107e033c38787bf05d220cc0b688130c0e11e4058812f01d5033e02f8017071220fc173815f07b6191472c80cf0c16314c3aa849d0b5e267c2b3883c8c8b017c00b8389107e3964304412f8162057c6d8811d024601d409743db802e1e9c02fc15f0c8a0f6c02f46df8ada0eaa1edc0e30dbe12a41ec83db0cd919160af877d0ffe1bf4322477d8efa017c5e08bb109511e5e2fa85d88efb0b9c47c88030e02191602f84a9816e005c148832f04fe089c3648cf9139d0bde05882f68333182c5c8862c832b027c072405f80be102c0cc84a9032a2c843c2419580be0664254877d05ce2a7c316862b096619140ca87888c8b177c20580b10706057c37b866d111e089c07588cd06ea004c4cf8644832b16440ca8b2a8eff18ac3058a9118a618242a483aa8e1f0b545df46f38aa209042d044a989520b9c21880e1185512a6173862d096612a444b879e89530b9c3158a9f0de5066602f87af0bbe102c173862d09662fbc21b405f85ce038402f8c2b0f3906562b6877e80bf06640ca805f05ce23e438787848303103420f405f82be0b9c3cb8d2f11f20abc1c48415064203840c0805f08f212a416f862d096613b43b444a9882a23e46298a9109511e5e47c879f02da18b424584b309d91bce3ac82df18a618242a48b2283330654157819909c20e243d282e7082a0c840708d21030212ac02f4199871220a417388f9106106560ca87830eea0b9c1c4878b0c5a13543478c530c1229ec59541958de60e2417381950f7a1ed447c87b702da267c0cc419587120b9c07087c5032a20a469d8d19054d0656173879707120b9c47082c3032a0a623f4c9b10b411f163ce87af05ce1e5a3d7c3890f491d16617876e8de70b9c1c487450f8a1bcc41d8789104e1eec3cbc2d5058618b43158c5309aa15441d546f387120b9c3f486f30e1e1eda379c0b10de506560ca89348de70b9c00b8a870f2e1df436e878502da2a24039832f044e1bca3cbc38905ce10543cb87af05ce005c1c48c39101e1c340b68bd302b225dc113832e8f8b1e8c17383890f8a1fa641487830f6a0b543058c530c12297c4fd47c585ce0e243a2878f07120b9c20a87a50ee61ebe16a862d0c16314c26a84a88f2f20c416a862d0c56314c26a8b668e8b23e44148783104e351c3da4725837a327a387c62d0966225a379c6c912ed1b7e2188df08d9304ac5ec46ab892e27fa1dfc7ff077d19de0588d128cdb177c636465788ea22aa30ac947147118464a38a130ddd0efe3ee86fd11450ef611985b2877327e431543899112174c61441db820a2dec09088a28377158c3024121892604661a88a18820b17ac58f403390a609743768d30802f005c0af8aa31b620ca406482e7054e1e9200bc01702be36c419480c905ce0a9c0134017820a00cc0ec801702be02c4194832f178203ac17882ef00f60974429868302421df2019c017006606ec08c815f01622d141948bc1173a1dd43d78bd70e7906ee5a2875a82330b7c5a281ba80670464019815f01620ca41978bc101d601ec0ed87390e8a2a320edc0b102be03ac19781e113021d5a08cc2d70066057c0588329065e2f04075807b1196005c4058a8d0f1100ce2ed800f002e00cc6a3876c820b)) (q (ReplayFast.packedGroup 6 0x29940d386a28e4f076c3c3872f0e4e175457c47278e4e20dc0ed87870e5e201c3f08705146a2906057855b0ac6028c1488295050206b442e89ff890a27fa51ac7270bfe20da393c7270fd704cc41684a30ed628d43f587b8946b076c3c38bed0e5d1c9e393881a94171cbc00b87cf03b61e1c05b89bf08f22ab43be87b8937704cc41682dd10c635744dd486d90da20e2393c72f002e1f3c393826b0ed51c9e39780170f9e04cc41681db0f0e1c1c55687a10f720bec6b88727067d26ee6a1860a92c320243b548b78092036451088d71c41056616e880512623882099c15908f2076c3c3813313ce206a15ac28f033317cc04b413383321f3c0b38133106a076c3c382b50e5e056423c88070fc21c144ad8e0d135e089c45b8afb104a12ec2764199833220dc0ac849f094e0eac431876a90fb0fc412b85b690c70b746bf42b5856a1f3c0ed8a350f0d0ad60ac82b5106e218c40d84a7093e0eac0ed8787015e0a4413f87a10f720b446fb82fb0a99218e0ed8e708b4b11e44f3415983b61e1c0ac86851035111631f8a41114505662d28199106e076c3c384450e5e02bc5f687b902b21f3c4dd82d10c1e33dc3b544458b4a1114412887d08ae282c3f9415587da258443184b9091e13bc6b481550b0a1a342da4a0b8e0a1f8440381db0f0e04cc41a8a8d0f9e06645058836951b059c4d78e0d18f2094425d8afa90fb076c3c38133106a16940cc8837100e1f84382842918c20d2443e87cf02ce339c28e88410f8a2dc428c487d8ed60b7443e49bb8aaa26ec3074a878aba354a191c251064626a463c847d0272228a312c0bf0c4a007414a4a418f8a2d3a516c7c50d4528862288a20941b0d0419d827105f9282e30589bb85ba1daa2d2c1db0f0e16943dc827f1107027c14845a58b4a1daa3bec2d10c151c4e17d82c28b4b1fac41b8199892204cc523883482b3076c3c38161026620d440387e10e0a0cbc4378a130dee09440ac89768267076c3c381330e9e06a40cc88650f7106660cc87cf0b4a0b3c3b545a58b4a06643e7870704d20bfc19d813d054e1e822d2c1990f9e34ac3d04373893e1eba099c7a102661cbc0cc87cf04f2076c3c38cb7106e2fb41d287b8856b076c65b8786845b100c03385390b921694389413383321f3c1b9830710720bec3dc85f303b61e1c13f8707100201cc17385a701c6201c38282b5045a04cc57a861e86e706643e78a0b10720dcc0cc87cf04f2012429c8a4086e71fcc0cc87cf04f2076c3c385a701c6201c3f0870507c620943be87b906e6179c41b83a585a234aa1b9c4b91ad224b46088dad0d8a055409a84ef10820e9417a83730d4d1df60cc87cf13ca20dc4f4876a888b112c215419983b61e1c19084e101c6066430980070e5e2834439419983b61e1c40387e10e0a20e40cc872f015e21120ccc1db0f0e169c40387e10e0a26bc0b3886b05ce089c0cc87b905d619a431684b3088906660ed8787135e21ac17381670fc21c143be874f034e28043b58491106e0b5c0cc477d8f420b9c2708e0f07c60194352877d0c5921161488281052a05b407280eb06520cbc09a807b002228b20edc1db0f411a3e38388828c8f21144bc432b86820cec18288d283b72a7454689bb0f9e20dc195881b002e1cbc34784970c8e0c444c88825135a027c0ed829c8c8f20dc543864705c52a1e3e7829903b735ac0ed4647906e1f3c32381db83b61d3a323c7cf0656206c00b872f0d1e383c03280430cba28fa195c7cf065620dc0ed874f1ad60a7404f80c1147e1cbc0e3815f0c8d0cae195882d09462a1c3054aa192b20eaa347c8390f9e1a3c40d8947802e03fa347c7cf1542027c0608a3f0e5e057c34781b3038e191e39780e501920a8c17386468d1f1f3c55080c10e5e28fc195882d05161d3c0af883903b620dc5a287b90ed61a3c4a3857d05ce2b8c41a432b8f9e138419586130bb6001c3978aa7120620da553c32b0bb61f3c2708613001e206c003872f168a1dac3dc82df0fd6127c5088a3e865720e44dd87cf106e0cac481872e9543331414e432b906e1f3c0ed874f1ad61f3c41b816703b61d3c51f86a514da0b9c125832a9207240c4354a9f83b620da54ecba705312a3616c876a950f0b7c3b54a7b82ce267a536c1c714bf324470748b78f9e09543a783e30f4121b66408834877b20e400385e7094620da0edc76b14be059c0b18153105a076c40d83bd04aa22da1deca5f02be1cbc0b1815303b6206c0b3882d1476030464c8b7b100e1f84382832710da126445b88a30aba0ef20edcc9916f6201c3f08705092e23c40ed86050f7209342b186a3064e069c117878703c60b4c5724a5f99322dec40387e10e0a297c40d84970c0a158c354865511c60cbc1948b8d044e014c4518131023d297e4cf8c9916f6201c3f0870514be20b424889e50c0a1ee42b186a30652069c48187870e5e0b4c4da486d8c0217b443687b894bf1dac45bc8351476238c64c88b70f720b4c5798a3e90db0b4c383886c916f2dec40387e10e0a17b45cb85ff0ac6228c5cc82eb116e1cba51dc7871ba60a3c14a8c271286027c65048b783b211542f688790f0e03043f085ff0876155441c8329064e18040a7824b08f22f8c45b8c21075614fc2c885c2946b201c3f08705015e057c509886f05220cbc364827f044e33e40754a1382be) (q (ReplayFast.packedGroup 6 0x2f440c476b8a1e14d43b548cf9c7620623b5c62b0c52170c70a814d0f8e08e43ec831a81e703cc40c80b7052a30543cf80f3103202dc418829104fe1edc290c2d1046b0bec161897f005634ac09dc235027503ce418872d11f61d34467882f01e620d43cf876b060a0354151890511e620ca079c79f12461edc13f8819017a233c417832101e60cfc173830710662c6429040f39072235c0e580f303e2067c14948cf8f3e09e4467892989d20ce4181883892470b4442d492190020cfa47dc1a9064223ec40c827f017a0a4a47dc72d0f6e1f34418879f02b21da2479c0e30b062212290c521039a1e7a290c0e30f9a1e7c40c87010fbe16543b5807300860aa46b981f1019203643db819f10462e045a7852114e2253a470c07300e11f860e687e091bb035403848d380e6383a467c2dd0ed1232e16e8863176d039e06680e6811b0cec11b813d011a01c245cc88710b605c4340432b84d627da0cec19d065620ec41e855503090cae2a5832b0c1515d6308876c8657129c24f8b46833b1f443dd8575033a29ca015c02b065522de01588b682b300ac0ac488780562832323c02b0c8d21b601588ce90ab00ac42a485b8056252a045c02b0115202e015880a8b3f00ac2cf40478056011a428c02b17711e8601587a08ed700ac3b548498056384a41cc02b1c411c9e0158726906f00ac544468f80561a3a41ac02b11a504ee015813a902b00ac40a459580561652133c02b04cd13a601584e8901300ac404468180561a02402c02b1009200601588008ffb00ac3fe47d980561f623e3c02b0f8d1ec601587b084c700ac1314269805609a217ec02b05f901c60158070833b067438545758fa21eec16882cf0ae920b66598298904b2e340ed8db510b9206e2ae881c902300844aa412d897a04b42764807815e310230ccb7b0146250c3008605051e04342f58618801700ac00545238b320c24317422d8a4608b2379c5230de5013e4ee804e8fe738ac02747eb8a46259a3f0c9fb009d1f3e2918b288117022c027459f8b3e013a0e4c1c9009d034629180d0847b148c11e47b995de013a3d0c965009d1e1e68b804e8ed7221c027474f9692013a0e9c1d3009d1d1e4d8804e8e5f334402747279c2e013a383ca6b009d1c164b1804e8dc7272c027468f91ba013a32bc939009d1686684804e8477148c11d459b91f6013a2cbccd7009d1656408804e8afb23cc02741d183a2013a1b4c369009d14fe2cb804e8a5b14b4027453d8b36013a288c511009d07360e6804e8a6b14d402745378a6e013a29dc5230a7d14ce299804e8a63148c2d041d78a46075a28ac531009d143e2ca804e8903148c28a441b8a1e013a016c5230059104e291853c87f7148c29d436d8a460db21f1c849009d0f262918850877b0f241e6842685cb159c30341db89020602099c489143104360598c30805700ac3714097833e2c52027c133105a025c3e7804f0afa05ec38389610f41013e0868133105a15f404b87cf02f61c1c0ed883505ca25a44918405077a013c3d043bd83b620d42be8133105a025c3e7817b05ca04344b484050e0e09e4393833e85cb04cc416857d012e1f3c0bd81db106a11e441b8a0511de20e43dc876b04e6295a0edc7a1106e0b940ed85a7026620b42be80970f9e05ec559886c85cb1e84032857d012e1f3c3838801141d076e04b87cf0e0e1a043b5410d8ed6043441b809713761f3a086c1db0f0e15f4099882d08aa206c227820b1049025e04b883703b61cbc3f582e50fe6025c41b810d0f7217b40ed878704fe15f407188070e0a1e842ff83e30ab6209443281a508250b962be8133105a1cbc22a8097106e04343dc85ed05ca01243d08a27005a22e44b9883485cb1cbc0ed809714750b1e14785d508361802086c7a10642025c0ed810d05ca15f43a78097153d082e24b8a2a821b1dac04b88370afa04cc41687e10e0e043434782e70e5e115425088cb0f8e05e41fd850c821b15f4099882d0e5e115432b88350e8e0b1c1de820b021a126c0bc850c877b15f4099882d08aa0c840ed878701c61c1c173814d04c625640bc850d09360eac5288839077a2382163c7470e5e15f4099882d08aa195c41a8097106e1f84383840512520436099882d0e0e082c0868475124201c2105c3ab04160b1a3a3c72f0afa04cc41684550cae20d404b883703b61e1c19080e310b61d1c2838479093618041d58daf07791d1e2be8133105a1c1c54d874690b704cc416857d08aa216c4acc097106e1f84383892985ce1f1c465c43b1071216e0bc895c8e5f025c41b81db0f0e29dc40d4657812e20dc2be8133105a201c3f087070e0a1e84532893112521d1c17382c514920eac32b849b0a0d025e2be80e1026620b404b876b05ae216c07f883918a6232c3978e11074d216e04b876b05ae04cc61f882c8e9f1d3c2bc8a3e812f025c3dc472f8752256204bc097107204cc416876b10b61cbc2b5857315411cbe099882d03b61cbc3c3485b826620b43b581db0f0e15bc397c85b14c6206a04bc1db0f0e0bb42f9827f01c61f843828875012e2192393c8010f4115f6397857d1036076c3c380b70e4e1aac41b47278afa282c40d457d83b61c9c2be8a3b906e1fae51d874e8afb1d3c099882d0fd620d42be876a8fd72a743f58836953b076c3c388070fc21c1451acc9b1932) (ReplayFast.packedGroup 6 0x133c5454785894610aa3b4c60b18a61d3624e83aa8e5b129424e87f28e07128c305470180e209a429f85c88da711640bd850c8d2315744ae46198bc22ae22f1c023108d022e032808a8a9b114c2a6450b8bca379a17ac5e305e90ee618883b889c3019c436445b89c2116a230c4e108c1060e2708182895b1384256445f89c2117a26ec4e109b9136e27084da8957138425540078a16001a282c505000d142628480068a0f141c00345038a06001a286c50d000d05e60bc800682fb05f4003417382e6001a0bac175000d13262648006893b1274003449b8936001a0bdc17b000d111e2238006889f113c003444d889a001a22cc459000d13e627c800689ff13fc00344fd89fa001a280c501000d1016202800689f713ec00344018802001a1ffc3ff000d13de27b800689eb13d400344d189a2001a269c4d3000d132e2658006899f133c00343f987f2001a250c4a1000d1296252800689e713cc003445588aa001a251c4a3000d114e22980068c2b09542da43dd85a209e442d43d985fa0b0a19bc03b06fd0c8e1ec83dd0a4902ce706847d091a05b45d88bc1065e21cc42287fb064632740598649008222aa195c77105ae0e9c076cc530c1615ac62240cf8a26002a008c0a301c6201c5f680af02c20a4407582950baa0a0400880cf102212e44968cd51b5a1b12067c6c91a4d003e16788b8800f3804067836d0fe20cac3a6800f0e0620bc34888030fbe1c042ee853b01da1e140d48b3716d615542b1855b0f3e001c0f481e5049606fc2e185cb0af614941b0882319e61cb4681885d08c617ac19b88330c3a119430c43378e0620bc2c8883707fa0eaa003c32b0e9a033c3f880ed0f0a06a428e879f10ca1edc2ee803b06ea1cb42928dd9000d03b607689bb0ed103b60768785066e253a076c09f06562ffc3a640cf86561d34067809f01da1f3419b8bff0f090cde195874d0d221da40608a390e5a057c1978329049a0b9c3698bc50f6d03b63cf80cf0bba1c0c4178769118a0cdc0038969060e03b415343378186033e3b4879f019e18544758785019e185419b87690e0620bc13982fb059e0ce230ac72d001e200c3ef87010f9a25843c2832b0e9a1da40af832f0652093417386d30f6e0b4c30a46d3801e0cac3a68b7b1932238c2f687cf0da617fa067c32b0e9a1a443b4800f08ae033c3c289bb980a0a72067c1a90a3a0d2421480cf051d001e195874d001e200c3ef8701000e0c844a78785136306a456647038e061f344d888c50f0926c6195874d195a003a381c00f0e062a143db498d845e329a381c98d06560c843a688330bb61c0c596872c931b0cac3a6800f055e169c6e186910ed2200c3ef87010c26238c5968327065e1cb40958977045e078c0cf8c19146a1e124b4c273156520960ed842312d60d34412865f103306fc34b8bac8d2320644b48785001e125c3b48ab511e2027c34887b692d3206453b800e91d70b6414d426d84da097c03848d79072072c4c688d68fd723ac29485250d4608c46c3440784d60b6419c432b880e1f340ec876907a21e1419583378f6e003c40187df0e020cda1e8c2d919d10cde13f85ed0bfe0a442b1855b0172029c4328c991b3d0cae3b484070f9a0b3c51c832b036209ac10383d1010a101c3e68769059e09ac19b82fb0f3d1a9618887ea880f1a9439684070ed22b443cf4967892e291a4b2c0431c1d258e29c8d1a880f003c3db86a50e5a101c478881912c609fc4b249638f6e003c47888190d4a1cb464c85ed0c0217fc1dd840710061f7c5bd86a312c6259663f878492c71f7c3808291051e029c3e24407880e1da24b0c0af0522175452085fe8d4b1e7c51c86a505ce21ba4aec5190a3618145328ac1003a125c61b4959839a27d440087468b1b08cc2c6495581aa34524a7c7cd118b253c4628768929f0b643b449298a961822418c92902e305c4134400f8ed2003c3c2883105be2312491c0c112460a724a5c5911c3124e622589569247065c00549058a1e18a247dc5350a29233e224857c91530da406e454d91522e8a007c00f0ed10d660cd82a481e71534454400f801e20c407983591152245c3e647b98e8e2824152435990c61f32079c00f106203cc3a68359105e1da45e582e710ee09fc3db82d7149222a459d806e86b30d642aa856f12d90d663a683590f72181a1acc7010fbe200c72387691066181c6ca88a90b221e7c6aa883704ea171c20187f106da33cc396815f015e2652079c00f106203cc3d087690ade09bc1ac806f11522fa4203c1b114710d66137856f06421edc46786071b2a22a42538a510b22170c29c836d080e35541ac862b19e62182479c0e30f9e2bec1748a33064d233e19080e3000e0d665f6872c81e7003c41887a103b203cc1ac87cf119e1eda1acc359119f0e9c3b44359905e038c66c87b704fe21d443283590032029c46782e705d218ac569857b1849233e3e7801919b20c9c19482510226378456947cf85d61c3e0a9832881e71554079809f0ed215cc3ff8e1a86b30c840718007015e1cb2079c0e3105e0c84380880310ea1edc14885d505021e7c0798833000e160c6a4872d0a4e16cc0e182590cea0d62079c70f0ed1003e0718831103203cc3e6800f1066233c3a688f311f62894148879f04fe1edc02f8d711ab21f3c0e648fb8c0e11e44f3881891e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29042ff41fb8ee209bc29c87e70e2201240fd819f1419249669e87a71436249439a829d0016027c0af886f05ce273446f4647859a191c3894a1b8faa07641e88770942b0ffc50d49518bda369a433cae50a3504de1b0834d1686285464f8525138a25341bd8137046225442d48866924b24944108a5f092e2a3252fca5f0ff22b3c54643958a720ffc1ca44e1944203642708762959f18142ae8771083220f252fca5f151b20fc72c8d7494bf249455b882093eb007400d8294876f25240828601143218144a185e9076e28b4147472d8946181a15ac4bd096e2c042af89f48063095c01881e8811707b43d98ae7056a20840f68781011621e43a4408b83da1e0404587290e5a0b9c58f472d864e2194125819f0f36073452f408b811620740f687810df21f6c5cc886501461cb417481258f8a0924092863e8e5b07b43c080a310ca1be43ed8327065209443e28248856b1ecc3c0827f01c61be43ed82ed056a2a32045c1ed0f021be43ed872d011628fc410408b8f36022c3948afb0eca2b3c5798b330e91022e0458749159f07b43c0827f03da21dc3c0472d8e5a2084287879b0c52132c28785970b3e1014569876515e6171a045c1cd0116074a396c72d103e07b456787808e5b17e43964b678c5610143ec4b658b2230242698b1495cf2d943d98ae7064e0ca403f87db0df207b4479878095cf07b43c08875014e343c43287cf04fe0bb417488210f362b9c03988e31c1e1d22573c19f0df21f6c32c8b7d0e921d941378ae696cb207466c81ed0f021ecc37c87db11e52d2625983e70a052d062f3860113c611e42028be70a112b06265890483db07b43b2472d8e5a2b0259dc27b045908e611c8c16962312943034a07897218624afc80102fa00aa383c5f312e507b6503855503da316440f41ed940e304c3d9879b03da0b6440a881b04e60ce440089e502f907b63e48a07103607b43cd8c130f6617b4503855512be143c31489e30996134c58a840507f22c443ec870692bf1f6c4af8820836f06dc0e6853504de07ca424cc9910912cd61758c3a83db304c3d98b35103a07b459d89e507fd2cee0f68b35103a304c3d985ed140e155437c87db08ba1d243e78b9711c63264300866113170eec5bd86a888bb09bc4c541ed966a20742ee879b140e155460987b308ba2d043a481b704de2cec2e585c710de15ec173852703da06f41cf4b418bda18041dd8c990f9e1be43ed8b4088bb281c60987b30bda18041dd847919321f3c4f28b35103a1e6c37c87db08ba1d245a0cb9711c621265bd88a288bb101460987b3168203845a2886f10420b9c6a78849054e01c422e8cab0296141a5a0c729080a383c07f8820967709bc39485dd0b8e03fc2bd88211c1e010c67d4b35940e169c40d4b338a1e1cba594c21f0432021411fc13f047d281e5038c1310ae1eca593c44d0a052c7e3a3879a958b2b144374b1d8bb627ba58ac2630b8d2c360ba817d00e12bee482859b09960b9c4394ac1903e2b04303881e95eb0ffc1c94501880a14044904af38ae215a4588423f847e01c2577c5bb0c511ede29c87b695db133c3164ae794da1b5a569c2630ec9221e1678887067205f417e4ad181c61f1414185d901320a42567c6f90fb603fc5208184959b179c5854ac596f6236a560c56f0ec92aee06c876292ab01944aa4ab981b205ec0808ab3808a20044c84a618f0e1b32380c50d07f2308a266c5df10561334530435d87fe14cc22683690e0220cc28683c706b91c060be81750e0116be250849b0b5d20be1b48cdf0a6620ba556c83d002e1f544648770954f05f413e833c95431dcc39d8bfd0ddd2a7e1aa86950d45196e32d80409223030448848718496098c19384d310e12a762b58d5a9537128424d8b22951b21d43c0400d801a2bb23fdc4cb07550c8e19187fa80230c8c0084a2d864628b24d8c3231361209619188248fd70c8c3f5469186461a42479c32311e529061918a4094270c8c509415586460552222c32308892a261918a8c908b0c8c42242b786460ada539c32316e11a36191868c94d70c8c59942238646088a4bec32312f9236e19188da831b0c8c0c6485d86462172019c3230065256e191895a94c70c8c65242498646092252bc32315f5214e19188528dd70c8c3754669864619a252ac32318c929461918e468d8b0c8c3624a3f864638c251dc3231c7d28e61918d0084b70c8c12d4a358646363a512c3231acd283e1918d62941b0c8c5664a0b8646319a504c323183927ee1918c1a91030c8c44049f786462fda4fac323161927761918b3491470c8c45149cb86462dda4ddc32314a90e76191839c8c6b0c8c31a463d864618f232fc3230cbd1aa619186a88cc30c8c330465986461962031c32300c51a8e19186a28c7f0c8c31f497786462aea4b4c32315812586191897692bb0fe4286494f82fa2002462c2db053120c641884e8917326b4466848b06921164436c4010719216e00b871a8d6b1c5c00b875c898f131c19186b50d661a246c4865e908f05d40384837880205f4003435b8a660d6a419c369089a0e2a417c3ff08a613241b4841b1af9208e24d83aa90070fe425085028f6310143d847f386d2337a047c507011e140a3f8c4cf18111536172854c8fbf12943a647cd894a1832191c7a10bba0c8a3dbc3ff0b951e1622a87848f3f) (ReplayFast.packedGroup 6 0xa8415480ef05390a865e5883d07fe2352080c0711c0e05e4436810106be3632121c2a1048601c4703879e857326444c284e10486381a10dc321069a079c4158991130a255c121809f063a108c6a08497107d079e64a88cc82cb079c10d844f02ca20aa10dc1e706e21054724845a83cf1fe422c8451105626bc0c3c711049a094c3b888bb107e27944358c83112d059614e86cd01e20aa43928786829b0354153814d01c22c7c09f814d01aa038452e80fd08ae03fa0a6ca1d01aa053441080c1054e0b9c09f8a5d030e03f20a6c0d5054e287418787bf029a2a5c0b2414d81aa0aa450e80d514c206f40a6813f0eaa03540f387f912aa113c64f882a83cf116422080fd020220ac04f802f0816079c20f825508f220f41ff8504830f21ac22c40f991be061c3ab80f911ae22ca07cc1870eae237c0bc804311ae03e40788d1e830f038415c81871182231c0c388df08aa22cc3b18100830f086c46081870ef20fa421881d9005e012402180ef0ef6383c3c383e50f1a0d8430c84bf0a5214941be85890b0e0d2c0e1867b8cf61aa210dc8df08aa22dc021821b00e203540b980fc843722dc02488df08aa1d5c460806b04da06c4101821b085922de46f8455188622da476c04908b22bd246fcd1f01aa237c476807091bf0fa446f878d0972177c68f80d50192248421b8b2f0ba61dd4608830d0e8e281c2c18ab10ef524861f4892100921dec4608a070a2124860e581f904da1d5a476cd1f11ae1d5a45bc8b71181237e68f87571c1e235e06a80430cba2302463c0d5116f19743ab42b981fe1e343ec8d4c85670acc2ea82b887d32dbc1f444b5896a0fa406c844f130a072c0e688b30ec601c43cc814d06da2a2a459c0430f3f05e408044b593220fa625a8e0f00ca010c1f487668d7300b40e644b580b21f2c41580e10d721e0c07f80c109691ae602c86b90f951b3e46f800a8d7320ac36782ab0f6a15e43b342ab949e0aac08988748a03113c3cf43e98cba1b3a1e7c2310bc50aae2f982ed179907be12f83e883d70aac3fc896503d607bc0e386b883df07bc1fd81f6855707bc3fa86b900b21f0c5b687ad0af21d820f7c1ef0ef607ac15586b884f729b413d8e0e855701643e187d70de217743b0826f0af229b43d687f904fe0bb40ccc865033221d20f7c8b3055607bc35c81c7073d07be02c87c301c2010c0f78e0f0ff231fc07f41b3838e06cc0fb42ab85561d8435c81c7036207ca155c26f0ec109de4008265880a143202cc00b032e0162116c305055507ae35c81b10ec10166116897b037a1e842ee83cf03d6016445b89750fe9016602c8d2312f507ae02c897b038e1b3c3d083cf045a099446b81eb01f2027c080897b037a289c227899105ce09dc2ee8975103909de1b8836d04ed0f3e4bd81c714461b32116c05904ca235c0f580f9013e0404511822d1056289c227882111da20fc4048770845b1e84511826512f6071c46b81eb020203e413c8963067e0bec1b682e7013e0f3c5d8822d08b609dc3f643cf84ca25ec0e388d703d6040402c844f0d9d08b61b6809f176208b422d42778916231c20f422d918e2da40f687b313f21e0202cc26511ae25ec0de8a230f4208b43cc8059193e1fe202cc27712f6071c38581eb04ca00ac3d08a2312f6235c080822d0f320a9c198880105ce179421881bd0a02287c1e78c9f00b20b745a087f6879f0f3c59941eb92f6099402181eb12411e660248459020108b63d088d704ca00ac51182770f3201240808457045a0cfc13c883d103a2dfc41d88c51ca21e22116c2e710020bec198822d107a2c6c3dd47998f3225ea46bc97b0396235a4bdc26500562e8441a833105551e660e3879891af0354150897b00e11e662188a2317521e8213bca230f4209dc5d081bd038e235a13bc265005609dc198879891af3494366426584ca235a5d8c36d19e62ea636786b9140e1b325d3c47109b52e860f888d7008624825bec4a30c1d234e469873116fa2fb43dd4b7d8eda2df440e8ba1101e20ea469c57516fa207422a87a30eda2e8441d84a30516234c3dd806f0aaa146c38585791b8d234e5be881d174220ec2ba8875013e31843d7872c8aeb2e8441d876d10d60b9c46987bb05ae15d2469c86b135e089c3d187e30e122fb451f87cf10f21cc441e885311a61d425d1c17902e601c25d0c7e30e12241e50681ad034a241a5becb7d10761f8c38483b7892e0eda5c8c47914012e2e20a894696fb2e2c05e8b7c971716943054401880201c25bec8750f760b5c3b64b798c5218b43ec87c7048e12a25a3c4a5093a2d1a5bbc1790802001a483c9070df52dce22a850696e3114c5a1c3ff0a192cce1d083f90a12053426f4b1f818203fa30bc3ff0b810d9630b836518221a5c2f7865e84cb099441c458b8a86162a580c04908ae040a57dc0c10dfe1c7c5fe871495cf05ec19f4ad388f20fbc251495f8056257c0ba883506712b3e13c895f06712a360e68d7294bf25ac5ed8519171a0d4442e4a419072040a076c0ed0c1107ee2fc81fa8df717fc2ea85e90bd60a4428c86050df6029c1da8a0f0c6507ee41f87e70e2207ec50dca0d120f158c2ad8c9919ce28b20fdc83f0fce1c4448381a514361fe434881fb1079286e2ff85d50bd217ac1488519014e283a0fdc1a90eaa20fc3f3871103f61cd405782910baa)) (q (ReplayFast.packedGroup 6 0x1d5c0f188c50ede1d9414c89790eb617b40cb827b0eda0a74060871703361cdc4f18335013e16041518771019228144c3847916e21d820f1c1970496066c39b819f16b2078a13dc19704f601e43ab8019118a25e43b78a850eb5066e365819780f21d5c00c83070ee20bec3ad88010eca066c0cb829883370b9c2ed85f30c4212cc30f80730ebe1b6416d83330ede061430089e50a8611e41dd8509011e1014223876d0ece2e04538407980f2066c3b8801905ce0bec3ad83a584fe038c3af86d9033108b60e6853708b5066e3b280790ee2066c2a7876f0aa61db400c83210ebe1b641d2824b04d208b438b8011075d08b639b8019045a06f449781e2874b00641d283b90eb5154e00c80590a421c9438b454f9a5e1d7c36c89b10e6d066e03c87710032038c0cd876f0aba215c3ad854f151a25b22a7c5e700320c8436c8acd0b062d5409c8aaf0a4716cc2d8822709af020c12d43af89461df43ad8bed04fe1c5c14884551909066e3b280790ee21ee4497801910ca1d6c168893b00320b4416184a7093e154c6c84079875e066c03c8019060e1d9426b875b0a4617d2170ca6505c1148e168877e89af1cdc26b80190a9e239226bc76d1b22135c2bb8d9489af118c13f80e30ebe1b643b785ed052217fc2b085590d4621945898d9a833701e43b280190336135c3ad85230ede17dc02c8cb70e2d17de00c84d70eb6148c2fac76f00f21db449788b08a470b4462944d7875e0ee64978864875f00641b9c3071a5d066e3b684a103350b8664c81a719361a8a0cdc75f0db2066c3b7855d141a25a467387c4833700643818b3d05a21cdc3ad805917da1c5a03cc765033601e20fbc523161a142203cc0191282364400c80e300f21dbc183875f0db22134472857b03ee32dc38b89b100b21cda0fbc59b15da2c342508b710ece26dc3b0419b8eca0064183862d099601e43b78475033627943ad419b860e18b440983b880f300642d3830701c6222c2cd88e50af6164403c8d9509aa135c2aa8767166e26dc39b851b06e61d8203cc7af1b2200e62538606803300643ae80390ebe1b640d4887903362f744ed8ca7184e267c1478bcb13ea04ac03c8ac3045e27744b0419b807200640d486d903360e1c01c8e3b0031066e01c801903520dc41d781a90ebe1b643b28c270a360a3c14a834913ea0d2c2aa8ac3013e1af44d8876f0aca181c4c185410335025e0de8527039902062238426803300e400c875d0e2e02043af80af02be339c4378291052a039407586c9065e0a040d6881100f627ea040c88f044e21ba034c36300bf149429482310385006639b875d00321d84024805f039a14dc3a38dff03f1017e39b80190ec201241f4843101c21d7401c86d9005a017c3b880ff082a115c03480970a721db46928583070e067c0d281f104960cbc19385b501020bbc6c389dc812f07dc04b839080d3071c36d405f8e6e0b8418886ca803300e4071873707d20b843af86d90032175c140828316d618e42fb81cd0bea0aa40348d5f00be067c06480430e4e1dc428d84370eda12fc53945f7993e0f3c4db40198072038c39b83e90ebe0a441478019033e06942fa8c9f06c226dc65183ce8beb1cdc170875d039a1d1c03482e700862b6c0f842e18e6e1d6c17087650d6a0fa401c827f08162b24071875f0db20a3c0d289490c8217642fb85f518f61aa2170c2e10ede00e43ad85ed0ebe1b6450d85fe86e7067c42842e18e6e1e7c3ae80390e2e211c3ad8b350ebe1b6451f877104fe0a4404f82e10ec2115c45b42e180721c5c1f4884705161d743af86d905c22a241b948b780721d743ad875f0db2383c03980430206053c194886d85d2295a423c03905160b84381479f80721c965f6875a8373089c01d8253115625820cdc4a71b2100e63ae80390eca06e40cd875686e7182c1b986088a030ffc281419b8e2e065c14e809f0016057c0cd89cd0551065e0cb86da8373248c3ab40398eae1d7420a86b50072251c3b88a1d04360b9c0dc886b05c7116412141b98eba10544a387710d6a0aa406489850ece06e450e821b062e381c3ec82e30e4a122c5d5845909662dda171c9850ece076405a829d0fc2027c01688b883731d7420a81b9128e1dc410d831105c509ee5e786da84370a940cd86da83731ad43ae8017082a0a6467481d901fe1dc414d809f0372064c5e7898505521f643b380c901de22e42ef8a16836739b436d40398eae06cc39b875d04f610544a387710d6a086c24b8039143109ee3ae8415128e1dc435a86db04f61d9c06c89910f0e0b9c1b6886b0a0109ee14e809f081600e421041b38d6a1d740ec8b8b0ee2383c02180b50db606cc13d88f68e4b1d9435a875d0bf21cdc4d6809f053a1c9410d87708b4b1d5c2d287648ec7127c2134725928e1d92282c447087913362668847067d13360be833e8287050c23b445b860a200441a89f288a314e447643e584de258a15cc25513310a86265849d0a11086e0cf89230eca1dbc5988985054a0aa43b382e70fb203244358bcb02f226642028bab0966001c58284590ec1079e16f8b5c82cb05944918820830f113c4ab41658eaa17440b28dfd132220ac0f3818716b2078c28b87711176354c41f4165829a1d542e88165099a086c3fc82b91056079c1a4810105420a940e786cc8543133415c82e70486) (ReplayFast.packedGroup 6 0xe7e112839f06220f221cfc225073e0f264f2871c873f10ec0278d590af63172112c04f0b3e0894399843b009e0dc4188871d0bda17fc2aa859b0e321f6420283190c0211e400c8263162a172c2bd86270a760f2404b8509010e0e7a2cfc62b15da15ec036872a8b37089439985978da21c844834225809e184c21d86d10e4211f438f86bd0e5a1ca41a681370b2e1cac38c84cf15da19fc28e8b6b0c520b9c0d281a90af6149c11285e28b2f316400c447d860e250423e83ab15221216581801888fb150c629446d875612944f5404f809e1c7423687330bda1c142cb859f11fa1c7c2cd82e70b2e17b428786d10e420ebc38a85ff0652158c2ad8019162a2e5c3008405084a11f432f446d809e1c7435e83af0e2a21e400c8c590e31119e52c80188877177457840f381e61c74176886b024503ce21d8733024603fc309886b05ce11b430580f30c1110ee2f389e30247119c399872102460eee2f38d4905de10ea091c7210da2119c399818507760cbc194824b05da1c7409187151436006438c867d109d048e2aa80190da21c8452881228777119c39985e70c0212140c283bb0da21c840a981630ab6228a233caf101fe10543ac873116da1c7400c83b30e4e114c2338c890e451d6607f87578d7a1cb23a7c90f00311cde251890d00311c9e2518b7d18ee15542b583ab0b1714641a4876288db1cd40b3832905da1c741d9c2d70031048e38c89190dfd04760b080eb0246047427684f100ea00341d9846d0b150a6654c82988b6f16dc11485b08d1b1774292462387fe1a321f8c0f90ee50fae2c183ed07e20fac21c87271a4a188c30e81c10ba617bc52a85250cbe0e0c61947278b060fb41f884b9097a2202139c273059e0cf2392c44911511c5e66480068da70ffc36946eb8e56005c40b41d7923a075a34dcda90e7512ee2ee8526870712ec1c1468d9746001a1b2c4b9182210e431185d50ba60d9421a412b8abe155c2ed83ed00760e0428b8afd0b5636cc12b8c790c4604ac34642d185a21c0a333c0d31022199c0df869b17591b6e404801880f30d345c6807908391a0634080188db309cc00c46318b222d9c31846cb9192006235ec56f00311ad625386070ae715cc00c46758f1619d424e84a5165619e643180188ceb1e2c32ac9170031192e16780188bfb179c2fe85b10c3a11e45a446318ad22d922fbc6070beb15ac00c45a580a6162e32a86a88b03030c63045778aaa15861d380188ab31f6415245538bfa17ac52f454f87fe14cc419454385ba006226dcbed018d135e2aa87fe846b016434f8735124a1e3411a84b597da1efa235c2cf05ba1ef2208c4110bb211ac285447591a210544a3813688cf1ca4223872a88b71d043c984b50e4110e625b8c5e884b056c0b7865880bf19d402f409d813a10e2119c47b08390836119820c877308bc0e1403d80be00f43258678875f165c28785350ed620d42e143a5881a120c20e43338b0617cc60842cd9472271213ecb4d10b909ee24889b8808b03040228a40846f11d40a384da845b169c46185390b85086e2f381850ab6158c1478a0515a2119c35141cf82a6228a0d9c08314d5006e1aa801b002603aa0cdc0c1160106364b585fd0ac61aa209dc7af0c19049e287863080fb17a42f586a280f3103c03e818c803300643ac40638b66135c2d8404b87fe1164003401980321d8403c819f160a012a00cc21b00320c0c182813b024e06cc38b8431060e1dc417d875b0be6176c400807305ce012c30f86211706066c2598063029e02c424580e51b6a032437585890cad018e00c8303060a04ec09381b3060e1dc417d875b0be6200417380790682018c13e8c8a836720e40d9412780320c1c3b882fb0eb60b9c58d876680c71c5c00c83070ee20bec3ad85f30bb6200403982e7033e012c20a875f0db208b439b812708f2187c3108b831b6a12dc5c68c0f0c7e018c32c86390d8e272c2c58bda8367381c510413b8032086c400813b089a20dc2598019060e1dc417d875b0be6176c173862082771d9c0d9871700f2067c0e7813b0096105406241cf8096260402580190eae0b6c33b876e8337012c00c82fb0eb6066c3ab82db11e21dba09dc1b30032073c1818305161a08dc09d876c846f0064183877105f61d6c2f982e700961054585822d0e6e049c14d85a4832f0cec0cb8338839f1c5c025801906760ce40a78b0d046e0a8c05889cc836700640d981ce83c7102c22c8067008a040443d8102839f05ec22c8ab906760d041838305100202445bb8d830a1906ce00c804b03361d5c16d82cd0ede23c43ad40798096006403c830705f61dc43ad85f30366066c3ab88c511121dba0d9c01900f20c1c3b882fb0eb60b9c1d282990ead04ee134834080f301e43ab813b03370064025819b052209fc3ad82d114ee1dba0cdc0bd009504ee03c813a811b023419c413b80321d5c02580bd06720cec09d88750eb5065e0ba8268827725fc09d871280f30a6400c88c50ede0b343ad85ed1112012e0cb82a5003201e43ab819b05b61dbc166875b0bda012c0cb86db039e278c266419b80f206cc3ab404b83361cdc0cb80190eca01e43ab824b04f61db4134827d1526078c462829d053225e43b780c1066a1d6c38b86db009617b43a7802d13c60ccc0de8cfd0ec2114c1ff8b71084a0e32199c01900f2))) (q (q (ReplayFast.packedGroup 6 0x1c0a409c2070015203e01d89d08e0b266441d40198e0a0062358c6b100310b7e16f8018809f013c00c427384e600620f3c1e7003111ae235801883df07bc00c43e587ca0062107c20f0031202e54e801890132c5400c480595e600623ffcc7700311f66443801888bb117400c40ed81da00623dccd8b003106de0db80188f5f21c400c479f965200623bfc8f500311df647580188ee3284400c426d84da0062203c407003107260e4801882b3056400c472f8e5e00623b7c8550031197632e80188edb213c00c476b901e00623b3c80b0031106620c80188ecb2ecc00c406f80de00623b0ca5b00311d7e5f480188013002400c472b977a0062352cba5003115e653a80188413082400c4571926600622b4c9e90031156640a80188a63306400c44b1958e0062212c57900310e46402801884c7098c00c43239492006216cc8bb00310ae6498801884eb244c00c427192120062101c203003109be13a801884c3098400c425f84be0062109c2130031081e103801884d709ac00c421d843a006202ac0550031086610c8018843f087c00c42158ad20062108c571003107a610a8018836306c400c41b5836a00620e9c2110031061e137801882af09c400c410585b20062080c81d0a62064c082883b0e6204643e88157107a1e8c0488751143a125c15c8605030e209c2ef8a4b06920d3428b87f508b2040403381d30ab2104c01681bd09620e42082c1050fa2046600c82d91999041641d80910ea21f8c384848912d604646fd8605143231a4082832314d6145c1a9865f0c9213c4212803f049a07a215cc09f1569064e0c982b50c12182c24e87ae832714c440e81930fa2024415c875083271cc43d188c51132027c385848b032626144d6882685730ae44d7453180322d8c40e80170fa2102645e801887ab25dc37d409181220f52167c409000d086e6168018812302443af8788812302443958730812317743f187090a6220ec3af8789015e024410d8185141a0a0c2b1855b13fe28b2048c0910ebe1e2446987d100320b3c41e86a50f451d7e6c0809085a70b4c00c475b92320062298c0910a621d6c3e845318122234c5ab878881231e8c04885310f121d760ec83d187a20062298c7bb012201645f687308a27113c283435986a62172078c2470a6102463e880910f46059c1ac40918fa2234c3c4875d103a005c4a38731107a1d7c3d18d4f1746383c69b800b053a29b446c80f1012214342898b468ebf1eec478883a8ebb1f443ae873102be1e8c1acc70b145e0d623aec7d111a61e2422a80288eb714843d147598f12234c3e8472b91a61f4402c87a28aeb15d43c4400f801e0062102c20500310fee0f881f300920fea10bc21700311c9e1f4874b12361cf225bc79107d21cfa089c4b717122d3408984ec8bdf17bc59247058182244c00546cb86e61cca358c2d9122224d2294c3450a510b7e16f8c590c1612744e7469f82f619fe60380188cfb147457580188c2307b43c0456f923e13ba262c4a117e510ee33086b086e7066438d42dd9196006216bc0f30e3d0ad616f8018833300e4368872108760b5c38f81990e520ad439882dd0a421c74262856f06e61cd45c08b830e8e0b9c4008b1700e6272c32c437385ae1c7c1b982dc8adf0b5c38f82dd0ade0dcc39a456f856a1cc416b871f05ba14842b7871c898b0b5c38f82dd033213122b7cd6516311316290871d033e231438c827f12010b7616b82dd0e3d080617d8200856b0b5c38f82b505bb0b7449b888c85bb067c54088c50e310ad616b871f03321ca401c843b0a4209e438e848b05ba00ac34f83390e6a0b9c40085f3056a021c310872308c20f8c25984b914de0db4395819f145210fa16ec2d70a861c7a0ccc01903320b5c38f86110e320b74540856f0aaa219438e82fb098915be0cc82d70e3e18442b787188c230b745d7456f9502146a15acb3b12b1066616b871f0a860b5c38f82b503321c6215ac1d915f622620ccc2d70e3e1a7c39a85210e3a10ec368872104fe0ad4398827906720b9c0cc42b585ae1c7c290871d0d3e1cd42f9803903b210ec368872117062e043dc82e71002188430f80730afe096c15a42d78ade1c7400c80f30e6a0c4416b8e2e8adf184438c80390ade1a143944631946a094431f456f8c221c6407987350072059c197832905ce089c17580190c621cc42b7894b0c5518c6368872104b2295a308c03905421c5416d8a7b0e6117de308801885b7316c00c42a191fe006201cc019054200e2091c03902461c7c457803902461c7c16d859f92521f7a01cc0390e3115ae2648506807300e42a1856b0c15166e33c87de807300e42b5c4790946279c39440398bee1c7c01c87310da21c843ef860b00320b5c38e8cd912b611f63e7886c8793141c0478b78874f0064150cc5905be0a821c7c01905ae0e9c150c60b0ad61f7a01cc0390e6a048c365871e80730f2401c87df12de13d460440398c0e15b42b383ab099611f428182a1120a0f2438d80390c5a1c8c3ec8453089a021c016838e88fb15b42b383ab09962bba1e4c3c90c0e15b42b385b90756132c31443c98fbe1c6c1cfc631003108963ef8606809f0b4c308403987920e7c3998225009e11f438f80190ade18b431584b30af6164434683610e5613541d58039112e1ca21e4c39f0e66089423e8dfd0e3d) (ReplayFast.packedGroup 6 0x5e40fb87b10c591afe1e4856d01121d32279cbed0e790f26044822482f30f245888178879315b40bcc17901120eac265849d079105e6044817909961b7c0bc84f30c0d05e60bc84fd0c5216ec30341798c5a022435f86e305ca14240bc86f70eae1f2237bc41510da022417280650b4e181c4348aaa8dc71afc04486e3002e00e40bc87df0a111b8e04486bd1c32203411c46bf81121f7c5bc850885cb12742528b3e8113164404486288473022c3e440898ace1cb42c887f109a61afc4b785c70472099c038808905ca13cc20d802d0a7624541c646bf8ace13d430345958eee37443e944e192e61a0a174c2e90d7d0116022859485d3138415a86e30e920ba443786f685d31b8c3a482e90def1c5437ac0c112a50ba636a87410ea60bac174897d05ce1cec0af888f10a601ec5f780e88dc70ad4169875311e21cf20fdce2503f51afe082873e8d7309a457346b7813e2682270c2d30e7903d628780f4896b2b04017439f8dc61e72195c60b093a277c30441c98392002a0fdcab309c1060e2a186790ed105ae13585430681059602c87a481eb14346c1800681db01643cd40b382d6336c075402f8d6e1d543d3802f0e6a03b441f81fb13ca03d2017c1650f1a060c3ea80ed107e07ec35b87e7005e05b443986830dee0cbc11382f9193602ca0c1c0ed107e07ec35b87a70eaa016439a8165196e1e32076c39f03061cd43ea8017104205943c680ed0766136a0c1c1650f1a1adc3aa84b50f4e01643ea81fb0fce1c44342882103060cac3df418388ae21ac4d78227009221d43e7809f14ae2c046218073030512d637a87f903f61adc1cf87d50d7e208435c84b50d051afe0b2878d0d6e1d543d380e30e22005c09b83e90e691ae60b2878d0fce1c4407683b31c1a23cc3df44b582ca1e343fc87e70e221af43dc86070f7e342c56988f2873f05943c686b70eaa1e9c1908521096a0e7a1c9c0af17da21bc44786c9044e25820fdc1650f1a07ec1c987350d721efc43a809f0f0a02f4410439387261afa366c459009233d40f146bf82ca1e340fd8981051e146c410827f0aaa128c03787be872705943c681ad034a1f9c38881650f1a028c31b86630d6e00bc34181fb0eaa02bc1c987d502be1bdc437832f01ca1b2411389fb01a507ee0fd883e81fb2e8c08180fd0086237235cc6b70eaa1e9c21286cc8d6f05943c681fb107e06a42bbc54f0aee146a355c0bd169917461c8864b057220e20fdc16503f61e322d7c09f17e110262bb89c482cb05942044565894a1ffa0b2c1650e6a00bc41e8925165a1d520b2c92502ca1e9a2a9c55d092e154a2a7c879018d124e5868272808b019c02243fd8eb6002a1adc0c11b2509be2ed8b8080ab084413783fd00aa17141ad83d2891b05ec1c841e383c601c221cc4930f8a01f2171c3e9029a2644171898487af067c46243038a861b6c41c830304c20ce20e0c5dd0b0634941f58439038216d449e825703be155c2af8a0b1156228a1d8c24717450e5e13587d886ef1d3c45a41b984220eaa017c1b90eaa00bc628878c805f00bc0af87d5029e19fa0dcc02f0372057c3ea41b98f4e09e4492878d005e053c19f82fb0969039e05080e68197111c040850d0692387a017c7e70b4e06e401780cb072e0ec424784f107ae0dda1d8c02f019606e424684f107620dda017c02f0f1a153c41085af0aca20fa2d7c541056a1af46544565837212444b5454f8b4e06e4556883f091225aa065c02f0f1a06e40658903081310243ea40cb8fce169c017878d0372153c1ce86bf0c7a1adc49287550e22159460f8bdb10ba02840668aff132a039453580cb0add153e0dc854f197220fa2a7c1b9005e1e3449287550b4e2ab4410847f108220ac2a7809f04e9153e4ca89fd08921fe2066c0cd014203920dcc02f0f1a153c0dc8737107d06e6017878d037210262e8840883731f54017878d065e153c4928755049a2d6c64c886f0fce1c440dc89610cc217b4300898b0bfd06e617389250eaa1c445cc86c90f7e06e404f82d30ff20c8c22985af0855153e410802f0f1a24943aa85a7155a20fc3f387110162125c6898995083e108c41587f90b9e0d242a78351104900be01786ab107e1f9c388887a8d5700bc3f38711015e1aac42287d48d5731443aa839397da1efc29087a6805f169c0178821016e2ab4355883e805f00bc3ea86d9110100be01787f9065e0ca438885a7015e01a6113899501d61b2401b8852805f105407187e70e220dc41c9802f086220bc0518387035206940d686370d2e19cc034439386e21c4429c875503520e1a017c45307fe02bc3d3829501d6067c0d4802f0eaa061c1c986b903e9221e0c387b691031f6426d487b8146239c43d40dd86da037243dca251b4201f2438c21116e921b6188884e8fdb1af430347c78e66005c40f47518e46005c3f646fd87f20eaa0ebc1d703f11b0e36886e10dd2016436a468381221d421cfc7d50e6a01643aa407f835206940d680e311a20a0c56186370d061b0c339839f064e0ca4519807f19c90e7e2c683b90a4d088e2c887af042a171c20285a70c560e7c17387c7064e0ca437e807f04461e3a431c40f0152107a42ac2d3020a1ea2427c79110b61e6a426c5f50a5d211e453800a84eb09d400548378bea0eaa37fc0c10dfd20ce25083aa8b3f167c3054815856a)) (q (ReplayFast.packedGroup 6 0x18143e341438b7615241e6855508f2050c31183ab0936213a0a1c089028516ee2aa8479011216ec0a1c1430a5116ee5d185bb0b7a16e42aa871708aa11640f689c50f29189e54187d28c472c3433f461788e200ba257c30b061201c21c9c53907fe22b20f9c535039a07ca18fc5290b210c164598cce855305ec0448801080a001c23884af08aa05ec1838801060a101400384df0726269c4c2836d03a21a62102c3070b31019e1e6864480cb019c032831f154d07c6541814b935a20a20a1ca830f49030e0a58142809b01343e880c30eee086c15087a90e0e1f4a061c0ef0409013654c80ef030e030c0e3821b03e20a946af804d00ce0c72077c8b5038e03bc15446138fa202243e940ef81aa03bc32e42a3838e115c024800903e2035467a87fd054517ee26888fa8883111c23d84408be712cc06486568be314cc30b40f182a603c2162c3110b250b0e18885f10de60b0a11bc237058917c61888590877b0ef461145e5928a1e4226ec60b109a1822221c443029613722f0c57b0b2102fe14a828f017e0a0442e45c385ce164a078c02f01e216621eacb7b141a339c0d283d48b8315ec01745bf842a20222d1c5290b2513e622984f90b8e168c2e545a58af601b4268426787fe2dc429c85030282054c13389e11a0d168e29d84d0863b184c18e431f8c260c7a26ec61309b9167630985a289bf184c26f402f8c5200ba2ccc62d005d164e315802e8b2318bc01744d389a600ba29ec53d005d16362ce802e86270c4c0174315862a00ba185c30b005d0c26184802e862f0c5c0174319863200ba26ac4d5005d136626c802e86030c040174307860e00ba294c599005d143e2c8802e89a3143c01744cf8c4e00ba188c311005d078e5d181e287d717841f544758bca11d209bc5e5026d03d62df80f48997176c30e44118bca1042107c3a3041d004603d801088cb0d0c54f42e388620b8a206c4590c4508ce2068232877704144da40138026196a1d7c5e70c3d0e6e3328af6832702240c9439388b22ae21c2c7fd0f3d01d624e88ae801b01d40064043928e010a1b4c0430f910be62e385c104ce14ea146c3b3018e336447942498112064c3c442398bea0ad42b98b2a840b0a2c06141c38af6058e552802e82a7132c01740db81b61344220407b82be0cbc0af80af10de0b9c11380eb0d92039459c807b14ae03241538792824b0dcc0a9815f093e058c35e88d30aaa028c28d8d33065e2f04128812517321dfc063416380de058c396415382a61ad41d541538bea054c396837302c702bc148827f0f561b9442241538766049c1d585f50ac1049e25387fe824717cc2ed8c0f05e6187a05cc0b9014e2172046c2a5011a0a9a07fc5db03a903ee0218017112e12cc07f802f15b221aa034c02f040a24aa021c0430e920c84034854d01f608e412a81230fb61be41578e5d0f020cbc0b1815312b626344b040fb864201a42a680430e92048c017881f103632b43c0879b10ae1ecc1698311157d01a6021874900d21842045cc9916f636842d240698fb61be40d48a0d103e153c0d380890d7a0ecc4d7816710d62e44306404380d21ca4091802f0f36383c03280430cba1b5a034c069103e03ec3dc808a81f70c842a681230c221be466c839280d301a4308407f833e07842f8406981c617e400b8249068a1bb41a187db19961f8c03f887302da0cbc125822701f60da43eb8069129a147428c828d05922e142fd82f881f70b9c3f18347068a038c3ee8c73086a00bc259812707360d0c00280e316a214a4613858d01f6070a1b4c34301c611241b4851d16a214a428c8c27033e15ec0de85550e8214e42e281f507ce0e1454a4369889214cc3f983690afa12cc06484ef01d20f9c526424980fe05b45e0887a80ff01fc376834319962be412482950352057c437832f01d61b24113807b10a509261a18d4a80ff2be403f8c4e8447007c01181e480ff17542ff894305022dec05181ad051a2ce4473897708c6119403f802f07762c744ee8249124d01fe2ea85ff03521554190828b12e61d645bd861300fe143c1d782230f5e171c1fc8b7488f7133c017411388f6044a2b6c3e7066d0cc64008331080a172a2b3c44d0992001a274c4e9129e065a022c4570089153608087588a2702243fb44fd893620ca236c78b150a1dd221fc79b0f3a19dc38d42718992144a11dc2fd04e508962e585c70a7614fa0bcc4c9164d035e43280c6819f251c4e287c28113022424e87ec8113190c112841b01ae0224251854c811308ec044802f02f2169c0f689471556033c112423b8476159c0bc80d70e5a182444382708477035c1ff808902f20eac3ef856d0c1a08ec29c872d04e30ecc044802f0472251c3d4877710f21cfa06bc17908da022401785670e5a09c44a380d70f8614ec0ec843f05b61dda21fc34d017a10fc3068479084510fe05e834d07661ea45f68039119a12da138c7c9024707b43c086f90fb6284c07f40d7811200bc2b3872d06da251c3e1834d01ae1cfc16d8c270eed035e138834d011200bc2b381230b86099c30383e708f213f427a80d70f960d841bd4123880a0f9c044802f069a159c2c9837b00e20d843e584d10c0e11e427e80d7887e035c09184ff8162108a20bca530ee50f2658684ff082d07de13c87b682f319e4236408981120f242b687fb0d7e) (ReplayFast.packedGroup 6 0x128c172836914561f2c23d844f0c8a16642c68b0517461e443e1800706321002170c77703520b84627871e85c31f043bb86e905c21f440d4831f0a0216561b484550ca514063bb87c10dd20b843e8831f04162c1c3e587c308f6113c280431f8bf2165424d84a108aa2cfc28786450f220c7c01785931746134c27a826302850c7e2c6831e8c7711645a1462d80721cca163c1a9058d18ae18b85908b471434283840509a6168a313c1530a5216fc4048211167d185e23d80070c8a0f9c2bd861487b727c42ac83da8bb3119c1d545bd869a332a2d1c07106270c4c2d144b185f6192c2588d71161916be2d782ab106a16e626982048b5f0c1c4e98b0c8adf0c4415245678096140a133c8870092012c13383948ac3134c206455981b21102191c3110645152e1a0833b06161a022a4c599067a134c340417389461154381872d076617d42b983ab02a611dc087c50702e6043a2a2c8130e2509c624e817b04e109862ac894f04c114c613485448287050c286452d8a12012c2e3433587fe114c5b88503066a12cc2e3857b09950236183808c84c30ce419d82611619139e0be8c4a8987164c28784808983036c42844ad86220a9a1dac31705490ea6085800b038e357c3b3437f87fa17fa15bc9710ef50876044878b0af61dd410e895101121e2c2f385db0a1212cc30e421d81121e2c2bd8405067e0b9c25785db075d06ae02b821c813b176c17389ef0966142420288010ee5017638c805d006e130c1bf809d07ce2af439c409d925a177436e877916161e24044878b075e18842c38589096612fc0c681ab0ef60d8464f894d037e0d3c50782b7013a17620d5c5dd01121e2c1d785870af61b743bc83ff10961ddc36c85c70aaa012c5ed851b0a322a0c369850903560ed438c814f019a21720c6c4c1097e29c43308563113a06321d1c3a9074612b433c877702ce0ea41d184ad0bf203cc26fc50f145e164a262c16109d911ce38e88650e3111c60b0889088d3177c1f487a488bf126c26244258ef6117c1f684310add0f7e1b1868c878f1f2c03d8782875b0c1c2c94297820a2d7c14b42ab860e0cfa148c0590e662fb440383df0f790596225882881ff03cc3e9826b01fe09fc3de846b1a561e9207fc29101fe02bc39940ff82ca1f4a079c0f301fe1c343f2878b00f61ccc15587bd0f4a29443a983a1884a24d2155c2ab0f1503fe07980fe85ab111c1de40ff85aa03fc021432d85ce0a9c3b940ff864209d43ba82ed01fe2d14194886b09660b5c0a784a316e50b5602182750556031a165c3ad08c909d61d983c683e3032446740f384ea0b2c0f8804305aa0cb41d0846910d60224251842b08aa03cc0af8b4515c61eea1d0c86b01122f2c3fa432d90d60ad4021832d0742049c1d543a18bea2df2196c04309460e846118455065a03ca16ac1f100860b541e3c1270ac2315441b4275859607c41e382e709ce0bb402187ad0e7a09d4234c0c10b5e03ca20fc03b13662f1a1e3c2a103e10b2e0f882a103e20b2c02182b516fa1554251845308d10b2e0f882b5059603cc0b683c7189a22421e3c2cb01e62f0c3d082b50596010c1e380f302da2f042ed8c730e961ed40e0882700161dc435e849f00dd0f1e22483cd013e03cc0b68c4d13f90f0e2c187a08597006402141f180860f0c3a982cb03e20f1c3d241f183e2107c3de41f185da0c9c12a81f11075107e5af8530879b18ec14f42cb879a0b2a1fec55507f90f3617687bd05ce27542fb401b803614721e3c0c1053624e473c43c387860bb44ea876c8787010c16580c11a520a72165c32902be1cca0f8c089008603045af829c83bb02240b240f58c5e016407a88308287012c00385c708e2137c26740f582f6012c4aa82690d720aa419883c30a7614b44c280f480cf0f1c68e404b80ce0c242aa84791506050c184849b008611c404487d303ba05ec02541dd8612155423c8a8309361554044865a8287126c184855508f202240a18a830cb5050e24d83090aaa11e404481431506207a0a1c3090aaa11e4044862702862a0c399414387fe0c242aa84790162050c1c981dd0db217220eeca8301121d4c38683ff06e214cc0f8851b0ace2e340d1814f01d6107c0ee8c3482870c242aa8479150611cc04481430f160f34123824117da0b2c3de43cd8612155423c808901620ffc586856703e10c2604483cd0a9214a42a5847109361034184862d0f8d0c262a48529079a152c238840d093602240a183ff0b2a0c2410285670f361e9423c8a790f06334c38c454b8a9216f42dc8a150799152630b8066863f0c5c2c94309961a0c2418f43cd842a0f34315854b0cca1bc43eb80890aaa196c1e6854902860eac3bd851b08c606b41ea46658a961b9c1a68369100a11c4102879a8cb71fdc4e2881e8a0b11ec282464588f600ba321c3010b310c7e27b831f161918ae30b83aa8b770a2c23c85bb0c22126c3528555150516ee2aa847901122a0c315454b8a9616ea317c0890f4918b62aa8a448c5328bc2cc462785ae005c31345bb879a208a0a1c1430b7613a608284e88b77050c2dd8629018226d40f4829c8c5318a40a185bb011215540f680430a5229143528471081a18ae4e287f68c53155423c80890c0a1f4a2ddc0890a920f342aa8479075611c424d85bb0fa62a0c2cc83110c071ea42f686028b77)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc0588153135a140c22687ca82c7125c0ec834d029a13fc38f414d892e0d3452584b68283259c1b440b594ee0da203cc4d10e5d00fe01f873f00f21c5403d873905d2211a03cc03f0e7e1b543a080b50ea6022434180790e72256c0a082e706d21cb42fa85730b32054c5ba414180f21ce405e8875071e1cf203cc2e90c12159403c860a816b00fc39f80b506d21b543a089070e720ba44da40b5892e1cec0a6868302821ce41748a3d0e860b8c3a580b510be26b20a0c497041628f43a5874308f605020a6c7410b7a1a4203cc49d00cf17d45ba403f82c605343168079007e019c40a8b2d1076023c41481a70a1e169411c80d4834f053401f807902c6019c40a862d034e2cb4121883a834f01e40b1814d007e019c42382b50f49053603c803f02c6019c122814d03ce069c0ef85dd09a2090a0efc079007e058c0338245029a079c0af81a7065e094c126819306520b9c64c8b7b0b2615ec26888d116a2149c45181df1155069e0af87e30e12069c3dd888f049a094c12ac5ed03260ca42ff82eb0ab6326445141e78e421b4439881e703261c7447187cf172e21220a6c067029a064c4718c9916f61c6c0af886f065e093437087930f1e0bac4514245848a2cb412a831105a61a8212aca850e39091612a888f0e3508e622983ff04720912121c2430b25091640188230a05090e18b831900e210142008153005d08e60a98833010d079e18882c505a613446ed84c2834f0c44027414d85a6211a033c0670c5a01ec3c58089165a1e22033c0670eb2023c4f8807d029a0c4416282a50af622142684163807e058c0d381e581820a6c0f3829c834f01e40b1803f034e1d64044878b03521e942ac882903a6078e044850f0a5216945d187f708be2dc20e9c2c501ad069e12a8b9f034e128c381872d167a155411c85b302a617020d3c2550f161f944ad81a7194e0cbc1178a3a839f0ecc3814163807e248c0b141bb8f561b944514193893206ea0b1c079007e019c3ac814d08aa01f416283131746058a0a6c54f0eea1f3c0a641638a1e13f42d1414d96f63264471854f0eea1de436e8b9711de1264451407d8ee61b843c989b080cf2dec64c88e3195a332c5e5899f173e29943bc8bbb039d00fe03c8369002e019c31680930e6200fc03c8369002e019c04987310c5a125c51e875107fe11ec2268007029e18a201fc497147a005c36887210dd626b452586010c0a02a405d83510a2e17ac2f685e900fa217438e864911c600fc21f81e5058a06fc2684093802e259c316406780ce0da403c8093029a064c2a681630c8a113c23d852909a21e94545840d06d9058e41481630fee11641ff824303a605fc40441d38bbe14a40f1417f86121a940a9850282c7102c63d87e50e1a0d344ce85a5149602a405d81170a3a068c31c86af0b860c9412981e107ee0e020a6c255029a11ec6618598829b05fc1d382551052177c19382e70f4a053415382a503c603241228163175505fe06a899f0d822c14414819f05b103563fb82b50c12182c24e8d608127019c1b4849712ce153406a845907fe090c0bf85dd0c0a155413188090af614a45d185251c0e01c41af838d0796024a0bfc4d10be2041e2aa860481ab125c51e86010bda1eb4169879506220b1411e84d080cf01e4033847b089e03540e9878b049219142cc82471746185a06ac47b06d2125c1638779147a1dec30286910aaa03542a6406780f20da4083817f03a61e2c3c180890492371419382e70b2616642bd84b30c2a19b41f3835f133e053c22c80890a1a1f7c03384130a79074e71d836882ff0da40bf81d30a9a022471d878a83a7102c71d877b069a2da45258117133d05fe3c18b070fdd041e1b48107092e11641638a3d0ef5041e1b48497058e28f43bc8783149618143bd8691069215542a680d507fe090c25988090cda14a41af810682831034294862a81ab0ffc121840d0a52202203cc2e100f2030e16f87d2810f2dc41ff814102fe054c04284010a1e0eac683821107a501e606a871f00f20da40e98087011f11ec220844710060b941d5849b0186141c047817e85cb143c322408783a6035438f807906d20b941d8845307fe2dc4281814102a605fc04384010a1e1344683802d071910062df85d88763035438f807906d2074c3e582e50f860ec420085a5005d1006269815304c613e410a81b881d310cc07443b18f8610ac04f8995029e1c02172c4a109360eac287802f0a1e134c27a85be83a71f442ae82e110ae074642a829882870c446ed4079892e02c44d687cb08f61f0437480790f8611340a187d1135a1f2c3e086e900f21f0c1ff8007029e280a0a1c55d1a09035617081d10182115421582e103a20b94060845508f2128441183b10fa2143c3c8829b0d160a74017859301aa074c27a84f702850ec6458855d1326180a172c5590f2107461b484970f821ba40e882e50f9626b40548a4b069a1f0c2a984590fa20ffc31d82430a06189c5d142e588f6113c283808f15761e420e8c369092e1f0437481d10f9626b40548a4b06920d343e184590aa61f4402583ff0486202429484d1005a041a121c06b0ac1074623d844f0f2226144c88a8b116a0c640e8824306d90b863bb82e10fa60b94628803885cb0b843e9877703520b9471d8594863f11ec322850707621662172c1a908f2) (ReplayFast.packedGroup 6 0xfe2028400807b00f43ba88f10c2100f653b87db00731be44834007801200f41028007001200f4027878b060e00e4269868117da136c235803e807b1e94003c0390012001c01e86830db2029c04085910a521332053c009007a1a0c36c80a7067e054c2698b0d09f614a440485bf10e1029e0a984d3095e133c20284670b7e2dd201ec03d001102060408008807b15742d386d50e82215c39e84e1007a17542f58739021a0f52040c3070e75001e01c80090102001c102800900720204003804f014e2c3405d80a90f1102ee6288038814f0c1c2698681009e11ec0a9833d0c96153c3c487830cee18441d6850f0b4a2cac3bd84530119001e00480070b32134c0a98681067e2c3427d87a30a5220242df82111645023e2df81b8800f0384004830b095e1a040be87a3080a023c29680070a12134402580d10b9614ec226843e811f10140a984cf08ce16fc5914081801215740478307009e020442b80870c9600fe15c803e811f00246568773007a30f44b940398012029c047862d00721e92053c73b0e2a00e60bd8038811f002404786d10e36013c38c81e70e62029c58680a98a520eb2053c009009e1c6436883070352079c398827308e5023e004808f014e02a405d80b5816a1e2205dc0a902f606a405d845501821644283820501a31e8c2878a9a818305ec2698681067d02ee623881d016b1b6457340a98aba023c6568773091a215c3ba40a786020c1c3c788790ee5023e082817b0a950236250895c810f153c3ba408184961a042d984d30bc1013e082808c808f18cc28c403980720aaa01fcb0d067900f6082830100d22c342a440398b721a02004c0b5008e002439685f50ae605cc01c83ab02be054c3144009808e02d401f800900f600f43c587a502be03840858945053a0654220403d816a0024023803f01c200f40408091011e021c070894502be029c517804e814f057c197886f044e2f043c9879d0f2a1e3c42b82550aaa00dc0418c8f00f102060af8973065e17342e985eb0bda17a41288259148e332c0c9832908f20d241a1865f05ce2f040408659009e04e409a8e7a807b01ec07081d910de0b9c01e8091011e021c3c180910ef616942c9403d82be01ec197886f044e32645bd86dd0ef215745328ccb13ae25f44b4851b073a007401e88ab0ce21b1c1bc8375035e16c45a9858e807b332c1a186908013011c01f803d0e661c6c2cb87190752002c0e388a11abe141400480d10a2100f605a803f01760fc402383db03b200f43f287a507d202a4048818702fe078c3fb82c5018e074c0cf81a5035a07cc43a8c9f00da029c1e740a98fca1c3469a895a807b011c22a803f03b2030404880a9007a10c42ac845b01271b84483403d830e07641b5800300f2024c2fd83c5042a073425a8b22800723444838345000600141a1803d0fad03066658973148e0d242ea8479110610a205dc04708aa00fc0608ddf0856040c27e8ba309ee163401740a988aa099a023c03f008e022405a8369002e00e40ec80a907d21d94218840b0bbe03e46f889490c4a28ac63d80bd188e120c43a8b9d034a217406385411ae20c443f482c4815300fc0238089012202d41b48017007202a423d859905ce02ec15e810f029102ee370879312b502a601f80b506d2011c044809103b202a43b2877281531b843ce8793017a256c515887505ce11e43c783b30b3218340a9880a8127134429a85c8808f02d41b48017007e02a409b862d0176024c04881070216090c0ef8047156e1d42049c137016a024c1b44137807e02d4054843107d21e94054843107d2113c23d8369028202440c380d5092e28f43ca40d587fe159c3db40a986d2005c054862d0da21bac05d85df01aa02440c38107021606dc09b875110a214e41ff8d5f0b9215ec04b4107802e1b4439083b70e3103562ef80170aba215c38e8311058a16642bd84b3012e28c45d540bb90b60da2054c36904a60fa408380a9012205fc14d87f681531f9438683e90bbe102c63d81cf03be07ac06a834d138a11d44ce83a5083a155c1cd8747015202ec08a885d0f7a0b9c28e818b056507ae5d186cd07d1073e1f487e50e1a177c20580f919c2256c3fb82e7039e1662083c497147a291c0488107110e07ac03c425384a61e920bfc18708b20ffc0bf87b68537169423a872f096a1a92129c497147a094c4b3809108321e52129c497148e02440c38a3d04a618143bd85550f6d094e04886e104a6155444380790f3a04dc3ca4253929234cc28d8605087217fa122cc9100e1090e18c8a92839f0fa422c84b309a610dc0648799060a0c5c5d14149811211ec227831f0c8a1664252824709522184167410f88f619142cc824709520c6c0a4879881e3197445a40b5816a1f4c16f877701e21cb40e789df02a6276408784db0e3d043e2518455021d03c605a87d305be1ddc1b480f10e3e136c1d9832a81e302d43e982df0eee00fc0ec80bd0f2212dc2058a2b084211e41a687c30112167c30381e913be17d407887e0816b00fc11c810b016a31fc12187d1011e1792043c45307fe221c02580870a05090e2ae885710aa1db211cc6e90f82241c3bb41e78aba242c0d281ad0df5077e0e583b4834f177c25b41638aba125c0588d04816b02d43bb8369092e00fc0a087d102c61f0c1ff88870832012c10a82110e3e)) (q (ReplayFast.packedGroup 6 0xecc1978cd906522c3c12882e705d618fc32c86610d2a194402d85570a322d3c00e835507da31e40e185b080bf03ec09281671086022c3bc86dd082a049c0408b0f10d61f3c1978cd9044e18fc32c86610d2a194435d805b0a82155c28c8b4f07560d2400e83550ec60dc4212405b8d5211fc084811d023e02b402940518ede059c0ec83f1065e0ca4128825905ce01441d98b0f05d621940d2805b0e8e1b843c9847c80b7038c468828d0c7e0d1402f405187e2059c19480fb024e014402d8875013e0eac24f80b680b70b9c2fb8b0e80a30fc4071816706520cbc12c8251049617d430784791352016c587827f05d621940cf821f00a2047c1588b850182295a02dc3230ec21d7a01ec02f0012001c01e809105b61ddc071805b0e3e1e4426d880706220b14064857b012e0ab202dc09105b61ddc35e81d90f2212dc2188e5100fe0da201ec02f001200f4701879105421ddc26d83b302860c8c240403d80b60da42d3802f0012001c38f803d0eee02a421887a10f2203bc05d87a904fe03443e184570092310c07840d183b2069c3e0841107c20d841a58bc90fd502ee1d98311046e0b0a05bc4d70c1d02a638f800903b212da02dc007005e002402d8095812a029e150877681330d341f6823313860dec01b836715ae1a2453985b6812b1f04034c0b70916394440388bf14fa36d40ff8353034a204202dc007005e00240ec871f007a1ddc72884b6807b0ad46a2402f805e001c02d803d001205b43d2800b1aa20ca202dc03d000e240c017c03d00120764003805b0e1a1ccc0538415005e02443d283e906b61e2c57b80690fee0e1c0cf83e480d31c34474806d06520c9c114816f02b6214a017c7330fca1c343d2835b0f1600bc70688f307421ef2017c3e90f16383423487e50e1a07342b787bd10ea21940cf80690132025421b84b3005e1664123831904da0912053c00701f600f202dc03d0012001c05480a7012202ec02d87210da21c8c29c89070e360ea438c405b8176354c2b1855b00b60d6c1f8405b82ce0cbc4358227092202440ec8cb912860a3c0cf805b07ca1f5a02dc6a9120e1a1c02d825c81831b8437888d10fc102ee0ec8d530ab6158c2488167135e21ac43f83ef1972089c09c8032814f0da4053855b0ac637ec2448a6702ce26bc2788cb9036502a65438006814f32f41b44069966a1f14318403f8f821ba44834017809214e44524009802e1cfc0038009007e1a0c35e80fb1b2a181c253816709be2dd201fc0170e7e002401f80678eca1ce201fc00702ce1b543a08329065e1cec12c847d0e7a0ecc04040198ae6019a00bc0190012001c01f806900f6005c1b4876f0aea1af46ca80a90c0d01a63e882db18a21dda01fc019000e2e6c00c8007001200fc0b08069056a029c3e580bb08f2183c2aa89df0a3614640cf8349053e1d8c04f8449132a1f0a05dc16113521f0c2248c930799029e0b08843183e10543748841019a029c307855517b6146c28c819f0c66203c14f40a78dd210543e084790a5e26a42a0885d08ca068c28e40698eee153c40380c9095a1e4201fc7c10032001c1b48161108602c44d582f709162c845a680e50f861f2c26285cf019207fc25984c70cad0066004803f06d201a400c837280d3002401f836900d2001c05385750d7a1dac6ca86070a9e02a625383a31655029e53d80068117049438c403f882a00fc034407f8c0e14bc2878593005e0c645d3406980120ddc00387770352006c1b48791166e1554034860f0a5e0c8c2a740698766153a00dc0bd18c50026003800900361cfc4818752803701a400487d300f61e2c003816d0fca1c3460f87a500fe2754197832916b62e645cb82e70c7e196434a801b0346078447c8636803705b400b801a80ff01ec3c5800702da005c38680810f7a21ac3e7832f16b62e5c173863f00fe1a5400dc51b083e006c247839880d300240348903000d020618885f680d73304278896b05961462034c009000e32dc3bb89e503a10056248816109e225ac05889ab02c604840ed815d14d5002600480150e2a1bd400a87530daa1d0402ac9070e71005601e8009002a1ccc0f287330fca1c3420a80070f16038c0d4838716d621dc14a851d0bae2b0c04f834902ce26bc435824d140219a423c838302ca10a200ac03d000e015439086d10029015602a89230011015601e800700aa1de436e80158922059c4358c9912d60cbc6348da1049a228c0988ad5023e0054045405590ee12444a1403d800e1f4c2488239053218042f688548013002401e803f81f6001a01ec73f000e0da43e984ab092e00f409981210c0a0d4c1a6886312d627942ae87c30f5221540808311047a1344034803f062a16440a38570807f098c038840300aa1f04374841b0a662cfc2e284630aaa2f6c42e403d8d0a1dda004c0070f22002439d87a506d212240908a6712d6059c2788a3d197231a45354009800e0da465f87a4800f001c0c18008800f002400385af0f4a00f40038009007e024413c84cd067e01ac294859109f609e42e3859102a6023a01fc03d000e00241cb8407150a2c3a01ec03f001212bc0be8007061620d41808081080a14b4284850f0cfe13f401e4081801212bc18080070122139c0828080807f0024257800709ce133c0a9830b06020414040803f012102062368a85018d) (ReplayFast.packedGroup 6 0x1452013c0070dd21f0422a85db0bce0d8430c85250b0e063444f894c803b02cc00380510d06061c16b802d0f22001c2f3801d02be0dfc0138328805b1a0c019853908a60ffc003805105ae061c0598071010601ec1d487830ef200b43d040838d0602cc028803300e214e422983ff030e1f043e58e03005b001c2ed85e7005a0e2c1a4851d0a3215542ad85630b8a15ec1d785270c3a062425f867b077101c6229807102161302038c82f086214e41ff8371000e0b5c0c3823900f61de4003818519322dec0c985550d461714344803f8af60f7a019c05101661a0c0c3803300e21e8400382d70f2201ec041803f07fa0612038c0b70f4100fe3c8802710dd00ce00380510166176c34185e700e2106c0e68033007e0dac47d857b075e187417384b3055a3464521850908ee1bf201fc447011a0eac24d856a80671a0c0598051000e01c40e681b705ae176c2f3803f0eee02141b583c711f615ec29f83af09960bbc19682f1097e223c0c9813d16f62384019403f800e0b5c03d803e810b01c400381870bce023c288869880e3001c16b85db0bce0db44688071010a024410d80d50107001c1e387770ef21dec1b0806d0b0e057c0414091800e176c16b88d10bce0324048810b053a027c3008c9916f612640268d4902be2d1443782f1037603ac01b87ac809b042c14e8007009a22d2048c0070bb6179c1e3877501821ddc3bc81691a9207545bd818c810b001c223808d01b610f425984c909960eac2bd85bf09ea0242038c0070bb60db40c385e7011e034404e82e7061e0c341d7862100e215ec2598405010a2024200804b08ee0afc160857881ab01ec3e089068107001c2ed88d10652064c64c832f14c6020c5b040d1829e001c06480c10216027414e813f01ee07bc18e40c9800e136c16b40c18eee293c3ba409d81be1b3a047c007088e036c21e84b309f61324265857b011e171a028c6830166014402c8093000e1a7c0bd8187067e01762f3860108f20272028c683030e001c05985e700a2114c1c980d50af612cc265405181661a0c02880070eba1dec3bc86dd030e179c06880c1032617fc64c8b7b0aaa197c35980c90f060d8464f82b70c3215ec118861b00ba29c2064c36d000e176c223843d01b612cc26586210af60b9c06440d18eba1dca028c0b300a2165a064c2f909f60cfa060cacf030e14d43a381f303d20cc2028c05101271e4c04940b38d06022400380f30c261d4c0ee80890e6602cc3d240b7888e0372059c08900fe1e2c028c4b109b500ae341800700a2207c1b48749090a1e8423c809b00560db423080a9102e22443cd814f0db502a651b8443087900ae1b4848508f21af42a1845d07ce13c40a7802b0f35026e36c809a80a31a0c003804300a202a43a982db0e7102a634188c3015202dc05980bb1ade1cca05dc34d090a11e416d842301621c6205bc0a701361e2c35b872a8153230c34180a9016602dc3ae878a816f150c35e848508f20b6c3bd845d07ce13c40a7802b0ee502a6053809b0fee10643c5409b8a861af404d40a7814e1f4a028c007008602dc3a980a900a21c52054c0a90e7d02de4d180070086230c341802f00a21b2a059c00700a20b5a017c0b300b21e94017879481671f4c3e187910d7a012429c822d07c607e42bd81bd097502a6181873a813712141ee820f0ad205ac0bb823f035500be29c85430f4201240178338812f05ec0cd4091884e0f04611408b81de1e12035c39f0e75014e22383bd184625741fc8175161a09a41124051816222fc1a98161091602c4326404f9a1a001a00dc70d0fca004439940158f821ba400882d6801303fc3a94007800e002400d808b00a202442488161183e00542ae8163135201aa00ac015082a013c04f877c809f09ec0b0887f092223bc60f899715fe03940ff806b0ac60fd435686510cd6014c08d809b1a590056145804f0c221e4c00a409180120f4404540518012022c00d8051009e1c6a028c10500a204640828ae51161022e004801b000e1244048808b11de325c3ba84b30c850246045801b196e001a045c01b0116006c0038009001e2794587408b8b2e1c6203cc7410daa241a00dc009003601e402787a481030414449407f820a355a03cc00910b2155408288668037002400d807900fe1e2c2a783010c961d1203fc01b00f21d4c3c5800900fe001a03cc2dd0011006e00380790f16207c00d800700121d4c03fc2910f49006e0d4801a80f3001c03f808100f21e0439486f91a1e06a40b08d03166e0a4c60f8c570502269203cc07f000e002424580790332081425984c480f3020403c8772810300242a180810e9208d43cd4081800e00242a18081033208d439c82050a8608d418382f709e61d2c70584d509b20442040c0070ee6122c68789be80ff0024181877300fe002418180070352006c3cd407f801201fc730800680ff05ac2b48177095d01e65ef837280bf03b43a4405b891602c4431827c80a3014419c8171067501461858531095d00f6058848b02c20bdc26280e50be61f2a017c93f03ad007638d807b0ee5002600481d9000e00bc01e801d01220b6c35e807902ce03ec2ee876b0c0e2c3c23c8329065e23443e782271596214a00ec03d005e002400382a10039004e05980130a310076028816701f61054092808b0dba1de43b9884300be))) (q (q (ReplayFast.packedGroup 6 0x169c5f687a90766005c39f8027019e146c28c81ad034a0d443c882b9004607340168483001600a2016c6e90f8227244d6818110ba1f2c2a0859d0b4100a6001836906a2001c02186e90f82176c051885d0afe148c2f7402380060da400380430f821ba416b80050eee2a8c0118612804f157c2ab8a390bae0a041418db7131e120c1ac4023800e005c692862514fe00762ea828105062c2c11785e2802f2e3459b81a91a06157c2ab8a3914fa0a04241885c800b001c0018043000a030a005c0b10bb605443648bf90bde2172002c00700062a8c1b44003800e007400180170016111c22a82d7009a008c00385db0bf22d140af886f16b62fec0c98b7b19322f0417883bf14c61964066800505120b22011c003000e005c005845505ae1ba422387cb08a61f0c01d80e71c0600ec003806d193e38b42c381bf069e283c1a58a09097e142a005c007003a000c00b800b1486001c6378239030a064c2ad8bfb11c632640148027003e008c6f586dc80530d0c6138778804f001c45188db0e1d002e003801d1486000c00b801d000e0b5c026802700620b4c5bd800b168a21bc3d586e511b5002e00585110856000c00b801d000e0b5c2ed804d004e00c442a80291932064c5bd87c10dd2027c01640318006005c00e800705ae01344238026805b05745c988a28053176c1798589075d009e00382390ef21b74562401d8006005c00380f30fa6128c00e8b3d0eed007600b800701e61f4c15a84a30c26000c45a860f0a22155404240178052005c0138455077605ec00183910a9e1e2405a808d003900a60148003004e0eec03e4029802e009c0bd8455005a022436c808d00521b4c01987a48053005c01686d9004e05ec22a802915ce03d413b4029802e18bc0164017804e00a400b83bb00a100a60138003195a153c2468028805b20ec2a18054804f009c04180530062001c045810500ba1e8c36c802d07fe019423c849b0942012c2e381ab11de15441b7405d8116017436c802d00961d6c377405d855e0414190870b033a081c3ad815707b100c60018031004e020c0298453000e179c3c487190ef21b7436c83ff0ee6017403d808710ae290c2aa842916e20cd42e38357161a05f412081aa80bb000c00385db013e057403d808719322e4c0c98b7b1486228c5b882211619014e04180270062014c045805d0e31022e08284e91059017600180070bce1e243bc86dd0ef6017405080ad00f6021c64c88ef03262dec42e811503460a1415d818f178d0176001803b000e26544c3815d029e04a402e86d90dba1de4001800704e60614043821d0aaa156c2b18c990b8e228c1f381230a2e0e02029c71b0006001c013808303b2022c3ca869b0f461b64048809300a611e454d85bb11de0f243c7833f05fa106c202853b0b95014e3d1800303b21a6c3c98795000e179c2ed8053085e1e741a4808f06fa38b43c78c9911de064c5bd86a7022e03a2049c0830f461b640018007004e176c4ca8987029e0cfc17389ef075e12cc2bd852d07ce0cdc1c0843306921e74223842c8123020c3d186d9020a000c00380270bb6027c4ca89870dde053c0da833f04120b9c54d89ef019612cc3ce8509086615b2047c349013e19f2045c0310ee502160038583176a146a041c017004d01fe3be88a70dfd01562518c550275009e0188051004e041413040278062014408280268063000c018804d8352309c0c98295051e32645bd8343015e0a0436880b8806300c402a883b000606a402680d700f7192c03cc2fb0572124a038c5130fe900c6316807106e2000c0038d030352176c19084150a9e02bc43282d105261c342ea82810a3614742af86330062300c12785ab0c3e187409c86c480e318b400181a908de340c2a780af0c960a4c0ae828100e21c0c3fb407183522bf44c3899516d6093c4fd812910210136001854f0053192c013c7030f49000e0038003004e00a4026873e8053009c0018007005232043a9405783fa15fc2a340298a86128c62a80190c19009e0018007004e00a4640800700ae03cc45a81b105461e4202bc09700ad00a601380030052001c2ae85db08a60f0c2fe4029800e00a4013845301e61f4c25180710eee0ad430785550b16277a038c0270052001c07987d305ae0a2c26d84a308a601bc2c089de8053000c00b8070804f000c0138029002e001c0798791000e03cc04587d28053000c01384550052015e00b805700a1009e0018007004e013664080f2804f009c03880790eee01343c84079804e01c43e9862d09b6128c3e18007000601bc16a87cb19121e82038c05700a20a8403f4057800e03fc02ac5430e0501463c58543094631545f0860c804f000c00bcc81000d000e00b86f50006009c39c403385522b9a00bc0b300061c5400b873f00f61ce40af80070bce0cbc194824b05da0dfc39e402d820a1b645b8800b161a05f40da8203042e08641088056804f01e4059401d90020aa413240178166000c36a874107a20152001c683000e061c2ed801d08aa000c29c804908a20e541af8349039214740cf898903e9000e001801d08aa02cc00b89bd01260fc200bc0510f22000e00e8683030e005c00e835b08aa014434181870166009c1f8800307c60734295400381c2001c2ed8002804f0fa4218836b08aa1f0c07780fd0442072c01385350a7e) (ReplayFast.packedGroup 6 0x176c0018415003a007c01580190916218c5c68e3b0016008c2a180210f4220c438c80bb02c202c423884ed01ca12f433340238006105400e801f005638ec00240198006105400e801f005638ec00c87730043007c00e82db0e09007e0018007003a1054021801f01c2008c01280210e7e02543e940258fca1d042d682a10ef100860138023003e001c2ed8003005a008401280610daa37c472b8c750d1e0264378402d803e001c2ed8003082a010c089848b02c202c459088bf17a2271c42185d706a604b401685850c3e1b14117822704562d2c2d9805b0a2e0642016c0070bb6000c5c18b810226008c20a804304b62d2c45140278f26009c00c87730542008c39d4027803e01a40014023803e001c001801d082a010c01187c10dd21f4c0e080270f52102401e87c28047008c00f801d006200b43868b390dba027c44c4031804600743f2877907ae11ba016c02d00460074013846b006200cc462820117a900ce3ba82fb00ed00c600e878b0c8e1ef2016c007082a010c3c880190046007c2a1802d16721b7456f8222805b1e4c0038003003e2e34089848b10c6058405882f7098a012c07284bd0cc6034a013c0070bb6000c00f81c102262e345c08b83004e272c02581a313ee103c052828710fa1e5c24389ba804f19cc32c803504ae071200fc01d005a007c0138733151e1c52013c01f005a00740038415008600fc00f8031005a00cc02c8066803f00c400e8027005a007400384150086007c01487d2803f00c400385db00920564026804f004a007c6f88aa903f61bc2027c0070bb6000c5c18b81171a122c5e88a6710c6044c0258658809b2b74587404b825e272a024c02d006500fe053873e80670074002403180321dbc3b9802d800e176c001848b17a2299c431841500861aac05e8e51090e271c0968e3b005a1b0c2c284450c3e2e0410680c7006212dc16b40318e4e2a3438a402d9c76000c00385db091602f44e3812d08460d242438e5113461aac5e88a6710c61b842c284450c3e083438d806b0f2900a61bb8776804f066439940238352009c1118022804f0a0c05582928047000c003846f02262d3c28e8351017d006600e87a4802f01cc4f6400f809e000a005c1010f110016040878a8007000c00586f90fb600140078781136206a42bb881e800b002c0018005103e1f6c37c800f120e1e02007c00b000607b2002c0050006002c3a4854312be1e6a005c0050006003c0058023020213a438d8019092e005c0038023171a2a0c2b1855b0bce176c0588b390cee36d45338181133600a45c386a702a22e3a011c9670033003c002800b020a006403a82610cf2202c3e68b228033000c0628296802f005c00c80050016041400780230e2a259c0164023802e0dc400c8497000e001400180b1150615542ae855b0ac61a0c533867703b61b641ff81f70e96197c2e3835d0d2e00fa00bc00f0032125c0058005000e2a0c2aa80230e2a005c3a14019800a002c013859b003100b634181970c46091c1c94019820a01d430682a10031009e3a9800b000a1cac00780030189008e085826b020a101c1c283408017002c00ecaa3000d005e058899a8017003c001862d0162009c0058017003a06a44e04017801e18b401380b1173a2ce400280170ce9002e007862d004e001400184790016007459b8bed09b61554235860d107601e43d2400b88f2008c1b884950906003c31680b1000e009c5ce815d16722e340028017005a2f6c00585850b6216cc1f9824f0875008e0138003004600745838070804f003c31680b100620124013868301120ffc3a9845d00961a940bc814a804f0124002800f0c5a02c400380330a862ce46da8b9d138e0604643804d12be1ce42798a7d0f8a009c38980570d45013600285430c161dcc39d849d094a29f426d826b1646067c3af4049800a00cc2a18c4c8067003c31680050ea61e2c26d84b10f4900c6007862d016200c4019899b00e100ce018800f0c5a02c4002802308460d343bd87430fee270426d826b093a12940cf84b10ebe2c8a018c00f0c5a000c23c8023003a0e240384023801e18b40588005173a008c4e28b690bae00b459c82cc805b15543c58beb0c19008e00286550fed003e0028003001e1a7c0808967000a003c040817b0b360414306834104260b62007c00502f6003c24b8007000a176c4b38a830aaa29dc47887890eea09cc11d82e705fe10141d7857b10110076124878a801f0014011800f003a00140bd81a90a9e192c1c884170f4a146c2aa82710f9a0514591401d801e001400e80238f160c0c3b9401d892a120c002817b017a06a42a7829307221b8414082830f4a1e4c5c6851b10ba02242ab87a2801f0074002800f11e22c3a00ec005003a05ec02c86db0ea500760bd873b02d61e92002c0070006010c1b48023000a00b43bb80310c2602f4003800300861cfc3e083690bb61e4425b899d119a1f0c1a9804903d6097c0e581ef03f2067c29b8293003a3492018c20b096d00b639f828b0216029c0a687c307ca259c34140058046001c00180430dd21f041b480050eee02f44d881a9160a184c3e184590f220a4c1408283171a146c31c864114e61a742418a2b0f960d8c06c8c750af900a64d681db10ba197c40c4023800e000c02186e90f820da416b80b1000a1ddc55186130fa6)) (q (ReplayFast.packedGroup 5 0x34004854f02b2207a006c00b0c2100260058039000b0004001800700120014374800d0eee003c00885f904ea153c3d4873f096e281c19987d1118600ba008c907003d003e0028e02801b000c00383771a1a007a002c00900020c0c00280590006001c68687530ba2153a002c3bb0006001c00780050a860564534804d0f12003400883330f050046003889519e500361dd800f000a150c534878902b2013436e8003000e176c0068783002205543bd40118006001c2ed8b8301c20dc402286dd0f121e0c13784b91bc6001c00184b9161218fc17a8c8d0869003606c878715c100263c8800d0002000c00380090352153c3708a0d0f4a1ee43d18b4f00261e7422580110ca6160c28d83eb08f216d42af8db309d5004e00385db000606a40058155070d00460d4844b0022194a004c00d0002001c004873b04d6026c34187a11a4a06f43b083fa8023106c6de40098006001c6868008801b1e44000800d11361dca006c001001e1ac43c540018016000c003801700021be400887288003005c00180070002005400681990a86151426d400d800e000c686801a8003005c0018007002a1c6c00b80190a86000c00380af0dc2136c3dc8001132e1e8c0e080248003000c26d87b902c202bc07580e517da1b840058683108600340008012801b000c0b08007108633fc1f68c79135200dc25e84790b0a35dc03740018006001c4218cff0aaa155c539860f0c7a18d432484790cde193c5e884f103fe0104006800119b900660018007003234343994019800632dc3d240178016184400b8777001e1f4c15a84dc802f008c2a18027002e211c001800702c2307c5e0854314d21e2442181c100422f6c00c8c79003a26a200cc00302c22f043bd80190142033407281f10f050086003800302c22f040e088430bb61554095877b004212e41b285a909dd008600180070f06068422480a90c1d005e0018021004e05840038cff1782008c2a185db07a21ce453485210d062c3c4218b8304de005c3a3858300c615542ab860f15d211e427840278e32041403f4023801e0012010c79100420dcc0038003004600840b08bc10ee61e840e082db0f45009600180070bb6058467f8bc1183e002c3d1879510861c943ce84b906ca0334277857f10ba16a423281a30a3d008e5508021801e1e9200fc00701e61f4a00bc003000e176c1738801162e005a00ec6dd000e000c25984b909ca007c00e8697007626546d28636803f001c00184b30972138c1b38337003b1e0c3f9877a8033011c005c003000e1054021801d003e00ac00587d31c7600a2005c01d003e002c3f287e314ce11e4242400b800e) (q (ReplayFast.packedGroup 1 0x240058779068e000c0038cb70fca27e43d585211729002e08288a70d25002600287930001001600380f31a1a000a000c00b000200141b4879b00be) (ReplayFast.packedGroup 0 0x1400083430f820024005877900061c8402c8c270e81000e00280010f82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1047 u5 5) u22 22),Z2055,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z343 7),(R u57 Z1244 57),Z2335,Z3545⟩,⟨(R Z597 u92 92),Z1583,Z2479,Z3925⟩,⟨(R Z807 u78 78),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2810,Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4139,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z441 14),Z1384,Z2366,Z3663⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1606,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3946⟩,⟨Z866,(R u101 Z1891 101),Z2855,(R Z4045 u27 27)⟩⟩,⟨⟨Z164,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨Z482,Z1487,Z2401,Z3820⟩,⟨(R u71 Z740 71),(R (R Z1658 u92 92) u128 128),Z2700,Z3985⟩,⟨Z924,(R u101 Z1932 101),(R Z2906 u128 128),Z4065⟩⟩,⟨⟨(R u7 Z311 7),Z1210,(R Z2275 u124 124),Z3390⟩,⟨Z546,(R Z1547 u78 78),Z2435,(R Z3905 u27 27)⟩,⟨(R u14 Z771 14),Z1773,Z2767,(R Z4005 u22 22)⟩,⟨Z982,(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,Z2060,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z366 71),(R Z1256 u27 27),Z2341,Z3555⟩,⟨(R u14 Z609 14),Z1588,(R Z2485 u128 128),Z3931⟩,⟨(R u1 Z814 1),Z1861,Z2824,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R Z2165 u105 105),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u14 Z447 14),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2377 u78 78),Z3670⟩,⟨(R u7 Z710 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3951⟩,⟨(R u50 Z879 50),(R u101 Z1901 101),Z2862,Z4050⟩⟩,⟨⟨Z187,Z1177,Z2251,Z3353⟩,⟨Z493,(R (R Z1498 u89 89) u125 125),Z2409,Z3825⟩,⟨(R u71 Z748 71),Z1712,(R u101 Z2729 101),Z3990⟩,⟨Z947,(R u101 Z1937 101),(R Z2910 u128 128),Z4070⟩⟩,⟨⟨(R u71 Z322 71),Z1217,(R u37 Z2285 37),Z3430⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1555,Z2450,Z3909⟩,⟨Z775,Z1799,Z2783,(R Z4010 u22 22)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2022,(R u57 Z3110 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4129,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1113,(R u57 Z2076 57),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u71 Z370 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u14 Z2345 14),Z3632⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1592,(R u121 (R u113 Z2529 113) 121),Z3937⟩,⟨(R (R Z833 u49 49) u145 145),Z1868,Z2834,(R Z4035 u27 27)⟩⟩,⟨⟨⟨Z153,Z4151,Z153,Z153⟩,(R u7 Z1148 7),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u14 Z453 14),Z1463,(R Z2381 u78 78),Z3696⟩,⟨(R u7 Z719 7),Z1634,(R Z2645 u123 123),Z3956⟩,⟨Z891,(R u37 Z1908 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4055⟩⟩,⟨⟨Z247,Z1191,Z2258,Z3373⟩,⟨(R Z514 u27 27),Z1530,Z2415,Z3895⟩,⟨(R u14 Z759 14),(R u50 Z1729 50),(R u101 Z2742 101),Z3995⟩,⟨Z958,(R u101 Z1941 101),(R u57 Z2922 57),Z4075⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1222,(R u101 Z2304 101),Z3491⟩,⟨Z576,Z1563,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3915⟩,⟨Z790,Z1818,Z2795,(R Z4016 u22 22)⟩,⟨(R Z1017 u92 92),Z2031,(R u57 Z3117 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1124,Z2126,Z3227⟩,⟨(R u1 Z396 1),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u14 Z2349 14),Z3645⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1598,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3942⟩,⟨(R u65 Z849 65),(R u37 Z1876 37),Z2841,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z160,Z4161,Z160,Z160⟩,(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),Z3321⟩,⟨(R u14 Z457 14),(R (R Z1471 u30 30) u157 157),Z2388,Z3756⟩,⟨(R u7 Z725 7),(R (R Z1654 u92 92) u128 128),Z2692,Z3981⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z1912 37),Z2886,Z4060⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1202,Z2267,Z3384⟩,⟨Z529,Z1537,Z2427,(R Z3901 u22 22)⟩,⟨Z765,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2755,(R (R Z4000 u22 22) u27 27)⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4082⟩⟩,⟨⟨(R u7 Z339 7),Z1226,Z2329,Z3505⟩,⟨(R Z593 u92 92),(R Z1579 u27 27),Z2466,Z3921⟩,⟨Z802,Z1831,(R Z2805 u114 114),Z4020⟩,⟨(R Z1021 u92 92),Z2051,Z3158,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1050,Z2056,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z344 7),(R u57 Z1245 57),(R u14 Z2336 14),Z3547⟩,⟨(R Z598 u92 92),Z1584,(R Z2482 u128 128),Z3926⟩,⟨(R Z808 u78 78),Z1848,Z2811,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4140,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z443,(R (R Z1388 u89 89) u92 92),Z2367,Z3665⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1614,Z2594,Z3948⟩,⟨(R u50 Z868 50),(R u101 Z1892 101),Z2856,(R Z4046 u27 27)⟩⟩,⟨⟨Z184,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R (R Z1495 u89 89) u125 125),Z2404,Z3821⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3987⟩,⟨(R Z938 u27 27),(R u101 Z1933 101),(R Z2907 u128 128),Z4067⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1212,Z2276,Z3424⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1550 u78 78),Z2437,(R Z3906 u27 27)⟩,⟨(R u14 Z772 14),Z1787,(R u50 Z2770 50),(R Z4007 u22 22)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4124,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1058,(R u57 Z2067 57),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z367 71),Z1288,(R u14 Z2342 14),Z3609⟩,⟨(R Z625 u5 5),Z1589,(R Z2486 u128 128),Z3932⟩,⟨(R u1 Z817 1),Z1865,Z2829,Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1143 7),(R (R Z2166 u105 105) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z450,(R (R Z1392 u92 92) u123 123),(R Z2378 u78 78),Z3689⟩,⟨(R u7 Z713 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2619 u52 52) u179 179),Z3952⟩,⟨(R u50 Z880 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2863,Z4051⟩⟩,⟨⟨(R Z188 u66 66),Z1182,Z2253,Z3357⟩,⟨Z494,(R (R Z1499 u89 89) u125 125),Z2411,Z3854⟩,⟨(R u71 Z749 71),(R u50 Z1724 50),(R u113 (R u101 Z2732 101) 113),Z3991⟩,⟨Z948,(R u101 Z1938 101),(R Z2911 u128 128),Z4071⟩⟩,⟨⟨(R u71 Z330 71),Z1219,(R u37 Z2290 37),Z3443⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1556,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3910⟩,⟨Z776,(R Z1813 u97 97),Z2788,(R Z4012 u22 22)⟩,⟨Z1002,Z2025,(R u57 Z3111 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1115,(R u57 Z2080 57),Z3211⟩,⟨Z386,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3633⟩,⟨(R u14 Z653 14),Z1594,(R u121 (R u113 Z2532 113) 121),Z3938⟩,⟨(R u65 Z840 65),Z1869,Z2836,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,(R u7 Z1149 7),Z2188,Z3317⟩,⟨Z454,(R (R Z1468 u30 30) u157 157),Z2382,Z3752⟩,⟨(R u7 Z720 7),Z1635,Z2679,Z3958⟩,⟨Z892,(R u37 Z1909 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4056⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1199,Z2260,Z3375⟩,⟨(R Z519 u27 27),Z1531,Z2418,Z3896⟩,⟨(R u14 Z761 14),(R u50 Z1732 50),(R u113 (R u101 Z2745 101) 113),Z3997⟩,⟨Z961,Z1957,(R u57 Z2924 57),Z4077⟩⟩,⟨⟨Z334,Z1223,(R u101 Z2311 101),Z3500⟩,⟨Z577,Z1568,Z2462,Z3916⟩,⟨Z791,Z1819,Z2799,(R Z4017 u27 27)⟩,⟨(R Z1018 u92 92),Z2033,(R u57 Z3118 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1125,Z2135,Z3231⟩,⟨(R u1 Z398 1),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2356,Z3647⟩,⟨(R (R u14 Z674 14) u142 142),Z1600,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3943 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1883 37),Z2843,(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z161,Z4163,Z161,Z161⟩,(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),Z3322⟩,⟨(R u14 Z458 14),(R (R Z1472 u30 30) u157 157),Z2389,Z3757⟩,⟨(R u71 Z733 71),(R (R Z1655 u92 92) u128 128),(R (R Z2694 u114 114) u124 124),(R Z3982 u27 27)⟩,⟨(R (R Z915 u66 66) u114 114),(R u37 Z1913 37),Z2888,Z4061⟩⟩,⟨⟨(R u7 Z303 7),(R Z1203 u22 22),(R Z2270 u124 124),Z3385⟩,⟨Z538,Z1539,Z2430,(R Z3902 u22 22)⟩,⟨Z768,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u50 Z2758 50),(R Z4001 u22 22)⟩,⟨Z971,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3000 57) 60),Z4085⟩⟩,⟨⟨(R u7 Z340 7),Z1227,Z2330,Z3506⟩,⟨Z594,Z1580,Z2470,Z3922⟩,⟨Z803,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806,Z4022⟩,⟨(R Z1022 u92 92),Z2052,Z3166,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4119,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1051,Z2057,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z362 71),(R u57 Z1253 57),(R u14 Z2339 14),Z3550⟩,⟨Z599,Z1585,Z2483,Z3929⟩,⟨(R Z810 u78 78),Z1851,Z2815,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2161,(R (R Z3236 u64 64) u191 191)⟩,⟨Z444,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2369,Z3666⟩,⟨Z705,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2615 u49 49) u52 52) u179 179),Z3949⟩,⟨(R u50 Z873 50),(R u101 Z1895 101),Z2858,(R Z4048 u27 27)⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R (R Z1496 u89 89) u125 125),Z2406,Z3823⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3988⟩,⟨(R Z943 u27 27),(R u101 Z1934 101),Z2908,Z4068⟩⟩,⟨⟨(R u71 Z320 71),Z1213,(R u37 Z2278 37),Z3425⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1552 u78 78),Z2439,Z3907⟩,⟨(R u14 Z773 14),Z1788,(R Z2777 u22 22),(R Z4008 u22 22)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),(R u57 Z3013 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4125,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u71 Z368 71),Z1296,Z2343,Z3610⟩,⟨Z641,Z1590,(R Z2487 u128 128),Z3935⟩,⟨(R u1 Z819 1),Z1866,Z2830,Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),(R (R Z2167 u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u14 Z451 14),(R (R Z1393 u89 89) u123 123),(R Z2379 u78 78),Z3690⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2627,Z3953⟩,⟨(R u50 Z884 50),(R u37 Z1906 37),Z2869,Z4053⟩⟩,⟨⟨(R Z189 u66 66),Z1187,Z2254,Z3359⟩,⟨Z497,Z1527,Z2412,Z3866⟩,⟨(R u71 Z751 71),(R u50 Z1726 50),(R u101 Z2736 101),Z3992⟩,⟨Z952,(R u101 Z1939 101),(R u57 Z2919 57),Z4072⟩⟩,⟨⟨(R u71 Z331 71),Z1220,(R u37 Z2291 37),Z3445⟩,⟨Z573,Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911⟩,⟨Z777,(R Z1814 u97 97),Z2793,(R Z4013 u22 22)⟩,⟨Z1006,Z2028,(R u57 Z3112 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4131,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1120,Z2117,Z3225⟩,⟨(R u1 Z389 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u14 Z2347 14),Z3635⟩,⟨(R u14 Z659 14),Z1595,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3940⟩,⟨(R u65 Z843 65),Z1870,Z2837,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,(R u71 Z1158 71),(R (R Z2191 u44 44) u171 171),Z3318⟩,⟨Z455,(R (R Z1469 u30 30) u157 157),Z2383,Z3753⟩,⟨(R u7 Z722 7),Z1646,Z2680,Z3959⟩,⟨Z895,(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z289,Z1200,Z2262,Z3380⟩,⟨Z525,Z1533,Z2420,Z3899⟩,⟨(R u14 Z762 14),Z1734,Z2753,Z3998⟩,⟨Z966,Z1958,(R u57 Z2925 57),Z4078⟩⟩,⟨⟨(R u7 Z335 7),Z1224,(R u101 Z2317 101),Z3501⟩,⟨Z581,Z1569,Z2463,Z3918⟩,⟨Z794,Z1822,(R Z2801 u114 114),Z4018⟩,⟨Z1019,Z2034,(R u57 Z3123 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z401 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2358,Z3651⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1603,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3944⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R Z1888 u5 5) 37),Z2847,(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z162,Z4164,Z162,Z162⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),Z3324⟩,⟨(R u14 Z459 14),(R Z1473 u157 157),Z2392,Z3813⟩,⟨(R u71 Z736 71),(R Z1656 u128 128),(R (R Z2695 u114 114) u124 124),Z3983⟩,⟨Z917,(R u37 Z1914 37),Z2889,Z4063⟩⟩,⟨⟨(R u7 Z304 7),(R Z1205 u22 22),(R Z2273 u124 124),Z3386⟩,⟨(R Z540 u73 73),Z1541,Z2432,Z3903⟩,⟨(R u14 Z769 14),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2764 50),(R Z4002 u22 22)⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60),Z4087⟩⟩,⟨⟨(R u7 Z341 7),Z1228,Z2332,Z3524⟩,⟨(R Z595 u92 92),Z1581,Z2472,Z3923⟩,⟨Z804,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2807,Z4023⟩,⟨Z1023,Z2053,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,Z2059,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u71 Z365 71),(R u57 Z1254 57),Z2340,Z3551⟩,⟨(R u14 Z605 14),Z1586,(R Z2484 u128 128),Z3930⟩,⟨Z811,Z1854,Z2817,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R (R Z2164 u105 105) u122 122),Z3257⟩,⟨(R u14 Z446 14),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2372,Z3668⟩,⟨(R u7 Z707 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2616 u49 49) u52 52) u179 179),Z3950⟩,⟨Z878,(R u101 Z1896 101),Z2859,(R Z4049 u27 27)⟩⟩,⟨⟨Z186,(R u71 Z1175 71),Z2250,Z3352⟩,⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R Z1497 u125 125),Z2408,Z3824⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2722 u49 49) u181 181),Z3989⟩,⟨Z945,(R u101 Z1936 101),(R Z2909 u128 128),Z4069⟩⟩,⟨⟨(R u71 Z321 71),Z1215,(R u37 Z2281 37),Z3427⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1553,Z2444,Z3908⟩,⟨(R u14 Z774 14),Z1791,Z2781,(R Z4009 u22 22)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2011,(R u57 Z3106 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1075 u69 69),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z369 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u14 Z2344 14),Z3613⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1591,(R u121 (R u113 Z2525 113) 121),Z3936⟩,⟨(R u1 Z823 1),Z1867,Z2832,(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,(R u7 Z1146 7),(R (R Z2168 u105 105) u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u14 Z452 14),Z1447,(R Z2380 u78 78),Z3691⟩,⟨(R u7 Z716 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u113 Z2636 113),Z3955⟩,⟨(R Z885 u22 22),(R u37 Z1907 37),Z2875,Z4054⟩⟩,⟨⟨(R Z190 u66 66),Z1189,Z2256,Z3372⟩,⟨Z500,Z1528,Z2414,Z3868⟩,⟨Z758,(R u50 Z1728 50),(R u113 (R u101 Z2738 101) 113),Z3994⟩,⟨Z954,(R u101 Z1940 101),(R u57 Z2921 57),Z4074⟩⟩,⟨⟨(R u71 Z332 71),Z1221,(R Z2299 u173 173),Z3446⟩,⟨Z574,Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨Z778,(R Z1817 u97 97),Z2794,(R Z4015 u22 22)⟩,⟨Z1012,Z2029,(R u57 Z3116 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1123,Z2124,Z3226⟩,⟨(R u1 Z392 1),(R (R Z1335 u89 89) u92 92),(R u14 Z2348 14),Z3644⟩,⟨(R u14 Z665 14),Z1597,(R u50 Z2560 50),(R Z3941 u22 22)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1875 37),Z2839,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z159,Z4160,Z159,Z159⟩,(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),Z3319⟩,⟨Z456,(R (R Z1470 u30 30) u157 157),Z2385,Z3754⟩,⟨(R u7 Z723 7),(R Z1653 u92 92),Z2683,(R Z3980 u22 22)⟩,⟨Z901,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1201,Z2264,Z3382⟩,⟨Z526,Z1535,Z2424,Z3900⟩,⟨Z764,Z1749,(R u50 Z2754 50),(R Z3999 u22 22)⟩,⟨Z969,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z4079⟩⟩,⟨⟨(R u7 Z337 7),Z1225,(R (R Z2325 u105 105) u125 125),Z3503⟩,⟨Z583,(R Z1574 u27 27),Z2465,Z3920⟩,⟨Z801,Z1825,(R Z2802 u114 114),Z4019⟩,⟨(R Z1020 u92 92),Z2035,(R u57 Z3124 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4138,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1128,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨Z440,(R (R Z1339 u89 89) u122 122),Z2361,Z3661⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1605,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3945⟩,⟨Z864,(R u101 Z1889 101),Z2850,(R Z4043 u27 27)⟩⟩,⟨⟨⟨Z163,Z4167,Z163,Z163⟩,(R u71 Z1169 71),(R Z2218 u105 105),Z3325⟩,⟨Z460,Z1476,Z2394,Z3816⟩,⟨(R u71 Z739 71),(R (R Z1657 u92 92) u128 128),(R (R Z2697 u114 114) u124 124),Z3984⟩,⟨Z921,(R u37 Z1915 37),Z2891,Z4064⟩⟩,⟨⟨(R u7 Z305 7),Z1209,(R Z2274 u124 124),Z3388⟩,⟨(R Z541 u73 73),Z1544,Z2434,Z3904⟩,⟨(R u14 Z770 14),Z1765,(R u50 Z2765 50),(R Z4003 u22 22)⟩,⟨Z976,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60),Z4089⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1242 57),(R u14 Z2333 14),Z3525⟩,⟨(R Z596 u92 92),Z1582,Z2476,Z3924⟩,⟨(R Z805 u78 78),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2808,Z4024⟩,⟨(R (R Z1046 u5 5) u22 22),Z2054,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
