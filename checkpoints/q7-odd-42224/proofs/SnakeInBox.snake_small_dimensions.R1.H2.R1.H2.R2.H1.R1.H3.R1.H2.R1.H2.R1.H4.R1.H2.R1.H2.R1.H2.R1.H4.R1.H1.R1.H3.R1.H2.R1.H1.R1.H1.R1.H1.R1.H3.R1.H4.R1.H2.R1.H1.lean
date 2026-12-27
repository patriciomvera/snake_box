import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 53331750395921) (lf 8855504637150434525356)) (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 62126769446953) (lf 136903762026649) (lf 17249018089)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3219847)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 66528037642313) (lf 3211601))) (node (node (node (lf 581639) (lf 1278019) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 8855446076609906966728) (lf 140203907735787)) (node (node (lf 5570207763) (lf 12482895930) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 14832853147) (lf 68727664902236)) (node (node (lf 121506840682645) (lf 131955623329876) (lf 121506840682645) (lf 121506840682645)) (lf 1423172670513905708) (lf 53332690051105) (lf 3326223)) (node (lf 1351717) (lf 7969930299079227113608) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062946280693907620) (lf 120960776315076) (lf 508967238281003056)) (node (node (lf 98966516727957) (lf 117660629778496) (lf 98966516727957) (lf 98966516727957)) (lf 1482805) (lf 123709890977949) (lf 140754603065534)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 1144019321196232862) (lf 9445746397716005191840) (lf 3211559)) (node (lf 99517413531813) (lf 128657491869900) (lf 15906726059) (lf 12482723847))) (node (node (node (lf 385055) (lf 105564659515436) (lf 385055) (lf 385055)) (lf 12819226791) (lf 122060220711062) (lf 974899)) (node (node (lf 117657945956486) (lf 17046683715) (lf 117657945956486) (lf 117657945956486)) (lf 16711590057) (lf 9298167940976811344028) (lf 141304224751841)) (node (lf 53328528744465) (lf 11953832472922519257092) (lf 531485236149411910) (lf 3350935)) (node (lf 6912598055) (lf 15906611405) (lf 132507057873069) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 32438747488291) (lf 62128917192721) (lf 69826572574827)) (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (lf 91882494582086001678942224) (lf 136903761928345) (lf 8523849851)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 12550750362) (lf 140202833862871) (lf 3285391)) (node (lf 8265006124671624773776) (lf 40136939708425) (lf 132506789404901) (lf 3195229))) (node (node (node (lf 1630343) (lf 14228357204) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 5839167571) (lf 140203773485287)) (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 53332555817045) (lf 17181941980)) (node (node (lf 990879889489084564) (lf 123159664394326) (lf 990879889489084564) (lf 990879889489084564)) (lf 1423205656265392172) (lf 53332622934048) (lf 3277079)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 136905372803241) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 13892911144) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 12148056213) (lf 123709890928845) (lf 140203706269886)) (node (node (lf 10671579287) (lf 16913301628) (lf 10671579287) (lf 10671579287)) (lf 12953575601) (lf 1892581) (lf 3244331)) (node (lf 1026915284316102818) (lf 7315529805) (lf 1941613) (lf 1105987))) (node (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 26941189365801) (lf 119311441764505) (lf 67078128812082)) (node (node (lf 18143619768329) (lf 117661166649416) (lf 18143619768329) (lf 18143619768329)) (lf 16711688345) (lf 1826911) (lf 141304224555201)) (node (lf 10625756950164884619280) (lf 125908377247941) (lf 16040927463) (lf 3342661)) (node (lf 127005338427555) (lf 1695823) (lf 139104396091621) (lf 16644104312)))) (node (node (node (node (lf 4630585349) (lf 136349643374616) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318601250) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 11879456905) (lf 126455917625396) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 9150562459341049888920) (lf 8523833451)) (node (node (lf 119859250970779) (lf 16912449615) (lf 119859250970779) (lf 119859250970779)) (lf 8389140539) (lf 140202699612319) (lf 3178761)) (node (lf 2617548835) (lf 360328107062231048) (lf 136905372803303) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 15436316774) (lf 40133852209157) (lf 40133852209157)) (lf 59926403915789) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 46730922074117) (lf 136351925076026) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 68725987057749) (lf 572024230805094494)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 140200686117039) (lf 123709890961617) (lf 3277083)) (node (lf 10773096719422698307588) (lf 876611) (lf 9150634525732254580904) (lf 1277959))) (node (node (node (lf 95118293082253) (lf 15302197288) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 531476438915366934) (lf 9445818464107210014928)) (node (node (lf 2080579607) (lf 1695811) (lf 2080579607) (lf 2080579607)) (lf 7919255590) (lf 123709890863261) (lf 141304359002305)) (node (node (lf 14966579351) (lf 138553901154406) (lf 14966579351) (lf 14966579351)) (lf 1153027620231053472) (lf 1892515) (lf 3211569)) (node (lf 25841275035683) (lf 7315628109) (lf 68727060930637) (lf 1695879))) (node (node (node (lf 1433759) (lf 15302230060) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 136903762043081) (lf 991351)) (node (node (lf 17593863946248) (lf 131954818023496) (lf 17593863946248) (lf 17593863946248)) (lf 136352328220824) (lf 69825498701911) (lf 141303419248833)) (node (lf 123705863954589) (lf 125358554316997) (lf 1071984270166769830) (lf 3342663)) (node (lf 26940786663461) (lf 909391) (lf 139104396091565) (lf 10470227992)))) (node (node (node (node (lf 1105927) (lf 11544002604) (lf 1105927) (lf 1105927)) (lf 129204227498147) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 139650057355316) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 6241869851) (lf 8255135803)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (lf 4362510381) (lf 9371954918370892693662) (lf 3211535)) (node (lf 11476967587) (lf 119311039013061) (lf 128108608430249) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 17046929534) (lf 40134926016521) (lf 40134926016521)) (lf 95119232770189) (lf 50583239802900) (lf 62129856946225)) (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 12839492374438441861196) (lf 69826908110942)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 864796144299262110) (lf 123709622460577) (lf 3277089)) (node (lf 125905424130211) (lf 1794253) (lf 7449960491) (lf 11543085063))) (node (node (node (lf 139271) (lf 138549740404776) (lf 139271) (lf 139271)) (lf 16040468655) (lf 999917878962077846) (lf 9445818464106941382832)) (node (node (lf 5838725143) (lf 1867843) (lf 5838725143) (lf 5838725143)) (lf 12953493673) (lf 139103053717661) (lf 141304358904033)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 130307497435301) (lf 3244349)) (node (lf 56628003282983) (lf 14027432077) (lf 13429734148749316948012) (lf 15033171975))) (node (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 136904298930389) (lf 7986798679)) (node (node (lf 10268876937) (lf 14227767375) (lf 10268876937) (lf 10268876937)) (lf 1531963) (lf 69825364451359) (lf 9482761497348356702400)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3260747)) (node (lf 468400752277372964) (lf 1958095) (lf 130307497500845) (lf 102264782405656))))) (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 1400875) (lf 62128917192777) (lf 9298240007367613317292)) (node (node (lf 5436088337) (lf 109963242962996) (lf 5436088337) (lf 5436088337)) (lf 62125695639569) (lf 136904298930377) (lf 17249018073)) (node (node (lf 1270064574955216914) (lf 1867855) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12752216234) (lf 123710025195735) (lf 3227907)) (node (lf 123708011454609) (lf 1035945575865442438) (lf 66528037642281) (lf 3244369))) (node (node (node (lf 1122439) (lf 13423050824) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 14967070875) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 136353669906516) (lf 121506840682637) (lf 121506840682637)) (lf 1423205656265441332) (lf 53332689952801) (lf 3277077)) (node (lf 24741763391523) (lf 8560226109437932765320) (lf 136904835899561) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 11274838056) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907596) (lf 990910679573102740) (lf 508967238012370992)) (node (node (lf 116558702772373) (lf 123158187999296) (lf 116558702772373) (lf 116558702772373)) (lf 3557187621) (lf 139103053766869) (lf 140754602934462)) (node (node (lf 10805829783) (lf 15436906598) (lf 10805829783) (lf 10805829783)) (lf 1581121) (lf 9445746397716005126304) (lf 3227943)) (node (lf 125905692598437) (lf 1679437) (lf 1958123) (lf 12483354682))) (node (node (node (lf 647199) (lf 11543273516) (lf 647199) (lf 647199)) (lf 16040583343) (lf 123709622509781) (lf 1007699)) (node (node (lf 1253401) (lf 13422420040) (lf 1253401) (lf 1253401)) (lf 16711590041) (lf 9298167940976811278492) (lf 141304224751809)) (node (lf 53330676293657) (lf 117111747322053) (lf 531485236149411878) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 139104127639781) (lf 15436144742)))) (node (node (node (node (lf 1327238) (lf 15302066200) (lf 1327238) (lf 1327238)) (lf 58827831861283) (lf 101553310987325458780586000) (lf 62129856929839)) (node (node (lf 11879456909) (lf 117659824472116) (lf 11879456909) (lf 11879456909)) (lf 91882494649641645491191824) (lf 9150593986187843240136) (lf 8389615723)) (node (node (lf 120409073885339) (lf 16107044943) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 123710025162911) (lf 3293443)) (node (lf 8265006124671624741008) (lf 44535120453641) (lf 136904835916005) (lf 3277149))) (node (node (node (lf 1122313) (lf 14362574934) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 6107603027) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 15302344762) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 68725987057755) (lf 140754468831452)) (node (node (lf 990879889489084556) (lf 15302574166) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691405487) (lf 53332622835744) (lf 3162395)) (node (lf 24741763391493) (lf 630851) (lf 132506789159081) (lf 3219847))) (node (node (node (lf 756688309946753158) (lf 116559507521576) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719399) (lf 1761367) (lf 141303419363537)) (node (node (lf 17044108140563) (lf 136352327729216) (lf 17044108140563) (lf 17044108140563)) (lf 12148048020) (lf 139103322218709) (lf 141304359002361)) (node (node (lf 12819095707) (lf 17047519358) (lf 12819095707) (lf 12819095707)) (lf 12953575585) (lf 1925349) (lf 3309867)) (node (lf 1026919682362613922) (lf 6241755205) (lf 68727060930667) (lf 13422362631))) (node (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (lf 35737416622125) (lf 123709622509769) (lf 8523817079)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 16711491737) (lf 53332690034775) (lf 141303956250849)) (node (lf 10625756967207516225552) (lf 116561924391109) (lf 131407277777095) (lf 3211591)) (node (lf 783718705347707014) (lf 663631) (lf 132507057823949) (lf 16912449543)))) (node (node (node (node (lf 1409392645) (lf 138548666662936) (lf 1409392645) (lf 1409392645)) (lf 96218878664867) (lf 132506252353741) (lf 69826438324327)) (node (node (lf 14026940553) (lf 131953475846196) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 9150593986187708924056) (lf 8523833435)) (node (node (lf 88521223397525) (lf 16913129596) (lf 88521223397525) (lf 88521223397525)) (lf 3959857197) (lf 140202699579551) (lf 3211529)) (node (lf 2886000675) (lf 468414498119122952) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 16107405424) (lf 40134925950981) (lf 40134925950981)) (lf 3984712917445207425036) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 68725987057741) (lf 69827176611950)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 140200686117023) (lf 141302345474265) (lf 3326235)) (node (lf 10773132750418740527108) (lf 876635) (lf 1925227) (lf 1278087))) (node (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 531472590289027094) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 14227767363) (lf 47830836387863) (lf 47830836387863)) (lf 7919255574) (lf 139103322218653) (lf 141304358969585)) (node (node (lf 14966841503) (lf 139653412798566) (lf 14966841503) (lf 14966841503)) (lf 565315) (lf 1925283) (lf 3309873)) (node (lf 2751782947) (lf 14027432133) (lf 68727060930605) (lf 14227767303))) (node (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 119311441666201) (lf 8523800679)) (node (node (lf 17593863929864) (lf 136352864600136) (lf 17593863929864) (lf 17593863929864)) (lf 136351522816152) (lf 53332690001951) (lf 9482770506747171700960)) (node (lf 123708011454623) (lf 1630279) (lf 1908841) (lf 3162443)) (node (lf 22542605918217) (lf 1712335) (lf 132507057627309) (lf 92369177608216)))) (node (node (node (node (lf 73735) (lf 12080873524) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 123709085524113) (lf 110621361578709332299202606)) (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 6376087579) (lf 2072701)) (node (node (lf 121506572230805) (lf 123159530176596) (lf 121506572230805) (lf 121506572230805)) (lf 8389140533) (lf 9371950412022486253726) (lf 3244303)) (node (lf 1351843) (lf 128107668971721) (lf 136905372803301) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 94569274638376) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125901) (lf 46734747664404) (lf 62129856716849)) (node (node (lf 117108525703317) (lf 12885549120) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 12839492372788973043788) (lf 141304358887647)) (node (node (lf 6375596059) (lf 131956428636256) (lf 6375596059) (lf 6375596059)) (lf 1144019871287689390) (lf 141302345441441) (lf 3326241)) (node (lf 99517413499043) (lf 1925325) (lf 549499634927362090) (lf 11543830572))) (node (node (node (lf 253969) (lf 139649252048936) (lf 253969) (lf 253969)) (lf 11745452199) (lf 122060287959190) (lf 9445818463007429755056)) (node (node (lf 84023517438318590189256710) (lf 15435874371) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953493657) (lf 139103053652125) (lf 141304358904001)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 1062977070777794724) (lf 3277117)) (node (lf 6912548903) (lf 14832738501) (lf 13429788191944845393964) (lf 15033491552))) (node (node (node (lf 2214731785) (lf 139649520484396) (lf 2214731785) (lf 2214731785)) (lf 62126769446957) (lf 123709622493337) (lf 974951)) (node (node (lf 14563877013) (lf 14228774996) (lf 14563877013) (lf 14563877013)) (lf 8254873627) (lf 69825364418591) (lf 3162371)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 66527500755017) (lf 3293515)) (node (lf 468396903785332744) (lf 1712209) (lf 139104127393965) (lf 105563317338136))))) (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (lf 32438613270563) (lf 53331750363153) (lf 1957999)) (node (node (lf 5436219409) (lf 12080242740) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 123709622395033) (lf 16712016089)) (node (node (lf 1270064576834289691) (lf 1867983) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 12752216218) (lf 140202833862875) (lf 3252619)) (node (lf 7084274890716363292816) (lf 1646665) (lf 62129453998121) (lf 3342673))) (node (node (node (lf 1237127) (lf 1278031) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 3025491222364862709779) (lf 116560715481146) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607913) (lf 122060556427418) (lf 140754468831452)) (node (node (lf 121506572181645) (lf 138552693194836) (lf 121506572181645) (lf 121506572181645)) (lf 1423205656265441324) (lf 53332555735073) (lf 3211543)) (node (lf 29139809902627) (lf 8560262138234951729288) (lf 128108474212521) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 109962437656616) (lf 110511187435657) (lf 110511187435657)) (lf 1062944631225090188) (lf 120960776315028) (lf 508966138500743216)) (node (node (lf 116560313385109) (lf 15302393920) (lf 116560313385109) (lf 116560313385109)) (lf 3557072917) (lf 121510733455517) (lf 1153061708313116862)) (node (node (lf 12819112095) (lf 16107995248) (lf 12819112095) (lf 12819112095)) (lf 4362477601) (lf 9445746397715736690848) (lf 3309863)) (node (lf 125906229469349) (lf 5436448837) (lf 16040943787) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 109962706092076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 119311441764553) (lf 1007667)) (node (node (lf 18143619768341) (lf 13893173320) (lf 18143619768341) (lf 18143619768341)) (lf 12953395353) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 53330676293649) (lf 125907840344261) (lf 531481937547149350) (lf 3195205)) (node (lf 127004935774371) (lf 15906480269) (lf 130307900350637) (lf 16107044871)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 10994520702001000833058) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 14026940557) (lf 123157382692916) (lf 14026940557) (lf 14026940557)) (lf 97318524526761) (lf 8265118743802991411352) (lf 8389615707)) (node (node (lf 102265185861787) (lf 16107823216) (lf 102265185861787) (lf 102265185861787)) (lf 4362559541) (lf 140202833862815) (lf 3326211)) (node (lf 8265006124671490523280) (lf 44535120437257) (lf 128108608659657) (lf 3211615))) (node (node (node (lf 22541129293829) (lf 15033663584) (lf 22541129293829) (lf 22541129293829)) (lf 7315267629) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 46732801122323) (lf 126456320278586) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497287824) (lf 68725718605909) (lf 16980476124)) (node (node (lf 990878240020267148) (lf 126458199326806) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691405471) (lf 53332488618016) (lf 3195163)) (node (lf 29139809902597) (lf 876621) (lf 136904835670185) (lf 10200743943))) (node (node (node (lf 900812294652502150) (lf 117659019165736) (lf 900812294652502150) (lf 900812294652502150)) (lf 7449485359) (lf 52232641372183) (lf 132507191877809)) (node (node (lf 1677910035) (lf 138551351017536) (lf 1677910035) (lf 1677910035)) (lf 3422871575) (lf 123709890928797) (lf 141304359002353)) (node (node (lf 14966579355) (lf 131956831289446) (lf 14966579355) (lf 14966579355)) (lf 17248559295) (lf 1876131) (lf 3326251)) (node (lf 1026919682631049378) (lf 7315497029) (lf 62129722712109) (lf 13422878792))) (node (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 136904298930391) (lf 8121147495)) (node (node (lf 17593863946260) (lf 15302459464) (lf 17593863946260) (lf 17593863946260)) (lf 105565197238424) (lf 69825498701915) (lf 141303956250817)) (node (lf 88521357631641) (lf 125358017413317) (lf 16040911047) (lf 3227975)) (node (lf 1035923583015338118) (lf 647239) (lf 132507057823917) (lf 16912539772)))) (node (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 123709085556881) (lf 69826438324271)) (node (node (lf 11879587985) (lf 136351522422836) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 1794139) (lf 8523833403)) (node (node (lf 88521223397517) (lf 17046683727) (lf 88521223397517) (lf 88521223397517)) (lf 8389091381) (lf 8265145767599913156766) (lf 3227913)) (node (lf 225203073663139875) (lf 468418346611163144) (lf 136904835915977) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 16644276344) (lf 22541666230281) (lf 22541666230281)) (lf 97318390292621) (lf 51132995510293) (lf 1974385)) (node (node (lf 46732801122309) (lf 139650460008506) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 68725718556749) (lf 69827176611934)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 123709890961569) (lf 3178785)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 7449976939) (lf 11274616839))) (node (node (node (lf 112711552966797) (lf 131952670539816) (lf 112711552966797) (lf 112711552966797)) (lf 495422350444281894) (lf 531476438915268630) (lf 8892402629997261095088)) (node (node (lf 5838675991) (lf 14362001475) (lf 5838675991) (lf 5838675991)) (lf 64874541793302) (lf 139103053717709) (lf 141304358969569)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 581699) (lf 15906709733) (lf 3178813)) (node (lf 56627600613411) (lf 14832771277) (lf 62129722466349) (lf 14228185172))) (node (node (node (lf 1695919) (lf 131952938975276) (lf 1695919) (lf 1695919)) (lf 26941055115281) (lf 136903762043033) (lf 8523800663)) (node (node (lf 10268893333) (lf 138551887888456) (lf 10268893333) (lf 10268893333)) (lf 136352328122520) (lf 69825498701855) (lf 9482770506747171569856)) (node (lf 88521223381137) (lf 56630687899719) (lf 66528037642343) (lf 3195211)) (node (lf 26940786663433) (lf 1695943) (lf 139104127590605) (lf 94568200896536)))) (node (node (node (node (lf 188423) (lf 12483526714) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 132505178546321) (lf 110621361574202983892762670)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 4501428942933745877018) (lf 8389615725)) (node (node (lf 121506572230797) (lf 15302557780) (lf 121506572230797) (lf 121506572230797)) (lf 8389140525) (lf 1843297) (lf 3260687)) (node (lf 11476983971) (lf 119311039013001) (lf 132506789388489) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 98967321215016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739076749) (lf 50583239688212) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 13893107776) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 123709890978005) (lf 141304358756543)) (node (node (lf 6375596055) (lf 136354475212896) (lf 6375596055) (lf 6375596055)) (lf 1144019871287689374) (lf 9445746397716005191888) (lf 3178789)) (node (lf 125905692565667) (lf 1794255) (lf 16040960235) (lf 12080021511))) (node (node (node (lf 385041) (lf 98967589650476) (lf 385041) (lf 385041)) (lf 12819226795) (lf 118761685827734) (lf 1007735)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 16711688373) (lf 9298167940976811344076) (lf 141304358772929)) (node (node (lf 53330676293663) (lf 139654620758136) (lf 53330676293663) (lf 53330676293663)) (lf 46734143692805) (lf 1892455) (lf 3309885)) (node (lf 3154436131) (lf 15906480325) (lf 132507057873125) (lf 1867783))) (node (node (node (lf 3288473609) (lf 102266661453876) (lf 3288473609) (lf 3288473609)) (lf 62125695672337) (lf 136903762026697) (lf 974935)) (node (node (lf 14563942553) (lf 14362992726) (lf 14563942553) (lf 14563942553)) (lf 549471593488007194) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 123705863938193) (lf 127008023060679) (lf 66527500754985) (lf 3342667)) (node (lf 468400752277372936) (lf 53331750395977) (lf 9298240007368016167116) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 62127843385361) (lf 62129856929895)) (node (node (lf 2951695242168969035784) (lf 13893009460) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 91880723694654925561987088) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 123710025195679) (lf 3260675)) (node (lf 8265006124671624773784) (lf 44535120453701) (lf 66527500509225) (lf 3178845))) (node (node (node (lf 1368199) (lf 1695900) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 1810525) (lf 17181941996)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (lf 1423205655862738988) (lf 53332622934096) (lf 3227927)) (node (lf 29140078338083) (lf 8560262142083443769480) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 11274936360) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693858444) (lf 118761551593620) (lf 132507192107241)) (node (node (lf 116560313417877) (lf 126456722931776) (lf 116560313417877) (lf 116560313417877)) (lf 29140413874196) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 14966595743) (lf 16644866168) (lf 14966595743) (lf 14966595743)) (lf 4362469408) (lf 9445746396616225063072) (lf 3195179)) (node (lf 125906229502117) (lf 6241787981) (lf 1925291) (lf 12886007872))) (node (node (node (lf 1187975) (lf 11543371820) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 136903762043093) (lf 679987)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (lf 16711688361) (lf 9298167940976408625308) (lf 141304224686273)) (node (lf 10625612834976808763408) (lf 125908377215173) (lf 4353927054535982366758) (lf 3227973)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 139104127639725) (lf 16107233392)))) (node (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 10994736874783114616866) (lf 123709085556937) (lf 62129856897071)) (node (node (lf 10805715081) (lf 15302295604) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 9150593986187843240088) (lf 8389615675)) (node (node (lf 119857371906203) (lf 16644694136) (lf 119857371906203) (lf 119857371906203)) (lf 4362559533) (lf 140202699612375) (lf 3350935)) (node (lf 1335331) (lf 468418346611163204) (lf 128108608659625) (lf 3244383))) (node (node (node (lf 22541666164741) (lf 1867932) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 29138736029701) (lf 131953878499386) (lf 29138736029701) (lf 29138736029701)) (lf 434227) (lf 53332555767885) (lf 2089087)) (node (node (lf 990879889489035404) (lf 131955757547606) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200686117051) (lf 141302345490653) (lf 3244315)) (node (lf 88253503491431971867082756) (lf 876623) (lf 8855486620552901755048) (lf 10201653272))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 3154468903) (lf 531476438915366982) (lf 141303419347177)) (node (node (lf 47830433718291) (lf 139650862661696) (lf 47830433718291) (lf 47830433718291)) (lf 3355754518) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 17248559265) (lf 1925351) (lf 3178801)) (node (lf 1368103) (lf 5167947789) (lf 68726792478765) (lf 1105999))) (node (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 123709622509721) (lf 8121147479)) (node (node (lf 13745371906056) (lf 126457259802696) (lf 13745371906056) (lf 13745371906056)) (lf 136352328220840) (lf 53332690034719) (lf 141303956119745)) (node (lf 106113677910173) (lf 125358554284229) (lf 16040911015) (lf 3260743)) (node (lf 1384489) (lf 778319) (lf 139104396091597) (lf 17046757502)))) (node (node (node (node (lf 4630814725) (lf 11275567144) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 14027071633) (lf 138550545711156) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 6376104027) (lf 8255266875)) (node (node (lf 121506840682651) (lf 17047347326) (lf 121506840682651) (lf 121506840682651)) (lf 8389091373) (lf 9371954918371161129118) (lf 3162383)) (node (lf 11208532131) (lf 468418346611146760) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 16912711804) (lf 40133852274697) (lf 40133852274697)) (lf 130304007577771) (lf 50583239802948) (lf 62129856946257)) (node (node (lf 10182981059645083369476) (lf 12885450816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 483379) (lf 12839366271999406669900) (lf 69827176546398)) (node (node (lf 6375612447) (lf 15302656096) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 141302345474257) (lf 3211553)) (node (lf 99517145063587) (lf 1695949) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 112161729937549) (lf 136350717116456) (lf 112161729937549) (lf 112161729937549)) (lf 12819243183) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 5838659603) (lf 15033172035) (lf 5838659603) (lf 5838659603)) (lf 7919157270) (lf 121510330736797) (lf 141304358969537)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 680003) (lf 15906676933) (lf 3195197)) (node (lf 3154452519) (lf 15906513101) (lf 68726792233005) (lf 14362402902))) (node (node (node (lf 927837191354318982) (lf 136350985551916) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 123709622493385) (lf 1040503)) (node (node (lf 10268893321) (lf 139651399532616) (lf 10268893321) (lf 10268893321)) (lf 1116998272785121432) (lf 69825364451415) (lf 9482770504547611443392)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3244363)) (node (lf 26940786647049) (lf 1827023) (lf 139104127590573) (lf 98966247473176)))) (node (node (node (node (lf 319495) (lf 12886179904) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 132506252353681) (lf 132507192090855)) (node (node (lf 3422724115) (lf 109963645616186) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 14967087323) (lf 8389501021)) (node (node (lf 88521223348365) (lf 126458065109076) (lf 88521223348365) (lf 88521223348365)) (lf 8389042221) (lf 53332690051153) (lf 3293455)) (node (lf 1400995) (lf 8560262142083443769540) (lf 132506789388457) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 102265856147496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 792728653582860428) (lf 121510599237829) (lf 508967238281003088)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 139103322218715) (lf 140754603065566)) (node (node (lf 423355959239458838) (lf 138553498501216) (lf 423355959239458838) (lf 423355959239458838)) (lf 1144019871287591070) (lf 8302034753247350751392) (lf 3309861)) (node (lf 125906229436579) (lf 1925339) (lf 1941739) (lf 12080701492))) (node (node (node (lf 647185) (lf 102266124582956) (lf 647185) (lf 647185)) (lf 16040452267) (lf 999917878962077846) (lf 974931)) (node (node (lf 86871620378758) (lf 16912449603) (lf 86871620378758) (lf 86871620378758)) (lf 12148088985) (lf 8265136760400524181660) (lf 141304224751857)) (node (node (lf 35736342700049) (lf 139654889193596) (lf 35736342700049) (lf 35736342700049)) (lf 46734412128261) (lf 61029808136231) (lf 3326269)) (node (lf 6912532515) (lf 13758931085) (lf 139104396091627) (lf 1867911))) (node (node (node (lf 5435957257) (lf 105565196386356) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 119311307448473) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 15033172047) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 123708011454621) (lf 963883583378350214) (lf 57731273269289) (lf 3178833)) (node (lf 468400752277356552) (lf 62128917192781) (lf 9298240007368016167084) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e2270c4e7077213825b0c93916bf152449b4b5d8192116a5adc54912992d66012802908c12d5e3e1807696ab15244634b53819213a422d4b518a92152c3194b4f8b8a08825a6c0511697002c5a4c1b5042e08fa5a3c2d10cca1a825a2c6890d692d0e0288175025d2d06346868b07692cfe3d486fb000d1d9e3d38766967b092c3204b3b81aa03ba3b2c6b90a4e14a409a840308120d840b387650f561cda59cc4b10c8a100c1e28ab8966f033407747158f4e1c5259ac0d508a12cce33d8952966319f449a49c393860192597c4d908912cb618d88ce96571df41da4b29855e0b52593c94b0a92254a592c46508892c8e20283949643029c0794b1f816603ca58ec57706ba15942b081df0c0e2602567c4b108712b361be8acd159d2c6e331843896330344066898c962f0b1c3338438962b13a42304b1383aa1592588c0d50cfa0b4a180c10706011d3e14e828f00ed0a1e143874f00c92c3e38c806485570aac1a84b0d829a0442585c5950d0d2c26032877f0f521c5a583c42908712c160e382ca9607100c2964b018eee0ed257fc16301d92bf61ac843c95f716843434af9807603ca57bc66d12a52bd6053812e95e702cc21d4af187ca04ba577c1ab03fd1de63c58709876a1c243bc4aed81922862575c055048d2ba60eb82d095cf076c2b24ae5807603ba571c47513912b8610d824495bf1614201839495bb19ec0ed82d095b7007400f82d495b3076c2bf81fa95af130c2244ad5837a002a569c6230cb22b4656183330a1a1b1a567c54f07812b362818456958b1ecc5624acb8aa2002a564c82f158f15244184ac5931e20ba561c2a9052a01da560c3310d812afe2ef8aba957b107403b4abb8bde0f0255cc6a10cc61a343458439086e0ed405a8ab786c21dcc3d487628dfb1bf43b983b4956b0a14204864495670c1425186c8956316f4318826304be0c0a0c6c6770c1a15e44b74187830e01a40c64aaf80fa01ec1a34aad829a128c28b46b98852114235bc6b90cba1ada555c6610cca1ad2554c17702f2230a553c67705a52a962428a6e95470b2c550c1c710a12a7e10b8302953b144c03b4a9b8cfe0bba510c21514ed281e5108a069533183431f4a978b921ab254ac6d10d4d2a4e1be846095230c040b78a8f842a01da546c4d30fe12a2e3ba83b4951307141654a878a1a1b0a542c6cb0d512a0e18788b2950324fc18e886e94ff041c0aa4a7d866a0cdc03b4a7b8d9e29e628486c294ef041c03b4a7589a61b3c3544a73842e0c22538c0bb148929be0bc80fe94db11743eb470f876a1c3c3be4a6b93ca1f7a50ac32b142929a627886b494cf26941814a65934a0c2251ec3050612051451e4a63851a01da530c00b043a0c0a52fc9ab00ed297619a830294b702ec07f4a598b4e1a1a52bc4d30d5125c64b882ca94ab0c64186885e94a70cc4199807694a312c42964a4f88b6201a526c6cb0d0d292e18d88129493085c1204a4786320c6c43c4a4589b21112521c5530781290644a8a3f8636256a51ec25d00ed28ee18c8876947315d4428854910a528de0dd82ca946b1b4c3434a338aea28c64fb880a945f1ab42fb880a930f1a942a58986945b0f741ed86a494570b843fb4a2989061b843434a278bd21a92512c6230d81288e2f886a49443283c1d283a706ca109a3b7c7a10edd287e1b883a08617085c1854a1986fa1172503ca19140d28762d288c494371f1c4c788c494330e9c1d28363084d285e15782c6942b0cb403b4a1384ae051403b4a118f8e263a507c3f307ea0e9a506c7bb131e21c2149c29300ed282e44787bf131d28261978304940f0e9c1d283d306e1281637389f89407060407f40c7818e03fa500c429087527fe2f6829f08321bc432d49fd80ee27ee109800a93f317c435349f78a9220324fac549112127ce392872d8f561cb24f8c7e7001527be3f4800a93db27b414b829b119127b643082a510e927ae3df800a93d317dc35349e7852e27960e185a50401278e3dd800a93c306d400547478f561d1a4efc80b0f5e263a4eec5f70d59276e16f82e510fd276616f889493af1f5447d807693ab1f1c00549d38f86002a4e8c6cf1185273e2a48382939b1ba435449cb891211cc49849b38bc626ca4e4c58b0d0d271e0a6810e8c1f183c30389c580ca0ed44e1c7190f561dd24e0c4cd088926fe2cd8686937b136435449bb899611124dcc303033e002a0a4c14901bd26de08584a4936b136435649b38bea0f024d8c54911dd26be26884c1078126b603280410e2e1ea438849ab820e0c124d4c0bf0595269e33d8562934b085c00549a380a2091a4d0c771133f01943878720933b0cdc028807683db014404d419d833a07b24cdc29f06a126660b9818300ed265e1738844932b10a43344993848e090c0cc8222932323b43e6898f8a9a002a4c6c00700ca1bfc3d587189317001c382c7050e0526262f486a6930f12fc26783c0930b01a403583389307029c1654981800e0ed438187a70eed25fe1df84e4854f107c153865892fb001c387870c92f70194144874f8e2e1ea43a7497985fe090a4bbc17d02e201da4bac17f06a125ce31386c092e306dc00547018e321c0437f81d3000d25be0ed856292db131c26d83c092d70784307856292d30364279896788a2199c169496586ce11024b1c57512892586458830f10ed) (ReplayFast.packedGroup 6 0x8c5de8bb9053e19fc1608bb30b560bca5dec4a70752266453081ed004600ac34d842f15a22ef450a8a530ce20c543fc88a9113a1f0445088b5055e0b4416980b3163e1a243598a17087a05841298191002e2c625dec4a7133229840f6867f05822ee602382f294c31fd40598a17034210e421e866306b21a842e488710b3a156a0f6c3a913321a6c2178ad109c2129c33f82c103da29845dc82f2977717241234bb98d3610bc27081ed053e129c2d58bb3004e1ebc10080b3176f068458b4bb38d3610bc27084a7062a2e7c54887f90166285c21c843d0342198c1ac86a10b92156c4554a9189c22b44510811715212e7e25380a7024a2c5c21c81a10cc6091c532c5c90d41298614f8a61173e1ebc0598a1703421f7c21e85ed0b3a29925cfca1514a619c45cf8bb10b260df418a88b5055e0b4434486b3159b073c302857094c316ac53080270f5e08040598a778342285a0f6c29f02f607b2530ca150ce20c543fc80b3055e0b4450b81cf034208024ccc3a914ee008c022804913322b3434d842f09c20c5442f8023173a13741f1804503022b4407c8127020e298403b4acd875229dc011804500922664015869b085e060407184a7053e0d445bf86db159a2e7c5d98315107e22d445686890afa076c35081fb0b9222ac0d082c50b3a2eb6532843c973f0c5445a8b9f114d29de506842f07520b9434d818109c20a7c5d68a77004a03fc0538125142e068412385ed0fbd29de34d842f09c2060414f81ed13320d4436d8a7717661a6c2178181053e13840f6899916fe038c1a886db159a1a6c21784e1094e0c5441f88b5115a0abc34481db0d420b542e488ab019203fc0928bb595aa091a5bfc4e11442046c185c30b001528865ce8a2107c2137253bc69b085e13842538a7716fe029c092864f162e06841234b7f894e29dc0538b7e9333038c34d842f15a228544cc8bb11767164c5c34bb1862a20fc4568baf855e2b724ccc42f0d362b4418a8998975b1a6c21783a909c2060414f81ed01c62b442398671062a26641a886db01f629dc3f787d7173f1a24157899494ef19c418a869b085e13840f68a770b3a193c4558a2195a213845ce84dd07c6049c510824294ef129c2178a771152229c2b784291536149c227835907f60dcc1d14a7795a213845ce84dd07aa0f6c0f68a7707060e8a53bc5f307c61954093862514ed2e76250830496ff2c5c21c843d0342198c21483590d4217245bf4ad1876e0ef426e499993320cbc3e18a5293331a6c566856d0ade28543f787db09e21f5a2b7c8a9116a13c445341ed883a07b21d4c67f085e1a6c16086f108322b445ce829f173e0ea45d680e3030212144cc8acd0a8a0114274856e975b19fc16082f297571ecc50a881c975317cc32b4999853e1064378869b01c606042428acd0a8a13a424f85350adf0c541a8856d968a1fbc50a88b48a6b026c1f1805109c90ea6160867f0de22e7c14f84190b56196c32c85e10ade0ea401184190de2196429a8b8d0942127c2a2899904c6097c18a8307174914d629a831506a228545d243a98de20a7c160867f173e16ac4ff84190b56196c1f0842f075211ac1b883a30cb200a42b6838287530dc41d4456f80d6060c0238633013608f42b78200973b2b4443d82af0cd61a2420c86f1103205fc4ca886d08d615145b2c4e90d692b463788b6515a220625b2c6f10cfe0b045cf86f108320a7c5ce869b085e14743578b65062a2e941978975105d2e9e1978350974b26bc40e4ba3804a008c3d98aa50f5d2e862c986230cb12b4620c88690f7613044d7862115a221a45c6859d10e12e7e20c829f07ee2db441385ab02fe151424282f2973b18842f0865697370cbc10d8975060e0a3c14e8a769733294c03b828f06a12e5601583a696cb0a7c2f6859d0cb62db44ff841d09c21f6c4a08a5316ca05bc1a84a9b885210da0cec19d05822a6a5c9c21b0605287600383cd0e1a0d843b08768833b28740ce4a6586b2156a0cec19d0ce22e4c18f886114ca2e6405987fb00922e525ccc315113622f450b81a1103e134426083c1043609145cbc11d06112e5615780a7103e2a9406482d294cb0c5444d8b93063e218434d88c5085e070c2ad83db09ba12843e38a6497270abc338831f10c222f445d88b7094e17241f088c50b4a070c2f685e511920f043508663103e13044618439086e02cc59c87fb04ce012410081cf05a106762b984a7033a1fec0598a17087210f40d0866306b2231435085c90ab5067618a889b063e21840248b83118e15d446488c50bda06725c8c9951181067643087c7118e15d44f688c503862794120821503392e3e2a4885095ef1f8c0054acd8cd619bc57b8917102a24d42c98acd170d2e3632c865b07c216f41e0418182ee06042704b8b929a15244a24b898c0a1aca5c3c47306fa2e0426e849f08ad2e162a4880a95ef19ac57b4b838a922312566c48506fa2b345c0c3db07aa0e7a5bfc55b12552df610f830896f706a44284b79804e00a42b84b77865e0c141a8810715852dd6284845696e726bc40b4b7196e2161c2bd885296e321142be88ee85471edc2c387cc85270a8c1494b6f96aa23124bfc3bb12fd2db61fc83f30cb110ce219866896d710a42294b698ba625125b3c4030c892d9603b86270ca6195c2ce83d508452d8e56e84e78a92)) (q (ReplayFast.packedGroup 6 0x198c216842b000e1a8438685cb0ba21c3a55bc6dd065e29e2543c7f101662c5c21c843d0342198c1ac86a10b922a1c41740478cfe0b040238a65852e0bca362c54b0fbd159e14e828f00ee28540838307043626ba023c4a7008e1f443d789af01660c543e1850b962e086c21c81a10482198c53240478cfe0b0402382f281ef01ac0348340808f05fc26084a7085e1a6c023850b01ee159c36289750dba0c543fc88b501661a2458b843d0d4206841ac85c911562a1e2d2855a8d8b294c15782d3062a03243fc88af116a2c4434488a70d66286430688ac8acf0abc23583150ff22c44453450b87e60fd440180b3087210f4214835911fa11ac48285a5073d03de260817f008e285455b40478836011c29a4045808a03dc40c44338dba2e9a07bc87110d2152c4d740458ce2159c25381ed0d3610bc0c08485008a0a5c07b829d051e20cc3d98817069201dc2c1858d10721a24219882b01ba142c5d984588acf129c0f6869b085e06042428045052e03dc14e828f04ce0d2454384850d3610bc0c084a7062a22bc41f87c30b0601dc2b388b50dba14342a286c507f6181432145678b060c5424286890866229c06e850b08b20dcc1be8567115903de42480f7055e1b7448b8689120a2eec21988fc97770fd41fb8b9388b2032416a81db157315244844a87808a0a3c14e834901c62e4c4e7458d8dba2a1a29bc54f176103de1fb83f30a8901160228ab901ed14be18a881c81ef1a6c217818103da0d4417286dd0a6e14bc34d842f076e25fc24284a710662dcc41c82af0b061a24417843310562ecc22c80c901ee0b541d381db0b1a20c25d9c37306fa20c42b3c1db0c1a159a55ccab914c12e4e5d189af0236086c1834a6194c20c544514a61862a29842a588aa88670abc2194ab9808a25d429b82e50a5e1b740f68b9f090a129c1578ab707ea243442489170b06241455c80f717260d641cf858d1212076c5d5c60d0ac52e4e1fa8a9b08b223f255cc485154a283c064858d05aa076c4844433953610cc5834ab7972626ba535c69b085e0edc4bf8a1514c30c545d2404583da011222fc54917610ef61be845e808b1a6c2178045062a0ef41db8baa877b038c5308b9f17450ede1db83bd09c9298618a869b085e011424281810d3a294c50a88af116a1a24359860d14bf2984456469d87ee0fcc34e4045890a060420d80450a6a127c34ec34d0a89048618f819d03da0e14253869d0242218c43388750fea02cc50b8439087a198c21580170d42172c50ec5d107532adc1da41218ce21a6c2178ad109c20e1425383a9143a05bc0908267052e0a3c5e6807682431a6c21784e1143a0484091815707520e142538a5f0f5e29ac3db80b3163e2f340fb8b1694bf2f2c25383150d3610bc54887f9115e22a444e88a10166294458b83ff03422eec55c4a1d97960ea425383150d3610bc2708ad1070a2ecc1338297051e2f3452f87f9115e22a444e88a1143a20fa5e6c7cf0f921f6c3f387af0f6e28760598583162e10e421e8017034a10b41578adb143a2ce25dcc6fd0ec52ece5e583a9062a1a6c21784e10cfe0b045cf82f314d62ecc51085a5115529ae011802714d50ea634d842f09c219fc160817b053a01445dc83a897971a6c2178ad1094e2f1c5e68a15065e00643e787c90fb61f9c3d787ef055e0b4416980b317952f3618a87c30ff222bc454889d0f82228452980b3055e0b4416988b517972c5c21e86890d66005c0c886a10c6e1844528816116312f1e34d842f09c201ac0bd829d00a22e7c09384a109ba0eec1f0897913251a760ce869d178d2f2601580fe978f0c7c5e1c2e5178620ea5e0cbc105a12f0e18f8871170f0abc5c34bc183b62bf25c3cadd15fb1524439499990e61d962a488708d3b1a6c217819d03020c7c0f68bc113321d9414b828f0ce21a724e7c30b00ed1a76133869b085e2b44270869d0056008c03b830b062a22bc41f858303fa273c455469d84ce1a6c2178ad11786129c5c380250f9e1f2401487db0fce1edc34e87d708e603fc1d080a715f92e1e253831504ce1a6c2178ad109c201dc18588af107e22a444e88a10b061a74453847301ba03fc053811b087210f40aa8663167213a42898527116a18dc358469d8b060abc54d8b0716721a74219430b820e0c2a3b2c31f033a07b434d842f15a226645e184e10302129c1728765004a008c01487b7055e2e7c07f87df08e61f5c54d83590746163456e87e28ecb067434d842f03022f04172899916fe19c43b2802b094e0c7c0ce81ed085e1a6c18a88af11562f1c4538bb10b1a2e1a38ec7a10e392f1e18a883f0b0622ac58382c5139e07ea3b2c69b085e067418f81ed17822664270818116fe0b945688bc3173e0c54457883f055e22ac3b2847301fe032416a89cf83b6152445647658d3610bc5bf84a7062a22a42c188ab055e227407188a715362c1c1ac80b5139e163445681db05aa1d941e28bc50a4d1d963b28bc5889a15924e7cad1139e0e8a5e1c3d5084d2f061a489991782008c4cc869b085e13840c08ad1178200943ed8671173e03fc23987d7062a1f0c19787ef09e215b25e0c69b085e2b4450a8bbf85ca2ef65d8831514c3152445549998d3610bc2708181053a011402883a981360f5426e84a1024e1a6c2178b9f09c107b6253867f05820ea44cc8a6103da) (ReplayFast.packedGroup 6 0xfa43388ae501de21241c4859f0b1e243458e8908830319c41578adb094e060414b85670f6e1f3c3e487af135e02cc2d9843d06b61f0a0c0c4a703021ebc4d780b30a1506064d784e109ba1b745cd40dd88be010c022831501ba23943e6889f10460c2c47289af09c2179447640dd88be010c06e831511462e94172853681bb129c34d842f030207b406e87d10f661f9c4d785b3043610cc13382970f6e13943f78533865e0c0a272c58100461f243e780250ce20abc56d86890d421a742e887d70f8611bc4e144338fa2129c3d989af0b66008c3e487cf004a1a6c2178181173e03fc172853308de1edc4ba87d7065e2a6c3f7835b0d121c8435040dd83da1a6c217818108660edc41980dd10721b741978351053a163206ec581094e19c441288210d3610bc1db82af15b6060434486a10b9617442728267052e0a3c14e881700ee1c843e1882b014e0b1423780dd179207fa272c4a701c619c434d842f076e208441286890d42172c2e88701105e17245da83e3173a13923e1cb17087206b40d2842d08562602390c5810ce20abc56d869d04de0a0c31c86b109f613dc4e247018d120abc56d8a1505a61acc5a280790c2204f403287210e361d843d3877d0e4e0ed421584f7087202b406d458d865e1b742c68b98886710cc14b826703da19c415784a706160fdc1f483f511a224344248581120a1a7447e846f17251a7633882af15b610a454d8b0706ba02b416281ff03f200e41c481d708a60364298c70100c90c2e14e828f00ee285418544338d3610bc0c0843303da1a6c2178181094e14c448689170d121a842e4890505ca212434e8bb5023a0c1234ec6710d121a842c088d107d20abc56d869d05a60b443598b4508de075c31b813d11fa2a6c06b844d06ba0e54380803900c914c626e84e1935e086c5cb824289bb129c2e486a10d1226bc2f2894a83db19c4157869b085e060414f86f106a20cbc16980c903da1f4401187b30fde26bc5cf86890d66178407f86050a62195a0f6c69b085e060414f86f106a20cbc33884a703da29ac41c841f0d121acc35086050b92195a0f6c69b085e060414f86f106a20cbc2538b9f03da172435084dd0d12245a0f6c29f06a207b40288a1507f20fcc32b44dd853e1bc41a88a1500a2049c4bc85e1135d117e02188bd103e26bc18a889b04362e5c22f82450bca231222fc7c7051b2b544624043808a0c7c253867f085e1a6c568804310de2194438845f09261fd40598a17159e10f40d0866308520d64350886d0b92156c14688650f76167c2c788750702100c22b84e90a4d0a3641d803b15ca0a34064887515be0dcc22e445f863e2f0c430428d8b0e1724438867110ce218c3dc8a17159e10f40d081ad034a10b4215835906b6001c2ad870d0b121d84439877d03b6158c2da83b480870a34021829708bd0a3614684a7008a0c54455869b085e1384568867f0582273c3fc80b3162e10e40d086630d42172457584dd093e0bcc18a87f9016610f41ac8b17034210e433186a10b92156c21488a7085e124c3e1858f0702115a4d2c9a500c9273e021828d177d267658b843d03420d642ad858917611be62938387089d117e18a828d08be22aa146c0430df20a5c4ce828c92d725ac3ef49c3814e03fa146c69b085e0a7414784e115a20a344e746f9808a010c217867f0df2124c4e1802500521f6c3d780b3159e10a453649c38d3610bc2708b9f0cfe0b041468a9100a22d2c17946f980861be4172899d8fbe1edc157896b95ba1dce2a487e28df31a6c21784e103020a345bf8b9d00a213741f0800b042e090a146c69b085e2b445e38a148087011418f84a70f8a22dc45d87c71172230c18a889b00861fec0598a17159e10f446281a10cc610ac1ac835b06ba1a842e4855b0ae60674133828d108200ec57281a5163e07f40b081d716310a362b98671117622dc3e289ed0b1e2c0c2e588c702b605841da896b1385010e46184a70ce20c5444d82af0d3610bc2708ad10cfe038c02188c90df216042018b030a4e055c09b88c509d21dcc13386430c0a0a3450e86c71339287642088bb0f8a095c16882ad03ae01e40328167134b1c5c3d48734851b1f1c146829900ee0c2c19b899d919e18345aa47738d3610bc270831511361f1c5cf877315aa06723b9c69b09c21f1c56884a70b920f8435084dd0d1212845ce88cf024e0cd44ce419d934a0902021c2af063e18d402189ed1082048e4628add16a9010e31a869b085e138446184a70ce20c5444d82af0f8e22ec45b87c515a20c7c33f8b9f0086210446285ed02460674331868b159e10dc05a80ad06b62d043bb87730f4e1ea43818797000e17640e98b46833b17b427087c715a206745108051176906762f6819d15ba162446340438d3610bc27084a70ce20c5444d8b9f0cfe011c0218663086e0d64462870f8bda14d60e1855a80871a6c27087c715a2129c35085c90086048e091817502da2a3c121404389c21f1c568819d14422e7402184dd07aa14d20cec7c7033a0cdc19a807700a207b64bc8126833b233c37a81218d66181432940478b3e2312022c31f094e0e140ce81ed02420114338804710c6219c43488750fea02cc38789af0b662c5c21c843d0cc610ac00b8a1d0d41011e25380470e1f2a1c3f888330f622084412881701662c5c21c81ad034a))) (q (q (ReplayFast.packedGroup 6 0x5562da86b082131c740324047821219fc16082f302aa19c415781091006011c02180b311a20fa418a88a3142e067448083f707e6150c36e8917113e1bc448681ef068107a606a82d4833b06845678663138617240ce4155821219fc16082f302aa07a40848047008607b418a8671055e011c1a886dd076e227c378843303de1474084889d11421fe40598a17068302cc34482af15b60b4416986b3168a2c440c880cd04a618340f185370e8210f43d5801705ff1bfc00341ed885e0b0417f869b069a07b41a0805500a20abc33882d1076e073c5a284e90a82150c212839d13ca25e20f6c2af0ce219fc21782d105a60edc34486b3168a13a42a0854308321244225831507e2181433882af113e2b6c28e867f058222743fc80b3019a285c29b84e10b9222ac0f6865282ab0424023804302a907a60848047008610bc1608155062a1fe445480b30e062b3c0d08663138617245758247048222ac02881e9018a04a217fc6fb14a5055633f842f05820554179842f0582278417f41558df62852084c04702120abc1728849120a2b7455c4109808e010c390835105ca137436e86f114ce04240aa41f183b607ea0aac3150e02055450b88ab014e1c620aac1a115d6090445581e9025203d40058213043201dc0aa83c083d3284c4fe41098ce217240f882af0b9204241db899d09c104261578adb0b920c5450b883f116a22bc0d681a50d12138445584ad096a1c1444f8109025604a411d80f50016055403b8249070e13a435886050c1a09940f488ac82ab141c0aa4109894604241c3824900ed227e169813d16890e1e2c188a1113a1bcc1fd853f090a11bc44f8387114d07c65a189ed014e0fec3388315107e22bc2c18a170c8a07c44ba499d8d121dda380c05116861c04123477d8b062512386c0c908b90e1e214838714011bce31f86450c120a0c4e24387880e0e1c03284530e36035c4c544dd808e1c8417283510086273c38686f309ba2874258831511561c6405380fb01ea2c1c0058ad5114e090422d821315391c66097812900aa284c3be80768de7273c26e867f0d36011c39083510de6010c17289cf0e1a26bc18a8719014e04bc09480551156284c4ce8076942704241e0800b15aa27ee10c8240933b273c18a80470e420b9445583510e1a1df64fd8ad504811c662588315133a22aa386ca130db613742e484b113860c54331889d0f82228441f88af0b062b3c21b80b5015a2ce413782830016063c003870d0dfe1d843d5877d0e322d0403283ff14a204dc2934a1d80d201445a1812b014e03ec07a81110946116c18a88a9114e12c45834a138b921374258831509c222d24f6c051168603e404d49cf8e42299a4e1c4b10d4126be0288b43048e029c0d087028e43010c02382e50e422ef24bcc315115525d615782d0868304ac4ba814b0682044412e83b9077e08fc56a85fc92eb04ac121814b04ba0d023bac0fb0a811c863908a148e0712c458b4095812a284a17fc19d05fe1c0a37dc0510e0506c600381b10df61ea439e4047903e19fc160804705e11c0e062812e8a6f094c0c884ad096a13f43c7878d0f4e1eac38187430eea001c1da81ad0c26078a023c0470a6d193628685430c9a1b1a484c2a1052201da29bc53703011dde21886688a6f1f1c53342ff84760c0a023c0470086060412b87c7117a14dc03b8051012a2d0c09580a702160bfc50b81a1048a2314382c5f90bca0f0229bc145029604ac11a8308867b10ac334428d8206001c382872e808f060402387c7117a19fc34d828d02f205d453e86f4851b011c3e388bd00860cf429b8a7d00a20a343bb4537919e1a24157867105a62d140648536867b1f1c45e80430cfe1a6c37a872114f90cee19e8071067523f620d853e8a6f13a429b48e5876a18643ba87ab0f3914de29b8b90808f011c3e1c841055e048a390c05116861ddc380c0a714ed011e02180470a3a1c02023c7210ce21f1c45e88c3062a226c023815702ea05142968a7d00ee0fec46782630d121acc35085c90c6e195c46440478ce20c5444d87c7117a010c4f0877700aa014402388c914fa233c34486b30c1a2dba023c671055e0b440e787c7117a010c023820101f201240948423020e196413180768eef04ac17f823e8e43010c2588701862a226c55488c30ce21f1c45e89e10e0213a40a98b45119e0cd45a680768e0315042a1848501f62d0c094812f02160bfc02a824107821784212469d877608822c7c4e908ad163624f86c28acf0f841f182428a6f11bc22d450b91462d5a272c6210d81138634486a089bb0c54454445f87aa0f8432b4433862a22ba1dbc31511690c2e0598b1683030c5444d40458bda156a021c31f008a206418f804510d2010c4d7854b10e103762de86c0808b129c06e80450086117c0c0867f05821fc441180b3162e10e421e81a10cc60d64350882f0b92156c18581ed10650c2e25380b3162e068421e8359105e17242ad835b087210ac2168017104a20843d8869b085e0edc4bf82af0ce2172c3e183b516e61ddc2c787a710621c0c00381df05a107b62cf82f283032984253818111ca1ffc3e680b30ace26bc10d8b97176e08fa0c0c2af0ce2129c56d818107ee0fd440180b3162e10e421e81a10cc610a4216842b06b21a8447e89050b92156c0f680c908c107b6482835b11a2) (ReplayFast.packedGroup 6 0x309c622830f0d6a1acc15b862d15ba0b4461c80cd03ae074c5e48b0f0c121cb4623c10316a130c634a8c2d186203b2622c66b17f21a546138c45110221fc15b862d155a1ba437386b50d660b440668003111a224c61c860903ae160c5e48c1d161d311634a8c2705620b1c61281ad1559310e1a182f69883063c4f54c3f84fe057c1a34c3d82b204f40764c3b8eae1e4427e8b070796280261cc42b092e10e261bc2bf182930d60b08c22986710ac25484ed093930a60d183288937126c6144c318d2a04f435a4c2f8e2e2c3c3b182ff085a10e421d83cb06c130b609b86b4985726940b54c2981460a3260bcc17161d309e1f883ef0d6130961ab8668984700d41418409010d308634a8c1f89ea1ad260ec27717b217342ea875697b3191432083ff17b1306e34a8c198c221aca60bc2ff182b10b433441238246216460a8856909321241e04c15907e1aa43718841061e20ec4ee885081270e941cf80930095304e0e3855a98232524607c54d113d30360dd889e9817120c57d4c098a5618ec35b4c07885612a421c45238c86148c35b4c058be21ab2601c67512610ab65ff894680e301c403482ac9803178c3564bff8a9a27ba5fec54912392fee45e83c097f3007400d80ee97ef21844ee88c497eb29545f9c9dd11552fc620686fd0efd2fbe2fa85e317db221c1e04beb8b7a146a5f4c16310592f9e0df89d497cb1a545344be38d2a2f5a5f0c4a917bf12bc5954bdd880a0ff45de4bdb952e19025ecc6090ead29a633a8a6897af19cc30686b2972306ec401412382462e425eac70b17a71db41bc4bd18b4e2dda5dac0b3058d29b62388afa9163166c329463181aa2b92091c631024629b445841238c62048c5da4bcf8da21aa25dacbb50d512f364a78bcb8a92251a5e4c06502121d2c3988bc7841e2f0e08182fc977f27744a34bb591961b444ae86e7176a25525dec4ed09ea27125ddc03502c203ca5dac695176a251a5dbc03b0b0a07fa5dac6770d6618342a4894e976713a45494bb1946e27ba091c63102452e9621680cd01492e7e4348abb10e9048e35486e302452e76216843882470adc0914b4d805e2d325cdc6e50d5518c6318834305e92e5e3758b9388da1a1a318c63117232dcc4594b8d8936040c27e87330f292dfe2ca8b7788e21a1a5b9c2b715ba2d5e4a88b558a9225225a8c6950d660bf412885b915a701943d18618949f166c4a4463195a618c43fc86a90dc21b7c4548a91115d18c631886a90d061b2c40a86950cee18b406486cb102a1b8440486b509d213c452746318d521b2c3188b4f8d5a17dc4a54631856e1b7c37086770c5a0b445a3863102c60d1c13f828103ea242c46e8a87169b02c40794631856e19dc16881d70c5a03440648adb15ba2c4446b88ff125224e449d8631050223ac1a3803b0b0a057c5568a6106ba0e4a5a5c3ff13892d1e48d8a9112412d0e1b98458968316e459cc0070e96083a58ec30f0fe92b4e56987f5061e1fe24f9c0a3020627cc06d4ad38d521b8436f8ad316392cd6187885c963b217c4548b1984e62b860b1834695ab00ec2c2840315f20e5c21a852c95a70c3c4378ad1952221d255cc5510ec12ac60d08982955b19dc15b862d15532a1c1684aa7905a2a764198a9182c62a3e1408346951700ec56f4a8783ae074c38e4a7786ba10f2536c89b13fa22ca535c2770c89299e0e981a303f529861f689a106f528860c782fe943b2064187881c94271b7c4ffc5910d0d27f637186a893db19dc16849e5908e210c4c649e191ae23fc3ec898c939f0fd43c4898c856b151c35e853e85670acc15a898a935f0f841ee8448851f0a3c14e8301942a0c0403b49ad89420c224cec2af05a525a612185e10781240636d8b7691cb19f40ce48d18fb6002a44fc7ed0015200e3d7800a8fab1f5400547b38fae002a3d5c7b300151ea63ef800a8f4f1fbc00547a18f6e002a3ccc7cd00151e4e3e883c08f131f3c005477b8032002a3b0c02900150fd63e4800a87070fd41c1437f87ea0dfa1c0c3f507010dee1f6837a86f30fb41bc437787da0dda1bdc35506f50de61aa837886ef0d541bb475f8ec21d7a3a6c7610e991cee3b0873a8e671d8439943b58f260ed2032c79300c9001e3c980068e0f1e8438347438f4e1d0a393c7a70e4d1db63d3876c8eaf1eac54542ff8f560bfa3a0c7ab0f311cae3d587888e3f1eac3ab47178f521c5a38dc7a90e550ed63bd83b480cb1c7c03247178e2e0192385c71b00c9001e38580068e0f1c1c003472196da2e3238ec01d16311c6636e8ad28e0319f44b446ff87e2239237dc3f9156118ce00d89ac8c6311c450c462f8bce2b82316c2b7154d18762ce89fe8c370fc430d41e3803e078a206c3eb08190d861a983608c330fc430c453787e21872280c3ef0a0113f61f784fc89ff0fbc27f40418036010201fc01b007d00f600d803c86f700841bd437980420de21bbc02106ed102e1f5840a81b7007406d442587f22d42025c02300950fce1f9842488470fcc211442787e6109a210c3f30841037e01280de8a370fe431741eb804e07aa28bc3f70a2d14661fc862c8a2b0fe4318450787ee146a26ec3f70a2910ce1fb8518876f0fe431940e1804a0382026c02300990e7612f8b4e870f0fdc5564149804a05221a0c6dd03db14242a04047808e2b120cec4291669)) (q (ReplayFast.packedGroup 6 0x20b43678838840b1ab416585c9034219143208bb703fe07e41f5825300362c3c38b80650efe1e8c20583ab075a0bfc0ea853682ab02c405580a70a3a0554335820517be31ac01a816118e631942be8b6f0dce2e2a639c695010a14b42188c71856e19a2636c5b905f931ae058866b0d2a309c6368c6a98df09343594c6d8dce23745564c6b8d5e19fc37b86ad0bd223125efc66b0d2a309c2c18c2518d6016401a8161050610240ff81fd0a56190c296819109da18245ef4c6b8d2a30946138aac984b0adc6124c69895214a2102c6af0a3a19fc1a186f7061e08143564c45803a006c07842058bd217c44384155814e055462285830d5a172463482770c8a10241024c6998d21b44633cc6710f531a640f82cb10c20ea611e812e840b05546228583075202c405580a7040a03ac6324205988a160c35685c90c8a19041ff82050da2252c36882cb037e1e9a633ca370f4d08162e482c10f8a207c45b82cb025e0684027823d03f2218412982330b7208140c98b2b131612a438584ef0a5105560538a9102a931960ff8b4f83420b2a0aac30f05961ab40aa8b4f0d9a21d20aac1c7047a04bc41740058562048c0aa8005006a2eec63189d10933057c0794005800a3184631849913a1318e36886e9128127464e888ce98c3317c4ac86e51281317e36786cd127512662c18281155212645fbc3eb07e2190a554c159151d12662c1828109321ab42e486450cbb0f1c1e2843c893319742c18bf90502307424c86670cc610ac2168c5f087a2aa435685c90c82182c1288b2b05fa1ccc0814aa98502160c61f8bf90e2e2fdc5548ae489330a0460e8439087630fc62f83b30d32126418786ad0b921904630825104a60bf40fe82bd057e00ec59f8bf698c330fc160871700ca1cf45fb87a300762edc29b81fd03aa06ca62fc28118be2f6a32ec58317f20a0460e86610cba197c336843918ae1ab42e4864118be0ecc24c82fd04a201943d1853698bf12e43c581090c161c225fbc6ad0efe172420586448ecf17dc4a2475d8ece0d821d4cbf70653058c62340058ce20012103c5010a55018e587876318b60d82002cc07183a0b045fc800500c6056c57c80ed01e604f40658139005e14ac29484af040e0d1c140840d0f061e044c58757057a1a5c10582fc840f307410386630d2e0ea421d4207983a317c33382fd040a2cac103820b0652001c3ae42058ebe25f4102832898bf307421d8669057a2cfc3b1836098bb2cac4be8c17857a19a2002c00502c6305c62cc26d068d305e0b18c4701e600bc57c8aff17f22a4460b4c4787d60fbc2954c1782c6301c60e8717161e0424385877f0f222aa462b8c170d2e1d5a554c6671551305e6038c1d18ae103429585010cd2033c15e898a800b301c60e82c117ee31142c1800504de316460b875707fe12bc32283cd0879305e2c18c5b182e198c6234c5b84de00ec20181fd04a6190a623cc07183a315c37e87630b0609bc21d8c29987e0d8260bc78d04de160c5fc8c07182e10a42168501188e1d040178c2898b3182c5ed4c29980e30746148b2a988f075c0fe4c298ebe30744be81d1185207e260bc26f17f2301c60e843b18ae305c61f8669057a262c59f8b010ec6182c321840306c130fe017801703fd305e15f866897ef245436888ba800b2fe46038c1d161e0014331869718ae1d5a002cbf902121e4458787170eaa160c60e800517ee199c15e843b05fe005c01781ff04ee0ca25fbcc1d0e5a301c33484290a021d043ab810305fa081c194474187fe12bc2934005800a000415f8c1682ab19ac34a8c2717f230c460e815506861ad43598c3f18721d045fb87870c2e185462584fd0f1a1cb43ab8c570cce10b46234c5788720f2c21d4c4b983a10a45008439079630ee384878b09711e1e61c871702121e1c3c884fd0852280421c83cb09712fde61f8c1d0d2a309c0b18bf68e8319ac34a8c270d5e19fc31a8c1b0c121bdc58781090a3a30ea0aac1551776315c335803501e6020c0408bbb18622fe42c1864503fa190c0ff85b5056e064460e8695182a0f3c3a082ff002e06ac21e83d10bb50f3e3c68c4a82ab05541e78c5798a6315646186e51191314e37486e712750f3e3358c1d0d2a309c1e78bf697bf25f45ef43cf8cd6301c60e8c3117f21a5461382c118a61ad435985210c2e094430a824d087a10e4333842d16a2040c39787310e361c243aa835f079e0f34194898b034608ca629c2b70cd630c434a8c2717f22c3c3968c070cd210b4628c103189f1a546138add16a105560aa866b18621a546138bf9183604243c88c4d856e312e34a8b110d6a310e61c84fc82ab19ac60e8695184e05545fb4c1d86ae0d4c21d4bf781e600bc55641558cd6301c5fc8c310d2a309c60d8b0f0e2e1d542c182c102aa0d5c60e832882ab301c6138439087612bc292852106a61bcc0aa87568563048c158867f18862fdc6114c45988a233c36688c8988b1b44373895898472264368887e97ef0c4c5a786d117ed2d3e5a7887a982f30945fc8c168563048c3358695184e0ac405380b30162220440d862d155a30fc072887f0dd21b9c4468893025e013c61142b18cd61a545fc8c31188a00d45dd80ef01e6057c06686b518720ac443f86e911190ac615882c7184a06940d68b1118930bfc3c684fc988b19ac6188bf90d2a) (ReplayFast.packedGroup 6 0x32c379c4311569182e3388668819703cc01a802f15f21bcc06583b50eae1bf43d1876b0f021d8c20583610c7e191421d8a0104de07d432f83770aca14da065c0f3006a03b457c8c4501960af410585bb0c162ecc38b877f081619140fb81f503292ece09c82fc819703cc01a802f01da2be462280cb04de30bc5848139167e1d8c3bf8361081610ec31f866718d92ad63388c709553312c4be4a3992fa0af4510c1d305a11e0e57c80f3087a00bc1b046f38cd6306c6228af901e630c401a8aa90de50afe1f583f10c7d0296322864101061d0c09a813315ca03bc205802f0f06262c15f842d01491d0e0b58c2b0e6e182c3ab40cb8c8a190420587830f021dfc4c587570196182c38b422997f230744e24123920623643ee89c481a7048c002883f01a6216411486a8893311ac2a0422990b208a442086e7093108a642c8229093328e442a40d381a61aa442c40d39096216406986e7108208a61878c051075034e3f9885910861ed4423885501a6210436886e910b6213c33586951836308424c80a7016620f440b8aa3025220ec0808c33056e0bf411482271639126624c874302c200dc0794743880619ac6108c1b0f6a1d0c31680d517c603a453083948e8719ac60d87b5108e100c34a8843160614ac2578bbd0cdf18243594499908a19ac34a862d01aa2f8c35a80c9109a2ecc42940d38fe60c3441e80d3014e2a8c187883a81a70d0c42a88590f6a211c33f80d30d5e19ac34a8c1b18621bdc35a851d0f0e081e557849881a70c3441e87b710b61b3c4278163040e19bc3a18c3b01a6099c13d884d102e20ec3568aa30bf6179c424800b0a1e12940dd89e58232067c11f47439902058c0798aff180e210c3da88470212267c3c88c550e8600c4201852b0a0210a40678c1713c91d0e38587430eda2c3c60386330006004415b80d5087a0b441bb84af03c61d5c30385608cdf2a5c55a42079902058c0798c0710861ed442387b70cbe19bc21d80110d5a172455a8207187a2c24295840300821c4c510800a840f00443198109071a1e441034c8184e22b82069c0d301d931fe62b898098fb0adc16881d70d2a1ad461c862d019a313c5878c7b8e5a040a63cc2b718e531de63a898b15df00bc577464d86a219345614c758346074c0fc4c7385a22a1c1694c6b8e7a06ca630c76d06ee159262ac6630d2e1a6462b8b2a989707fc0c881fc986319ac6184c3b82b20d1a5edc25303f92f663368560961302ac06580ec800b00146084aa99612102a489c913078100160918005100a1aa4554857d168f247455dc549123d2aa645286ad1552249c33588f911a61f4c2e4891d180217dc2f485f510d6248447d8277092a0c3c45f86e91236306c6108b1c91f723ec1e04aa98da21b3c3668b47117d001600286a8921b27d4447475d8f821d7245ac27503fd22865fd85ef11911d9e2f885fb0ecd1f062f485f50ecf24341e0475d928a241455d47358be21d9a35cc66f0d71081620c854282ab21d42f48870800b048c00287c1113a22843fc815511361b4437486e7116a22a44578583040a029c05580b1103a04bc094804f020230d463082ff0e6a18441378bda8e6b1c7458784f502b604fa159c1d305720b5407381fc840b1fe40aa889b0dd222a436888b50dce22bc102866b180e160c450889d17b6182430882b309ea056c35a874115aa03cc3318b01005e1d7421d42058d5a09dc102885e8567228444e87c117b105563fc88a1113a1f040aa8aa910fa02cc61d88af0dca22a40b180f3005e1cd41a3826d03ee0b1c1598aab187a1c2a61dc0b318752aa63fc81551896029c1658c6b115e315405382cb0ff21ab40d085f110be09cc5544c6b8342160c1408aa898c3063c4e94c4b9876312a62ac57d14bd312e45786ad0bd222aa61dc7350d5e0d0c450889d0f8219fc31a858305021bdc28e8a8f02b22a5c33586450c8219743048611161e1e1c3ab86930d691cd601a849882ab22d436786cd1152055445742058bee22aa0aaca910ff100160918005040a05543fd86e9101219ac34a86b509da1cd25ecca9716391cd63fd86e9101219ac373880f0b06308460d869510021eb43fe86b50d66182454b8b1d050618ec38b8bbd0e6a12bc0b3852c963b19145ec8409161d0816102880f061e30143fa420582aa0d0c34a866b0d5e20043fe867f0c6a0a0437b851d0d66182418687f70fe22c740538204963b19ac34a8347185a1ad461c8c4b0a4a13f4216878f0e4e036c3164525987210e4158cc571875055640a86d10d9e1b343fd8809101e1fc40aa80a7040a0c343fb42058ff61ab4165812f047a2c720aac7fb0502160c10288010f5a1ff460381550d5a17242928ab50c8a19041ff82b113a2094c587872d0eae040c34b85b918a70adc17e49d183f2003c0fe4525831e200a158c2ff13162c3c3058b0082ab2a5c0aa420582ba2a3a0aac5830502191421684390a4a2a3a002c1230562001405380ab0162055410289d118a631841878c5498c331843728c6590ea318e51b89f098c324ec602886e97bf21bc0e38936955307fc075834693a3029c2c189d1006a0a0c63249d18cd61a5461389d115521ba446b8aac955322dc55649d18b06029c14082cb151e068407581fe840b3184631858313a20a045548bdf025e1ab41658205047a0f9403c805697bf)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9409a8af8857b0ec41d78c78826f2fe41d883af068630ac4cf80f315f21dc43b487a5005e0d843388c2f1402074c10583770aca186c2dd40cb86860af43bb80ca819f19c461240cb857e1a3c35084b5095a12c45fc8c1d0196033c3ab8c170ed61cdc3c0879d02d6018409b81350d722b940778377081618fc322853703ea19b42b242bd8eee0af25e1c0350506312c56fc1ff15532cfc63547778ce21dda15ec3b1057e1a3c35084b5095a12c41a18bf90196305c15e826f185604d4077867115bd28e631086be8f470fc41f6854917b2241a3cdc0b1131513be61480d28933142424c449d853e011a203cc1913890ace06880ec81d7071c4c1406380c60296455854d13a5018e4ef80d3014a018c18a888880c7018c3478311062e0c543a688930f7a2204442881b0de21b6c4468899096219ac61086a118660acc2ec83cd079210f421b852d014e02ac058866702c203ac0948101080e1acc30b8b50880f2c3c03282ff0ea60a2c62542b38cd61a3c2da86b280c71d343478bb9062a1ef4440888510361e6c3d1869f00c6223436e88990cd6306c15980a7015602c4094810109de1dc43b48b2b0856127421b84f706c200ec5568283080e190c1ca860d06f513be44087bd14710ace21c843d18620acc215842d045202045958035187e2aa2031c88511021ef40e880a7015602c40978129009e040461a8bc30856127421b84ef13d6063c17f8b3f00c52f0e0e880b10156221444087bd165628e6620897c8f471e6c18a888511021ef43a683430d1e2ee435084b1095a223458086dd1132033c05580b11882262a067c68f0d4212b42588bb9019e305c065479b862a1d3434785cb0d4212c444686dd113219ac337474d86220c5443f40a581a602943cd892114721bc436d891b124e19ac3a68c2111a61a3c34f86b30b6a1ad427687a300ba00d40b0852d0802021437f81db03f91e8e2da88f90fa62f0c03287a30c322f7e15b8adc978723e44698bde8e9b19ac61088f911a61f4c34786a1062e12cc255882917862cac3a68c51014e04a408082b7189e0b4417e805d03a6083a628cc2111f2234c3e98bbb133e1acc5efc253049a27445564bc3905219ac5e180a70252040415b8c6d0d652f0e3358abb184223e43e98bbb02121cc415b862d019a314251cc311117d1e6e6148a390b921a3c18b869f17861e6c0538c7d18ca1bc4416886f17be04a414f82b70482040410182fc98fb28e418b869f17861e6c05880a70412238463286db18ce19c461985d9079214b40b08aac98b7019462ac753051530ce2768b448f37082421c843d08560f3461988e10bb30ed43cd85d8978728e434f83170d1e16d462d80a70872315432f8bc318f71bc425bc4b7126d316e63286db18ce19ac3594c55875e2fe421c843d1776197c1ac8bc30db631546108c7c98ab252c43d81c7008a16244b78952978725142a4896f129928e634786a1062e12c425684b5178630cc05580b1189a1bc436e87e511ba242c4ac8b2b0cd628e2626c7d911fe235c580898b1877063c4684c33983a30cc37886dd121625643ab866b18621e346264c33983a23fc49d87570db61e344a0866b186231325e1c6f3075e2fe461986f10dba25643358c3115aa00d407783cf856e033435983cf0b721cb45e14c3397f20ebc49d886f0db60a7c4a0866b18622b5401a80f301de02040ff81a1126e17b41208203056e033417e8c7b079d30a61888a1a819f1d5c3c68b2b0e7630c4335816b01da03cc35a802f09fa10a40678c5c95ab30c43358c7c957718543594ab58a9a1e9a3bcc54d13e112de2a688d0814b034c18880a5096d182e0ad80d101e112de48e82b70ce20b440ed8aba84ab1de425b40cb8d1e1a8425682bf183a2ee406541d58ce231e20e8c8e117762ad40ad860a814b1a3c5dc82c1143607440ea867104aa309405280ab01620adc56d87770b960cf456a4777856e1a3c3bb86a0977312d43a1c5d10d41029660e868f0ce2095418b80a50b961a7c21e84390cce10ac2168bf916561bf439d87630e862ece01a828301de312c6148c3f17651d0e3388bb902d630a409a8ae4814b30745fc86710d1e1a8415f84ad182e2ee43a18645014a1d5c62587810076102a60bc283010619123a1c2bf0ce22ee415ec2bf17f2190405287430b720af4602c13305f92ee65fc826f185604d40778adf83ea0b5a48ac1c70c7306fc4f141d58d1e12c40ad81610d4217442e5860b01d60adc0ea867115b5075630580b1015623841048ad5085610dc48a876306c2316c2018adf161e149c17f84eb1896298431c81d5134d245659f871704de312a305c8e104122fe421e8c070c1523861f583ef0a4d182e4e286fd04de316c3b18c2883a31a3c47085d10b961a7c0e882b30c1623fc36e8671184e2452305c2b7016202ac1048c4515aa10ac3054bb393162cfc17f87490e7a06cc5db826f05062c3c1078bb295ab2cac4be867114410ace10484390f06197c21587630dfa095647f8c270dba24520e8c69f0412172c2e88c4514a214a46238ad5081218dc31e81d1156908261ab8353086d074605880ab056610ac277843718521d8c59f871703a2082412a42b3816202ac59586fd12fa1d8c1b084370cbe0aca55acc1d180e2ee43c148e18d1e1a8425884ad096a2ad446b86dd11c219ac6124ab5857e) (ReplayFast.packedGroup 6 0x1a9a66ec025005211721bfc02906fd336e26d86aa9953152444745778aee18346544cd986da112266bc1b715ed335620281650a59334e202839699a313c45348663089d333e40987f706361fea666c6890d6132b632d8cad0cb11c6613187190a35332e3608cc98d7e054c26e4cc7998e225c1898878998f0c5418b885c998b19cc30b86b2998706dc4f14cc1836e27c265fc93f0dbe24ea65ec1b711a132ee49286df124132e6460827b10d932de43c86cb10f532d6462827b10e132ce4ea86ed13e132c62e08220995f06dc44f4973866225ca60fc677183e2c3a656c5bd076d16ee528863b0b7532ae057803101e5209e41383c099530dd433a8560994f19ac35a49b3921e26ca55fc90f157d16662cc837d0ae1329600587b30ec200942304ca38f26002a4fdc5e113f5328658d86a0993f100c2934c9d8dce1a92560c62b1581326e3668a249933136c2f786ac992705ec64948a3914625b264bc29b15d53256053843c992705bc03b4ba188ca115a55ecba1191a2af2648c5df0d4d323e03e807f0c89323631186bf02a61b02645c07f00f614aa644c6651621321e2338444990b0b84326453183ae14c2641c0e31785320633d80d506ea114c33382d498fb16446364c79896214a215fc3b1161d023e24186eb08320e9c025808f01220afc2a2849f0e4131b63118a250ae2154413081ea98d7199c2294c6788ce2f0a632c49f0a2d31762028a8698b702ac05882fe98a302fc4e04c4f87620b52626c5a71469310605d8442986311f452c4c298c2218244e24c25885202cc5674c17880615dc54c4223847e17041114c0b8b8e088a602c5970ae12f66201852a978711745e18456978f17ec3564bc382a2037a5e0c63b14a21a443594bb3801e03ca5d4c3470d6e29a40ae81650c22182434989c5163a29441e8852696971a445a54b8b8852113a5b6c271068d2d8e3068bd70d6e1a445de4b4b8d26271257ecb0f0e3e0c9a56ac4c30889297e34986b094a310245a5465181aa2c44333845084b3196c3288259076d28b632d865104b210924d8c6bf09d214aa4d1c4030b0a190a4d0c47d1615238e30087cb87c21aa23d1c4a70d511e7623c86868f07179c1e047778b7e18023b4c1470a0d1d8e0b18af88e7b1b845c943af86ea0eba397c4cb0dc21aa238cc5bd0d4d1bce516836c8cdb11242ac86ac8c9b0c6c188887c8c3b119c22b460f801e0b1a2ecc6eb0d0e16442d383808b6f11b45ba44ef86ee0fa63b68b00876b158c2b081d913420dda1d9c6650d650ec615c82bb05fd0ebe2bf867b15cd0d86150841717510afe37584190906151a0f6c6d508da07b215ec6d518150a76204816114a10a36322864108120ffc30741378a860e6c2a0405980b215f409b8a5e83ab0c7c42f413780b2034c09b857d062a24320e8c57d036504de02c857d168e034c02c857d026e28c434785830afa161c5c581d503a20a3418b8afc83a315cc14f835116da0af43ef88ed12860a7433889370832081438c865909d207444a542bd838e17b4120854d0a960974111429d928619c44e185c90ca6181431186b3129507562be858317161b6c0ea828d062e21ec33582b717810a3618b887083ab1bc42b98b61036612c414f82250db6240c46c894b0cd613842e48c3303aa18142da86550bb20fec1e6852d087a039431641d58cd61a3c359413781a601642be813683a3181435841b38a9205ae2a68af6826f0c445b740cb853a268a031c4e91689016605280d300b20c54505405980b2277a030c135027a14a202cc059056e2b745a3405f892e2d1202cc0d300c613bc02f805900c21a7c33880cb014e1a3c18b8c65041202c4055813702d606cc10480b1015617641e684370762199c63c805d00b60b440e9898b0e5e1d245e3416b8d1e02ac0588209062e04dc0b585d9036710ac638416b841202c41e4852d02c231e209bc3b30b6e31c43338adb18f2016c16882fd03a60a32030c05f06861a3c5fc8c1d00c210e421e83170cbe10ac1e680cb0bb216d409b8079006a2eec079808301021acc1d7413797f20af40178c3f002e03bc0fd80d10496316a067c253049a07e2030c69f00bd0166160868f0ba6018405380ab0162033c02c813707d21f3c4128bf710ce04bc133867100a20d446138a5318cd016602c8bc2826f02c406781d480c317442e985cb06860b043478bf9183a1a7c0e88439087a199c215842d01961bf403087631765018621e8757076a1bf439b874b0ec61e0c0b58061057e30141b08003041d032e3d1890280bf1a3c3508317096212b425a80cb026e017c05380ab016210d42188c4d019e19c463283b1036631721e7c24d0dfd06ce1f583ed10ce240c1c7861d11c5017e1608c1d079e017c02e805b006a0ed438480f30e961cfc3988081189607fc10781b3000230fc081843b0cce0bf21e7c6710a6e0adc57482290f46048a09bc6f3026d0ec6010801b0fb21ee43ee83930c3a1f2a09bcbf9026e016c03c803501de03cc04180810ce20f3c1d7c67103fa07fc62582c1075e30fc21d8a01072e199c0ed83b110ea1eec434886f10f6294c32643b18762252c4ac89410c3a23da1d8c3b116c62d6c30e89b0876324dc48287df1256294c53c43af876206cc39e8c37167d04de5fc83af15aa19c429b81370c370adc5744537856e102e06882d2857f)) (q (ReplayFast.packedGroup 6 0x2e62026c7d10fda1b5c5608c9301c60b042a8804c9817049c09784a10221013602886d716fe013404d80510dae302c5bf823f0486072c2f6858b172610826c1c6771b06257a6c0c0e305820bb433b8d81153e19ec57b8d858a921ea26c1c7d10dae1b0c3f68d7d0cf6144c4a8874f15820d4464988369b030cbc593c67b164d2e663e88c93173135fe33e882a9afb19f44994d7b948e233418f88609af320dc6bbc31b103d2cb6596895e8cbf038c16082ed0dc61aa42538d771af202941898819137a197c4354d7981c60b0417686e30d4e1f2c3548d79065e1f4406e858d078135e633b86a9094e20e44de865f124d35de3e880e305820bb437186a70f961aa46bac9e90bce0f04263882e9ae71aa43e586a70a3212fc41385e7103135c618980a49adf1f4441c81970f4d35b626c873f043620626b5c0b315fd1bce37984409ad30c6c4994d67861a029232fc65f1a353596186883e9ac70c6c42c4d6186fa2f0a6afcd53014935762a78bfa9ab70c540524d5988ca25926abc4c1136d35563398bcc9aa71f440cb89ee9aa3166c5cb4d4f8b222e4a6a5c519105134d62a4892a9a5f256c49f846d1265293e3758a4e967f1b7c4194a73924620d426c895a948714a41e3852a93db249441b84d7098a244a39fc4d90986135441341af82aa1ab2003c0070e7e06ba01fcc750c8a07fc59f840308121c4401f496989a62a5a48bccff1601241636f86a68fa31f444c78904917b02e4165488789a61aaa434c6cd0d4d216e0b2899e8cc3076c167463d81be11821fcc2af13d90c0615d80cd05a907b615b89ec80e707b4039830105ce22f2180c2e70602095e26d86ad0bea2312039c1ed00e6095a03ac4c7136d01ce1fc82e1110e01d403986af06860cfc54f831910d114663708a5687f30fe4180c55306010fe60cb82e109b61ab42fa88710632223a1fbc63d12850c061e0810b05af067c184425783da095c14cc54d1295095e12b86cb1a421aa42638a4284af0fe41fb89170d961afa0f6c54d129106f6241846d06fd065e2a8807081f3216c42988550c1a190204ac91d0166202a038c2d70776002453982171a5e06f4038828f0a66090c11f85670be606840dd8519012a28540bd812f014e285c4474095842e34bc004828f047e06ec0cb82d704860f5c2b38d3104ca0c04649809b025e03e4062407185ae002410b8d2f153e34d404a8071036a0a6412281071a9501c66978a73042e06f4428807114e6085c69781bd12d22512038c1ef05ae002453982171a5e06f431a8661037608fc122826700e20f841eb82cb06060c2408980b904ae0bd4462880b12862b8449b81ed1a9e350e4958c8111d9198653982171a5e06f45a48d4311890b5e5398a42859f0b5c33082ce9a9f120c15a4d4d8cea222a6a5c3e10255351e5a986b49a67082405682fe8a47148c1a34b49833629cc10b8d2f037a09143c1894894c7135c097429980122d2414c8a629a6334bc10b8d33001229cc10b8d2f037a34c4695828f1a8d352618d88c49a8f351446247058636231a0dec1bd0e0a09126a2c9491a870c6c4474969842e0c0c184814b1a5e0024539890912d135064278281127534fe3448a689a6f34dc1a34d3d8c6a34944284d3b8636230a69cc2af162134de0b18a4b0fed34d610b8d33833608fa697ca731a5d34c653984d90d5a1e0e2fd87829a5f01545214969848617cc4b44d2d909e213442c84f1168934ae0dd89a89a3b21144268d1d10a5349e4498bd71121095e12b8d269a5321444a185791289349e147833e9a4b25142c288ec9a470d8c26b84409a431b2c3e5c7cb0d4d347e1ba867d0ac9347642a857710b529ce0858a72973304ac0288b989a3702cc21c4d1981562e72137c28304de283a68bc69309da1ac431b852686570cac1834d1587a6110a689c59b0ab6196c34383d30732108a688c65907ae194a687c04d01353436085812a9a1712c421e4d09893e1afa683c161006a03c2668c46718ce30c46684d0582160c12681c5c10605340626386a8997702fc2244a59924232ec52c4cff835a06944c54cfd8ae2154456081ea934b26940b44cfb91ea32045ab4cf9857a252267bcaab15b9293e527868699eb19dc4ce4cf38c4e194a668c9ff070130be085812c9783130c3524ba587d62f02203c677080d05f6035817c8a4b307429244ef86aa13ba301c0ab174917fe2ff83bb0c052ea62788ba897ef30746174407984e101a2ddc3eb0b751e1e1f7878682fb00a40be428d97ee0a32292c3ef0a492ed61578bb4857f006c15f4bdd87de2f72614c67519a12ef61f88c2894a30fac52849678cfa259a298c01f0a61194633e865092df19ec4b7460f816a183a4e7c77b139d283e1f78bbc940f283c50344ef87de13ba002c1ef0009325e2f98c9698fb1b4c63e408f8b4e023a2ecc0290bb133c637386a8974b0aec5d249738db625ca51ac591146929860108a60973f1d9c5cf4cef817e1f523e0c0b910051d9e2f387668e6b178c3e041558e6a0552676c6e7144533ae43483c0921f243c1e0438380520e0a1c0c029070133a62bc828103f10afe01a802f057d339e36f89f899cb086c1844ce38bce1a9a640c1db1901338648b83c092ff220c2bb888a8c7b23b42bb892a8b7718f42dd417d8a360e0420d85450a7a05f44bf44ef89e213b42774cdf8bc6) (ReplayFast.packedGroup 6 0x37be217854f1c5a11122b7c56f1bdd38c65a487d49c5f02142954e2d8e7e20a2715c4a71c2138a62a687b29c4f0fec2964c6989da31a228bc54d0ec10e1e1c38517093e04a2712c60d0ac125fe4bf889287ef0fdc4a2425b90360c6c41b416d82da096a4f7c21d13dd388e3598cc50c26283a710c1bf0f65387e3e5893b1c3b177c6c44e1b906a12044144e199a621eca70bc35506ae2354278844e9c2b377c038889e9c27131c26d854b17f5384635686a90bd21bda14cc2990f4d383e03d89a499c3131c26d8ce088ab0074010845497e30fb41a38a4317e209b41ba86fe97e30d1c521852b04fe2fc2706c88b063221b2705c2810b062ea2704c31910d5376e6ed881a9817131c09441279816052c0934e0793ba131c26d8e058a961e4a2b7cb45062215ba701c6b30d6e1a2427889329c031a3c3344dff89b226f409486f70d5a042c450c635114137f618688a9105a37ee18c8df990de37de0cb88d09beb14a452184a90ead2e2e2788b8a97ab0fb45ea4df386aa30a446a43e989e229a46148a9b0a4e1a443498379078a0fa262ccc590e1537c613981f89bcf129c5edcde70d510e2e2788cd50a4e14a41fe834502ba29a461486b716960e2c5ed4def92662f944594ded832e1f526f5cdcf1ac537a626c89bd1bcf1ab42f886f69bcb145c2304d63948e225c18e885c966b358c41e4a5594aa2cd443e4dbb9b7627aa6c2c5511b09378e1ae84369bc305742944ddf8c9a1d3444b4d659aca20f26eec1bf13dd376e18c88189bb30c6441d4dd790da37560cb87b29b7306dc4f74d87924e19d448c48f791ee19d44744c03980625726a6c04d1a9a22626c0ccdd131d044608886c29aff0c34453404d8ce20132651cb4911a12e165a487a89707153c1e04b2796921eca571ca610729144e28986c68223144c03b404d809a04446dc459590ee09866a9883482232f2c026c11105d201342ca82e904c1256633b895e92a7256433a892e9283257c33989509197250433a89288d77257c33a89328cbf143c35f462b88d229c2088c11111960c64186883510ee02940888d5283d7153c6d94111809a04440f582eb0b2b19ec4064261809a2e1212dc17500ed07ae0888549009a0bac405411184b62c9c0f581111baa18ac23a831b0632361c32f86cb149a348435386a912a6131c2d789e90bc633aa12dcb8302220c6c6ea862b16aa1b2c5718da083d707ac088862b164e360453686cb0636361a0f5c1111baa18ac12d854903d6231212dc37d0b2a11d42b8825b0d76115a0f5c1110c56375423a8595149a07aa12dc59508ea1a1a0f5cd791af61d3418d8b4903d6096c13083028c57328c2a7862b1afe1b2c6908d890d51375616082ec988313646204dd38a9636ca487c4c9121d37462f383c096eb11b4284873d1b8e15ac5ba49a38502268a599c67716652cc633b8b308b2f165c2d683809b9f0c6c6be4a4b94961fea33cc6790ce619d44964dcd86360c6418687f10fea1fe46e5cb49100537262fd84db0d590d06231817f099a0d026e3c6cf0d7d1d36160874c9b8b207c186881c809b19c40264dc392660c544534dc1924a0c544524dbf8bf608826dec8bf063624926ddc30d13a5364645f830d114901360268d911b7319ec4a74db7814a36d65a489ee9b67131c26d890e82d705ac4a14db18a960da26d7c6cd0d5136ae6d589449b5b042c1e04dab8b0223b26d4c42f0e7e27b26d3c3630781348e2328d229a2b34542a34da5865e356a6d1c58711d936862a887a886d30da41e04d9f89aa17d43524d9d8da226f26cdc4a7179d232641a80a5119221da6ccc5490701365e28484609b2b35e418d830d148e22cc6c9cd31113d232669889ee914323242ef88a09b2301345e54d8f8d9a289a060c4d90181363626a84c30a96243a0bec17d00ed342635485e7098e23ea4a9c6350d4e1aa432385df1a122e7a49ac8f513d2219233cc9530cf224d26b7cd6f0149362e28784609b13131c1e04d878cf625426c0c67b1285328e33d8d80887f10fc2ad819b0a96328a379c4cb0de5360633e892c9abb065c3d04ce18a9633824b6c1970f4d1f463e8896c832f1f440cb40718fa201c2149c7d105251e0e3e8878296931f445a44d318fa234c255ec7d11579324e3e88c928e9f1f443a7428f8fa20a3a1e0c7d1078129f63e88a7c94a71f4452949018fa224022b6c7d10ad924263e8890895871f4456149878fa2261a51ec7d1147928563e88a1480ef1f4403b49778fa225da5ccc7d1032e002a026c04d05ce04445cc8d7b0d9634843548d810cf6231c40f84c71ab9360636586a91a420c6440c867b098e21cc2a78cea9733044402682e705822e646c0874d814a0c343a688cc9b071f440cb89d48e0b1c144a84d818fa2044402682e7173235e40cb8d751afb1f440cb889e9aeb0c6c4ea462b9afa0c6c3154b998fa21b2c69086a91aea1a9a593c67b118d197e33d88308c5719f446041118cee2c9a026c67701c60b0432f82ed009a2e6436b8111062a0c7c052832f0cf61b0443986290c5615441108532822319dc5cc86d710b221e46be867b035225440888687176a119c4924b9990f60c7c4af404d8cbe36040528315009a20da088c58b129101363e8867b12a2038c16082ed0cee257c36b8d7d0fda2b046c183490666294c028804d07720eec4c983e10222))) (q (q (ReplayFast.packedGroup 6 0x1a4c1688e1104a6129c2938529086e0f1442d8b2a83eb0c7443b83111abd000600081eb03ea251a483cbdb10ed07d605c89ca800300040fa48ef862237b445241f581c6112c5fe81f4877b1a546a3862c83eb396448f400183d6115400088f301c6112c72c8e5d09d207d41de894283eb112c72c8da311da13d4274844b03ea2d7416741f583ae07d410488ee91e702e458282cb037e163e44f856f863a278a000c1eb08aa15bc4798000877b0df42c783bc91e7038c2258e5915da250a2c7c0c90b1d000600088ec91df0fbc0eb81d303ea23ba000cda3089602e407182cb0342000446c84f50342368c47988f99cca21c2479c3ef04e631d41a381f90a42075c4774001803e39646538aab0d6e1a4434982d105a60fc406781d30002129c25786a90dee18d446c86fe8adf02e42a4856e83eb148428f834704fe07d457148ef803e33540008b0f05a60ec43338de28adf038c2258e591ca107ae59a81eb108e210c3da884b10ae213441e84f11cb60fa465386910d2625d437c86b704a612bc5f086ff10b62f620f5cb350ade22545e2831b12b607ac498894f075e36122b7cb3511e623bc12d856e91e7007c6f988f9123222242788701185229a472b8e0b12ea1adc34886931cd123be59a88f311de223c00f8df3175e25d40eb892b120613c43808e0b1ba62fc2479c0e3070a34d45b88e59125923be6f988ef1116220c2788e2b193d23be00f8baf12ea075c1c5c5491be623cc496890711de13c45348e0b07161adc348869316df12bc37f4b3596de2cd45b78a4116de3514071844b1cb227d418d831910f238de6be874c96df2dbc41e8e1b861a395441f4da18a9621225e2ca3b11292dbe70d8947089611540718e59178a2dbc576c37d15da163e169858f15552f1670d8da301c6112c6d08bc49c371f84071844b1cb215245b7ce371c71122e03f852c88ab1154416848b08d211fc5b7848b08fe11a421784551c352fc62788a8f194e198c34886931be6113c5f886b69c37386c40b87b1104a2084415882309e20ebc7058701185229a455586b70d221a4c73482d089171154245882c9cdb0b8c4464e6b8d3624ec65f898889171154245881e9cbf0b8c43f4c9f8d6a33dc55586b70a4e327c348869305a20ff472f448b88aa205c22a848b091211d44158823075e2b2242dc15d10b5122e22a848b10691c1607d8b0489171154382844b09160e145b888288e0b1154382882a803f007400f82ce9ccb28dc3d4470588e6038c3d888251042208c2c386171591115638284551186399449f831d10de39ac18888a89cd734c446844558e0a11fc234845516df210446088b9075e2dba22ac705090211a473284551c33215c426885909e2383222ac48108d2386422a895b063a21dc18880a50902354a22ac4f11be625bc22a87011a7e29a46148aab0d6e244434886931cd60b4270cc46912660c7443683111c32229a735ce0b1cd3075c569816517e1399673287049ccf2f6c4384e6589b202ec23f848101fa1ab40978e1107ca3362731cda1128524162f489049cc3357441d4e559aba3762729c8c51c222332722cd831af5384e7098e109c1b1a246534dd382ca2b4a0f5c1eb17b534d61c2855d07d234d26c2cb711cae247a605c3c5086d2dc672b83e891e72dc44a7857f11e52f1672a89428fc3374c708400199aa0184587870b085a1c9c00080da8e0b1c143f082e3111a213c5d78b608fc3038c38287e108e624a4427893d12de2d824d2c10b1815020e04189a492df076c2be8cf7178a19823f0c48b11fe235c3ec884f118624f422588eb0b0e2d8430bc1db15ba33dc330896f05720aec09e861701b61c943948e5305fd1c163f0847509120b8c3418705117e230445c8b6f06ea2e2a382c705107a0c6c42c8b8f1a3a35a635487cb0d4e131c2ef88489a131a9c2fd8d088e0b361438249359cc22192382cd690e0a23b41d789428e0b1c141d7888306360c6449a4705912239143824d69911635a449589e91c1938be0408e2e871f2f741c74ddd825e1ab41f280569397377416543ed923a0b2c0df87d487d3112c6f98b8b14d20fb41bc86910d260fa43b584af0ead1f863f082ef0a92272a569cca715561adc3488adb07e22b4a4e5c0fb139539860cb87989cbb2d144a449cb8596272c0dd87a8939715440e4442d84120bfc1d8842d05a6027421c47e19396112c278848b070a39744a787e111b6241c42988c7123e329c1f48e0b0cca1a4434984af0d6e0b4472fc1d70dfd39764e58e571cb713c44258857194e19941688b8b0abe1ada72bc4f119ed272e17780fb1396250c728c2cb037e2bda4e5ce51139622e423988c09397038c72b84731396213472cc57d1ca9395e42288f316e23952728c2ef01f639444628be797ce0b2a728ce5110a2038c2bf8e5583b62b74330896f0aca0aec555801d07e2185c1aa84f501b61c9439483b11ca7042413f89d09ca3393c2bf8b05059606840df89e31be3076c6f84e4f859639360df87a09c972c1443b4d3b9a7624fa724c6a71c8f17ec2f386a909860f024bfc97f112139164f48e438d521f2c35384c70bc62fbc18c8cea9c8313c44964deb9bbe096e12d8deb1c7f27ac0cb8d629c7338e44484e3d9c22223a71dc4a71c22214237cc4290df22a6a71cc30d115938de44883191c6b21cc719c07115ed) (ReplayFast.packedGroup 6 0x23040ee8be5113637fc40f41eb83d6207a3e1c1b503ba11a4538881e836b000416f81b50f86225c483c81b1c7e19323e1c1b5068b0c6c6bc8e371af506d600082eb000206d41a282df10350d1600082df03ba06d41a244018dee26f21a2c4d91c7906d600082eb068a0774000831914e220646e28bdb1ada1cfc2f386a70dee0a6c12081b50f550d160ee84690d3610bc18c87c3068a29cc483434589e20abc56d8df307f210b4200870118521adc0b283450abe094c5698bd50b022ea23e1c82b1bd221b20c0cd7b1b0606020eec1dd00021f0c4d3896f05be2e2a4b7c96f1af11f0e3e189da990f256c18e88769717225c40d8b350c99269e16f8d6292df373c3a641dd83ba0bac00048a1995225fa0eec00103ba22fc16f869b11120c3445288291c6238220eec8a103ba0b7c00041dd83ba25bc4d3888e87d30d1c1f4852c934f269c40d496f911e206c72186f71c223264263896e83bb0774162c31905892c9e27a8de095c70d1c296824d05110b16162887687d3092c14441dd8d360fe40ee8df306320fa46bf886d164e20aa1f4c42d003e13c420083e90e022e2c35b816506ea094c67b8ad283bb112c00080e303ba2b8a632c165068e02142964ae395c60c6440c8e11098e136c564c54b19d528fe34d8b4913d5269e2fb86ad098e136c4b7c54b17d90fa627883e917161adc555855f05a10b1641a869b0589216e6da8834858b0c346db41dd83ba0c34162442d87e20fbc35b42c58d3602945c2882e83bb0fe467a82250bee07740c8801f058a1ab4253814b00c210f406d8017085a1c920eec3f919ea007c15781ef058e02d405686ad094e2384104806110b6036c27687250e5234cc0ee810902ca0d1c144852c91432314709881e8c2f177c1e040018002185c4508d3b1cd9187634d861d1185228630b8001118639b434d861d863221bc18688a9194620b230bc001126e000407188ff11ae1f6442788c3127a139c223c57d12de185a0a8cc87088e0d9c1c0861d08ba054463240018002286a22acd47133907ae26c89bd0d5a228437b400183d6269c64f81eb08aa269c0008d35063a28fc563c311014928fe1718ac710b9269e22a8d790002115418d89a688ab2b240008455147d34c61ef8056821f0c0c087830896a733ac6008870959307ac171800108aa29c440d845500022ebc5388ac8947f29c440b440189e2329c33286630d221a4c1688701089e1adc29582530abe0f6e52886190dfe1e94200899e83d707ac00083db107a205c4d4819b0f410f6e51f800103d611541ed4a4985a62d4c5a243db87b623ce4ad81f583ea20d21edcd31158a02f4222844707b6038c52484c511e60f042a7894295070c745414d9390f20c4442f4d319036225c6b1864d158f34c44f54a3f800207ac51f883d10a202f47274a3f800211540f58a3f158d36162618db0958f225456389469abf01ac19f4ac7817a36342224a3f800207ac22a80e3149229c440d8831017a37ba0f5c1eb158e38640718a3f14920c6c46f87eb122224cc2788ca7133a198c348869301b2382c1fc844f1cd2380a563c001158e37646f48816958f000418c8d5f00020c640718a49158e20644188bdb0a9e1cfa563c00106322b1c6f48870958f0c645638d5f906a37a443b4ac781c6292456384d91c2129264b78e5883d700040f58d94934f0c6416088791b26377a0f5c00108aa29c440b800108aa29c44178455000229c422580e303d620d23e1ca49103d000600089a71cbe269c3e14b9d977a2d2c35949a78002269c5ce82e310792e764d38b9d102d33de35b86b50c221d045a54b9d934e386a0a5c0ad1739043e0a5810e934f00044d38c9f175e2b2264fc2e31035269e4d38c9f000234d418e831119ed34d6171889699ef02941718b6e993f0c6c18c8bfd90f20c346be80a497e31aa43e586a7098e177c47d4b5d90ba339c44949a7934e00041718af7121a063444949a7934e2d746b34be797ce2514673887097cf24145d2c875170f065c4f84b5d863213c46eb845509d22d7467a49a7934e02945b8c6950d692bb64488a131125269e00089a705c62bdc576889296df217459ac19713d52bde36f8c990d521a9c26385df17d92bb6486860d0d6d269e4d38ae915c5269e4d38319170d2ba60cb87a895c70c6443849a7832e15245d78af68fc3076c2be89a6800300044628001103e384c3f08a499c8a1d323f0c87f01722f9a3a9c1db03d91be6125824d0c9f0ecc1684289810a01945d2875305110fb60dd8a488003038c0008835102e0fb441b8d3f1cb22b221f6c0011052205c41a882107da20ac278885b15d90fb6000882f0002038c40b8835089607ae72c8ac6800300040f5884b10ae21342788e5b1c32329c42983e90cca0e1437c86b705a20dfc2538605039e1aa435685710c9e1bda0f5c00103d602e41f687e1123234fc49247e195c6251c59a87e095c72b8c4ad831d1c952b8e58287e109e224b6499831d10d91f8600f8df3168a33dc555893315d22b8a1f6c1eb01720fb400081eb125a1f844a3492d925a2bb459ac4f112552bb600f8df319ee2aac16881d712562b8e35b83f10d6a1a4c3488b711c162dbc37c492d9be602e442d84f11c420b2a42dc01f0d6e0fc442d400183d6000449688509397059413c8346925b02e4727485b8d6a2aac35b86630d22)) (q (ReplayFast.packedGroup 6 0x12bc62281ef0c6a0b0c0da8385092610dc4e5830f04d604c446c84f509d210b44e2825d8b662eb2098c4a7101a326435685df11b222ac35a8691085a12a425789c502620f0408583050612097419f443782c60d1c21684af094e311421b86b514d21acc27484f50a3e09344bd8aaf01e603c421a80c907220dcc22c892a886f1a6c5a88bdb10c5089e0df838b1092058c62281ef0c6a06566328163068e14b45938c69085a346410483ab075a0f1432e84370162199c33186b3049a2b8c38583db044e262c0ef8194909306fc0b18c4507160b0c29683fd07f614a42748cd5164e10b40f786350d360d1c104826717ce0c3c1358bdd169616cc359860510922eb6455807519320f02424c5e90b3e19521c5c1bf02c60e2c4248e3b17592f9e5a88be198de25ea5d6c845068e099c63488430f6a211c31a8b270a5a31941fd83ab078a10dc33186b30c0a21442f4859d0ca921260df8163071631a41618e3b068e210c3da88470d3614a429684e907fa2ea4187826b107e2f7403a85b3193221225d4cb2715c61acc5a8c6950d221a4c1938abb8ebe2caa498c30f01491e06623852b0d6a10343488df50f010eae20687810efe1d5c38b869115750e2e0df8163188e3114291869b058606d41a3827304da09fc1c584a7095e24c45d484f50212267c3ad83ab064e38440b18c450c6a2364398c163188e13d4084873118d2388c61b8103056e2d425d4cc470c6a1a6c295840d0f021dfc38f871718420c9a498c1b5058606fc291838b094e058c1a38273188e3844498851f128e00ec2c38763086a0e5a498c69b12621ad434a832692631d7c35a83ab894e1a445ed886317c10e2e0b1834704fe09b41398c69188e311431a869b164e14a4296870b02121c5c58784f107f61db43ad877f064e1a541c5840d06ee0eac1d683c512622ea41ed86b29753251c589c57d087a2c4c62d493184e6099c2f489310b3a2e2432a493190ca071c64a82ca87171a540b1834707f60e1401d83fd09260e2c46c86950d66181401d816304fe0fec139826710e217c432a857311ab03cc07881fb01622a1a1c5c4f102c60d1c13f826d04ce31142f48ba912622354711838a975313a40b186b30c0a19542c4838108b2032407845358b4617dc29a4a4b868e0a145254b9184be0eda291c2c3141506fe0da8523101e06fc5c5c905101520362f486ac837f06fc0da880905861fdc3fec7fd094e2006708880a8ffb319440580a70872198c35a843d164e1eb43fe88010a9220347118cc506b60d7c5fb818f0f821fc25bbc18d0aa220320dfc1b505861fdc0df880a8a470b0c29181b50fee2ddc0da89f793ee202a5c2cb910fe927de0da818d13ed2dde17087f296db28dc40141bf859606fc40145238c6a06d440486f70f46148a528c3050d4e1aa43e584a11a060f02291c5230872198c5eb8a308a47029c405881118ca2c9c3d687fd0fee2db42c1828114a20b2c2918d17038e2ef42ea87f496db1fdc3f981c516930b2c3fb4a51964e160c14081f90a46191412986091176294259fc5ad16ed0b0e1618a1a95b717ec5fd4a498bea1ab21a2c6b314921ad2161c2c306892b5601780f285870b0c41482c31b222b541618dec95ab0b0c704461d8d3632fc30e4ad38bce086c12042c3858637f2461cdf710591c4e2638d0c858b129c59f86a885870b0c16283191186058c40c8ce7106620843d88ac90e25230e18c82c3061a02945f382c502c6230c564c285068d230e5698ac911852b4e00e899c959302cc60e48c386321c4e548899d01a202cc603842d02c62db4461842d0e2529ce25783ff0a59292e5b68347173a13d46044a4989ea2ef24edcc990d52269e70e86a6918712bc5ce42c5836a0c3405287f106322092161c2c51b7a0b1416081b514960c6c059893f11be24440b18aff01e62ed4161800f05a234dc55788c28e2702cc60381631a362c9c33183e886170bfc3898040858b0c2c16243e995c61aca185c3e912360c644378de7061525b633186910a490c2e0da880901661f6446b8d190616346c583843d0cc610ac00b83f919ea03446538191189123864be8794904b276c3fa43e9836a0c644b683e90fe2206441284a713ba20ba461c19104961c72412c8291ad603240598163163e2094593830b1a3614b42948b07087a003c331807f071a13a441588230c662a4c662883087d30fa4253830d17ea129c70883190d362e1443843e992da0c3418c81b506ae230c45d83f907d2058c402880b134e1fe21f4cb2711c20fa24edc69b1b95269e34d8e1109b6131c4d38b490bee27a437b87a11006167c0e180b31759269e18c8ac892db06d416081ef05ed0d5e1ab835311a62bcc3fe48c3803a1f4c6b587ac91771a4c27686b4916f25b443d41b5836a0a620f5c1db19d107760ee8b6a807300e429841dd8ed60de20dac1b503ba230c000893f063607aa44dc07311a11f166fc882c8c3b1aa430e87cb1b111f0e2a589368c3b1a6c49d8cbf192107760da800103ba07ae16f888c83bb18740dac00105be07740da887f03d6233469f87c3055e233452488c08f8723342348d3f118107ae00082eb036a07743e287c315aa07aa3e2c0bb103d1f0e3e181dd08fe06d445c88c109e21f1445b88bb1136055c521852b080a13c44ba899d14d21adc06c896f84a62d2a44dc1b50f86) (ReplayFast.packedGroup 6 0x864170840d0512029434a884710861ed41f4885908be0b12144c40d05c208641f4885902c60b14144835288bf1ad4276816314e6292a10cc40d04da0652092c125098e1f443c18219048910361a186af036a0b841f488131716203c1a186af036a27dc3f943e986861abc21782c307d20fbe34d890687d312c4344819507d2058c622831d071609b60b181a10596029c13680f287d31a6c3578343036a0fa422f427f832e1f04165426d83ee2b820cac6af068610bc32a86af068610bc0ca8730844f20bc5748870832b1abc1a1842f058604c411386f50622029418e82e106a6065418880a5063a2b841408ba51065065631a84b102c614b41fd86af068610bc098822705861bd462286890622029435a84f507de0c74570826704fe09b43d18717032a1dfc20687bd0f86166c2c88ad912851f0e3448b890cb11ef634083fb141a1094574882e884b071c21247a389621a241e486a08f0b15344f1478189e2239232ac131182110962f68655048208542124731826206d43f88813063a0c443fa80a5032e200a37acddf0acf225c18e843190ba0bde59a881a844f06d4161813105ee089c2b3425d9afa20da113c22707d2058c18e8c4513960d1c133827b04d6255c12e84af1292244446f8163038a167c16580a715fe03cc44f80d100562d2c10086b51c4607944a8425d82c631a4593852d04ba029c544894887d30c74409422783de1bd40b18c45044e1a24258838b8d6a13b41f7820907d1089e0b18c4503de237c488895b044e12bc25487810d6a0d1c52584f507fa01f407980b1015610c41c58c71064d1bd6409845f8fea0c443fc845f0fe1187601d858703fd159e0da82c302621bd417b85670c3a0c7458c88588c3b058c622861d10b2210c423868909621ad427683e88c3b1874570827f04da1e145638163188a10b43c086b509ea04243ad88df12b6089c19384af0e611e1617c8ae104da09fc1338163188a10b43c086b30d6a181427a81090eb60c9c3d1878511b91e8e25886b50d662b84136827f02c631144e185b5141e0f2429647858962270c2e48e270cad1e0634488df12b6089c2578b508c3b058c6228a9110b2210c423868913861ad42e884ed1495159e40983110fe21fe418e87f508bf065c3e08b6c85ef1fdc44b87bd110222140b1868909620c7445d82f703de0fa659383e8878b159c1f1845f04be264a098c1bf0a460b8409881bf109e20b41e2861c8def136c524457b83ae0afa1e2c18d16c106fe098893d037e06d43ec88d711fe148c34d83c505ea09e40af81590af618ec35986b50cbb1e1c129861505a2199c292463b8cca198c4b682d118ae25bc35b457b816202ac07282d3059e199415c86b304a6278213cc7d911ae23fc34d834704d609e421b80a711a203cc076818f01a21c743c38011194e198c21d4437997a0b2a158c2b116350f1609881bf036a1f64291869b10de230c45486950a6e18b40f686b30d6a094c17a81c10756057c072878687571f6416580a701e62abc3c3418b8f860f02098c131037e148c0c582e102c60f14162834584e60d1a162c855102e1b7c6b4428984f60d1a0c5c131037e148c16181b50512129c1a28079058a10dc17c869b05c2034c0c5814702821aa41d586df10e90b1625380a50d521b7c162843782c62b221fec42d17cd0eae35684a50ecd0d160df852302620b0c14484a7095e12a41d581af02c60d1c14082e10d2a0d121d5c4a7014a1aa436f83ab058b2e9416243ab82c60d1c052828107230b841a943458f6a210c1a243539cc2205a144cc6502c63114170816305120eac05283470d2a1ad427a83ef0d360d4c5f086950d6a058c56a839086a7058c1a943ab85c2058c05880a50d2a1ad434d835307230eac1fe8163068e13d41f7826d07222c3a1fec86319ce23721c8c3ef07210d4e1a386950d6a13b41f7828114e6210c5d4428982c62b841a98b2707fa0a2403e80f287fb1ee41708ce70f6a0a043f2428995c20d4c1708163188e31a429683fd1076210c673885504e20a221fec16304da0a0432e819501e50eb6550883a86a7058c1708b27188a0d4c13f828507550d4e05382e105f2058c6238353154620ea1a9c69b04da2bf212ecc45085a03cc21e8b1b0cba0d4c12e439187220eae41d8ce710a90e461d88c72871b0e441cb857b06f506564cf878512f600ec20641318262065441a425d871a0d141d54195826206fc0b1869b058631141a3819504ba089c13d883284bb31a421684af1042292c4194195837e058c1a38c4502620974135827904e60654253880d105d06564108635085a058c59385290a5a06541fe882f16961524711883084bb06fc0b18c4502621a6c1618227094e2f6c40c4131837e0b0c09886f704ba25541d68877078b09ec57043ad8d52338c6d9425d8dee058c62287a302c60d1c34d82090a5214b4274822704e609ec187826b032a22bc5ee80750b661d74353422782c614a4278852d164e08246328c69068e10b411386b30c762b8c1268c590eda097401d858711a909762168b0f04120eac1d683c507b60ddc58942278412198c6058b508263089c253880d095e06fc0b18c450c6a0d1c098843713960c3c135878109d2097446c8a0e8f0323643c04437894e2034733438b8eb2262c15c8668826306fc0b183470716089c253880d0952))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7643f8800509a622f43d6865d12d2147413d83470d5a172451989d98c821844041c135010619124b4c83513b2242e6a98a3a917b001428e863503b210bc1a1828113de063457e85830c9e007c216834702ae04d4041890b0c8a07fc2e481a1151a22f44b48b139b8a206a45ec8bd10621ab426784bf0a9e209a546ca8d00b12bf64f7865d102220d40528961061a225405c8bb093df0a04002851d0c6a076432e86af13de160c327801f068e04d404186450b922bf2488c197122128fe40d8a3f10b92bf635684d3099e12fc413810f043e1eaa09ac135185a199416949ef8686204441a89ef1aa62f124f7c4d302f202e411e83030d5a0b2c6a989ef033232c211ec0b90d5a04bc1658129047a041c6af8ddc907f1fe416f883e86bf0d7c21e4ae3831a2f32327c61103ae193a09dc13b02722aac169444d8c1a11345eb49d990ae27644084ad5911e269413f4ac9861a134c5f94abf885a2e7222ac04d08a9278633b8d2c87e31a244f043db87e20f6a1f5cc471be9020e1f5808290931b944244aa18ce62eaa544c6731c4901660f78058949f26f45f84a4b89923452524c04d165100860108bd4933b01344ce4975809a25d2523c0b913d528ae1a18dde8bb30e1469e41bd837a17621efc3df06d9272e26986ac922327743d448df96a61bdc438427f97de1ab20ecc27f03b2255c3f588df122219744ad85950f6a2d5a404c3b105a518ee2ca80050a3a0ace31d8159056518ee31d89ca8f6b18342ba8bd70ac6199433181e103be0b4c38e80d10162315c5a541d984fe0d0c0ec84fd8f6a225a0ecc1d904fe0b7c409444d8d6e3894332869305a6113427e427f90120c6c344827f130732a4693427f863a0764003827f0d122d145dc86b30c1218442ca8c27130630f461c82288b2b057c5644431814a0c742ca427f83b209fc218834305be377a218c31d05be10c213fc27f13ef0c443fc427f83b21fc43fb831d0fea070413f49e18d221a4c15849cb8d661ad430887868563198c15841d9939607645ab49cb83b21dfc18e83110a9222b63e888ac9217006c70744478cba07d20ecc447121621643f588df1222255c2bc82810c1a190c32083c917ae1a4434985630eae07641368346930f2c84165490b930e2022223c44710b206344ab44478cba261c42a87e5121623742238954930f1a245eb49078efe2522404c31d10ea20cc1888b87115d197632e8005108e241c32e831b181d197632e8005130e1b841708808930f19744b6c2e1112e0c7440d885d166a3212483c00512da241c423888e92df0bac515496d920e3512136c15904d9241e170865d800a197441080050cba1b84424865d000a25b4370890692db1b8452b86a90d4e1f2c4a8c4bf1ba2170249ec2250b8318042e0810e90431b8452b8820920f146442148d58a32208a421ca1d11aa1aa442186a691ab133c2fd86aa90931a9c35487cb0bbe12fc1e048478dc20c646b948438bce2032410c6a70d521f2c2f1880d897e209a404ca5710351ef62a487a399022542398c9490a920b041a18a471c2a35e232ec0050f4619743c18731102621640478cfa8f0719fc28e8d2f149d1cc600287a30cba121c527465d863619743c1873086df0dbc1f347318f7a038c00287a30e62023e24185d9011d1cc63de87a3101200142cd8b97063a0c4405287d11c52320439848098f7a2024002846d0702320a404cd4312851ff6640892a8fa338d441847c3863a21c23dec77f120e0b8c13cc31d0fea1fc413c8b048f4701c43d18b548f6b0b045238d791afa377a3d1c0710f0715243bfc311014a0c741134731926a208a038c07110b2255c0c689508deb00ec0fe407180e2197618e83110cab0d4c052407180e20634418831d062221cc71980a480e320cc18e8875158e01c44f845619ac60c6c17b45239baa20aa273c4cf0d49117e18e8130875b0eb44a3440d88260daa1fec6e50d521a9c25f8abe875b25541d5c5e90dca261a1c5c3550ac10a261bb856084f315343e041bf8f4206641814195838a3932098c3ad000f07046614005832a0d0c35781b51012001c21782c3111a06fc49f81310342001442782e1127a235c3ec88ff0596029c13c815902be18ec653865d0d6506fe18e8007832a001442786af068610bc161888d036a202446b87d910de07041c58289127e06fc46188a90d2a18b40f685370d661ad4066819104a6001c1d5801502be1e1a1c5c6af068610bc1618195111a0014170884e84db057c587400586861abc0da800503de0bd2002c195000a24dc18e893f1cd606342734005832a1abc1a1842f0586223413681a105960e2c00243e993ba24da002c195051224fc43786af068610bc13681a1036a07bc4168ce711a23504092800502ae0d1a1c5c195051224fc43781ef19ce350465181950d5e0d0c0da880917d20d1a144c19511a20654416886f032e2b1a136c1950d5e0d0c2178131127e2b1c1a186af032a10bc098893f063a06543e24219905a37dc5404195832a1abc1a1842f0a45065610c8b4f032908663578343085e0b0c0ca83e9043209b40b18c45014e10b41c58c1d05110e2e0b1822b068d0a260b18c69068e03cc5578289095e2d4452586b509ea0ff2144cb1b071509b60ca826d043306540d086af068610bc16181b516920d0c35781b504320fa43fe88128433) (ReplayFast.packedGroup 6 0x8f4221865d1232176448d480f8d5e23dc32e88e6888708f432e892087631abc40783b10885203e11e84438cba352a0dcc80f0372203c22186f3107e214e4978d39112520fe4288a8f02c624da412c88b111a1766278816317b1110e40781b9101e1cbc22188450b8323c454888ea8887203c22189bd0f961a9c35484c30b82179c39f4443901e1cbc2ec884f125200ec06a80f102ae2fa426c80bf025e1a0c22145d98bb2165c49745d98bb2209441ec5971099209601d828110231d8c55881fe888f1abc68e8447031a058c7208bd88e77353432e873a901f038c3578b310cba212c48c88e71902247c6a5848d1236284c0b184f117b224823dec38118cd1ed63da804d0ce627d23dac65d0d5e0d0c44482c30dc227a470447ad88ce2f0c55c83808e77222442382c28de71b8423c86f28acf052425245038bae173c59543b3876623ca1fcc3df08910ece00083b307f2140c07186af0ace24cc69c873785c2225a281c3f90766216439b85028acf256432e856712491cde2a486af12821974492864d88ce3602281c00107f2140c1d945239266320447a450391ea1ef449943f98766000432683f90a06038c2b381ef0e6e0c6c291868914d2222a39bc31b05c22232281c3f90c9a0ecc00080e30a06159e6cc8c668a0715244f084470d1229a4714444791d624a4640893887f30c6c1fc8c8505c2159a216c0d50a050fe6563864d076600040718343063a0bb423c842d0a921f441a98479031a32042238d5107f11cae02682c28c9b0ecc563831b0c991c4e0df884a8c9b06fc444831d10d620a40cb8cef1609190e4448d4d0cb918ee039800a87670ecc398831b076515862f9865a8767000407183b30ac21dfc6338b55070115863bf88970ac217c617088588ac31dfc0008933112e0ecc2b0893f0b2f3224534456191ea24cc06a803b08f203c40ab8837017e1334097844387be110a291c3911909140e6358b1087230c741c844b994d220b2226c52310d9111e628882a885b314441143f99126314441943ef809a19746de43b38cee1974492831d10d623bc41443b18dd62ccc6a78b30875b03540f28acd059d0e2e48e8007128908f63578d87000e254a024c4bd121d00060248001112a359c11e80490002225434d831910b621da11ec0010092290207cc1a7130100e62f88886806700cc01c4049875a000407c804907160d0c02686af036a08f44238837017627021d6c00101f2012418d838b8d5e0d0c33b81b507de1cbc44b40f581ea1172159c5610c99012607c8049009a19741a186af036a0c6c423892484ff21ac6f68828809300040248888847b11d42438d4d036903e600080f882631cf42cb8bc281f337343fb4001809204c440882df12460d0c00086af068619dc0da80bd01f20c7418888c882630b8c40282e30262204c17087f310062ddc40781b98dbe1aa426a84c319220f02098c2e3063a1fd43f88d2b100503e64dd895a80031abc234847b18060002069c3111155020e188881c809319dc32e844712b6197400283ad000f001c0248d66800f001c024887d0d2a2f5c4864049800e020c02480d30cd6001413f80a70166206c2698b6f04f60d1c0ab8ad481a7034c02680070ce62432069c0070cba22544858834800f007c11e866b009203e4069827f016204c413d80a7000e0b2a098c34701ca18b4216889d0565034e07c823d0cd6012400281b901061a6c071842f102e134c069827f02ae029c1a382cb04f604c207cc23d01f209fc05382cb038a236400f80f9047a09fc05382cb038a070402480b10cd60d0c1c58cb5068d0e2e21680e505670b4c1d88665183209b213fc04917f2307413f40f981f206e45c7427f809219ac2ca842d000a1474041869b056503e6041823d0cd6012400281b90d3610b42ca80f9003e09fc46d863b014e335c165427f8cd6007c216860d0f6a15d41c540f98c6a1abc42988170aea134c35683530b9209ec07c423d847a06fc5e5423d810606fc41a8677000a134c11e8bbf12c108f604181bf0cee001441a84d3129e1ab441a860d0d6e13a44a38075136508260e082ca83cb19dc1d98b10837f19dc32e41b98092038c1a181ef037219fc17a41b98cee197457141698a0601d209ecb7d001504d637b8c010781020e31a867703b1012633b80050c6a012409e81d9117a05a4041813505be2b2452a41698c6a012409e813505be21f434a8982826b22f40248083027a04d441d8d6501722a8a09ec0490ff22f8c5184135844a0c3c41f8a5481070d0c3f8881705be2c4a024c7ad0d5e001432e863503b222f44b48ac502f2134c04185730aea160409e8e61122221cc438886511be1bdc0248713026a278a09ec4d302f20d0c1128319037e0b7c448888f110609fc37b8049134a1c4c52381358372079402b808b0401020e31a81d9158a001426987ad02f21abc45e851d068608f4041828504e204d41fc8911133a05a409e86b70c1a21cc2a48cb482d310b400f8065133e1d143ca88df089a26940f180a70322285a09aca3f05be06fa041c63503b2001428e8ac5085a1a6c1a381350106017430881690d66190432187370e761a4434983c90e562cac25c8208810718d4002851d03b2007c2698a97010508f600f827b068e2a5c4ec41bf89a605e441e80b9047a06fc16547ad8c6a07643f888250c6a)) (q (ReplayFast.packedGroup 6 0x1acc30286b50fda06bc0ec80050a3a0d0c08f829b02d225dc45986950cd61abc15b81ed0c5a14dc19d8b11039e03341328203171a0bf20b4c0c1035e000433581d90072047c0e08c970536034c45986950d6a1acc3f580050a3a227c4fd8913098204a40538155987a07b41298206823f000433580c101a61fb40d781d90072001421780e310b205540dd816900b205c44bb8909042608fc08f82ca82d3130426881b882ab227c069c0c102d2034a060c0010cd60014003815504b620cc37280c084b705540b480010cd6001400383ef14ad05560aa8169129205a43e14207840e1e1a0aac155007210bc07187ab018628da0aac16915d100e6000866b000a001c1a1825b14562c4c52a84d3044a00e41868155173622ba01cc0391125096e0b480010cd60014003825b04f20c640aa838907df1b944a24389910e20ba13cc8931036071e3728a5682d30d0c0b481c71bd509766b1825d1455071e0b48279038e0b0e2a6889f0622274a0e3c0010cd6076400286af085e303c18e82c3038e0d4c2cf829b008a109420c840c85870c743c241c58d661ad41298786835f2a0c6c94169800e0004335800507560b0c449827910aa071434d851d1066134c0d7830f115e05a4165892f014e10a450088e5085a079406a8c3d0a4a03b407786150c26057c1c4802085870c644198155139509e600081ef043319fc0efc343037f038c17a416989a61ab40b487348373154c1e041518686204c13c8cce82632474003894500e2212448340398dca206c01c885c81831a9c3e586a90bbe2032038c0010cd61abc1a181b5000a2012024c2d105a607840ef871c800303040388001026236340008343037201c4060813100921abc70841318002251a060c0011246001c4aa807107fa0b0a047c1c105e9012623b854b00922592038c00100e2256a039c55f059d01c60fa80018372000407186af00e201cc23882e1011e08640988c6706fa06fc6ac80c102a106fe0dc807300e211c410c869b19ba0b84447830d014a18ec417408f80e201cc0dc847105c216b41a1808f09721cf42e0408f80e20b841a183ef0a6901ce04782190e5e1a6c03882e1000206fc2cb882b00e6222a0dfc69b111a20b418681be8433086418d8730843325b403840738f6601cc6b341bf91360292047c6af166219740008919011e06fc2cb85a2837f06e403885ad1451023e2c2807106360b842ec4071837206fc23e844d00e236044284071837211340df847d19ba263c000808f00e206fc0dc844d0886038c633837d0432145e54889448433086449d444d837206fc23e808f00e200043578b310c86145c509864d089a2a44497464d8002023c3218b5f0a2d190e41e884e8a2f06fc03881b90c9a000407181b9037e0e0c0498517125e253406a86608a2f06344a1409388fa024a10cc18d127106fe04781b900e2086423880010e261a6c0df891b15222962221c6df17a1086600080710e26023c35785a316621974570828104e619d4221408f80e206e400080e30906023c3708b0b0e5e190c38940718002086403880e30d5e256432e892518ce145c4a444fd878209fe2a9800a843301c400080e30432319c28b877e843306e403884710002038c6b08311014a0c743578b330cba09fa038c34300e213f4159807180021abc0388b31043224fc499844d81aa0b4c3328a6884331a24188831d014a1134534821880e301c42a4890680e3000407181b907ee01c2049c5a106ce024a326c6df1861190e0df880e8bb31abc32145a38d5e19e22c2c6af124a1aec32e4535837e22221fbc2e1011d028e05480a301d90b0e6aa800483730b0c0dc8bfe876720d40e089a8871736e44d442c38372251a11ec449135e0db20dcc00101c60b0c3d681b88263119c09841b9847a0b0c0dc83b300020e2c1fb89050b46176469c85850a6a36144ee45d986fe222c1d6897e8b0b0d0c494892f19722b821fbc1b90716168c16183b30dc21e721c5c23d05860ecc000838b085e0fdc36f8a4f103634e441543f787ee16144298551125617644684585910634e4474438b85861bcc1d942c383720ecc1a1823d071619dc32e82c30e7a168c48e438b847a0ecc1a186af0e7508f617081b983720e2c11e81bf0c9a212a11ec1b9071619341c583b3047a1ed225cc0070972197211ec38b0766241400083b30716208411e803b0ce6248448d82810b0a2042339c0070cba19cc5ad480f923e063449045c191120134161438b871617041d9467599ce21aa2e0c6df0d4e177c35481bf149e38b225cc04d0ce62bb21c5c001071606e2223c67707790e2e07187ad071508f6473800711e106e61d98001037208f442686750cba212c22386df144e13542618da0888f1abc2a48d1c847b241441085c1120a20842a48447125e32044a641b9876600040dc80a5047a12e41868882897312e411e8635101d2096186888c85871abc1618888901f0c3c1868b5c897308f440784b9061a209225cc30d112508f611e88e911aa2f94475423d847a203c41884b90dbe26f225cc695097220aa418c80f106221345f2884e9063203c11e803b1a4a2a9c4d481a1106207fa41fc2b7162120c61408d4117ca24ba407c6f304790ec64158c81106108f6071880f0762123411e46799196197448d423d8d5e08f450986790cba24645f2891a847b) (ReplayFast.packedGroup 6 0x99c03e80d10056004433382d1033e092c1818309133e29f408c81130f2a026c1fd852b01aa1402008ca8102c6084c1a38aff01e62b3c60e843b002221e4135871c80a7014c08fc2190071034e0f7845f195d014e06980dd00a6134426083c112e2046e08d813c81a7147401c8005032e0704165877b07ea227c00580a70ce2034c6ea816901aa06745888a01095a03bc61e81bc81a700940cb811e80a70374005855301ba00e4069842f02aa24b436c81d914fa0cd44bb80e30cfe1af40c3841b00a626dc1e0405380a604bc0538a0100160d642a685ff07cd061e24881870a7e0234095827f1b59076606e89b882ab14240ec81df12ee14940aa41df866a0c0c12f86c883b314246ab86d903b229f427e8187882a014c005854d030d076628483030d92097c2e2839d0aa2146a0c3c5ff06dd034e06984d109820f040c381c10596046c672418781a6061c25380dd125a2c1c0538970830f130426883c10a12170c35f40d38072147400280e3030e034c0cb81c11baa0b2c1fa8671014e1dec06a819d162203bc61e8a01187206f615d82b90022238427f40d3807219fc21780e301a6037419a897714fa06f4248841b0a8613a4472892c837b29f419a89770a820ad4282841509f9061e2848a79066e061c0cb87610c79061e53c83350a121afc6ab80dd12ee29f42a184150b860f0206ec0090ade1fb201cc0dd03be00e40de86cb03ce287206ec0dd0686038c17681df007206f436586a91a4210bc071833b066a061c0ec84df077e1284184819f0442339c41681df01ba2a7440b41d98d961a9c3548d2107ee0af44a84187807206f419d81df0d961a9c3548d2101ba10bc1a180e3030e076426f848d093e293435f85550c8e15a42d741d9807207640de4187866a1b2c35386a91a42112c12e818709be0efc24f84a1061214440cf8a7d0442339c11d82370842343a12ec6cb04f22dd429a41f58ece2e7c2ef887483bf00e40de86cb0d52131c3538d21097106f60ef80dd80720ab436580dd063206f440c81e793d220ba0dec6cb1a421aa426383190d4e374467585e310e1037615680dd05c2206a06ec039055a1b2c3548519098e06f459f82e101ba0d7c66441bd80720ab417086cb0d52131c28c8af7111a0d7c441889302c6100c4d8417d8d9a27e201cc03904ba00e4159415580ee29f44d540eb8a1e116a01cc03912b603ac0aa80a5056e0b840be8b11126505f64ab8859089a2a4449f415592ae109449f82e11522216201cc03901d60c4405281f505c20c741a98aa702aa37dc5488b8682ab0c740f3403981d60c4405281f500720c7415e8226807300e40be8391154e0c740f3819702aa37da0bec2e106220c740de817d044d06f61a981bd032e37543cc8c81115a152411341bd837a1d944564039863a10bc01c839103ce230c54e819702ab0554582851682ab029c0aa41e795a22a02075c0eb04ba03ac15941bd90da2194640883a81d706f42c280eb10b224fc4a487ed106e0b0c5cc8b1910f103ae0de8585063a0c4405282270622029418e84310da61f1425880eb17a238a40f38b0681d70c741888655063a10344168823103203ac3b1440d863a37e449a831d0ec6079e05382cb160a18e20dec585037a10344ad41bd86860c7418880a5044e10c415e8d5103ce38a432a81bd0fa2320449a458585c223ca2b0cbd3160114d636a850914f61c646e34145828a1a9213cc2790a1228e41e084bf0d5100c6338803101e5149623588fc85631a5c34c82b08a2300246524499805216da0a2ca7b0a1212640a28dc704c60ce224cca7b0a1212644c28dc70a8619241eb83f289cf1cd43ae85df128912e62df83c0885b19f421643898d9a0e244d38dae83b31b3c52b82e1105e05f640b82bd02fa152441185b7076106f61708817037a16dc0ec42a78a221b0a0f3c6d5037a31f42d4862316f2289460282a703ce29f46468338806300dc0188048889b16dc0be8948884b0b84206842f007224cc67c8cfb10b1103642c80e30f0606f41fb8c7d0f4623d20ecc1ef01c606f41fb8c7d03b105f615e8d98807300e436a8b9308da14242db8337066a1afc014856b02f90ff610284910a8103763658d0101b90cee365833a811f023c16543ef95e21ab21c4c5ef19b50d7e3658d210d4e16f45f6433b8d821aa42c683298f961a9c2de83c0854337241e0429b8b8a097c28d42798bde139a132c42b0871096e41b84d1127d01d6287807481bb1b2c69086a701ba2fb2106c0650e9604243c8870b0e2a03cc603823f0a0208345ec8003008108fe0848791180e03cc60e85010a562f6431980110876198c2dd4213865223fa104c7d902c63112103c41705421582101c69b056507661d88822838f0c140d7c6c302e3128c4e34169814e2c1c3d941558ec61e6208fc5090ec21182069c6c10606067c1ce40c181620d7a01cc6d514f10016000866b000a001c06080391066207418888370dca210a01cc0c1007200043358005000e034c0e388af061e21d408f80a718c5047e00380010cd6001406080d3038e22bc34a86b50d661f9434d851d02a9034e0608039035e034c606811f018206bc000866b03b205a4069829b0072227c4f2820882d3047c06080d3000200e421780e310b205a402c8113059505a608f803902360b2a08fc0010cd6030406988b30d2a))) (q (q (ReplayFast.packedGroup 6 0xd5e3f183538a921f7a003c0090faa0014003813107561f9a102c6f104090d060378009136a0c0c6828d031b7e1e4a031c6710052009458887d708c60d0422c80630fdd046e08d87f885230a44679433b854a0d42131c263076d0a863658cca84fb0a842f389b481f312c40a58c0719421c0c2e885cb122d017660380f900ba04f419d8611177a2c74257827c867718fc320851f04fb08ac58b413d8e8209f202ec05d027909f65de86b681f30134603815b09ea29cc0798b090d6a2aac34882c70c1e03e209ec27d1639045637186cb036904465298110815f324c09e8215022a090a054c60b055e013468380ef05aa02bc0548530865713642f48c9c864f1b3435242f78d1a12ac35042f18ba629aa161c27715dd0af630c87a509da13d41ed86ff096614b40b0899e856b042c50442b389a62732040c08118550ac61258a608513130c30b42238e9e01dc028822301950a1636b86c284ff04f40954279870a3362138c0bb025d09ae0db89a884c32aec190425f82c200d4296808503fd03d607d80f484bb128c58642598dda16443118cfc813b11d422e4013802602744c5423f8f8e08de3df831b0fd9087e40d852f106d086613d8644837311041b181b884271b8c4de420d850607f2105c6950d6508260d481f883eb1c3416a41e78a3e0e5201cc59b007226fa0efc5e715b507660588a768383104412c41bf8afe1bd2048c09100d6107465641bd8e56233a0cec59b0089062e69589d482bf23042a4815e830f1c7c190415f9902231a0acc41d0cb105566408918828b02fc097413d992608541954135843e0c0a08fc001124e001440a40b788ce0dfa050c3b9077e1802010c451089e0364010409f81da03c400680b70142027c334411990d613640b1869b0cd6219c431830d10be1ab40fa8495136e13a42948a4309761e2c38486910d69040e4d480bf0cd9004600881030232047c3658e48823f00143658d091051046608c8859158e04640088d5d102d046608c83430e9a04641a1811f1af104b62628c2e823f00446e7811881d7143c2b380ea8233040c39b8103190a040c00882e105ed040e0088103112a09846b341038022001442b83b3124500c658a8bd880230044018881681a7119c4ff87bc80eb11f457d4031806200441708dda8073367c2f48d8f178210fa018c8350023001400880310d9600e44de886a8073001400880310d9600e418c89bd111100e635484d905c2212a018c00510ae248c43b831907162252008cc871ac60044170883a80230c742f840058022001414c4011958a01d4008834301a600c40b1812d026a0462018c07501a6001400880390686040c54783470b2a31140968135023e0c344428881111a00c433882b701620124486411f868e09c42ca8a55044a047a09ac6cf09a60512096c11b061a20fc445411b90fa34e44534119904a22a2069c075002229d4069816311520c3c4378dc907d2131c0c540d3820600e4008807514ea034c08d8c47068e31142ca8005151e19fc1a180e3011e029c60e803112620462069c011007201d453a810312622a3c34d88a911ae23fc3ec82b70ce20b441a38595049630ec069411b92622a3c002886f0f72218c433885f0ce20adc1a38595006202c402489988207004453a8075007204b43388c4504260d1c08d88af11ba0c3c15b853716220b4c16880cd0496040c4bd8b4d150d046e3668daf0d4e131c2ef81f5061e228a08cc28504e22a3c0028209042603b406880d5041901d6562801100720d0c08c815902be058c03a811b1bf6223208dca75002101d634d8a751946046c03a80a7086d046e33f81be80eb04b431a87d90d36046c1dc83bf00ea131c49486ad01aa23943008549059e04f43c3411b823604d209ec1e1127104d609a893682371f6c26d83c1023610da096cc5f025a1aa208cc0390cfe0d0c071811905e101060078040823f311421780e30426047c059899d163e25d450b835701a203340c8800f1319047e1098671188a1a6c440888d064e1d643ad810901a22c24169811f15fd04b670f86a68233004453a82c105f21a6c01c867f0686038c08c822502fa065c193875b011e029c3c48ca313e21dec2ca834715fe09c40688108823300e433f834301c604b408c82f4825b004453a82c105f21a6c01c834704f609c4142886f0f72218c43383270eb21d6c338810901a20b4c57f82bb023f0ae43cd4119868e004408c80a705960e246604119800a004453a8209042603cc0768c1d155e034406a811910ea24bc49d826b00ea301c58781090f22140429483eb094e16cc3ae86ac823336bc36684c709ce1a9a041c083106d00460088ac4806329cc33882b705a2092c29b80650e8a1c2c5878b11180e08fc4e2820b0b7200c2081c163068e00146328aaf1c5e12bc25480f30a0202c43c7878d13161cb43ab819302061a5c17e401180222b1c60840d38ce214dc03287450e162c3c15b82d3019a0b4462d81e300620ac4303866908562f22018c76d0ce20b445888c5b03c600c42ba82888023004401c867f05820d0c07182f080a713442608792802338fc0298039002208640cb81c10596002c4688761113e00940b184b102d2026e58a8c788023047c00880d305950226096808902510046540816301ba00e400280a70b1e063c338820904260d1c57f80f3180e) (ReplayFast.packedGroup 6 0xc43ea805d013e1f5c01480250152026c3f640a980122344401867100621f5400287c700ba027c3eb80a913a6073425380e916e213a45ac41cd8a5204f6274851081d300241d940a980122344401867100621f5400287c70cfe03d4249805d013e1f5c3e48019015203a425384af09521ab45e786a90fde1b9c3f386fb071604b42958409081604f2096c0270f92006428f863f0c8a2a64304826f0fc616643db40e98012234440180310faa00143e3867f01ea124c02e809f0fae14a42748025152605ac56e80e8815319c400287c7070a1f5c3e78019004a17243568a950d4e129c3f786e70a5214b427a87e709d20e2c204863705b21edc54983b502d500c604f87d701ea11943e6805d00122344054812d00620d7c3f3412d813e1f5c00488d10052009412586ac815302a402e82b1001223443df87ed0f56027c3eb80f508ca1f34338806f00da019c11f8315063e142c4f1812d039a090c01887e70be60ad43c940318052009401842438f9a1f5c00488d1005200942f080310fcd073600488d10ce2027c3eb80f508ca1f34036806700de142c09682430d3e0ad40e687cd04ce0a5c14f82a316ce1f9a15ac06d00ce01bc28589b709d2143c2b68d04848704b42948b0309d21f9c4db829f039b2bac120821b0f2504b625384c509ae2c0c3c987e70bc2086c14f8240815301740048803013e1f5c07a84650f9a0ac43df8cab11a200a401281a1142e029c3d581cd0fda092c00487bf0342200c18f89e3142e029c04f87d701ea11943e688d10f921f3c2248359025a0f7c0e187b7054600ec05481fb18ba0e5a096c7bf0342285c0538449025a15643ef412d8012200c3df81a1142e029c3d5806d00ce01bc18a850b025a0c7c4f1809f0fae03d423287cd08921f7c1b481c304361edc12182670c39073600484d9165e19b41b68bc703990ac6100800913521eaa100c0091006027c3eb80f508ca1f341ab8195840206840f881948497129c58a852883e300ec0f842018b0e06560ca87de835b00ec30e8ad9056207ea074c2d90f6d039600487aa80bb01743df8009100623440b187c705b225ac3db405d8012200c12580e511a2058c3e3816102ae03d433f802700461f243e78019142e068407487d5092625d40d687b7068a10343f3842104020d2414b82b50f761fbc117805c884316943ef440d804e008c2d582a504010d1601380230ae60d121c5c57506ad0d163ef82010a920a941c542b5856a009c01180090da21fb418f87df13ce278a15ac3510d82099c15282970c0a1f9c3dd822f0c8103a604f87d701ea11943e686710012200c12580e5142e068407488d102c61f1c0b08027004625d40d687b7056a080413382a5052e1f9c3dd84030b0208bc32242b58fbe15cc3e487cf0a9205ac0248017072e167c20187e6835b1f243e781ad150d092e33882d2813f002440180f50cfe112c247842f013e1eac677840c813f002446888030cfe03d422585970f4e123c06a806f00da019c3e487cf013e03c40ab81630f8e1eac12587b701521efc58882b705960fd428582b50a661e4c110823914c5092e0b187c71a720b643df409f80122344338880301aa19fc07a844b091e0d1422884f3085e1f2400c8b111a720b3c33282b9057610743db84210496273c38381610e46027a210c1e106ad10763e487cf0af50fa6361864b0d910d163338b108497003400780ed142e058c3df82d90f8d03d6125834501ea0fa420e87d700522f0a20ec0a700122c1c20accef0f550fa63df800901ea200c69c83468497092c1a3ccdd0fad092e1a28671001203d440188d10f921f3c00c80d507d2058c38080ed01e214b4006807f059e20241a3824b161d0fa600480f510061f1c1f4840d9a721efa1fbc5890fbd0fa6033806f00da0fa44eb800901ea200c06a87ab088a135c262879307eb153c0b582d90cc21eda1f4c00901ea200c06a83450ce223440028b0711ca1eac3e384f109d61e9c1fa83e90fda2a5426d84c70f26178c3ef43e98166001405580b107d20b4a1fac00911ca13c43d38b07016600143e384eb015602c45e787ed16220fa63e487cf0032199415c82b70d42262c4be85030eb20c821a2c00911a203d44018cdd0fae0d1405384a7088a1f5400284b111ca1f1c3f684f107671aa436887a687570f943c985e700ad0d1606a80ed0a42259a08bc0d102b603b207ac00911a2008c01281170faa0d143df83e901fe029c50b80f5094e12c43f683ab05ca0eca1d5c0090f6e06a41d543eb93ba278a07ac117004600941f480ff014e00243ea8029160e03d43eb43e98012045c3ea83450f7e234433f8029004600940ab83e90a5214b427483fb0f5611640bb87d713aa0bbc54d835907421f3458187df0fce167c38783e687d3002408b87d511a2129c25887ab0fda05dc1d9c3b313a90f9e18c87ba876700241a287bf06320eae1ce89e2868b0b6c1608009004600941a280ff148e1eaa1a2c00913aa01b4033815703120b7c3db83ab068a1eea1d5c0090582291c1c8cb050fbd045e037806d00ce008c0048025072202f407f82db13aa062422284d909ae131408b87ed01ba1e4c1888ce50a1509f6004810304fa07244d4439d93ba1f7a1c8c0090f56008c01280bb14e203fc0bb823e871705ac2ba87e6871317dc4f1436f89aa1e4a1afc5e90fbd)) (q (ReplayFast.packedGroup 6 0x51411c869d00ad01fe033806f00da01244eb800f08c63372024c00f0ce200a4012842f00921f5c03f80050f5e11bc22c84e90a121fbc5a280070fd901fe004800f00921f5c014802500fe365c3d3407f8f8e003c00487ab00921f5c014802505661fb4230807389d23832030c023004a11bc5014049801201244ea80050f5e003c03082df054601243ef800913aa00143d7800f05be1edc33880610f9a15240b5837515cd018600280090f561ebc0118009004a1f0455240498852112c21782c1001e19c433f80090f5605fc03f880301aa239422984e90092018415987ed013e1e9c36e85410a8612441cd838500e6026a04fc00f00121eac160807f1006035403082b30fda2394274817f089610bc33f806701521bc404f8385092214fc16c83f30f6e0f6457a8ae4813f003c00487ab058201fc40180d500c20acc3f6868902fe02a437887e71772239427b84290ce2027c22940a98012200c47284f70d1213a4214867101aa114c225842f001e19fc2a083fd09221f9c1c28bb9013d01ce472849709d21f3410287e701aa002425a809f0f4e1b742a0854307f60e64054863f0c0a2de4039816a815300242e485d313c6304c3ef409f8fce07943e487cf0c1218342b0409b801e018400482c10f5601fc40188e509d205fc3e682050fce03541a1844b0f921f3c0b4812f013604dc37486dd0fda1fbc34484e109ee18b45dc85d30b96098204dc00915360d6422581690f9a003c033802900460e8c207839100ad018600782c100121eac03f880300a603541fa404980120b043d5807f10062394274800f02fe00a4013857305b21edc018857d0b06014c3f187e70c3e15c2018c7b70546160c10287e6801f002401887d5001e038c07a88d10ce201bc03680670f921f3c00c80490fda12c404d807f02960c54285809f065e26744ba87ef0ada018469f868909c213b43eb80db0d6611cc392872904a616d43e687570ede04245ee835b0a5a01ec1c6409f8012003c3d5809b00fe01243f6831f13c601b4033806f11a200c43ea84b1062a142c1a1804302ee027c21e80a7025204bc08580550d8a1e4a04fc09b001e002403f80310faa01243f6867105ca1edc15780a901d2027c346833c81d3026c00780090f5601b4033806f00fe234401887d500921fb425883150a160d0c021817707860f343ef8ca1014e04a40858e048153002400787ab013601fc02487ed063e278c03688d100621f542588671055e05dc07a8029004a1a2c35085cb0cd21f9c214899b0fae1b6c07d838708c1027e00480310faa003c04d807f11a201243f684b10ce2052c15787c90f9e00645808cff142e02d451089808137002402487ed01361efc4ea800f01ea027c06e409b801235d2024c0090f56003c024809b014e291c00489d50632278c50b81a101d20e7204dc04900121eac00780f501fa19fc04d80a905960bba054c00f0012275416f87bf07ce003c16f87bf013601bc036806701d204bc02a80a90a1626943c985e70d5903a6037806d00ce131c26d87930152142c317811d19c902a6004830d13a9026e0078671001227540da809b05be1efc18c89e303861f7a04dc1a10012275403387b70136072437b8057025e131c3c985e30a9e1a9c0b586cd03d61f9a04dc1a102fa37243f381eb0fc6153c3c984c707521ab2024c00f009201fe16d87be8093012400487ab1c0e1f7a03ec1f900fa07ea024c0f5001e03ec3dd80090f56003c0bb806f00da019c189850b134a1f7c37b8e04806301243f6807f0ce203d400784690fae002446887ab00de01b403380bb02ee367426c82710fde00c428589b5134a0eaa024c07f00921efc07a800f08d21f5c23f87cd001201bc0368067062a0c7c3d5850b13c602ec0bb82e50f6e0ebc3f1854f00ba04bc094805502161e4a03fc049047e003c33881b50012275407a847f0f9a234403f86ad1b5e17243f384030b0208644f189dd0bce17ec3c9836d01f62b5a03fc00909b21eaa024c00f05be19c4024800911a2275400781b5017a03d423487d708fe1f34037806d00ce1edc15183af0fc6153c03f850b01fa026c3d5409f8e0a1f7a04dc05d025e04a4085879304fa015406e407f8fc6153c00489d500de01b417c831106721fb46d48c9b0d5a1f9c2e484030502191202ec4c509ae1e4a024c2db001d00c62788b70801f0024468806f00da019c401800f0cce0abc3df8049006201744eb87ab040226a202ec00508722b3c3e384a701d21fb2018c06d00ce01bc00782b70a16002402487a7013e1f5c40180f5006211943ea80050f8e14cc3e4801905760ae4058898b0eb2001415782b7001201bc2e38221044a0c82018c00f00120abc3df880301ea19fc3e6849300620d5a024c00f0cca19c435a809f027900c600487ab032a26a2007c09f0fae19c4004880301ea234433f805d00621f54249838501361efc0598b1f01da285c066800f0152090c02484b10259012627487c90f9e0094296807f152601240b5412d870a2c7c0598a1701da0334121800f180e00143e38009094e12bc09681cd13c504b635781a100de1f243e78019045e06a40d387b7130210341a285b30fce14540964243801e1f2400c8c790a52322c25381cd0f7606a40d3830a839b0e743f640a9800a1f1c00487a70a2213a463c85291b361fb204dc00911a2) (ReplayFast.packedGroup 6 0x1f7a072c9d5018e1ebc00382eb0fd1031e0048007000200443d3409b800e1fa4033802900460024503847d01c9009e03187b6803300643db80070fd2002403189d500021e9c17580111005006600387e90012009c4ea80010f4e006406387af05c6026a063c0070fd201bc03680670052008c00289d706c611f41d083d508810066004802713aa07bc3e6801901c600ec09b80c705d904de033806f00da00144eb80070fd2002423c846711a201243eb40c7800e1fa4033806f00da002401389d5003200144eb87cd007600043d38029004a11743eb80d500921f6c36a80f102ae1054525404981aa058c0784019800e1fa43d782e30092009c09b8009000e009c4ea80010f4e0eec3f4806d00ce008c012813d0d961a9426d801909aa0624063413d8012009c11b89d4826f001c1dd83b90fd201bc23a84870fbe152428d81370012001c3f489d500021e9c150823e826f001c17187e8804f009c3ef412d865e0a1208ecc810ee5009e00387e9004e1b5c02483bb00de00242a4816b0a3603fc5ef89d281ff0cbc36040c5800e1fa436b80310fae32043f189c90fbd009e1dc80070fd2009c06287e30b161f7a062c0c5011e1eba07ac5a10fbd031600387e900da00a401287df0b421f3464087d7018a03a66408346818b11b46f2408f800e0ba43f4402780de01241dd85150052009c2b8816b03b61fbc3f3860d011e19dc2b1408f8052009c2b985790ae21f8a024c049011e1edc03080c50f99023e003800900c6023c4ea80010fdd01862bf8356809318d400387e900de01b4033800900921fbc0008cb300c2275c1a980f50f9a001c3f780010f8e1fa417480070fde00043e380630f6e03740b5406186ae18d400387e9001201243f7800119661f1c1dd806f0aba0edc03087bf01d202cc17487ae81d3018c3db80070fd203a445887de80c3001c3f4804900c103d61dd85a7038101863f7800105ba1f1a024c0070fd2018417480090092018406287cd011e1edc01480070fd231f40b586d300ce200c64087d719a21f543ef82dd0f7e02cc0748d13034207c2074c2af053e1eec0d482c6818b00a400387e90046169c20883a306ca1f7a030c0070fd21b4c00489d5018a1f34618841100c203963ea8489000a200a062c00913aa00a400387e9011e31f40b587b70da601bc0368067018a001c3f482e3175e1efa06ec0070fd200a4004880318ce32043eb40c59006320400287d719a2275a04dc0070fd2348411f408f800e1fa400481ef00c6275400882eb0f5d018e00382e70fd1018600387e90052008c2d383a680af00244ea80070fd232043d782e30f7e211c11f4049800e1fa402480310fae001c3f4800908f2121c24187d510061f3400287c700ae05ac64082e70f6d015e00387e900520b9c63e40498da626fc3ef4031800e12643f44019897e133c3c9400f89860dba003c00f0062023c00c80e5068608fc53a834300de01b43f7833f0682001a00cc0090f5600c43df82af001e1f1c033806f00da00644eb82b30fda002402480631005012623d80bb0091006601887bf001e006402184d30fd9006633880310f7e003c28e8057014e1f3c3e480dd0fde0fc404d8061142e10bc06287c702fe00644ce89750d6a06442748c390a8211bc24287d70f9a10a450080d706ba31fa06ec09b00c200c43df8057014e285c21780c5001e1f1c0bf808f0f921f3c00c8009156e1f5c2148b07140203ec1728c57094e005c2a087b709d206a40d286b913c6035c0e680a91301026e03080310f7e015c0538a17085e031400787c702fe023c00485b300a6026c3d3832f06a2099c07d82e50a82151c3db850507f606a43c989e3081e104c0e682a30fce172c322409b801e16cc0298061006210bc02b80c5014e1f1c0bf86710a3a00a401387c90f9e0fc404d86050c2618243f187e707ee15c204dc6b109d21dd2030c67100621efc02b80a7142e10bc06287c7055e003c37486dd0de21fb43f787e70d122ee417287b70152305434487c90f9e006467f866f1601015e00787c702fe023c01887bf0f921f3c00c800900c202cc50b81a100ae1ba436e86f10fda1fbc3f38043063e1a24094812f13c62ee4080810b00aa180c3c985b30436026c12082970f6e33fc58080a9895a099202bc0310f7e01840598a170342038c00787c702fe023c33f800900ae010c18f8129025e278c08580550f26086c04d8a650481026e2f287de80af1f1c0bf80670fda134c355812f07ca073402b4061801e2e8c3e387af05ca1edc03087d70f9a1f7c1d78772811f002404d87c7011e1eaa04dc009006236ea047c00913a600c43df800f062a023c37487ec811f00244e9831514ae1fb2040c25d02510126011802514dd00c6007806f00da019c0118009004a01244eb80310f5e11ec05e80ff00ff05e43d540318cfe003c033806f00da01244eb803100fe1f5c41f850b010200243d580e306860024677808f01b902061a1806f00da002426586a90d9e0cfc1a087aa806301fc3eb80090f8e0b6c401883f001e019c037806d0092275c07284cd0f8e05fc28e800905b6200c03f87d701aa02a427487cf0032142c4d4809b03420b6429987b700621fbc27d8b1103ca0b3c067841d01e202040ff40a980fe1f5c00482db0ca2200a04fc32f035e282204dc06f00ce0024266817f1352)))) (q (q (q (ReplayFast.packedGroup 6 0x24e36d89730126071a102c2b71c01019e4b982050062019a049c0630071015e02b805d046a041c049420183de00420cdc19b001107ae24f81690d7d067623281c882db0124153802282c7070c5e1414f8c22050e59e897481bf037c0a7814306a104de0138304823b0124361411584ee0822088c22f04561902074c0d50c5900de01b8b2281cb07ec11581fc81bb085c0cb810e818f1de44a24007800e1272057c0070221027600380ae8137001c1114093800e09fa047c00702d901de0038b9880df001c130406d800e0a4a033c0070481018e0038c9280bb001c3a74057800e0a3a023c007008d014e0038a7c8093001c5294039800e2402018c007158500a60038a3c804f001c50a4025800e263a011c00700ed006627a8c2d0a51003e2be8df0801709dc32040098016001e0048063000d002600381ef00120392003c009000e009400089d5004e015c150800f0f3211f40338029004600643768a070b421ea2012c0570542002400787990052009404987a8804b00243d3800f0f32009c15082e913aa006436986810135006600482a100ae003c3cc847d00a5003e00480570f420a8400c8029070a012400789f100ba227c01287a7007208041b680dd090231043d5402580120a84003800113aa00941748802804b002402b802500621eca02ec00900ae00943d987a1004e234400c806d00de1abc219808f100632045f2814b014a1e4c3d5805d136d023e00480070002023c4ea406f8d36002400789f100ae00943d987a1054200a43d382011902200c17480e8801f015c00480250f660a84007889f00de27541748803026e1ea2007c00900ae00943d982a1004e234404e89d5001e0ba42cb8802801f002404e89d500ae00943d987a105421e9c17488031902052c0078bce813b002401388d10806012402b87a1000e000404e87a7136218144d140498012015c01287b30cfa009c46882a1023a031c44f86e3022a0124401411d8542001c00489f119661b4c00087a6818f015c00480250f660a8403789d50dae04743d34025854200a4012846708b901be0378056813b002401388d10542008c012815702c61eac401848114b501be1a1869b0012009c46882a1005208fc171880318ce01243d9405780120a84003806f00da019c4eb8057018e1e6404e89d5000200143d388030d960a84074c2e3047d02761508029001200941a186d719661e9c0748803023a02743d9411d8aee0d5a074c00905421b5c3d386e3113e009c46884b1068632cc2018029004a1e043d98b150a4d031e033806f00da275c004802711a20a8407489d50dae1bb43d380c708e212243d987811005031e00c802700ce109c15080290046031c50340e980ce01bc03689d7004e0a8400c80070052008c0048001000a1e9c40186d30912026c21380c78b42287a02bc00900ae200c15082e313d60ba44ea87a90632278c4f4823e80af00243d480090542019c037806d13ae00144ea82dd13d6015c3d987a1005200940d980c70d0a1172063c0090f660a845368799007600641b5806700de01b44eb80e9018e227a074c009054229b43cc8ad9034206a44f1806700de01b44eb8009004e23442588019054229b41b5855b033a152c2e482810f26197c35086890f4d031e0048bb5034206a41c4855a80af0024033806f00da275c00289d5004e23443d082a108520b744f582af01661ea45678d1b058e227c25381a907d500c63d0811d0f51009e15080090062121c401847909061e6423680270f6500c61508009006207bc02b89d5018e0bac401405780c600c600482a100620ba440187a100ae1e640f580e9036507ae00487a880af00243d480090542008c01882e910061bbc037806d00ce00a453680930b421ecc4eb83a505ba10a41ac8af313d500c600482a1000e275400087a70daa1e84018879900a72bec3d44031801227540f583850032019c1f9800700021e9c01887b305421b5402b814b0f26141429e80530f5507ae004800713aa00043d380310f660a8402b81ea8543001c3f442638aba098a14dc55d172102462ae8090850b157414d416b970605aa12cc25902d50a062ae8bea84fb15741d8426f93fe05aa132c3ad02d50986565816a84bb1574694424b952605aa121cac102d5090655e816a847331b40b54237944a05aa110c9a102d5086e64d816a840b32340b5420198fa05aa0f5ca3502d507365bf816a839328640b541c386fa05aa0e0c62502d506be314816a834f15ac0b541a58aba16c20cac59302d506262ae851a82f315c40b541698c4605aa0a5c54f02d504f62ae838281eb15741db40c58aba0e0203fc58902d501862c8816a803303d43e68061000e1fa40048019090e11e423688030fae009e00487d5000a1f1c00387e905ce1edc08e87de8033018400c83d707c2001c3f48009004e275400087a70daa151c062807f0fa9031600c83dd07c2110203fc0610012001403f87ae804f009c03683b900c200641eb83e1000e1fa4377800905d2200c29e80f50f9a031466e850681eb018400c83d707ba001c3f480290046120c1d0406180320f5c1ee80070fd200a401180610f9a03d41d1404980122754063803b009104de2a4816b1902009a030c019026e1f7c00488d10806006400387e90bea17e43f687bb063e1efc17087b700c20bc209bc7e70bd6) (ReplayFast.packedGroup 6 0xe5a07bc19b135103660ed8a48816f018405b823881af15344a34081847e1aa203fc3c109b60fba039c2eb004500ce14786a8800f000c63d817f000e0b7c039835e800f01fc003800318f61a240bf844b0ce219fc16d849101b1001e225868900fe000c63d817f0d5e19c433f8081000e035c01980d996ca0d5a06bcc7b05e6124406b834705da009a019cc7b02fe03ec019812900d20bb4085850706bd001e452887d000e0752019cc7b02fe009c07d83f3006604a2040c6890ce20adc18a8995111101fe35780030cfe112c06c80f700fe0a4c63d811b01021aa4663408180fe000c0bf8c7b0cfe1abc22580d9010203dc08d8293144603a43fb83151025046e1f8829302fe0514698811a81ef31ec07b83ea82370a4c65d407f8cfe1abc225800301b231ec0bf80810ff20354149811b017e051421681e5059e0dcc2af844904ca01fc0ca83de81030a4c13f80bb01020d5a08dc44b0235036606c829302fe05e40188107025202fc05d82f282f331ec149817f03120d4401382ed06be0d1c283827f02160bcc05f812881b30a4c63d817f054a035c0c4802705da0d7c283810b05ae002206bcc7b0675016e1d680f0807b05dc5624033820e00c2010c76d070d007e13580088007165c278844b0ce2007c70b896714d21adc55580d901ae198c34986910c0a0b4422781cf04a60dcc2af817907b615cc293805b0716019401083b70e221d141e58397006600f400181e280b713c43388a690d26007c2258e170d6e1a444b380d915560b441298663089e157c1ed85270a56073c302837302f215cc06b8d3f17ca016c6458165072e0f2c1cc839f070e1d7c3c584bb086a0d744c58191142e0c8a02dc05b09e2112c70b8a690d6e0ff433186930d22113c1ed83790a4e1dac3b6839d0f3e0f44322861887fb13c471742bd80e227e2077c0ed057a03ba1fbc39f0f210d8e06a80d118c20d8a1f8cd2b0011083601a820c874f252c2f48ce10d590df61108444865b0b7c390430b8566088c22b402d850600b40ff41e9861624720c4c16f065a0d420b9c1890d7d05561dc83bf0bf903d61a086a8812305cc0c1802280d7076c01d81f1037e299c0d5826904ea0b32022c2e710962d1c0ed83f1055e0ba4402804d07ee011423881e9123101161fb868501222d1c173884b07e20df437688e702aa06840d4886b123a0a7c2a580450bda28b432983d301ea01ac1b44155968e0b9c42582e903e22012048cb4705ce212c174880502aa0fda025c2df074e02440254155836a088c0aa43f78dda26fc48e43f584461a1a1f9c17f06a10df61be83f185ba22221bec37d19ce21ac049831311490df66e08039105105560aa88e686e30acc361430b8a9a1f52044c10b0111050616f81950616070c1be8141068e2e041b8437d98f6060c0b9837c867f0cfc4b243eb83060aa41a843e78ba613821ebc2210d0d0f5660b81b2857b01ec1d6418183020af207cc18101f10f0e0c0898080670604019426d830209b21ddc18107e10ede0c08b4a857f060415f428783020a1a1dac181183d0ece0c08b628763060429843af83022c721d6c18118550eae0c08c72875306045fb43a58302271212ac18104a908a60c082288747060437e439f83021c221cec1810ead0e660c08b2a872306044cf4109830204221c6c181161d01960c080648717060438b438783022c021b1c1810e150d4e0c08aac859b060438e421d84ee2eda0cbc2cd0ac9049650d80b9043a001440181bb032e204c0928a2e832f001405c8803032e27da10ec7f5000a21820c2c2eb03060d8a0a0c1c306160e7a086c33f06ae00242228387094a02f405f8141021a0614011821d0a650a9e15882a706a50e260e18ba0870f0d5c04b8352870332441c04383838e09821c0c6a90f960d041e0426184c21aa21bec0230062070432c40218cfa0082003c343000d07c62bf81f086eb19dc327410389b2040a09dc6770275024e197809284e305dc138420b8cee082a1b7c67716e1087e17c821e80e31b9c038436b8a3a138a1b4c51d08450d9628e84dc86c7151425b435f8a8612da1abc541096d0d4e29e84b6868f151c25b4183830612da0b9c173096d0d1626084b6868312fc25b433f897a12da19ec463096d0ce629d84b6864311bc25b430b88d612da177c539096d0bb620f84b685d7106c25b42df883212da163c50d096d0ad628284b68567142425b42b1882612da153c4c9096d0a8e26884b68543133c25b4293899a12da147c4d3096d0a0637584b684ff11ec25b4261899612da120c6e5096d08fe36784b6846b1b7425b422388da12da110c479096d05fe0bf84b684131b5425b41c78dd212da031c477096d00e601c897300c501c636686e500e106f62c3803b072906d624184b68303009448141198da630c205bc221016e1a1a038c071143600044ae811906360c641868d6f196d04660388a1b000201340da811f107226f45964071830201c446681bd0232136440f411980e219fc0c08e5280e301c441c80710cfe0b043958d791bb60c646e28bdb098635b40874071863206045fe8071000a19fc08c892709b20c645ed887a82331cac26c867f06322f6c25b80710e56001433f81190c6a1002038c181009a06d433f8813102a01c43f884d91001060618d8d770d360602057c973015d022604480290251)) (q (ReplayFast.packedGroup 6 0xf64057808280c31b4c0b480611a21055602286d301861394174880b0d0a04941e0831f02b9049636182b50a1e3094495410385ce2142061c32f014a0b74505831512920c4c0be4039862a205c01c80a4810705941608083065e0d9c0e58246810705941aa83bf0205014e16e805303d2020c09282e30185043633f8001053103ae135891c80a70df4029867f000200241b5883880a7014c041c3610011014e02982e300de10bc08680bf001206ec2a98155010603ac10b82570149020e029867f0012055417182e10022067c2a980bf00de043404181190179020e041828506120cd40b8817282ab1a9c0af8a84821f148c40940bd904609f43f8405380de1b2c0c581df017a002402980eb88ce319c06280eb0371014e037810d0d96062c0ef8009033e15340dd80bf0da6020c142810f00a60554051808b0489077e341844482bf0d7439f410d85ba0e7c10482e3021a09844ef826503bd043608683a303d20b5c41b410d873e08241d181e9044204340af80a501ba0022086c2b50219057e18883a303d201bc16e82e1108208e4110839f0412231457d830b02be22e21d1c2dd07660e8a185c223073e082457d80c506150ece0028a1a87470e8c17182dd059604943f843a385c62e12135c26b11890e7e33f837d00020b8c08f82d710710df616e8a1a85af0a4c05f837c85570b5c50641df83be28320b3c167141908961558a0c842f085c50641cf844a073a050c2250141007e112801e83c708940f140d7844a035a1cbcbc71419015e02b8a0c8723391c50640dd81ba28321c5ca0514190e0e6718a0c85230a44506409d813a283204dc09b141905f60be8a0c87032b4c506437999ce28321b5cd2b14190d9e54f8a0c86cb266c50640cb8196283202ec05d1419011e0238a0c86c328dc506405180a2283211dc23b14190d762f38a0c852f0a5c506435593262832122c2451419015602a8a0c867f17ec5064247848e283217fc5e114190aee2f98a0c837706ec506419795ba19840648b43032d06ae30287e08113131c04441a3806a22d2035c67103b615f43f0806b034601f406783630cc1068e0ed83010356068c17f876b059e159406a837680d701ac33040e5807603920eec0ab166d071606a8b1116d60ae415d837903ba1dac59d802f05fd028e1f68a0c802f02cc33186910876315c00b80a283130eec0e2406d831201b219dc1c70065085610a8a0c84a7094c4ba432389da1a4c65342fb87461e5c2ed42eb8d2219ba16fc3550ac90b5e02e835083bf1a9c354834103bd0a7e48e892b129218ac417406580ca3152006c76b0ee20bfc1c8800d17750a161828303050a0536559814d0d91059e2fd86e7053e0f1467641098212283c39c816717b10b564fc8a0c848309041c040f581ea0f02168c36114190af615e8a0c855b17b450642ab8086270c02b85c9013a011a033c6db00cd077606a8c5b03b9058e2328162854b3494238892a851b0114490407780ee283213cc94b0002231208ec235056a04720c5c18b141909c60ed806e84d700144054265800a07a212dc67f000220540f780b719a215fc0ed8d1f100d085e0048217135a0dac1f083e30489062e0c5825b014a0fc41888836802300443f9425b8012085c4d680dc83170b740c5881e84af0c444f6423985c61fea10ec21d0542096a10ec913051e209a109c5d30c81081e2558d1705ed07862598742830b02a41fb8c42829305241824165853e28320aec207141904760c2811c82a723144a2891d129209e4417411182ba05941c641038c42054c51c4071867a0ef200fc01f00e2264205dc253059901c605d89bd017601c41c188c50706136411c826a80e3040c088887f00e2284405d821d0eee26d2088c6e70176367408180d709b2283410983671ab22cbc0f080a7018e285c0d985750222183455a42138dce251450680bb01ae040c6ce821312961b9c49584d908ca2c943158163014e258c306888f0222285a109cd9d0006252a081c0d70176136405f8103164a095c6ce821284af02ec08188c4843b035c05d82571a460e0c6ce86f70427252c001892a83c3222c0018c2281af0ab405d8213143502ee45f80bb12421b9c5f840bb803e283405d891d117e06cc36889270dc6248c2ba866b038e1f4c469800315420784544860d06ee1db406b8a990c8202141ff83b281af17342ea84ef14be0e1a00fc01f03d102ee35484c709b623ec66f891c803f0e1450d8d9d01ae09e400f862b0176040c450889881770e1405d84d907f209c200fca1b01ae09e46ce8265141a007c4da85c9020622641ea8892803f0a3400f888f017e202c16588510342087200fc01f111d0a364a2827989b233c206bc0d7136a26bc13c8557165d09e626c827881af286c10980091436099450689b5137a172437380c701ae160420180a70c8a08ac50b426b8dee30045fd426589b20e0c1328c011189099612b89bd048226d40128600847f071c1f942378db608da099c3b105a9028e1e183990c061ccc17d80a3026604120f1c14b11c61a9a0adc15b03c505360a6836480e702441ab8347058e01ca11cc063067d07962ba828c83c7034409d84f5027d04c6002813081030a3c04041d5838e1aaa0e7c0490555054e360815306c90036006801503f506261638a7e82f3035452441458576305208dc3cd0792) (ReplayFast.packedGroup 6 0x8dc199804906620d2c02880450592049a029c06702d21b6c07f83430ce218d402980490d8e13a4411881d0f62187429b861b1c5e0192029c6710c6a01e4411881d0f62187429b861b00c9012e07181a1046e0ccc0248331105e01160b486db05a203fc0f7800502f6032c04d82ff05e60dac1e081eb00b100360b282990db60d0c31a87e10fba0114006801a808b18140ed81ef000a18d41c2803b037e0694305824d00ca1964688807906d1003633887dd0afa1f840028635008a0b041a18add03b60c0416f82b90aca012c30581fd049a0034032837701aa341a025c1db05720c0416f802f1551006e2be81db0ce20b7c06781fb00fa07e400d802f05160d8c6278750808b07bc07182f2807307bc14c80e3000a0bcc0f780e3000a06cc3f0860505ea245415686db02ca195c329824707b202342ce8368806308b417b4005800a19fc0188a1b000220e40188a1b000a19fc00083a70cfe0004030895e806301141a18039085e00c431a8152808b011402582dd14160c7c022867f007210bc1a180d7129200c6376803900620114195859b05ba282c026800500a62054409868900d1014e376803900e601d4022805305ba282c04988e9036602740f881a9055a020a04ec6ed007201cc04982dd141601141958dc28127035402982dd141603640d94069863e0ab404940458072014c3768031105e01d403980bd036500e6022882f000a011401c82dd14161bb42cd8905106e0c7c0b282ad0ca606cc2a5826305360c0a022c0390c6a0b745058053051a1bb403480b3008a285c041c1a10352032c0b28027013a0d42022c5c9008a18d414682dd141601a40598053010606a450b408385ba282c15e80831291011616e8a0b063e011431a828d0072001445b8689138501a616e8a0b006201a4409831f0106202a049c1650241020e0b280390dda00142cd808280d31bb44ed403985ba282c05283130072014c0348b730dda0e0c6808167078101a616e8a0b00d2087a029c2e70dda040c029898910b1020e1568653013a06cc2a5826306c9014e16e8a0b063e014a039c467137d014e173881700970b7450580771ab5011614080450b4e06d43434045808a012c14080530b3606cc0b282ad0ca6196c002854b137e098c177836480a7014c1118281006209bc0628bc280a702dc4288083008a014c505804b0c6a01cc14680b3125618c44764073806202dc14080d30442001404980730526205a039c0730881024e018804b016e037c022838b0502034c0578039014a01dc05e404b800a19fc50d80010126252a022c0050cfe011413c80c3008a02dc08781190b4e012c09e84431291046602288ed0232043c05b804505ba282c5bd81f10105046605b804510a1043e06180450502052c4a486a906820872086c02707e5037e140822104dd030e02280050cfe0c7c50582dd04f102de1408031000a19fc2d482e714360f5c08f4045850200c42cd83f50126286c17381b3027a012c05b82dd008a02ba05bc281131102be087885881270a0401880050cfe047c11089be80970a0401880050095020e01889de809706d4025407386da0ee415882a70ed20d1a034c31306f101865968068806300940184039862a0c5c01c403185d2001433f82788023043450d40058022282c1718004802300940188a1b00e600c450d894906320af2002c03114360184008800500e70c6c034c31d0073014c505401180c200c450d8011102600e418d896e807300443f980311436004401c87ff0da6096a008c6d319a2018401c8031143619fc10080b70022043c034831d00a501a60188a1b00c200e433f82010022080c087406180c21b4c54286a71a420a22030c03101d61b4c4c44045863e282a002c813000a249201cc119189a122401880eb0da6313424481190062286c0f4800513120542018c2dd141600c40b280931ae100c601c8031132e046402282dd141625cc03082e9006200e431a82e70fe604944268c25058a2162018c2dd141600c45d7816880c3169c36981b500e6047419640318da61b040248333006201842d3815880c31b4c07f86c1066600c4052803900c2166c482865311ea0c5c15640618da6030c3604039815e1b4c04180610b3600e42f58d110cb6189c20b804900461b0c0a383508073057431083c10c4e0e140418061036600e42cd82e90da605b4034812d0cb6025c06f83e90b1a0c9c0af82aa81bf06cc06282e90da624140aa80df1b1504b601c808300c206cc17485e9055a057c0968d7082bf0e14287831f021d05761c2808300c206cc01c859b0da60ba432985e90bba1afc36083c10a1e05566d2810e80730b9c0418061120a00e442c408385ce0ba41c28349006205940aa802510a22dec04141558da609640b4851306fd04963698bd11089018603080af85ba282a030c2e710a2030c174880b0da601844a4821b06f22dec0ed808311da2f440bc892a810707c4405406185d20b9c4288083015e011440586d30186139409283c100c2169c208865b063e0aea030c2e710a21b4c06184e505d2202c04180af008a04941e0806103b60abc02688ed018a32040fa892a815f202c3698c3104de23b466887fc81070b9c42882e910161b4c0418c3108ce350c05b40838da6030c27282e91016011409283c102aa0c7c34282bb05ce1b4c148865b0562))) (q (q (ReplayFast.packedGroup 6 0x3a4316820b0a6e0dbc0e980cd05d6022405880770215048609b80d700450126338868916d21a844a288d90fba1df413b8048823f03ac46280950139047607582dd118903ae1a180eb03360b2a04fc09f023903ae05c808301d5028e35386a90f960d74051411d81ae0c1208cc3670f5100860de852706f613b4010406d80da223a008c449088a0f7c19c8010808f011c03740538b92014a081c0830205044e224811187be004204dc0f90221026604d8099004504461f084b8821f2dec50b410d818a1aa2085c69505fa126c35a4109867a007c22d410793fa286a028c05101fd040e046844481fb036407e405580aa091a07fc12b158903f60948ac481f70a8c56240f9868a2b1207bc16f158901460288ac481eb044c56240ef82f62b12070c4d9158902e605c8ac480ab015456240df89ae2b1206cc10b1589035e0838ac4818f1b0414c40c38d8e0a6205fc2c7053102de11a8298814b06bc14c409f866e0a6204dc333053102661988298812b0cbc14c409182d20a62047c6db0531022e3688298811330740c240818cf6065a03fcbf901dd01ee2c381ac80e319dc0384075838e01d200ec6890d65004e00e801280ef09445a0407389aa0e5a036c30d014a2b1418c807680c31b445f1829880af0a6410a8a5c808704e44f94039834207dc4c3402b88ca06541c481c3039213a4064852b01e20fec5ca401f85660a62003c4951016100c3ee88d90c5a306c610836f088e0bac06484e908d2118448e8373071e0e541ad810905f6323a002c09b00c1000600088c5000e01ca000c00512920b0412081ef0cfe071c000832f0486027c11f80390122073c036828f011602641a380fb025d00060028949038e10bc1208945000201d2002c3151a9222ac5d7801f00560014562817f008500ae11a8243063e00e200fc42f0fba236418f801f053200ac0b4894501f22b1404a817700ad00ae18f801f05320cbc25886c909d214a40ab80571589007e1a186890185003e1478ac4801706340374007800e09cc1a1830f06322b14455888f003e10bc098826b053202e404482cb016e068400781ff0056002c35684db02d5002e044807b128a02dc04082730b9208645b3800b07f623b4302814b078201fc1ee80fd011e05d401483a1066a070c0a6407b8c6a01ea05bc5830efa01ee2738868800f0c744a44001853202dc002800700022b12003c949038e18d434a88ab0d4e028419d87cb1279000614c80b7123a09dc0008c7506ea00144a487dd11b2001c2e485d50b9a08bc03d828f03a901ee14c83750cd600041918387073a0ed40a2802d1315001e14c80b70fba236432286410c120cec20483ff076a0c8c1ce40058d360c74462831f111e001413b8ac5017e01ea002c0d7018e0a6418f888f063a2314344869b128a001c2e7831711562b1405f891d138631ec16d880b000a0304133810c81af0a6418f888f063a2314344869b158a02fc48e84ad0d4208b403d40c785321a2434d80c701ae2472003c69b000e035e05f8ac4818f12d42eb86a0800f252418f888f11b21f7418e88c5000e01ae0358018800f23644a48299063a2314344831f111e19c4562800700f7001400cc2db1015001e1e786b2800b247400c800118ea19c4577807b000a07740f98300800b247446c87dd00d605fc000894905321a24338897d0ee208bc35084a7095a12d41cc80d3018e31ec003892b06f600145b288ed06be0fec0de40d38c12084a03dc91d11b21f74035800112920a64338861d11da07144958005128a0f9c024c2130c12012200cc00112920a6434486710962270c00c85cf0bae08bc0fc81ff03ae22ec091807b091502fe4a480f7063e223a027c1a106b200240cc81350a66369c14c800111da000c0ad81a3007606b41c9401f923a02fc26c801f06860c3c45589a9136a02240d085c909ce034c06b812f009e0f943d483c1031e06dc2d98851148a160c13d87dd151e08cc0fc824f04221d1c136811104fe202a06bc9b502ae02fc04484e7135200240db8a8f10a1034e4a38a8504f10306344866b18f60bb40c18b6506be1acc253860509c2172406040cf98f60faa061c2251589027618b88aa802304bc562400598f60502000c0c3013a251c04e80c301ae282c0028011000207bc12e80cf01a624ac15281cd03861b8c1a68949062a02940a4845c81a70274008880b01ae034c50540d785ba000604e80011189027604e81b281a709c40bc409d8af202740618bfe819f349400289468197000c0b1892a818b131c56240c38afa01ba000c299000215f4731829903a20002036c37107e6038403682f281830bb41548656817b001432d8657034a070205dc8ab01d224aa05bc8c502622472023c57d10a1010e1a18043008d015e1a18043063e011e02b8046815f0dd41d7403380662b12051cd89158901d61c1807501e900461748010813b0014063409b82c2323c58f40938632007c562408d85262b12041c0bf158901f60bf8ac480eb0a841cb407380ee2b12034c2530285019e0a78061850e1912029c0a30011012e3358c1a80730cbc11a80910d8600e45d34049895a1a245dc8387028a31da022c68b0b96270a01cc2c700b9005e4ce80d112ea064433882eb031222ec00b84070d6612bc06080ba801b00e40f7829901c6001436d800d02d203fc025805305e6) (ReplayFast.packedGroup 6 0x22c051400d81c2003200dc27703f231d4338861b0a6e068c5db83b101560ea200cc0eb118a006416c8850803300244a480eb118a1b9c00982d4802b00244a488ab01d62314045809514a1004e07588c500de04744a388d90fba01aa008c0eb05b22312006c0eb118a0b6442882db101600244a4811d128e0684164861d11da2c94354892b0006022a004c0eb118a006408e894701d6231416c804701d62314004834b001a00440098049005a2472009c11d128e03ac462867100221a2400486b509d20074302800d06960d241a68013002a0bb401388ab00e202ea00ac35f0136195a009c11d128e004407588c5001200341a582d910a2038c0608027115601643a980f901f605aa008c0eb118a04744a38009012a22ac15b8b111256026403c800d0ce20b6442888d90fba14dc30d82d307560324084891d075a2d32006c009023a251c07588c50ce20b6442888d90fba004404a811f013222ac00680790d1e0adc5ef85370c36251458882d314c20784022892b01922a2c48e819d11d9004608e894701d6231433882d910a223643ee868902b6007445d8011128a0bac0f08bbd070e2eec683820d186a074c0094011823a251c07588c50ce21a2400486b509d20074302800312560d241a682d910a218d4008891d0962270c2e485b50cae194c1fd8015073602040ca4015928e214446c88ed034a00ec08d8020802304744a380eb118a19c434480090d6a13a4001892b003a056c1a5834905b2214446c87dd002223b401d802b062e039445581db03ae009c0c080790b9e29840f384e0802311940408388801303ac46282d910a204744a38009002200c400680031256008c00a801b094e12c401c8b251239006e08e894701d6231400482d910a20044018800d11b2006c00a83531156059402984e0802b1f7407588c5023a251c33880090c6a004401882d910a200340ad801b009e008c071802f13a230fc0ff81db002a342c065891c8037008c08e894701d62314018800905b22144008800d058223643ee8bbb02c2341c01a801b019a247425880b104be14b455480851895008e07588c500460d3c08e89470062002416c8851002200340ad81650c6a19c446c87dd11da00ec015891d096207640ee805702c2101429640578762013c0fe403991b2029c1138bbb00ad00ae0ad80030056172401c808302b619c422484a70596068412f861d009f1be4032403980760d641ef8cd30726091c0d0807a8057138425380830225008e07588c5006204744a3800905b22144008800d000624ac0b2867106a2055c01588ed00762be407880a70192008c48e804f0072172427084a70479015e1a988aa809f025c1b480df07a6112201cc6570cb618140d28ccd034e2c52011c02b01d62314004801102ca0d440ab811d128e0b644288031001a1a2425889c30a5a03bc07b85c907f602f4011402b81d62314004801102ca0d440ab811d128e0b644288031001a1a2400d891d0962270c29685c907f6196c32b81ab0329006e1c2811d128e000c49580eb0c6a19c416088d90fba00ac3f081db00360c0401c89d10f52063c554403181d62314004801102ca31ec1a880eb00fa2312008c09d001204744a380eb118a19c416c885111b21f7402b804f0bae173c0088c7b02b630cc3388387006209a40eb830118ed00c60188aef18ea0e941e180cd1a0d00c613a80310749004602d80110011016e08e894701d6231416c88510012015c02785cf0bae23643ee805b0b920d440ab80ef01ee008c124805d07f6195c30287e1038101762958a0f034609d401a8231010d016e14a82a90241015e07588c5023a251c04780c70c0a1f84048404f801203ac46284e1094e013c63d801181d60044462404f823a251c34480eb118a0b6442889c30006247449580830596112402783b9164a0db2008c07d019e0d4414a81208013004408e8947128a03ac46282d910a2038c16088d90fba017c004807d06a20174016891d00b6015c05f88ab00b2030c5ef80f901f602941e0402d8106040c046844900c60442004c0eb118a017c008894505b2214408e894711b21f7403b8101001200b445580d700ba0d4407a88f8805b19c434481e1040e0dd40ad81ed0c5a314c0e980cd05d62afc59c8bbb002a00b2004c0eb118a017c008894500ae0024455405780ae027c02e802301de0d4203bc077060a22aa03bc05f0012251202fc01101d6231416c8851128a23643ee8b6904ee01dc4a280eb118a0b64428827716d21904302801100be031a03bc6410c0a0bdc063815b015d00464a2801100ee0c5c4558303033e1ea203bc009023222aa004c077001101163388045053a0e94215820480ef0d8408e894701d6231416c88510ce21a3c0f0861b0a6e029c0418bbb123a01140548228802303ac46280b7009224740418103011a018c008405f809203ac46282d910a204744a38671128a23641f3827705e2034c1e3805f04a9012607588c505b2214408e8947128a0b0446c87dd0092016e3448bb900b6035403b405b86ea19c403f80ab0162022406880e900b5034601a82bf02650226616813b027e0b3c17584f903a60f0a03fc07f185a03b203bc0770d1219c45dc80d101ce2d14175808881cf034406683750162039c0748187071903a6106828303a62b7a03bc6710d122ee415b831703da)) (q (ReplayFast.packedGroup 5 0x251c0e3808b0006024c0598a1702b608bc46c86e7128a301c3ee822b03ca398a001c80b00021b9c04581c70dc6251c002869b00060a7c1728009111e251446c87dd10a22dec3be811503a6285c19180b5015a003c4be85cd0baa0e62002c00101161b8c4a381c7000624ac004888f0dce25141a1804d11b21f74003815b000a247400588ab0d2a0184316820b06de012c45d82eb08aa03241ed84e908ca11844768dab06e62a2c01b838f157e0f34033400b81c21ab4039835d0782036400580ef0051001600086e3128e002444781c70116001c37389450d3623643ee80b3142e001445581ed0c5a005c0c880cd177605845d981b0800b002444780010dc6251c0e3808b000e02cc50b81a1180e056c373894506861a6c46c87dd05f20c943ac87550e2a1c6c082860319fe214414b8381001a0f0406280d9094a1ab427485c9001600140ab838501e6322c020400d867e0152003c00101161b8c4a381c70006002444782af0dce251434d804d10160a7c00380111156003406286ac8023071c04580030d2a07b43168c21009622ec175804305fa064c10787490e4e30dc06d400d81ba1ea2003c001038e1b8c4a38009111e013434d808b0006202c01e892b0dce25141a186a306ba0cfc1e0800b115618b41b780c909d2018412588ed1b56001a005c0d900a203fc013823b060d000635380010012223c48e809307210006006800100660024447800b1016056c35380b3180e285c051822b0022172446c87dd0c6a07940f1400d8d4e028c006863500230434273400d8012223c18988ab0d4e0284194800c800b002444787dd11da36ac20180690009003604a80c680030004173894680170b94000c009111e028c0498b7b176a002444780a3062622ac5bd809310a2003402386a70b9223643ee880b007a002c000810f014e02b405a800f09ce031407e400f84ee00fa000c009111e09040078321000225141ab818d003d002e004800d111e214402380a3012624ac18988ab16f6002c001809506a2099c13881f88017002444782410002002c4a2400d928e0d0c004888f05d2202c051809316f6041c05984a7162d002e0ed811480130024009801110a10026004894901d6231403a811d128e006400888510efa251446c87dd001a029c05c80830f52202c48e818f022e2eec00a801b0586002c00e401580320044428811d128e19c44a283750c36005200dc3a9059a2b92006c0190022214408e89470ce21df44a280eb118a23643ee87a9031e0d84165827705b606840ff81f91016068c01781d7059a003448e801b002a056c15f82d2801b00240068948803b03ac46280091292) (ReplayFast.packedGroup 1 0x128009111e00044a4831f00022524004888f044e25e2000c001118a00240364001800a002444780010dc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h30 h31 h44 h50 h58 h64 h66 h73 h92 h113 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z2026,Z2802⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1200,Z2265,(R u92 Z3096 92)⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R (R Z1494 u89 89) u94 94),Z2408,Z3320⟩,⟨Z803,(R Z1814 u97 97),Z2664,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3966 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z2058,Z2834⟩,⟨⟨(R u1 Z396 1),Z4054,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1224,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z691,Z4136,Z691,Z691⟩,(R u30 (R Z1521 u14 14) 30),Z2439,Z3390⟩,⟨Z864,Z1866,Z2687,Z3823⟩⟩,⟨⟨⟨Z164,Z3984,Z164,Z164⟩,(R Z1124 u94 94),(R (R Z2164 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4071,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1288,Z2359,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1605 u91 91),Z2484,Z3500⟩,⟨Z901,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2736 101),Z3907⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4002,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R u57 Z2922 57)⟩,⟨⟨(R (R Z543 u73 73) u91 91),Z4101,(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,(R u92 Z1435 92),Z2378,Z3302⟩,⟨Z776,(R Z1735 u50 50),(R (R Z2615 u49 49) u179 179),Z3613⟩,⟨(R u27 Z935 27),(R u101 Z1939 101),Z2783,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,Z2031,Z2808⟩,⟨⟨(R u71 Z362 71),Z4025,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1205,Z2269,(R u57 Z3106 57)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2414,Z3324⟩,⟨Z808,Z1822,Z2674,Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3971 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1085 30),(R u57 Z2067 57),Z2843⟩,⟨⟨Z443,Z4058,Z443,Z443⟩,Z1228,Z2330,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z701 u94 94),Z4140,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 (R Z1526 u14 14) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3427⟩,⟨Z875,Z1870,Z2691,Z3866⟩⟩,⟨⟨⟨Z187,Z3989,Z187,Z187⟩,Z1129,(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R u92 Z1328 92),Z2366,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z742 71),(R Z4156 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1637 92),(R u121 (R u113 Z2516 113) 121),Z3521⟩,⟨(R Z913 u66 66),(R u37 Z1908 37),Z2753,Z3913⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1183,Z2253,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,(R u92 Z1439 92),Z2382,Z3306⟩,⟨(R Z780 u14 14),Z1755,(R u113 Z2621 113),Z3641⟩,⟨Z956,Z1958,Z2790,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1049 u5 5),Z2049,Z2815⟩,⟨⟨(R u71 Z366 71),Z4029,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,Z2273,(R u57 Z3116 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4128,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1504 30),Z2424,Z3351⟩,⟨(R u1 Z814 1),(R (R Z1840 u44 44) u164 164),Z2678,Z3754⟩⟩,⟨⟨⟨Z156,(R Z3975 u14 14),Z156,Z156⟩,Z1095,Z2124,Z2856⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,(R u57 Z1242 57),Z2341,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z705,Z4144,Z705,Z705⟩,Z1588,Z2472,Z3446⟩,⟨(R Z887 u50 50),(R u37 Z1883 37),Z2697,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z287,(R Z3993 u50 50),Z287,Z287⟩,(R u7 Z1145 7),(R (R Z2193 u44 44) u171 171),Z2906⟩,⟨⟨(R u27 Z499 27),Z4082,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u155 155),Z2370,Z3294⟩,⟨⟨(R u71 Z749 71),Z4160,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1656 u94 94),(R u121 (R u113 Z2529 113) 121),Z3546⟩,⟨Z918,(R u37 Z1913 37),Z2767,Z3920⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4011 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,Z2257,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4110,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 (R Z1443 u91 91) 92),Z2388,Z3310⟩,⟨Z788,(R (R Z1763 u66 66) u97 97),(R Z2645 u123 123),Z3651⟩,⟨Z971,(R u37 (R u7 Z1974 7) 37),Z2794,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3961 u14 14),Z88,Z88⟩,Z1056,Z2054,Z2829⟩,⟨⟨(R u71 Z370 71),Z4033,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,(R u30 Z1511 30),Z2433,Z3384⟩,⟨(R u65 Z843 65),Z1855,Z2683,Z3811⟩⟩,⟨⟨⟨Z160,(R Z3979 u14 14),Z160,Z160⟩,Z1108,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,(R u57 (R u27 Z1250 27) 57),(R Z2353 u14 14),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨⟨(R u7 Z716 7),Z4148,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1600 u91 91),Z2479,Z3472⟩,⟨Z894,(R u101 Z1891 101),(R u37 Z2716 37),Z3901⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3997,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1165 71),(R Z2218 u105 105),Z2910⟩,⟨⟨(R u27 Z512 27),(R Z4091 u50 50),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u92 Z1431 92),Z2374,Z3298⟩,⟨⟨Z764,Z4164,Z764,Z764⟩,Z1712,Z2586,Z3601⟩,⟨Z924,(R u101 Z1935 101),(R Z2776 u50 50),Z3925⟩⟩,⟨⟨⟨Z334,Z4015,Z334,Z334⟩,Z1196,Z2261,(R u57 Z3013 57)⟩,⟨⟨(R u92 Z586 92),Z4114,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1447,Z2398,Z3316⟩,⟨Z797,Z1788,Z2654,Z3666⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2798,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,Z2028,Z2805⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1201,Z2266,(R u92 Z3097 92)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4120 u50 50),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2409,Z3321⟩,⟨Z804,(R Z1817 u97 97),Z2665,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3968 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z2059,Z2837⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R u101 Z2317 101),Z3198⟩,⟨⟨Z693,Z4137,Z693,Z693⟩,(R u30 (R Z1523 u14 14) 30),Z2444,Z3417⟩,⟨Z865,Z1867,Z2688,Z3824⟩⟩,⟨⟨⟨Z184,Z3985,Z184,Z184⟩,(R Z1126 u94 94),(R Z2165 u105 105),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4072,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1293 30),Z2361,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z736 71),(R Z4153 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1606,Z2485,Z3501⟩,⟨Z903,Z1905,(R u113 (R u101 Z2738 101) 113),Z3908⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4003,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2250,(R u57 Z2924 57)⟩,⟨⟨Z546,Z4103,Z546,Z546⟩,(R u92 Z1436 92),Z2379,Z3303⟩,⟨Z777,Z1749,(R (R Z2616 u49 49) u179 179),Z3632⟩,⟨Z940,(R u101 Z1940 101),Z2784,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z3954 u50 50),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1041,Z2033,Z2810⟩,⟨⟨(R u71 Z363 71),Z4026,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1206,Z2270,(R u57 Z3110 57)⟩,⟨⟨Z635,Z4124,Z635,Z635⟩,(R (R Z1499 u89 89) u125 125),Z2415,Z3325⟩,⟨Z809,Z1825,Z2675,Z3746⟩⟩,⟨⟨⟨Z141,(R Z3972 u14 14),Z141,Z141⟩,(R u30 Z1087 30),(R u57 Z2070 57),Z2850⟩,⟨⟨Z444,(R Z4059 u50 50),Z444,Z444⟩,Z1231,Z2332,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R Z702 u94 94),(R Z4141 u50 50),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1581,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3441⟩,⟨Z876,(R u37 Z1874 37),Z2692,Z3868⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3990,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1135 7),Z2170,Z2893⟩,⟨⟨Z494,Z4076,Z494,Z494⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2367,Z3291⟩,⟨⟨(R u71 Z745 71),(R Z4157 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1638 92),(R u121 (R u113 Z2519 113) 121),Z3524⟩,⟨(R Z914 u66 66),(R u37 Z1910 37),Z2755,Z3915⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4008,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1184,Z2254,(R u57 Z3000 57)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u92 Z1440 92),Z2383,Z3307⟩,⟨(R Z782 u14 14),(R (R Z1760 u66 66) u97 97),Z2626,Z3644⟩,⟨(R Z964 u91 91),(R u37 (R u7 Z1962 7) 37),Z2791,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3958,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1050,Z2051,Z2817⟩,⟨⟨(R u71 Z367 71),Z4030,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,Z2275,(R u57 Z3117 57)⟩,⟨⟨Z679,Z4129,Z679,Z679⟩,(R u30 Z1505 30),Z2427,Z3352⟩,⟨(R u1 Z823 1),(R (R Z1842 u44 44) u164 164),Z2679,Z3756⟩⟩,⟨⟨⟨Z157,(R Z3976 u14 14),Z157,Z157⟩,(R Z1099 u150 150),Z2126,Z2858⟩,⟨⟨Z456,Z4063,Z456,Z456⟩,(R u57 Z1244 57),Z2343,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨⟨(R u7 Z707 7),Z4145,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1589,Z2473,Z3449⟩,⟨(R Z889 u50 50),(R u37 Z1885 37),Z2700,(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,(R u7 Z1148 7),(R (R Z2194 u44 44) u171 171),Z2907⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u155 155),Z2371,Z3295⟩,⟨⟨(R u71 Z751 71),Z4161,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2532 113) 121),Z3550⟩,⟨(R u27 Z919 27),(R u101 Z1932 101),Z2768,Z3921⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1193,Z2258,(R u57 Z3010 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4111,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R Z1444 u91 91) 92),Z2389,Z3311⟩,⟨Z794,Z1765,Z2647,Z3661⟩,⟨Z973,(R u101 (R u71 Z1988 71) 101),Z2795,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3962 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,Z2055,Z2831⟩,⟨⟨Z386,Z4050,Z386,Z386⟩,Z1221,(R u37 Z2291 37),Z3158⟩,⟨⟨Z685,Z4133,Z685,Z685⟩,(R u30 Z1513 30),Z2434,Z3385⟩,⟨(R u113 (R u65 Z847 65) 113),Z1861,Z2684,Z3816⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,Z1112,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩,⟨⟨Z479,Z4068,Z479,Z479⟩,(R u57 (R u27 Z1251 27) 57),(R Z2354 u14 14),Z3245⟩,⟨⟨(R u7 Z720 7),Z4149,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1601 u91 91),Z2480,Z3475⟩,⟨Z895,(R u101 Z1892 101),(R (R Z2722 u49 49) u181 181),Z3902⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3998,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),Z2911⟩,⟨⟨Z515,Z4093,Z515,Z515⟩,(R u92 Z1432 92),Z2375,Z3299⟩,⟨⟨Z765,Z4165,Z765,Z765⟩,Z1723,(R Z2593 u122 122),Z3602⟩,⟨(R u27 Z926 27),(R u101 Z1936 101),(R Z2778 u50 50),Z3926⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4016,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1197,Z2262,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u92 Z588 92),Z4115,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 Z1457 30),Z2401,Z3317⟩,⟨Z798,Z1791,Z2655,Z3668⟩,⟨(R (R Z994 u28 28) u148 148),Z2011,Z2799,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3951,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,Z2029,Z2806⟩,⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1202,Z2267,(R u92 Z3098 92)⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z4121 u50 50),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2411,Z3322⟩,⟨Z805,Z1818,Z2666,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3969 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2060,Z2839⟩,⟨⟨(R Z410 u137 137),Z4056,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1226,(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z696,Z4138,Z696,Z696⟩,(R u30 (R Z1524 u14 14) 30),Z2450,Z3424⟩,⟨Z866,Z1868,Z2689,Z3825⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R Z1127 u94 94),(R (R Z2166 u105 105) u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4073 u50 50),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1305 30),Z2362,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z739 71),(R Z4154 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1620 30),Z2486,Z3505⟩,⟨Z905,(R u37 Z1906 37),(R u101 Z2742 101),Z3909⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4005,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,Z2251,(R u57 Z2925 57)⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,(R u92 Z1437 92),Z2380,Z3304⟩,⟨Z778,Z1750,(R (R Z2618 u49 49) u179 179),Z3633⟩,⟨Z947,(R u101 Z1941 101),Z2786,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1044 u5 5),Z2034,Z2811⟩,⟨⟨(R u71 Z364 71),Z4027,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1209,Z2271,(R u57 Z3111 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4125,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u30 Z1501 30),Z2418,Z3327⟩,⟨Z810,Z1831,Z2676,Z3752⟩⟩,⟨⟨⟨Z153,(R Z3973 u14 14),Z153,Z153⟩,(R u30 Z1091 30),(R u57 Z2074 57),Z2853⟩,⟨⟨Z450,Z4060,Z450,Z450⟩,Z1233,Z2335,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z703 u94 94),Z4142,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1582,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3443⟩,⟨Z878,(R u37 Z1876 37),Z2693,Z3895⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3991,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1139 7),Z2188,Z2895⟩,⟨⟨(R u27 Z496 27),Z4077,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1355 27),Z2368,Z3292⟩,⟨⟨(R u71 Z746 71),Z4158,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1639 92),(R u121 (R u113 Z2523 113) 121),Z3525⟩,⟨(R Z915 u66 66),(R u37 Z1911 37),Z2757,Z3916⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1187,Z2255,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4108 u50 50),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R Z1441 u91 91) 92),Z2385,Z3308⟩,⟨Z785,(R (R Z1761 u66 66) u97 97),(R u113 Z2632 113),Z3645⟩,⟨(R Z969 u91 91),(R u37 (R u7 Z1971 7) 37),Z2792,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,Z2052,Z2821⟩,⟨⟨(R u71 Z368 71),Z4031,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2276,(R u57 Z3118 57)⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R u30 Z1507 30),Z2430,Z3353⟩,⟨(R (R Z833 u49 49) u145 145),(R (R Z1843 u44 44) u164 164),Z2681,Z3757⟩⟩,⟨⟨⟨Z158,(R Z3977 u14 14),Z158,Z158⟩,Z1105,Z2135,Z2859⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,(R u57 Z1245 57),Z2346,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨⟨(R u7 Z710 7),Z4146,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1594,Z2474,Z3469⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3899⟩⟩,⟨⟨⟨Z293,Z3995,Z293,Z293⟩,(R (R Z1151 u31 31) u151 151),(R (R Z2195 u44 44) u171 171),Z2908⟩,⟨⟨(R u27 Z503 27),Z4087,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),Z2372,Z3296⟩,⟨⟨Z754,Z4162,Z754,Z754⟩,(R u37 (R u1 Z1672 1) 37),(R u113 Z2568 113),Z3598⟩,⟨Z921,(R u101 Z1933 101),Z2769,Z3922⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4013,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1194,Z2259,(R u57 Z3011 57)⟩,⟨⟨(R u92 Z575 92),Z4112,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 (R Z1445 u91 91) 92),Z2392,Z3313⟩,⟨Z795,Z1773,Z2652,Z3663⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),Z2796,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3964 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,Z2056,Z2832⟩,⟨⟨(R u1 Z389 1),Z4051,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R Z2299 u173 173),(R u30 Z3167 30)⟩,⟨⟨Z687,(R Z4134 u50 50),Z687,Z687⟩,(R u30 Z1515 30),Z2435,Z3386⟩,⟨(R u65 Z849 65),Z1862,Z2685,Z3820⟩⟩,⟨⟨⟨Z162,Z3981,Z162,Z162⟩,Z1121,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2875⟩,⟨⟨Z482,Z4069,Z482,Z482⟩,(R u57 Z1253 57),Z2356,Z3247⟩,⟨⟨(R u7 Z723 7),Z4150,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1602 u91 91),Z2482,Z3488⟩,⟨Z897,(R u101 Z1895 101),(R u101 Z2729 101),Z3903⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3999,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),(R (R Z2220 u105 105) u123 123),(R u57 Z2919 57)⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,(R u92 Z1433 92),Z2376,Z3300⟩,⟨⟨Z768,Z4166,Z768,Z768⟩,Z1727,Z2594,Z3603⟩,⟨(R u27 Z928 27),(R u101 Z1937 101),Z2780,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1198,Z2263,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u92 Z591 92),Z4117,(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R Z1473 u31 31) u157 157),Z2404,Z3318⟩,⟨Z799,Z1799,Z2656,Z3670⟩,⟨(R (R Z995 u28 28) u148 148),Z2022,Z2800,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z2030,Z2807⟩,⟨⟨(R Z360 u136 136),Z4024,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1203,Z2268,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,(R (R Z1497 u94 94) u125 125),Z2412,Z3323⟩,⟨Z807,Z1819,Z2667,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3970 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1078 30),Z2061,Z2841⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,Z1227,Z2329,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z699 u94 94),Z4139,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 (R Z1525 u14 14) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3425⟩,⟨Z869,Z1869,Z2690,Z3854⟩⟩,⟨⟨⟨Z186,Z3988,Z186,Z186⟩,(R Z1128 u94 94),(R (R Z2167 u105 105) u122 122),Z2886⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4074,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2365,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z740 71),(R Z4155 u50 50),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2487,Z3519⟩,⟨Z908,(R u37 Z1907 37),(R u113 (R u101 Z2745 101) 113),Z3910⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4006,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1182,Z2252,(R u57 Z2928 57)⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,(R u92 Z1438 92),Z2381,Z3305⟩,⟨(R Z779 u14 14),Z1752,(R Z2619 u179 179),Z3635⟩,⟨Z950,Z1957,Z2788,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1046 u5 5),Z2048,Z2813⟩,⟨⟨(R u71 Z365 71),(R Z4028 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2272,(R u57 Z3112 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4127,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1502 30),Z2420,Z3328⟩,⟨Z811,(R (R Z1839 u44 44) u164 164),Z2677,Z3753⟩⟩,⟨⟨⟨Z155,(R (R Z3974 u14 14) u50 50),Z155,Z155⟩,(R u30 Z1094 30),Z2117,Z2855⟩,⟨⟨Z454,Z4061,Z454,Z454⟩,(R u57 (R u27 Z1239 27) 57),Z2340,Z3211⟩,⟨⟨(R Z704 u94 94),Z4143,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1583,Z2464,Z3445⟩,⟨Z885,(R u37 Z1880 37),Z2696,Z3896⟩⟩,⟨⟨⟨Z247,Z3992,Z247,Z247⟩,(R u7 Z1141 7),(R (R Z2191 u44 44) u171 171),Z2896⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R (R (R (R u27 Z1362 27) u28 28) u31 31) u155 155),Z2369,Z3293⟩,⟨⟨(R u71 Z748 71),Z4159,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1651 92),(R u121 (R u113 Z2525 113) 121),Z3545⟩,⟨Z917,(R u37 Z1912 37),Z2762,Z3919⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1189,Z2256,(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4109,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 (R Z1442 u91 91) 92),Z2386,Z3309⟩,⟨Z787,(R (R Z1762 u66 66) u97 97),(R u113 Z2633 113),Z3647⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2793,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3960 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,Z2053,Z2824⟩,⟨⟨(R u71 Z369 71),Z4032,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,(R u30 Z1509 30),Z2432,Z3382⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u164 164),Z2682,Z3810⟩⟩,⟨⟨⟨Z159,(R Z3978 u14 14),Z159,Z159⟩,Z1106,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R Z465 u14 14),Z4065,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2351 u14 14),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨⟨(R u7 Z714 7),(R Z4147 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1595,Z2475,Z3470⟩,⟨Z892,(R u101 Z1889 101),(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3996,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1163 71),(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨(R u27 Z509 27),Z4089,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u155 155),Z2373,Z3297⟩,⟨⟨Z758,Z4163,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),(R u113 Z2573 113),Z3599⟩,⟨(R u27 Z922 27),(R u101 Z1934 101),Z2773,Z3924⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4014,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1195,Z2260,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u92 Z580 92),Z4113,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u92 Z1446 92),Z2394,Z3315⟩,⟨Z796,Z1787,Z2653,Z3665⟩,⟨Z982,(R u101 (R u71 Z1999 71) 101),Z2797,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3965 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1067,Z2057,Z2833⟩,⟨⟨(R u1 Z395 1),Z4053,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1223,(R u101 Z2304 101),(R u30 Z3178 30)⟩,⟨⟨Z689,Z4135,Z689,Z689⟩,(R u30 Z1518 30),Z2437,Z3388⟩,⟨(R u113 (R u65 Z856 65) 113),Z1865,Z2686,Z3821⟩⟩,⟨⟨⟨Z163,Z3983,Z163,Z163⟩,(R Z1123 u94 94),Z2154,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,(R u57 Z1254 57),Z2358,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z728 u31 31) u143 143),Z4151,(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,(R Z1604 u91 91),Z2483,Z3495⟩,⟨Z899,(R u101 Z1901 101),(R u113 (R u101 Z2732 101) 113),Z3904⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4001,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),(R Z2221 u123 123),(R u57 Z2921 57)⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4099,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u92 Z1434 92),Z2377,Z3301⟩,⟨⟨Z775,Z4167,Z775,Z775⟩,Z1730,Z2613,Z3604⟩,⟨(R u27 Z932 27),(R u101 Z1938 101),Z2781,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4019,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,Z2264,Z3052⟩,⟨⟨Z594,Z4118,Z594,Z594⟩,Z1487,Z2406,Z3319⟩,⟨Z800,(R Z1813 u97 97),Z2657,Z3689⟩,⟨(R (R Z996 u28 28) u148 148),Z2025,Z2801,Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
