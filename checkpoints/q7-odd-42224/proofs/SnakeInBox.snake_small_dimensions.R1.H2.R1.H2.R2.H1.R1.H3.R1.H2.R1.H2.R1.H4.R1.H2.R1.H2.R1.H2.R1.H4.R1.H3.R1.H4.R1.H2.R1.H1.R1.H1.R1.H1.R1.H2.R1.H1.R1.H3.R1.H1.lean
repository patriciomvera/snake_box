import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 11879686289) (lf 9298167940976408625308) (lf 3506485)) (node (lf 10182981046450943836164) (lf 106115557138589) (lf 127008828350631) (lf 3211631)) (node (lf 864779649745649808) (lf 954875284611965060) (lf 1648386740300103726) (lf 125359358771296)) (node (lf 101716168335525) (lf 1744981) (lf 1711436586065690716) (lf 101716168335525))) (node (node (lf 40134926016521) (lf 12148170899) (lf 1843297) (lf 3506497)) (node (lf 102815008792731) (lf 8523358271) (lf 15638257865) (lf 3416479)) (node (lf 55528088969251) (lf 12101532530700077006856) (lf 15906709681) (lf 55528088969251)) (node (lf 1053937981860438178) (lf 188022797254678) (lf 140203773386943) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 846776247694688404) (lf 1859683) (lf 3391829)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 15906726115) (lf 1523770)) (node (lf 125905692565667) (lf 7315497029) (lf 1859795) (lf 125905692565667)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 3449251) (lf 4228259887))) (node (node (lf 11879587985) (lf 9224227824150620029098) (lf 13134550210374361710628) (lf 3514795)) (node (lf 14966841503) (lf 869299194305118384) (lf 139104127639725) (lf 138549740404776)) (node (lf 6912532515) (lf 14027432137) (lf 8523833435) (lf 6912532515)) (node (lf 35737416622121) (lf 123709890977949) (lf 3391773) (lf 35737416622121)))) (node (node (node (lf 1409359877) (lf 7084346957107568115856) (lf 6510338079) (lf 3424567)) (node (lf 99516339626117) (lf 139101174472861) (lf 1071984270166769830) (lf 3359091)) (node (lf 2617548835) (lf 6912811079) (lf 16040911023) (lf 138553901154406)) (node (lf 101716705222793) (lf 1531270608053633044) (lf 139104999932092) (lf 101716705222793))) (node (node (lf 110512261177481) (lf 169328347856916) (lf 12987084341976316379168) (lf 3342663)) (node (lf 120409073868947) (lf 4228341791) (lf 15638241449) (lf 3539325)) (node (lf 24741763391493) (lf 8560226109437932765320) (lf 130857454665904) (lf 24741763391493)) (node (lf 11068532859376786243596) (lf 14564368585) (lf 140203706269886) (lf 11068532859376786243596))) (node (node (lf 1187857) (lf 170428463464470) (lf 7181492323) (lf 3539285)) (node (lf 1302559) (lf 35738356162593) (lf 1941613) (lf 1835104)) (node (lf 99517145063557) (lf 15906513101) (lf 15638143161) (lf 99517145063557)) (node (lf 7449600047) (lf 68725718605909) (lf 3547567) (lf 7449600047))) (node (node (lf 1204243) (lf 9224227823600260169882) (lf 1062977070778040516) (lf 3424613)) (node (lf 35736342732817) (lf 869298094524989600) (lf 16980484301) (lf 125356405981236)) (node (lf 127005338427555) (lf 14027399313) (lf 16980599019) (lf 127005338427555)) (node (lf 35737416572945) (lf 123709890928845) (lf 3375401) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 3557187619) (lf 8523603999) (lf 3359035)) (node (lf 954848892909928580) (lf 139100905906333) (lf 57731273269289) (lf 3506547)) (node (lf 15235063971) (lf 1884359) (lf 1144045712696983726) (lf 15235063971)) (node (lf 58827026571307) (lf 121510599237829) (lf 70927023726687) (lf 58827026571307))) (node (node (lf 24740957888517) (lf 103916265447603) (lf 123709890961617) (lf 3162443)) (node (lf 1286173) (lf 8523341855) (lf 1908905) (lf 3441023)) (node (lf 55528088969221) (lf 1925325) (lf 1007667) (lf 55528088969221)) (node (lf 130303739076749) (lf 6376104027) (lf 70926889394241) (lf 130303739076749))) (node (node (lf 5436088337) (lf 12416622761) (lf 15369789603) (lf 3490135)) (node (lf 2080595991) (lf 1441222253865320480) (lf 68726792429645) (lf 2080894)) (node (lf 125906229502117) (lf 15906611405) (lf 15571026104) (lf 125906229502117)) (node (lf 11745452199) (lf 68725987057741) (lf 3211535) (lf 11745452199))) (node (node (lf 1220629) (lf 139101174472891) (lf 1892455) (lf 3359079)) (node (lf 10625756950164884652048) (lf 46734143692805) (lf 139104127590573) (lf 123158187999296)) (node (lf 26940786663461) (lf 696403) (lf 17114816731) (lf 26940786663461)) (node (lf 106114751783085) (lf 139103322218653) (lf 3522857) (lf 106114751783085)))) (node (node (node (lf 13221798021) (lf 417811) (lf 140202699612319) (lf 3350935)) (node (lf 32437673631771) (lf 35738356244527) (lf 128108608659625) (lf 3187075)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 16040927441) (lf 8338730055520019054755)) (node (lf 102815948431523) (lf 990909030104334484) (lf 14093889002892771967038) (lf 102815948431523))) (node (node (lf 112710479093893) (lf 101716973625493) (lf 1013431976714764448) (lf 3342667)) (node (lf 88521223397517) (lf 140200686117051) (lf 7315742763) (lf 1277980)) (node (lf 95119098552483) (lf 5436448837) (lf 1666398938913718322) (lf 95119098552483)) (node (lf 8707709976289488486540) (lf 16846135515) (lf 3227907) (lf 8707709976289488486540))) (node (node (lf 14026940557) (lf 11585104751532957909034) (lf 1053968771944571042) (lf 3375457)) (node (lf 10805829787) (lf 106115691421881) (lf 15906726117) (lf 109962437656616)) (node (lf 2751782947) (lf 53331750395977) (lf 8389615723) (lf 2751782947)) (node (lf 16040452263) (lf 68725718556701) (lf 3178773) (lf 16040452263))) (node (node (lf 29139004465157) (lf 103916399599773) (lf 13208364209916567371846) (lf 3506535)) (node (lf 106113677893777) (lf 125907840344261) (lf 1957999) (lf 116561655005256)) (node (lf 10920688686960707141640) (lf 679955) (lf 2072701) (lf 10920688686960707141640)) (node (lf 97318390276241) (lf 139103053652125) (lf 3375413) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 12953460905) (lf 1826911) (lf 3522869)) (node (lf 99516339626131) (lf 139101174472885) (lf 1071984270166999238) (lf 3285391)) (node (lf 1008911880453079196) (lf 1026932878649892996) (lf 16040943847) (lf 138553498501216)) (node (lf 101716705222823) (lf 46734814781461) (lf 1711438235534458972) (lf 101716705222823))) (node (node (lf 1188972292932182020) (lf 12550824099) (lf 12987084341976450695248) (lf 3522881)) (node (lf 120407194837147) (lf 69823350956079) (lf 15638257833) (lf 3441021)) (node (lf 29140078338083) (lf 119310502125765) (lf 130857723298000) (lf 29140078338083)) (node (lf 1053944579064422562) (lf 188021991850006) (lf 140204511707358) (lf 1053944579064422562))) (node (node (lf 1433745) (lf 846777897163456660) (lf 6913040483) (lf 3424597)) (node (lf 8117414157133615939724) (lf 864796144299262110) (lf 16040943843) (lf 1572928)) (node (lf 99517413531813) (lf 7315628109) (lf 1859763) (lf 99517413531813)) (node (lf 7449485359) (lf 1810525) (lf 3482023) (lf 7449485359))) (node (node (lf 14027071633) (lf 9224227824150620029082) (lf 13134568224772871192612) (lf 3539297)) (node (lf 1318945) (lf 869299194305118368) (lf 16980484325) (lf 139649252048936)) (node (lf 6912598055) (lf 15101206733) (lf 8523833403) (lf 6912598055)) (node (lf 35737416605737) (lf 139103053766869) (lf 3178785) (lf 35737416605737)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 69825498701855) (lf 3473719)) (node (lf 117108525670533) (lf 103915996946589) (lf 1908841) (lf 3391859)) (node (lf 87650737709102135901454371) (lf 179227241021511) (lf 17114718383) (lf 139654889193596)) (node (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 8560081976655523119240))) (node (node (lf 92368641532036) (lf 1387137825643986964) (lf 123710025179345) (lf 3375433)) (node (lf 837756402579759250) (lf 8523341883) (lf 15638241481) (lf 3359103)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 129757943038128) (lf 55528357437477)) (node (lf 97318390292645) (lf 15101272265) (lf 70927023841377) (lf 97318390292645))) (node (node (lf 3288473609) (lf 170427658059798) (lf 6913024035) (lf 3359063)) (node (lf 2214846487) (lf 70922862583857) (lf 68726792478821) (lf 1867876)) (node (lf 125906229469349) (lf 14832738501) (lf 1900760) (lf 125906229469349)) (node (lf 11879702695) (lf 68725718605853) (lf 3227913) (lf 11879702695))) (node (node (lf 1543675923) (lf 106115557187765) (lf 1062977070778040484) (lf 3457381)) (node (lf 53328528777233) (lf 1613893) (lf 16980484269) (lf 126455917625396)) (node (lf 95668787273890) (lf 15101206673) (lf 16980599003) (lf 95668787273890)) (node (lf 11215841098488869093392) (lf 139103322218709) (lf 3408169) (lf 11215841098488869093392)))) (node (node (node (lf 10000375941) (lf 3557187603) (lf 12913288357932669026334) (lf 3391803)) (node (lf 188435) (lf 7084401006900703232156) (lf 57731139051561) (lf 3539315)) (node (lf 11476983971) (lf 1646665) (lf 16040960233) (lf 11476983971)) (node (lf 32438613270563) (lf 990910679573217476) (lf 14093889002893577404510) (lf 32438613270563))) (node (node (lf 95118293082253) (lf 101716973740181) (lf 123709890961569) (lf 3195211)) (node (lf 18143888187405) (lf 96114251527134608856825886) (lf 15638012073) (lf 3473791)) (node (lf 55528894341157) (lf 1925339) (lf 811091) (lf 55528894341157)) (node (lf 6936768500368374268044) (lf 6376087579) (lf 3162371) (lf 6936768500368374268044))) (node (node (lf 5436219409) (lf 12953526441) (lf 15772475619) (lf 3539287)) (node (lf 4228112407) (lf 11806492703664705503264) (lf 68726792429613) (lf 109961632350236)) (node (lf 125905692565637) (lf 14832738445) (lf 15571026104) (lf 125905692565637)) (node (lf 12819226795) (lf 53332555702301) (lf 3244303) (lf 12819226795))) (node (node (lf 29139004465171) (lf 103916399665325) (lf 57731273252903) (lf 3408231)) (node (lf 106113677910173) (lf 55531042086981) (lf 130307497500845) (lf 125357211287616)) (node (lf 22542605918217) (lf 6107603027) (lf 17114816699) (lf 22542605918217)) (node (lf 11879702701) (lf 139103053717709) (lf 3309867) (lf 11879702701)))) (node (node (node (lf 7231862348606289805445) (lf 3959840803) (lf 123160269373598) (lf 3375425)) (node (lf 32437539397651) (lf 69823350956091) (lf 1908967) (lf 3219847)) (node (lf 1351717) (lf 12101532530700077023300) (lf 16040927409) (lf 1351717)) (node (lf 129204227498147) (lf 990910679573102740) (lf 14093884496544365527102) (lf 129204227498147))) (node (node (lf 112711552966797) (lf 846777897163571364) (lf 1013431976714698912) (lf 3178833)) (node (lf 121506840682651) (lf 140200686117039) (lf 7449960491) (lf 1376296)) (node (lf 99517145063587) (lf 6241787981) (lf 2056419) (lf 99517145063587)) (node (lf 8707709974640019669132) (lf 14832853147) (lf 3252619) (lf 8707709974640019669132))) (node (node (lf 10805715081) (lf 11585104751532957909018) (lf 59930162520133) (lf 3408225)) (node (lf 12819112095) (lf 106115691389105) (lf 16980484331) (lf 123156577386536)) (node (lf 3154452519) (lf 53331750363153) (lf 8389615707) (lf 3154452519)) (node (lf 16040583343) (lf 68725718491165) (lf 3195163) (lf 16040583343))) (node (node (lf 46731190509573) (lf 139100906021037) (lf 13208364209916567371814) (lf 3539303)) (node (lf 123705863938193) (lf 125908377247941) (lf 69826438324327) (lf 125357748158536)) (node (lf 10920940892388331929636) (lf 14698586323) (lf 14020102025499227553884) (lf 10920940892388331929636)) (node (lf 11879686313) (lf 8265136760400524181660) (lf 3391797) (lf 11879686313))))) (node (node (node (node (lf 1335443) (lf 11879653521) (lf 6510338139) (lf 3359031)) (node (lf 117108525670547) (lf 106115557073053) (lf 1071984270166999206) (lf 3309935)) (node (lf 1008911880453079184) (lf 1026937276964839556) (lf 17114718443) (lf 139653010145376)) (node (lf 101716705222821) (lf 1531274456545771588) (lf 139105000063196) (lf 101716705222821))) (node (node (lf 1188989885118226436) (lf 12550824083) (lf 12987084341976450695200) (lf 3547567)) (node (lf 102814874558611) (lf 69823350956063) (lf 1908965) (lf 3473789)) (node (lf 55528894275619) (lf 119311039013063) (lf 130857723297968) (lf 55528894275619)) (node (lf 1417261) (lf 188022797156374) (lf 140204511707326) (lf 1417261))) (node (node (lf 1433759) (lf 3422871575) (lf 7181475939) (lf 3473749)) (node (lf 8117414155484147122316) (lf 1144019871287591070) (lf 16040943787) (lf 1638472)) (node (lf 95119098552453) (lf 14027432133) (lf 1728691) (lf 95119098552453)) (node (lf 7449468971) (lf 68725987057755) (lf 3514795) (lf 7449468971))) (node (node (lf 14027202705) (lf 9224227824150619963546) (lf 13134568226422339960868) (lf 3375461)) (node (lf 35736342749213) (lf 869299194305052832) (lf 15906676941) (lf 105565196386356)) (node (lf 127004935774371) (lf 15101206729) (lf 8255266875) (lf 127004935774371)) (node (lf 26941055115281) (lf 121510733455517) (lf 3359011) (lf 26941055115281)))) (node (node (node (lf 78582687194285503361908741) (lf 434227) (lf 8523604059) (lf 3506487)) (node (lf 117110136348821) (lf 139100905971885) (lf 57731273498697) (lf 3424627)) (node (lf 11208532131) (lf 1638599) (lf 140203773485287) (lf 11208532131)) (node (lf 1400875) (lf 1531274456545656852) (lf 139104060407996) (lf 1400875))) (node (node (lf 1155085) (lf 1387137825643986964) (lf 123710025179297) (lf 3424585)) (node (lf 981871590655615122) (lf 69823216705583) (lf 15638241449) (lf 3383707)) (node (lf 29139809902597) (lf 181426532859980) (lf 1007715) (lf 29139809902597)) (node (lf 97318390292621) (lf 123159866671304) (lf 70927023841345) (lf 97318390292621))) (node (node (lf 5435957257) (lf 170428463366166) (lf 15504023779) (lf 3408215)) (node (lf 4228128799) (lf 1441187619047604256) (lf 59930565189677) (lf 1884262)) (node (lf 125905424130181) (lf 15906480325) (lf 1900728) (lf 125905424130181)) (node (lf 12819243183) (lf 68725987057749) (lf 3326217) (lf 12819243183))) (node (node (lf 1812111379) (lf 106115557187757) (lf 1044961022799544484) (lf 3506533)) (node (lf 53330676293661) (lf 46734412161093) (lf 15906480301) (lf 138550545711156)) (node (lf 126455515512999) (lf 1008921229187940496) (lf 16980598971) (lf 126455515512999)) (node (lf 11215908654132681342992) (lf 139103322218701) (lf 3424553) (lf 11215908654132681342992)))) (node (node (node (lf 13221601413) (lf 483379) (lf 140202833862875) (lf 3440955)) (node (lf 253975) (lf 1564735) (lf 15638257893) (lf 3252619)) (node (lf 12013854883) (lf 44535120453701) (lf 16040960209) (lf 12013854883)) (node (lf 10994736874783114616866) (lf 990910679573217428) (lf 14093889002893577404478) (lf 10994736874783114616866))) (node (node (lf 112710479126669) (lf 103916265447589) (lf 123709622460577) (lf 3244363)) (node (lf 10478164982626875768844) (lf 106115691405487) (lf 1925227) (lf 3506559)) (node (lf 55528894275589) (lf 15705260236) (lf 811059) (lf 55528894275589)) (node (lf 8707709976289488486564) (lf 14967087323) (lf 3187075) (lf 8707709976289488486564))) (node (node (lf 10805715085) (lf 105565532881064) (lf 15504007331) (lf 3211615)) (node (lf 6375596055) (lf 11806492703664705503264) (lf 68726792233005) (lf 98967321215016)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 2056315) (lf 125906229436549)) (node (lf 16040452267) (lf 68725987057693) (lf 3260687) (lf 16040452267))) (node (node (lf 46731190509587) (lf 103916399665309) (lf 61029808365607) (lf 3424615)) (node (lf 123705863954589) (lf 55531042021381) (lf 139104127393965) (lf 126456722931776)) (node (lf 57727112241189) (lf 5704933395) (lf 16846250171) (lf 57727112241189)) (node (lf 11879702697) (lf 121510330736797) (lf 3522861) (lf 11879702697)))) (node (node (node (lf 1122313) (lf 12550840499) (lf 139653010940062) (lf 3408193)) (node (lf 50031738724379) (lf 4362592303) (lf 15638257865) (lf 3375485)) (node (lf 24741763391523) (lf 12101532526851584983048) (lf 16040730801) (lf 24741763391523)) (node (lf 129205167038635) (lf 6375923735) (lf 140204578824415) (lf 129205167038635))) (node (node (lf 774704907479523460) (lf 846777897163571348) (lf 1013431976446263456) (lf 3342673)) (node (lf 121506572181645) (lf 140200686117023) (lf 109412288176133265261609002) (lf 1409068)) (node (lf 125905424130211) (lf 7315529805) (lf 2056403) (lf 125905424130211)) (node (lf 8707709976289488437388) (lf 14967070931) (lf 3293443) (lf 8707709976289488437388))) (node (node (lf 11879456905) (lf 138001528610971) (lf 13134568226422340206660) (lf 3440993)) (node (lf 12819095707) (lf 106115557171377) (lf 15906726061) (lf 125355600674856)) (node (lf 56628003282983) (lf 1513254010118275088) (lf 8389615675) (lf 56628003282983)) (node (lf 1450033) (lf 123709890978005) (lf 3244315) (lf 1450033))) (node (node (lf 46732801187861) (lf 139100906021021) (lf 13208337187768711561254) (lf 3441003)) (node (lf 123708011454621) (lf 117111747289221) (lf 61030076833839) (lf 126457259802696)) (node (lf 10920940888539839889416) (lf 14295916691) (lf 1711438235534573676) (lf 10920940888539839889416)) (node (lf 106114751766673) (lf 9298167940976811344028) (lf 3424565) (lf 106114751766673))))) (node (node (node (node (lf 10872832132) (lf 12953460881) (lf 8523620447) (lf 3408183)) (node (lf 117110136283283) (lf 139101174472877) (lf 1044962122311188646) (lf 3482023)) (node (lf 1008911880453062800) (lf 1630279) (lf 17114718439) (lf 138553766936676)) (node (lf 101716168319113) (lf 1531274456545771540) (lf 139105000063164) (lf 101716168319113))) (node (node (lf 92918464454789) (lf 169328347856932) (lf 12987084341976450596896) (lf 3178821)) (node (lf 120409073885339) (lf 4228341807) (lf 15638241481) (lf 3506557)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 130857723101360) (lf 29140078370853)) (node (lf 59926672416811) (lf 15101272277) (lf 140204511576254) (lf 59926672416811))) (node (node (lf 11678236816) (lf 170428463464486) (lf 6778806307) (lf 3490133)) (node (lf 8117414157133615890572) (lf 1581121) (lf 9224444023324234498218) (lf 1736788)) (node (lf 125905692598437) (lf 14832771277) (lf 137454121795762) (lf 125905692598437)) (node (lf 7449468967) (lf 53332555816989) (lf 3522821) (lf 7449468967))) (node (node (lf 7674638256168252833928) (lf 9224218816401005428890) (lf 130307766132933) (lf 3391845)) (node (lf 53330676293663) (lf 869299194036617376) (lf 15906676909) (lf 123157382692916)) (node (lf 127005338443943) (lf 123709085524113) (lf 17114833147) (lf 127005338443943)) (node (lf 35737416605713) (lf 139103053766813) (lf 3178789) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 6376087583) (lf 3522871)) (node (lf 117110136283269) (lf 139100905971869) (lf 57731273498665) (lf 3473779)) (node (lf 11476967587) (lf 15436677319) (lf 140203773452463) (lf 11476967587)) (node (lf 32438747504683) (lf 119311307530437) (lf 2089087) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 169328347742228) (lf 123710025113761) (lf 3457353)) (node (lf 981886983952621714) (lf 8523341871) (lf 1908937) (lf 3408255)) (node (lf 55528894308389) (lf 1794253) (lf 1007699) (lf 55528894308389)) (node (lf 130303739125925) (lf 1794139) (lf 70927023611969) (lf 130303739125925))) (node (node (lf 3288604689) (lf 12953526453) (lf 15772459235) (lf 3473751)) (node (lf 6375612447) (lf 1441222253865320496) (lf 68726792478765) (lf 2064508)) (node (lf 99517413499013) (lf 13758931085) (lf 1769656) (lf 99517413499013)) (node (lf 16040468655) (lf 53332555767837) (lf 3162383) (lf 16040468655))) (node (node (lf 1812127763) (lf 106115557187741) (lf 1062977070777794724) (lf 3539301)) (node (lf 53330676293649) (lf 55531042054213) (lf 139104127590605) (lf 139650057355316)) (node (lf 1384489) (lf 1728595) (lf 17114816747) (lf 1384489)) (node (lf 97318524526761) (lf 123709890863261) (lf 3457321) (lf 97318524526761)))) (node (node (node (lf 13221666949) (lf 417827) (lf 140202833862815) (lf 3277119)) (node (lf 1269787) (lf 4362592315) (lf 15638257893) (lf 3449251)) (node (lf 15235113123) (lf 40136939708425) (lf 16040960177) (lf 15235113123)) (node (lf 102816082665643) (lf 972894631594852500) (lf 14093889002893577273406) (lf 102816082665643))) (node (node (lf 95118293049477) (lf 103916265447573) (lf 1013431976714764496) (lf 3293515)) (node (lf 88521223397525) (lf 106115691405471) (lf 7449976939) (lf 3539327)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 679987) (lf 88255274378863047984037892)) (node (lf 8707655931444491223180) (lf 14832853203) (lf 3195139) (lf 8707655931444491223180))) (node (node (lf 11879456909) (lf 1531963) (lf 15772442787) (lf 3318163)) (node (lf 6375858207) (lf 1441222253865205792) (lf 13429720636300764741676) (lf 105564391079976)) (node (lf 1368103) (lf 1712209) (lf 8523849851) (lf 1368103)) (node (lf 12819226791) (lf 68725718556749) (lf 3293455) (lf 12819226791))) (node (node (lf 46732801122323) (lf 139100906021045) (lf 56631493189671) (lf 3457383)) (node (lf 123708011454623) (lf 11953940561512800755716) (lf 9298226494919463764140) (lf 138551351017536)) (node (lf 26940786663433) (lf 745555) (lf 16846119099) (lf 26940786663433)) (node (lf 12953460911) (lf 139103053717661) (lf 3309873) (lf 12953460911)))) (node (node (node (lf 40134925950981) (lf 12148170915) (lf 139652943790238) (lf 3440961)) (node (lf 10404368998033204142098) (lf 4362592287) (lf 15638257833) (lf 3391869)) (node (lf 29139809902627) (lf 12101532530700077023240) (lf 15906709713) (lf 29139809902627)) (node (lf 102816082649251) (lf 188022797254726) (lf 140204578693311) (lf 102816082649251))) (node (node (lf 148437157003280) (lf 828761849185206420) (lf 1013430876934635680) (lf 3375445)) (node (lf 6936696433977169445004) (lf 140200551866543) (lf 16040960235) (lf 1474612)) (node (lf 99517413499043) (lf 6241755205) (lf 2056371) (lf 99517413499043)) (node (lf 3288719399) (lf 14967070875) (lf 3326211) (lf 3288719399))) (node (node (lf 14026940553) (lf 7010609527555859234970) (lf 13134568226422340206628) (lf 3490145)) (node (lf 14966579355) (lf 106115557171361) (lf 130307900350637) (lf 126455112319016)) (node (lf 6912548903) (lf 1513262256791060496) (lf 8523833451) (lf 6912548903)) (node (lf 35737416622125) (lf 139103322218715) (lf 3326235) (lf 35737416622125))) (node (node (lf 46732801122309) (lf 106115557138605) (lf 13208364209916567142438) (lf 3309933)) (node (lf 123708011454609) (lf 125908377182341) (lf 1648378493627318318) (lf 138551887888456)) (node (lf 10920940892388331929608) (lf 14698569875) (lf 1711438235534573660) (lf 10920940892388331929608)) (node (lf 12953460909) (lf 9298154428528259072156) (lf 3473717) (lf 12953460909))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9bc44b888c88231044206879891330e0c1c248978ae60ae413781f70c62028412f8263044606842d245e38bc600fa18ac423062a0e7a2f1c5cf0d32178a404c07d1011203e2ab857e8bab055c12342b38566175401f42658a0e203c43c425f84ca14fc12f4895841a20a2449c033017d22462ab8596911f09b4446c2b905c9222e24e85070a5117be2f7817a91131a0c2f7822a870714cc1c184608d2b055c34a44c58aae1312443c5290a560d4425f8334910b13e42ca4883841a1d9a3dbc1330d950ffe19883fe8c8f191c3db8582910315fc297838488030dc41d143fd88020cbc1fe4809898a08a22fec44d10f113162fe88090afd068626281a090ff04e40cc81b290fb083c116487b893a12121bbc377080a0e7a2d9c6990b66000234ac295048d172e34a85ca90f3141c24145518936154243bc251048521d6251854c90e719c42f4487184521dcc1c3486f8962154a436c55d10d70f542bf46398c720cb2434c74105a1219e10e827304812196273846e90c712bc1d5854a90c3110c24786830bd6117a42fc4af0aa1216612985528ff721643fd857e90bb19ac22f485b8892112c38b4859879a0e1a42bc4af0756154a3d9c52f070d1cd609787348f530bbc3d445ef8f6617ba42ac58110a71fec1c34851861211f23dfc1fd03e2011a335c7bf0cd517462e8803e909f023411e40af81be02ba250c4a10a9521362b4870f0fc1170e2e185ee86bb0d7401f863b0d32173a425c24f047521261278847895e1532422c2f9095611a22f6c6970bd9210e0a882409083125423547398e7217b231ac635065917ae33385ea8f53110c22e468988860dc41c487a90c7e1ab4344483b80fa20ea41fc4610a660e2241ec363087d1eb617787ac90770f3c41cc2ef071920de144858c906b159c3684833875620c6255854a905f12cc295482d807606f20e8c1d10226068a38ec53b089e1c742c245c18bfa17fc2e085c30d4619ac2c0852d08bd20ae10787669053057c123482788be14b42be4683891e057c0bd464b82be12440be46178fc2161c1a587e28bb31ab432545d58baa1a0c30b4081800202042d986990bb12096141878e90470a0c2c44821829a0bfc236481f8a0a206a40ec5030a45206e26d85229033140c2298482902f0a8416747758eea184240ac37b07251aae35586ad0bf1204e302869c83eb07d4023481189b2113c234480f8a7616923e3c5670f8d18c610381f7008d16d62da86310659203612482470126058c0b087369017155c2be48098d2e1a8a3f0c58d0b12041e26d84e90fc1040e0818041020d201e1b883a0809b0c74026831a900b158c12c48038a62165a400c52d0a6211843ffc72f044d1ff628581f50a511fee35186438d2e190a3fcc2ab04911fde298857e8feb18cc19647f3842a0a5c12d47f184e6098a15fc2bf0582011a3f7c19904cd1c2e2b685730e151eee15a87ba8fdb101c2cb47d981b2098c13380db0fb11fae0f780468fd309f42c447e7895e152a3f2c5670b111f8e2b487e18ad60cd23efc2bb057a011a3eec77307111f6e3b9822c8fb3074c02347d7889a11a23eac28d0f9704fc12045e1827e1f2a05ac5e101691f4e3a7822e8fa3138c23547cf83f613ac29547cd869a0d2c2c247cb851a08ea3e4c5670b091f1e28385a48f8b155c269857c8f871d1423e47c18aba15fa3dfc6870d491ef639784608f770adc02347b98cd61a1c32247b78cc21a9a3dac1cd01b6011a3d9c5c30bfd199e35086668f6304ec11d47af89d6161a3d6c37107111eae1ec85808bb71a6c2ed44f189e2161a3a7c5fb0c3917863a785e08f530dc429c47a786ca0caa334c6970cd11e9625285528f47125c2a547a1852e1d0a3cfc7810cb11e7630285e88f37037c0564799807e0cb42e8869b0c651e5e24d854a871f15041c7846c8f2b12942a547938ada1e461fb85888f1f159c2c3478d892e15323c5c4a50a991e263a682d68f0f188432fc6610cbd1e16212869f8d3e1a8432d477b8442021c11e46758ef61aaa307c6970ce917262e4860e8f070f3c07684248f031ab4355477f8d62182634b86088efb0dec2a3477b8d5a186a3bcc4e7040206f402c852a8c07172430147778a7215fc34487758d5a1a723b9c5c50c011dc61ec857e8edf1a2429c476d811a09023b5c03303791da61ea84248ecf049c11347658266089a0d3c2590afa069c16747638db21d86129873a8ebb12943ae475f89ce0544235475d89ce11aa3adc12f044d1d6638a86a28b8b1714323475789621d223aac20f04511d4e0de81b9021e068a3a8c74d05a11d3e350861c8e9b18743a5c6a10d3d1d26128854c8e8f110c095815f08be11ec3a2c6650ce31ab4338474383c6057c16682470e83186c302c6ad0c091cfe28d80668e7b044422c473b8962153239cc6970c3d1cde000803f0b6e1a6c2e84735841a08b2399c15f08f516ee00085b98b7616e2398c45f0e5f17fc396c6870cd51c8639082288e5719ac2e185ff0e4d1ca610782268e4f08341134725841a08a2311c5c90c451c8e1f183f306691c8630085c50c8e1c7e1b883868c831a84320471d87be1c6e1f683348e33010402182c28e2f000419685b90d2a18d21ffc33307fd1c562e085fc8e2715742be45fb8d4217ea388c535048d1c3e1f383f906691c361d0853704910f1e1e384050849) (q (ReplayFast.packedGroup 6 0x181c35486b70bf615f42bf859511221d6c3b3834309f60ec41964171841a188c30185c902e20b3a326c4870906055c27c88b50bcd0dde2ad83770c9a15fa4aec55b0afd256e2bf857d06860f1431a4171848e05c4113495982be192c18b847c92af0b3c16b8917053a03bc3cc495583d203bc16b464d8e961932202c409080a1e624a9c6370c89237620188dc92a30ea43f3494f899618d2352c12f08ca2004352494d8fba08ba452c22f114a08a23fdc371079a1fea3c2c7850afd252e30182269293128c2444387870e196a442c781110924fe30686090ca21ac449f49438abe250a4a3c371073d251618d84790ce218aa4a1c5610f3125062528469068a14ac29181cf0a21233609788cc927f0e8429787ec927b1e043f6493b890e04344854173891a110c0b947878e8219da16ac78705a924e620185a28eb708343ad4937875212821c3c641070d05ce326864f0cce18bc31b8461063a05cc23e4935879e0dc41c3839f0c821932499c1e3120d1ee63dc8384926304cc393492f8a7a15ac2b48393069b0d3419a492d85de1cae39584608d1f04bc0af820d048e1a3c113492b8d0217e238dc58d0ad615a438d492982de0952493c5670a8d240e18489028c2f138c2c386170a7611a2492c34b08dd248e3288678924312b43a4491f8ad6235246ec8dd0b452476127878a923711342434919906a23523e8c4a90fa1245e14f80e705a124563b9822883b3075c0ec85a486ab0d841aa491385de124c41c87b908c908ae09a822a92230894052826283eb08140fa430f8a96126c257830e921f08341508248921b057c414847f107b18dc305440f87d220f208ac11502d5086631a840f0b79085e10b82190b6d241e09588609207124448385350a6620a4481839e920f057c23e867b0cf2172432888290a6e0e7a3c4c7890b0523ee12788fa863f1244184831d063e0bac1ab84690a46110446ec4f908f123460ff828505c91a9639686a50af9164e20385928c7317643c0839f11a2164a1c1c3cd0afe1a8c33486430d3a0bbc2498839120e24141c284d1099614dc1ba83830c72237409885be918f134c463490b890e120c0ec816a92130544432490785de124c2efc45d0a660e1225cc4510ebd027e1b283ab087d01be12d806f04b2096c25c809f0bbe18e2482c373079223fc2bf48fb84fe23ea481c6510c1924061458083048123fe351864307091dae226875e83fb07f43b548fd86ea0e2247dc2e305d207f43ef48f98196035421241c3838e070c0bd48f78aba1dc247ac1c309fd23ce299847c91e314142b785a2888f18d422385ba8547078415182ce91df087c00348ed8442001a33fc11f0b6d135e10a882883db17dc0f6432d89ae0cb433f45db8bb6027a475c37307090346068825a91d30aa412448e7852a1692472c2b1055e1742471c0ed05a123860418089000d0cfe1c3833f0711237e1b983b1070d033606680cf0b2d2376090844707061a0246dc63708f10eb621083ac91b3187416748d7851e1622469c7550536234a46ac4e30b09234e3a782d091a30c1c467c4f909050a9615182a50b792336221848f08bd232e322872d08c123262b1829b0fd9231e095845e9083113442048c580fe1c5a461c2ef08c123062a6854f117f108425783ac917b057c24788b89177057c45cc44308f920fe24982ef107d042e0c9844b021507960f2802f035122de177849308c922d63bf85948f430a1c3d048b3915218742fd8766916322b4366485188862142451c21f027e08ea2f9c5630fd912ee14887a0832b124c4514001897600042f98194820f041c2c648af89d20cd2456c49b0a9922ae309861c9153078c16747f58f0216523d0c5890b1a15a42b584f506691a6614a85a6854f0a9c34c418f831e1cda356c497089a11b4235834d06011a863cb86cc8d37093c2a74699842a056c12346978506093c11e450d8a1a120a349c53d07291a4613c876a8bbb06642ee83348d1f17ec303468d8aee0f02345c2250446001a343c211042616ea1ddc57304c107c613681f103fa1eec02380a104bd02a61dd8577015219f611182668a8b15141cc4677841a09222f3c20d048d02a62bb80070152089413340a98152001a09bc5b30b76179c31a84d1026d19860dc865789ba0cd230cc2150f4116fe30c85be8bbf18642ef45cd8c321732196c657065900fe32b803e8003195c00046258d361fd22dbc69b0b6d171e34c85c6801b189400645f18c4a17c22fac6250be9174e34b85d28c5b1a5c31645cf8d42173a309c6a10c25194633086508c6f1a1c33b462f8d0e18ba085c6ad021514e634785388bcb1a4429c45d78d2614e22e9c68d0a71173e3458538897b19f425e432d8c6e0cb2085c5e5021500fe2eb803e8b8f173c01f45bd8ba600fa006c5c7001900062de80008b7f16fc000488d915222323a3c48f0e8d22a60ff888e8fab087c3ea47f9842a1fe22f0c21f0bc106860ea81a088f7110c23d48a78f6615fa404c3d9101122961098211025a16ea2dbc5b70001228e177831c9143066c0da46118d5a18423dac0610f691dbe22881188d031ab43b74633840207cc02345dd8aea09822dcc07f013e00042dc85dc89ff0cb427f86330d361a021dcc3b9076a169a44fc35106a606e2429c8530afd227628285a491371aec09786ca912f0d1c1a88526911b) (ReplayFast.packedGroup 6 0xa8412343ef8c4a077c0f385d084bb087442541f9841e075e09787ff119906c61d5830c82730f343c44111859e1d343e240c384a21ec2050c0a10cae13b436d40a18cae09e40cc81b1014207c40eb40bf8fea1992050c65704f206640d8825d07de1ed405f813903f206ec0508700817f097413c81b10332044432b80c307de1ed40ee82950dae080431984ed057e02840dd86e3017e04fc2d680710daa0b3c263c74f0e490fbe0cc81d684bb195c13c81990362097c050863303ad030e0cc827904ba030c33e825e84bb195c13c81990362075e27681b88187195c13c81990362030c27681ba81871ed40ee829502de195c088827900061a2c0cc81b10cc2046c09f84c70aaa15cc12e80c3017e0f0c1f7807103ae1ba437286f30dea083444446e98b621c0c37586e90de21bba381c22911b11bc6341893d0bd1075e37887050b5a075a33ec0a10c6505b60e5816c8caf09e4001868b033206c419a867d0142195c4ea46f78f3a1a0a32bc0030d16195a376c5ad10151b9e2ff87150e5a1a8c41346db8362066413c86db03751b8635785948db709e40cc81b1037206640f88139027e126c12a854c822306c40cc80030d1609e444086db037606e408d810d022204fc09c81dd03e218cc26380a10aaa15b44c0870b04be1bb437086f7052a1ed437380c3017e1c241f7807109361c0c39a84850b5e22142fc470186a2030a373c2a10d061e7444a46db84f2000c345819903621984383856d098d17761fa80c68363000c3458279007606c42ee41f990fe07e43f5466182820b140dd44c78446066413c826104ce03740d880030d16115e3198660858b137c4eb41d78e021b6c37389d30de106c60cc80030d1609e4111803b00660cd43dd82bf08ae19f42ba80dd058a075c0ed81b1098d138627a84e1066919860dc84ed0cc1257609f895c93af13cc19a49d58c6606e22f1c2a30bc5274e16789d18e9e1d6a4e7c25110e927362b389cb8b0e0d442c449c98556091a114c5fb0e961fdc11449c7843a08f23f7c0790d0d1a2e13c80a70aee1a2c3f743bb85720eea15ac2b504bd27161a2839a938714a41a48524938315cc4c549bf8aae16ac3f64685807e1a124dec2e905c6081c3ef49bb8a76169a2efc4d305de177a44ec56f113919f62ba867c9373136423549b7832e06ca4dac3e70b11178e2ab8447101615fc26883c50f3104b61ec837110a5047e096811f0b75143e24484830a761154287816a81e3178c07849b3852a0a5c2d389b18ae61b02358c44302be123c23e867b0c1e17243588959900620a2482c12f088608340af824b0c0e182c33385c30c6e241423049418a161492440c4ed0cad201e05380c48e430f3c03e87208d1b029c3464593906a0f8c2c2435d89ca250219cc5b111010c562b781c98ae20cd2028c3cd0b56155c2bf869d0f02164c2ec8371080e1a8c32183850d4e197c18a87ed0392201c06984250846014419c835c920b12444ac45dd8446177202dc4af00b524062ad89048217086c08547a9891a1ea2464c22112012116272884483fb0a140fe47d98b5e23223ebc0410fb1143627187d688a7114c28649818aea260214cc2cf05ae0a6407785bc935f17242eb495388860dc418482ef08fa254c1c4496982aa25a423449ad8d0219924d5c671117126a60ce826691e713842c3464f8496193c30583a30c6e23ca33fc229044e01e433f486990d2179a409c55d052e204a4d3c66b0b012696010801f0e6d268e3ac858293430f741f483349237110c246845e8933126448d499f85120fe42c6499d8882055c24348b9891a22e24cbc35b01de10a24c9c35b084d21462468850931314ac4c485288bcb19442f2493985d20b8415d89728cd313e449c45df8b021a8c32186690bbd22061ea80ed132d2086320874b11010bfe41082ff1326113c1fa83e50669266e1cb839506960c0a4ccc221010608fa4cbc4290d3f1a7c2c149958986151a4c9c821011615041cc401d803a0ca21c3c0ed079e0e1a4c8c0ed0d7123b643b823d0276052447647b1843e1ec22f9c2ab0be5263e1ea86b8931b0e54043800693170aec472c50b0b49102e47285d10816165a1c3c3870849262625f8510930f16bc3f64813842a20a4409857e930b180438a85c50d46229a4c1c07d0d8d1e161ea878490d7155c43547f1843a1fc24c0c5770669075e0e981d70231228626e88a092bb0a2c3b644478ab2132c2be4445888a111a1e5c3cb12b9253e117822700e601e429882110fee16ec2be83cb07b6253a287c50f057616923dec395072601c417587bd045d014e0e08429084a014c06b85bc92ff01cc114497d844e14d4230497b824a16ea3ebc4950fad25e609784648ed712543b5497787f213a42c5497381f225ca4bac50308a612124b9c0f3008d25c61a783008bfb12542fe496f8a0e168c07085a492db23cc1cf40a381460f024b5c52d0b0125a618083311281259e2ac84cf0af9205e2d6881690b312c442c49658962152a4b1c6550825194e0ad81590e6d0e962ec83a482a707fc273846908d614ac0a983450601193e329864f0b9218dc125853508f9027e24d896080b70eac1b2832706560044015805b00ba027c21e83b5110d2586283826510f2122422a81d702d51e7e2cb879f0849257e26581210e2d22d60af82a10b5a155c10685e702e2))) (q (q (ReplayFast.packedGroup 6 0xa9c30d862b059e1fac0f4859706be05dc19040bf851611c410e80a111c2242c1208441023611840e180be81e30b5443182a10aae16b416a84210d9a1b2c362848f049a0bbc18482cf05a20a8c3d386b103d2033c07844ff8d3a1aa43c086230fd62242153c2150aae18143088781054e096c2ca8891076613fa2b0c5610aea0cd23f5c2a305a2033c3f5424d8542186c30286710ff609341ce88ba8f9b1f3418245118a5214ac26d8510883f161421d856b083d1e9e1b887a6909b12a4271871d08d119ae3e284d3025619aa3d3c3d911fe1dc2259c4b30f4d209e1b886e88fa3138c38e87d08fff12344a947ed86121004491847e8fd31b043c9c2730d790b5616a86c8833702f41f3870f09c2066c0dd477f8f1a1b323afc78b0d951cde10e882685ab0b1c1c082d48e6309cc0a8823a898f210c2a1875e85ab0b54263470589ce14aa1a9c89f06a6225c0ea875287f3124c3c942d587f21afc16a86f78eae1aea372c28f0d690b5615086c905aa0a3c13b86b90cea1b0216ac2a10d9216bc21186cb0d6a1ae4076840705a91ad642687828caf0a3c31e828f0186238231ec25111d917362e6863c87f30fe436145cb8ada1fa21fcc6c707f21b24263c0510d9d033639280cd0e4d0fe636386c90542131c1fc829104f61ae432b86c087f3131c2e586c10cae1ae43d784eb07f2163232bc5af13061c122e5c5cb098f1af426386b90cae09f436085af0e61195e35e86570d82108c36581330d55131e2d784c68caf1fb435a86b88baf113c235437584260dd21f7c91707de255a27dc76509a6268a066c00b0cee01ac06643a5922e025420483a50c3511d603b89150e6d0596251845502c9052637b8828819b0b3c16885e7009e06fc37240cb8b5a155c1068809054213ec06685f90c361a74393872501961bb4407800b00ee0f241eb813710b604242eb85c90cad033610682a10c0a1e04340865708ea1652065c2a105a2052406580cd0efe243a3eec60511011ec622187fe8b331d943ac87c4867716bc15086eb012a101c19d455f83ba0b3a263c0ed098d0cee07688e310d2186c31087810cbe261c2cc87b10abe071c19d47318ac61cc43c089868e6317e430d8725122e01dc398422b80fe0bd43ee822a8fb301fc17a822b0ee60e321bac07706e908ae03f822a8e6f01dc47e46ab8e521aac3ec47318bf2186c3928727059e01fc09181e703be1cda35ac5af0e6105960b2848683df07bc4db46b38d6a1acc44cc6510c6e22223fbc7f71051224e112854691131244184896c815b098405682668ceb16bc33a40dd81da16bc06e486b84ee1b02375c6eb0ced217631f838481bb0b4430e874b10d502b606e80ac8feb15b43fa45978ac61a2c3bf8596900709f43f6c56d0f051e7e186810c8f0725dc2c4858707ce17de26d83348ac3089405289a906690dd61ba887088f7057c23d41eb807e17dc0f542d591120b540f083cf054203b43c1879f0cb2196c297855f0ac21e043fd86410b320e1417984fe898f01f426382d0826304c442e470d829e09021e9c15f10a1056e20387b10f021764302870d0fda200c2cc815b012a091c0e383d31285108e252861682b71e0430285970ff6200c2cc84230abe1584123835902b522262038782910b01f43924171893605c21d8c34307621112086c4970219172e2b687ae8b7f08742e5430b8b7e0c2a1fcc3f90fc505c610682a10aae19340b884410bad220610a85630d1626742e7487f8a76155432646ad82e21ada086c44d1216121c001810d0d59194e12382490126194a42ec2f508c1056e0ad84fe8ff718143c08958872f266c00c839687371a4c1cd47d3841e1fea378c5310a5a1bc236dc1270fa622a21e3c6db042625fa19dc33b078e1e6241cc443091e231a413c27704750e8e1bc806b07451ffe31b85388f7301f449a414985a20b3c02781df01e104ee09d8149000d1b8622182ef0f72118227dc44909f6173c370474f87b21d3a3fdc92b0e511fd613d87ae82e70bbc0b947ef80fa1c8429887fa8fd70b3c16881e901e11f0e0528893008d1e1607687848f6b0f3c03e871e8f6303ac4c946db823e1b6a108c211042623123cec407128d1b6e36d82268f270bbc3338641113220e2335c66b08c91ce609782ef12991cc62038730838713fc151873903851e4635b86af0c06199c4be467591c619d43ec47898aae1e12398c3710e611a361bd868c8e9f01f42ab88090a6e214a068c7290d8101be068806e863b021c047800680470c7402680228e6301f41c3470b86d2222a384c85d0af91c1e2b9891080cb148c03285248e0b03b44694703888e23d2380c9c5087d0bee17d833489df0fcc27787c889e70bec279846e8dcf1b9c113449d8a0e127429146f5893a21e2379c8350f2105ae086816a890b141c24246df8de61b6424686de8de7124c24786fc88cf0e44234844f06690e6e1cd84670b091bc639882268bd709f43c943938726005c1ca44c5898a089a213c5eb08c10cee212833b084d1bbe2b685888dd7101c49f462984e2161a2dfc5bf0c511ba6184839e8dcb042439b46e3811200dc06246db8fde08ba015c37102e60e7a008c01100551b5e14b88e28b9709dc11e4025804a172c2de46d582a2219a126c15f049916de0b085b68d1708544e4467d825e05f2330c44306121f0c3d44657841a) (ReplayFast.packedGroup 6 0x1b1c2c783a707521b2418686c50b5e033436782a106761ae41fb80dd0d9612b446a853b0fc621fc0b840dd80ea1b1c1d386c907521b1419d86b910061ad436082910d5604cc35e40cd80ea1b1c1d386c90d7e16bc15086eb137e025435b86230c06172406640b38d7e0b1c0b7812d02761b3c12a87a5054201d436386cb01660fac1fb86c90d7216bc4e888e281671a84365848f00ea1b1c365816f1136037422187bd0a7a161426488cd03f219bc36086230c0617d42f5827b045e1ae435e83c703c607940d482a501660b3209dc16f058e095435f812d116a1032096c16f058e09540964085810a022c003412d80ea1b1c456841f0d99016e03a805b027503a622189af1051016e12886c70d760a8402d86cf01d21b242d7815b0dca12940a586b9025a152a0adc0e90d9216bc02d86cf0542094435d86cb0dca1ae40a5812d0f2e1b34247824c82971b9447186b8825b188432f861b0752056c36240e980b61b3c12886bb074e0fac06e8237051a1a4c35e854b01d20e6c36540e9854203a4071c49b0d9903762c4892f0b19016e15082510d7616b402d86c901c61b2c06e814b0ed604b435e414b894a1b242d686cd02be052c35e84c70fd2101c198414b8b5a0a84096c8a90c361e044df40dd8542023406e86b881c7038c364411187ea0f9416240e3854226fc2d686b70d5e188c3a58955122e178a02dc3a70f2a0e9c12886bb025a016c3cb86cd0d961b1424982a102221af421085570b5a093415182d1102e038c0f482d504720dec19a84b507a60c2433986b10e96052c3f54239872a0e5c1e1886710261b02096c2510d760a8436581110d7a0e9c2ab85ad011e0c7411c8237025a016c3628493047e186c12687810d9a165424d8455119d08fe2d682a105a2205c07181dd081e2284181833513422052088c1e30221052e2bf83db082104ee03a86c70276109c43786ba8277109c35d82a1074e1b240a586cf0cae1ae409d829b0d8104ee39b85bf010e04ea0a5c3a70d9216bc4df80dd0d5e1ae43a5808d0c7a0a2c35e87c50d96052c25682ff047e266447744279162153c20fc3a70d920a841d486c5080e240a206c5510d990fa60cc80ac876316ac3c4438b891a1b821bbc21d0e610d761e28376827316c409c43318556165a196c5b10f090c3e13c87c2822316b40884301891a19820cdc2910335084e109847485e316c4471429b853619d2176c48f08f50b561f487008597124448242c584f215820e1c28b0dc506c62b686288303087c4ae412d83620c3a072c5330715032e3f486be80eb0b5403a80cb124204b435f86cd0f1a1e8c15081b10932055c0c085e70fa2210430386cf09920392096c0cb00ea0b542c7838108e20c4409687d109c621340a6871d038504b6176807502de0b54210812d0d9d070e0b883010756215c0c384b282930b1423540cb8d96032c17682f105aa01d425882cb06260c341c086cd054208341b8832100fa1ae435a81c305221b0435e8563026605243e985f9088218142ea848686431c943b987ac85e30b54065807509620bb417888630d890bc6177848d08861cac18481330d7a13ac0fd87cf0a4a0d5c27c894485970b5436682cb0d890bb603a87570d7d0b2e1d584a08423130422c40f184a21afa065c6cb0d9e0b5403a87570d7e155c2d684b102de1084150820d06e2032c36688630d8a0c34177864d1202110407840e58e961bb203ac6bb05aa016c1c0858f05aa01d407282cb04221b12165c4a509c61c74235846900320c04198879f06b9084616a807507021b2c44d849305de1e4440081490bf218042ff85c50b861cb44bc8461088214d429984430d9a1e5c24d81b108ea0e14115848709060ec40ab84f90c7205ec165859a829308bc394898304221b02074c1e30256241c0a484c9042a21ac2c340e585aa01d42c783810d7e039425284e30e3a1e7c4b4846a81cb0b5403a86bf05e21b0437286b905da1af40f182a10d8a163c16386cb09260bbc09582a70d9a1e5c24d81b106e2085419082cd01c603a4072832d09921194332866f0c0a17d4329803103510cb619683ed07be10c440e8334865b161429d87e309060d8c284841f0a56010410443218c361f7430e42f18ada09dc2c385891396136c1ef833485db0a34275871b0f5d0a9e22181e30256109c34142118d72070e1f885ca80eb01d4367417186620d7203ac0750d7504b61b880ca80eb01d443182d480eb01d42d6830d025a0dc445a81710df904b62ab85ad07020dc4096879f042104b60e182a10b5a1d3c2ab82d5084213fc405880f07ae0f24096832d096e1ab42ca41c38aae16b409786df05de1e4415085950b5a04bc17786a50996134448088b50385084644d86cb09260bbc39c86a5120201fc03b84d10996111431a84610d0e26b2096c6db1166259c108407580ea1aea078c5570b5a173c3bb85d30c3a1abc1eb86a3059e1c0c2ca405b87560c3c02d40bf829e219a03ac2d5070202fc03a88330f3d01d616a83110542016c2ab85ad05aa108436686c502be12441848903081a01d43f5861b0c0a19c4388847c80eb0c243b887a7025a1a7417882ed00ea19c442d847c817f0a8407886bf0936155c2d682d510c61b2c362830d05de1e9c2d6849305de19ac35e86b908e2155c16a8421120213fc405844709a216d431d80bf0d82)) (q (ReplayFast.packedGroup 6 0x15742874155857205521f2c3e50d190416210810487f710841fd436d88420db2081c42102051076210841c87fb10841fe443d887a1b2221dc43b0d9110e621c86c8886f10dc364443f887e1b2207fc0ff0d9103d607a86c881ef03dc36443e187c21b221efc3df0d910f761ee86c8886710cc364442d885a1b22215c42b0d9110c621886c8886b10d4364436b86d61b22217c42f0d910d9e1b386c886cb0d943644417882e1b2220ac4150d910d8e1b186c887db0fb436440fb81f61b221f8c3f10d910fae1f586c8874f0e9c36440fd81fa1b2232bc88d138225ca1a8c3511249140e281881a8ca714ec0b3864f8b8e011a1d5c3ab0d910e5e2f1830c86ab0d641e8842884bf1e5448c84a507e60f8c1c88811066907c64a5867a817f023c05f41d184da07c40d9418b888604bc248892c80bf016402f81b703a2062a125c5710495030605280c08003083c2ae87c1081e131434e86050c221e0400041cb84f21a4415f870680e701cc1cb41559382193c12f40578502213a01ec4e505f20d8423783550a56055402b803c82d7072c0b5464f92e6223216ac44108860b52326c07d07b221c22c2c495089a1212135c5070b490976177868883570dc43d883d283430dc4074410f849e15542ae86c104d6097415c858505c2169408781ab034118f612788b08bbf0f642ef428f851e1bca31dc2830fc10cee28385a284971f7c19d80468133064c04c40d38a0e128c032c5a50b46149403280e1057e0734161404b8fbe169a012c15f041a092c44a80d30d0619f40e0804b004902b60028199014202b231cc44d092a11b22d4c2770ddd0aee28582bb0b5108b61ec807d0c7208b430087150b8a1a8c3d985808c7314c429b885489ff0f4c458447188e213fa232c4650d99126e24d86cc890b121436642d585aa1b3209dc13b0d9907e60fc86cc8a2311c428844a189421b32108c471042105960b286cc8c6b1e7c366410d821a1b32314c70b0d99127624e86cc8c1b1bd4366416d88e205b2305c87b0d9917f64e786cc8beb193436645ef92c21b32132c2650d9917ae4ba86cc8bc724dc36645d78f8e1b322e9c9490d99172e43a86cc8b8f25bc366409f813e1b320b8c47102e116fe2fe86cc8b77242c366445388a61b322dac88b0d9916be3d186cc82d305a4366416782ce1b32281c5030d99115622a86cc8947128c366448989121b32243c4870d99120e24186cc8a0f141c366448189021b322d6c4710e7911662388458889b1134366431188e20c4224ac4950d991666106807d10e1098e03e883e84bf15cc2d285a704c60684130825f044a0a8a131c00504460a8c13141f383e625022cbc28711e50ba64c2872485c70f343e040b7816e0ad20d4c55b035107de2b682710b110446137811101f225cc3dd81f682230b8c08882e88b2b13a44cf4111840e1eea060c111018106e64b982b5032e02e40dc43f787ee138c41b441b8842106a2c2c21d077507de0fb82e08af7023c121450f84b61dd42be412d806e04b227dc5b1079a13ea1a7c11d02521c5a057c3bf015d0c1600a834f0609063e2bd88388133158c12d88050132026c0c7449b8936141c287433186120cc22bdc4d3134d15de20385758c16226430642ad90a21d1448d4109850e1eba000c2ad00160aac3fc868b100a16540358109000115862b789950b49154634786ca8a671b9c37885350e111436184864e8a1316ac2cc450189222144439817c87b712941ed42b1861212440af820d044e17e42ff86050ce2170c414824b08fa192c15882af0126112c4d240df857e0dcc2d380df04c513fe02e804306d22622277c8cb0f59137e3da86490c06221226bc4a510c9130610f87ca896f11443ae41c7838e101225ac559099615ea259c6410e96229a24fc3690a51126605086bc892f08340af85ef044d056e0ad86b888f7083c3b242b584f225cc0cb82b488eb03b416b446780b61b42156c2ad04b207142ca4465893e1212197c32f066613da22ec20d1011113e2548704888b0a5c26b43e98ae20f02154c2a90773035433b42fd8d0a1402134c1a104d108e638c83b883df087413981510daa07bc0ad8087063a1df41f441ef84721b520a2c9ab0c55006e13c8145006e07bc17e83f50036151406387d7008d109e1f28806883f137c2eb44118b620a5c436874d05e1103e3e087590ea90f6e2a584ef0b1e138c1ed859308cd103631a855b12b50f6e2b388d4878f04cc48d41a78aba181c30286130e96186c0d3439b8f0e0b421cbc13512f5028e3a98033008d015620c80a2804f031402a80c08037009c0a2801a872713e41764373808e0afc47240db81b60b0a19dc4190b4d0cc6414883d11790c0e3a8857c85f70a3427842d5893621e2162c1f5054b12c42954035806a019a151c3bf0f350a86044870c85370efc2d3421b89aa160a0c9c21b0326201213dc24d088a11844af845c84eb16ec3438123044d09361e488ea847f1c8c2c4423988a20c72117c3a9106107e625287970a1a20641c8891f05f5079613b842282b708740ad41a987920dcc429415b84ea1db20a5c5c70c760d7a09dc497089a120c49d890b08d611b41c78223097e151c2bb82fa825b022c06340dd87262632066c44f137102ce0ab86050bcd006600c800680eb078c264890680b7016c05986bb12ca02cc35d86bf00ea) (ReplayFast.packedGroup 6 0x1afa0acc3d505e216c421e40f98ae20a5414b89b30d820efc1de8223043a063413440798a920a5410680790d86094c16c87df0d76225430385fb044e1d9c08d87790d7901e6106829501761b1c1ed83a9074e1b3c362841105e20f542d883090d82186c30e8229074a0afc30280790092203205dc20d06e2166432683c311aa1b3a032c46700b612b43a4808909c6246421180650526141438740b987e61f2205bc4fd032212f200cc0a1017603e44b982b5016e065c05280b903a200642a283990a7a07d2086c29b0b5d00c61c88031020f119c361403182be18f41c8815702be1b4435f820d00621b3c350810d020e178c1cb86c503f20562083c48b0bd61b1c0ba8487060e101c3dc86b905121c3c08381f682eb14ec0fb87210e1e1ae2086c16f02260eac1d3810d0d8a056624986ca8063122c2a5839102ae057c24586d10aae1afc106817502b20b84220844d0d96124c362895100621b1c2038371079a1f642f2830a85c31afc243839702261b1c2d583cd098909b614a82ab05c209b436040018e5200041e283d08743155c269858086171e741d0830a8233083408c43d18e2a1a8c2fc86110c0a08342d5855705561f0438987f907a201ba1c8c15f02ae16141c8414182821af2242c7210d7107de0fb85890d820a2416486b8809715c420a804a872305bc0ab815f0916129c16dc485013e141c1c888470fce14ec01885a50b460c942e381bd06fa14a416d8633039a095419785a905850e46242853b03250b26107872084e71be41e686fe833302242784147828e1af2054c6f700b61b4436785b107860b2436582730332046c09586c101521af2164c16f00b61b4436785b1045e1b143ca8099094a0e4448486bd02b60984360415b83c6016c368857302de0e0404c849102be0c2422385e90c3605ec23a811b02b509ce0b785b112a20264362849102be140415681b510a2008426884cb03c219e4202865f12060b24212419982de204c04c40a9843a09cc43380bf0ae60c740cc80a90159086e4a8899a832b0f4410d4145828a0652259c8650d7912861e6857e888f1814338847f08fa13e4473871087d30c242ec867111ba209a191c15f0922192c0bf811b03c6135c35e40dd889203720b5c5bf0a0e161419183250a5205ac31c43cb83fe1af214ec6730e9619ec31185b107aa0bc44aa89170b06111c1e5829d07d110f630d861d0c0a1d2c3fb40ab8a1614a40e685a4809702ac025435f887a1ae2077c3a70a9d008e1af85cd0045039e07380ef0ba1071e22188b9038e11e20bec50502fa23c20c9c5c70a0e1494318806481f7158c12d8193013503d607a80fa88a31b0c21cc2890d69106e2d185a5057a106a0efc19f087210fc20b81de853f23e414f8248844711441118546892b168c0bec5a501c3038420d40098012002c0be447186d610ea22ac2bb033e10ea229c59d082e18c4293409981c60e5c2f7403187561282017c031005e085404c443d8f6a01f43ed43e989a21e6219fc33f11be18944b143e78a6a14b412d43df87da0f7c19a43b588861234461437d876a106a1b3c3d909650a66186845283d70df400341e780b620d20dfc1bf0531077e1b3804683b7168c2d382bf03b6036a0dfc1e703be16f2027c7150c3e17e430286770bce025416782d1037e013c0f543a186f2024c1d043dd8d821ae424c808482b7056c36343c184e21b1c0d886ef072b136c39142f58aae1b3a098c8a30ef6001c0a7857a81cb134c1ca407b80f60bd4072813087770bcc38b40bb81760ad21cac1330a650dee1b283ab087d0dbe1ea869f0ed10cae1b28886864f12bc33042fb8b4e036c21d40fb81f6011a15bc3e711ad0a6e08983ab0219098614b84450e8222a20fac7bb04c106f619d85c7083503ce07982b705c906d60bd887310a1027614089388137026c04e871681ff07ec41740f781ee03fc3df87df05c106b6146878e834312943bc419f81ee03fc023419b853a1e620c6c57105361fc20b8c83505f500461b28327065611c400841198b5604620b6c51309d2136c2d18415066905a607e83e10875057620b85a103ea14a208cc3d50989044e1d5830c8203159c41140dd82ba101205ec2b10d8902262b4856b066a022427185670a7605c43bf849508d20d2c1a2858d05ba14aa04bc2df087d022641a805b0d85020e34586c080671b0c35e80830112001c09f80330d9e066c25d403380660224041800701421b0402d828b01861aec2ae84c9043e04fc3688297042a037405e86070c261d2c12d857d0b02025c2d883c309ce13b426e86cb062a0cd420a83e90b460dbc0748506817b085414b882908aa175408c4033817a07ec05e80890106001c10f813f00b61b4414580330d9e159c0cd88d68067028436082970d76016c36880dd006606ea06ec55d042a0a5c0c68113022e0402019c0a10d82157410a86bb035a00ec019831501ba04643b7845503421b2a06ec16d02d2193a05ec0890106001c05086c1027e016c368828b036a06f4416818d0226045c05e83150b161b3c2ae80dd0d760a5c10a810184b21854304882901c6121206ec251114502ae1b380ff087900162b8837b07ba10e406e83950cd60f04002821f011a08dc06c80ab0202011c0cf83ba8cd710e403184368cc30d94295450f8bfa129e071830d0bdd00f6253803c8843)))) (q (q (ReplayFast.packedGroup 6 0x150c15a408b88ce1b0c36380710da2022c0fa86d103a200ac35d82f50286172c490884b0d96082c12e408b83a207d418f86c700e200ac36788e10d720f6438f863f0c8619c435184ff0d961dfc169849102be022c47b86c086470bbc27741d188ce093c36140a181421af2012c0250d7906960e886bc831b063435e4065834a019200cc0190d7909b613686bc8643115c35e40f781ee1af20d6c1ad0d7905c60b886bc826304c435e40ff81fe1af20d0c1a10d7905560d28154817f02fc35e40ad815a1af202fc05f0d79072e0e586bc8183030435e431f91461af20f9c1f30d7906e60dc86bc86330694197430f896e1af2185c44f0d790bb626086bc8213042435e401b80361af2051c0a30d790b863fa86bc85af107c35e41ef83de1af2150c2a10d7905260a486bc85a70ddc35e42bb898e1af215ac75d0d790a963d786bc853713cc35e41c383861af214cc8430d790a4e27086bc82a7054c35e429191a21af2146c8fb0d790a2e25c86bc83fb07f435e4289911e1af2143c6330d790a1643386bc85071f5435e427f8f9e1af2100c2010d7906760ce86bc84f3069427b41af835e1af201bc0370d7909c614886bc8413069410441bb83761af20dbc1b70d7900ee01d86bc84d3137435e426389da1af211fc4eb0d7904fe09f86bc829f053c35e41fb83f61af20a1c1430d7908a614286bc83ff09e435e41f785161af20fac27f0d79022e18485d90ce2209c2c8847e8073022c01c85dc838f0c241b883cd05de12341c2863f0c8a190c2ec86710c5e1cb43518827009a0c6c3d484b5067a071a0f6c56b136906ce03b85b88333066435e41818cde192413140a18d82028400340d781ae0ee2096c1b30d79009609681811192001a004c15f05da04bc33d86030b9217c439a8009004900fe01f81ec833f067c4c582bb085e114a07dc0fb001a208c1f180b281f70a0c00689cb0bee161a059c24f0a9e153445f802a8113055c244402f850618ec1ca8586801b07d435e856d0d82159c36882ab01121b2c2b4853b001a1b1c391863b0d7e04cc3b089510d7602f4441830d01c617e40598486801b00ac0fb86b9079e07d435e856d0d8208542b386d105561f8c19b80890d9614fc3b086bb025607fc36282ef0452244c1c684cd0c7e1924308802f01f6007c006422980e201f434b86be83ff022436581f50d7a1d8435d812b0ada1b040fb8215005612bc2a6824f06be1afa0fbc5950fc507d62b687e30ad213d414381ff06a61e820e8c2870b2e08fa0d8c2890f05065e2f2839e83070a3435e416d897624643db86bc82bb0c2448186691219025e221816c808b1cbc23d402b80561b4402d86c3008a1e8435e863b0d7e057414482710d721b0404b818304a60b7c35d82ab032e1a8421f868f06c61b2c3f188d4832f1aec36283a70d8e260c19081970c6a1b2a0c1c02b0da2016c361804502ba025c362863b0d7e09c4360820f0ac60a2435c88b103060e9c36389830f1609743654183916221642a986bb094a0aac2a8409786ca0eac04b885e82bb1f84022c15d07be136c1f583f10d720fb43f1802b0da2016c36185870362042414186c10d7a1afc4c18183032e1aec16284b1040601142884197824e21f42fc8605055622520c1c0e30a0505761ef84db07d61b1c1f886b907da1f8c01586d100b61b0c21888590b0e06c435086bb05061b0435f82ab112a181c2fd8884805700ac0ae83df103e10c42a5415d8ace235436587c909d2136c19a84150676110c264815d086e0eac1d386c50d8e12340b6c7a907d219920aec4e909b60cd420a85670a2a168a015c02b0ace05b43e4402b87d60f7c36384af0d8a129425880e311e21b2c35d830908060bbc01540d38a0e128c069833b11e214ec2b8833508ca060c4e140d38946167c0ae841501a60d241b28299066906462d882e282a3054435e418d8e0e0b0418740dd8bc21af2065c4d30d7a13240fd82a480e716c41ea80ed067210a426884cb0cc6196c301874b0452253c039840c80f3100c02d86d10b6203b439d80f1082226cc36082f1073615cc30d839d0b460cec33884f90886123423c40538d76016c368809900a601e426883590671014e2d883d501da014a03cc3d501da0f4c20185b10cf619cc311874b096a15fc202855503c21a64169403d8d8616c41ea80ed00b61b4401e8951094a1b1418685bf061201e435d849101960d542148769132e0d5c0bb82d70c3a187c3a585830992148c27c860f08fe037423c417783ba078c0bac52b0273139c35e40cb89220c2432c86630cb6197433886230e9618b416b858303ba1324292831f09f205dc23f407980b61b444a88795061a16fc362878b0b620f5407680f108221b042b980790b4e100c029c32d084a14bc32c85d90dd100f636186c7007a1aec2d883d50eae05d435f852f08b900f6363803d0d8a1b0c2d883d501da032c4c18229130a229430e865b05ae014c17840cb894a016c36886bf08221b042b9821d02721af406581510ef2037a09cc4110d8215cc25285b107aa03b40f184750272187430f8621099220842f6865f03260bac2148319064500f6363857901620ff436185b107aa016c36884ab031a1aec3f383710fde1afc0b581591366204c14a84030d820e1c2b980710b4a1b5407c8505007a0cd20c6c6c707aa0dc40bac9210b32) (q (ReplayFast.packedGroup 6 0x1b1c11686b88153049c201872702be02962fc85d90ce2222204dc07b04a6022c01f86cb094a1e54294852509c6136404d842b03921694051c03d0d9d026e0e485a2811f01ec046c2530d75022e03d825306260f2c04386bb03ba049c2488496810f0c3424d407b8ebe00fe189830d00e205bc24d8493025e0b1c2c7820d02be0b2c1e98331036a140404a867b0382008430182b308f600fa038c7610d7501b600286b90d8a02cc367810f0bbd01263ad86ca807b083414a82b90fbe1b04024803d0aba1aec347889502be181c2fd861311061c94393825904b601b408d807100f61bec2ba811f06121244204890d038a16f203dc7df0f160b640d040718fbe12bc1b481750d9500f624d8629061900b6199802c8067068c0db402d8ade05f200ac4a90199003e10a88f911d1001600a800f000a093c46040158d86016c00a8183106a0a9200ac00f0d8e005401987570d76001435c80ed079e119c03886cf0b6200b411b8233004a1b2c208829d0d8215cc06f8049040201ec362838306ce06a429885590c3a181c32d829f010e0bc2016c7570d76003c36380050f16211c45886cb0d8a0e0c297855d07161b0408d821d0f2608ea00ac015049e082a00ac0150d9605440168183033100b6002802503ee050c14c40258d9e00f435c4015801e1b1c36186f7000a00942d883cd002a119c03086c1043a15cc142802d01be046c35c8049040203b414e807b0d8a0bbc1fc83831202187432d855905a2245c043c355033501ee25783690c520e4c29440618b620f340b782970322157440986a90706027c350850701c6188c36283250abe14a2016c467004a0054176821d0ae60a1415080df000e010c10080a5031a099c03181af0a5612bc07181450d89009600a86cf03ce0a9200ac1830d9e1e4c36081f7000a104435c400f801e093c0fa8130801f1b0c02d86d100f60014054802d043e0884003814f011e087429f800f058e00142a28015010e21dc0e68061004a070c06d80af0b4d021e016821d001e00140fb80b48077263c367402d805a022c03d800f00761d5c043808d00c20012046c1f7011a0382043c53d0f2602fc05681ea80c3026c360403b800a01ec016803b03ee151c2b980b5001d00ee01685470ae615bc06e808b00f6003c1638005010e0cd405a83f50076031c06280d9020a010c03080a2810f15cc360800f000a023c043808d000e030c04d40dd805a022c002826301b90386176812d0481037606e856f0669037619a84bf0929022e2b8877c80f7060c045402d801e016c016807b035a05c4141821080f7003c002807b03ee1e4c05ac6c10eae026e35d809b016a16c436740b58dae1ae204dc61b0c0a111203dc02d0a8214ec0078005053209042d683330ac2130c07085a2805b14ec18e802d046e022c12886bb022e0234043800f000a1ae403d89b302b21b3a03dc4030546099c03d86c0811706b43f283e3052500b618e8117027e02340388005063e153406e87930d8200b4201807b8d9e157419686b8805b14ec00289bb0b460a5428d8513036e00b435c86cf01da0f5405a82f0801f17f404c4005801e0e9c350800f01de094407b80050f261b040b986c2801f03dc361808b0d8e00143c986c103ee060c03d86cf0d7215541ec800f07561b1404d88b10ebe0c241b882ef08860e1431f85d90ce21a04200824510a1026e04586c7000a060c3c986c103ee1ae40078371022601ec2b885550a76094411a85490d76052410a82970d9603a404f400f801e153a03dc6c70d9e1ae41ec807b0a9e15341d5848b0d8a22c43af809186e2110c17783e910b901ee12886bb042a0a5c00783ab02261b1404f801789220572007c6c7052e085412886bb0d9e0f642ae854b09161a8422286070c261904333874b094a096c2c086cb09a2132c009807b0242026a002c02b0116003c00b86c7074e001404886c1043a02fc2b981ef015a0c740f5821a800b10540024091802e1b1c1d386a10122003c12880170d8e05ce1d386bb0a96085414b84a512a21b2c19886c4825b053c0f5409181ee1b0a00bc381001e094404586bb0d9e024409683ab0226152436280170d96027c0a2c49305de057c1e9830906021ffc339814502e613441d186410cce007c13d401781160b5c09c84b305160ad40d082bb03e6005c4b8853b0a86037c0dd412d825a06ae3ca86ca825b024400786cf04a21aec3f386a10d8a057c09686c1042a15740d5412d850a01c43ff4091801e094435d808b02360544365809100271f9c35080130d89024608d82510d760eac08985490d8a17bc009c3d30e8a0ed2007c08b01de153c2a6831f0d8e0eac089848b001e046c0a8814f0d96001c11081d10479003e015808b047614fc121854f01de03dc36380330442024400981cd001e08740ed831f0a9a073c2d1825d07fe068c28d812c839f10ac20b82c3008e1cfc2d241cd839a16940e781d5025907360e981cd025909762d18519087506ee0d181ba83b7022c2a781130756153407780f7086610b421a828d04ba08ec29f821d03b50a362a78435085a10cc11e89c70a7e076e0ed804305f5097604586c702a21b2c08d848b03a301c436282d5064503de045824f03ea03dc146408b83a2153c0e881070116082e0fa831f0415022e1d383ab01161b12105c23d048608840a780068287) (ReplayFast.packedGroup 6 0xa1c19482f9066a00d436380f900921b3c2d883cd087a22a2024c7c903ca08e201ac00904a900ce36781910d8d00a600a80090d86004c01684af12a2132427284e3066a15c436786c7004616c41e682eb0b060ca434e8307062217644a384030675008e36786c70b620f341b886470709005600486c3002600b42578951005201742da85290a561324011878b09ca138c19a801502ee095436380f90d9e16c41e6843d059d008e36580090d86211c014801504aa24cc002401580521aea009c0490012004c01989290d8a008c00a86c70d760e9c4b240238066002407186a102261aec0698264802b002436180130d7e008c02b804d0d961aec01a801501761ae402580630b46169c02c850b05860bec28a836308d60cd42a0805480c71e5420a842b082e0cd427282c480b3168c2d3850b057e03d4238404b86a20f8419a403580121b0c00986bf00461aec365858f003a0dc408d8035029a04f429885590ab6001c11380690bf2180430285d90b8a209c20180d713660cfc20985e700fe16dc32a40358b1e002436180130d7e00cc0118057003a046c02586c1009a0dc436586bb030a053409e8187000e083405d8727044a1ae42fc85d90d02209c22084030a8e23c42d185a706fe142c15f833501ea0dac01a404b8aba012a026c58f0aaa15cc02686c10236012a02bc4a509621b72026c56f00ae1b2a025c37106121f4c394844b089217e430086110bb21714413840101aa0cfc03e87f3076606ca011c443091a008c1da86650cde0fa4301857301a1008e09a804b0046159c3674023891a0bbc221830901220fa404b83430c560134011831a80970bbc109848d05de110c1b883090b1e012c2aa85730d82083c29c85cf032e18bc39686370c0e0aa402687a910a211e4265816305f9012e0928133026a123404880970792132c09b401f861204bc42881b5055a140433d867903d2078426884cb003e180c32882270a6e1a1c10c839e806722c4077878b0d961b1401586c70d9e0514010c73b0d75004e00486c30eae0014362801d00261e2c458854d01de1b2c24580178d8e0bbc15386ba802700143ab80090d861aec0f180330d8e004c2a481130bde12440af8309028a1b2c00b817b0bd2181422384451361005e1b8830902be12440f1811b0252033402b8447002e17a431f833502fe0cdc1b184e50042148c237804b09f20bac26787ed049a0e24035834e80af14ec2b8846d069a11aa025c11b019a04a408e83710612057c24881e3088e18ac31f8017066a0cdc1b184e50a4611ac23784f908820bac39987ed049a0e2418d860f00d6025438b814b0ab202da00bc4910612057c223861b0b1e0ebc20a89b31206005c16680cf042e258a009c6c70eae1aec00287950d9604ac009403380121b0c35d81e301320e9c3ca86cb0256134c430401d80561b3a004c033001214fc2aa85670ae61d84360801d000a093c48e884911621bec36c86ff088620e4396818f009603bc10a86c706e214e2025c6ff04e60f5402b86d2803b0074031804987561f9a00ec033003a1b1201ec4d30795007600485670ec21afc4a886c70d7615cc360820f0ae215bc2aa853b06e21b3c19a83cd108a1b2c02485f90c021c5434085c50d460e1422d85808013016401e851b0a9a018c42486bf00b200f428d82071316092c28e820307960774283850509f200cc16e81550d761b041888009024e20ac0af86cb0bfe170c19a817905f2007201ec033007a1d8c257854d011a00f603d806310921afc4c5804b095e05bc02c850709f200cc036800905b200f436586170d9d01ee4238062809712bc1d581df00960caa036c06312a21b1c25780590a0e13e44c5803302be211c12786bf041a0024365879507560dc403682df0e421ae432b81b105221b0436781270ece15741e685f90c021c541ba887102161714351807f0b660e142c0862706820bda036c61705ca1b3c4b9864d0d710026247800880b3169415e87df0c620164031c0330d890166257849e807f225430385fb0f160122019c0590ae200cc2d1803f082900ce01986bf049e1534289806c807f018c01986bf049e01642b8898b0496081c04e891d0d9622c434d8313075a00fc1f1810080c700cc37b86be80b300cc35f824f0a9a122c48e800500c615542b3805900f603bc0cf86c7137a0a0436586b90bbe1b3a03dc0330d7e018c2b3853f049e1a6c458891d0eae0c4c1d680570d7600fc365405980661afc127869b00c61534290851f0a26001448e85670ade09e444b807b0d96027402c407b88aa167c21682e680c700cc35f824f0a9a122c48e831300f6144c29086cb013a106c031407b80da169415e87df0c62149c20d836a80db00cc35f824f0a9a146c01986bf049e027448e86cb104a1534245831300b2018e077806d0d8d016601986bf049e22c43ab86bb007f001436786b9021e0f540c74033862600fc03d825301161b2c252808f010e124401984e5138614ac27c834508d211bc220811b041a07c43994033813614140e4809b0a0a0cd42858505062601ec129808b007e1b2c043808f094a092c056852b00c60dac02c80a30b4e100c054828902be1b04052872902360c3c01940a384a60b6421180a2815b023c189807b04a6022c01f86cb010e1e5426484e30272145409380a90b4e1b3c01e83a702d2))) (q (q (ReplayFast.packedGroup 6 0x16001800900160c34002850701c6099404c848309121c64329400580161b0400286bf041e0024361800f002600b41c080030d8a1b3c2d8855d052e1044184835d074a005c0b784b100361b2c00f81a70cee091c04981630046133c26a83ef115601ba011c55d0b620c0c21085db01cd007e0fd8147053604e4185805f06d9006e18482970aba083c246844301ca013c3948755026a049404083a306f2179200bc0090d86002c3608005052e1afc12a803f0d75001600586c1001e004c00486c30eae001404c86bb0d9e16c4130400b8ae6003c001801300121b0c016830d002e1b14367801f09621cec4b280f1001609940c985c7067606f42df8165057e0df40538319010a07fc013400b8b6202c42b9825706120d7400586cb091a03941ee81ff09321164011801b006e109c19a40238932095c05081eb1125002e2d882ff00161c5430f86a30046259c0ca83ee8047095c09c81fb028e072c050400b85fe02c42b983810e4a1c9c08d800b071e088c00380690102048c09c81fb0395007e00786cf00061b1400486c301321aec248815f00461afc12a878b003e1b2a011c0090d86004c00786cf0b62000c362815b0009005e00780030026002436186c50d9e16c400b8757000a056c35d401780061b1400980090d861ae4076800f0d9e16c435f80250d9601cc1ab835b00a601e4065836e801f000c2c7800f0d820b8400b825f004609dc35f80290b26132418686c50d96083449881330bf217fc302872d1236141c07185d70d2a1222014c017006622bc01440338ace05f40094023802e159c3f28587139a0f8c2fb40178046002401986cb08861b0c00186c5091a003c36082e1006a1d5c00b40358d7e04cc49686c68067000c00983ad0f2900a62c7859301720cd2007c2570ace000c00980090b1e003c12f802d061a00a435f80330a0e038c2eb85c7013212240b382c280671b1436587230f92132411f8045078d00a62c7800f0006004c00486c30eae0014287828f0d761ae40768618801f004c00486c3052e0854011800f0eae001435d86e50065003e0118257001e1b1a011c003002600561d686a0801f002435f80030d8a003c35d825503161d7a007c0090d86000c3628567002612c4007823f054a09fc3e48271068e0fec11c836c801f01943658133091a0bbc221872a8007004c004858f12a212bc001836906c200a400785670a9a152c011802d064a0a5419a8215006a1afc12a86c705920dc435c81ed0e1e09c448c87c902da1b2c2648515002a1c9c2d180470bf217fc20181d90c0a1764396839f0ba6091c23b847308bd00d6014800900060da43618361001e159c0118215002600b419a8295095e152c1928757000a0adc35d809f006726443a1402980060d841b486c1062a0afc011400f80121b0c00989510d9e16c4257800f0eae001436386bb0a96010c1e6881302d5003e00486c312a21b3c2ae80130b62000c1b083690d7e083c3f38325005a0cd41d7857100460a5420886c700660f3417483710d3a1a9c3bb86050c22197c220871107ce003c30681610365008e44e85a50b4e0cd42858419008d000e01a80090d8600a401186c1000612bc4a880130d9e16c42ae80410eae1ff435f86c7008e0f3425080c9081e1aa403f80770c46180c13a81be80830024361801312a200a436785b1006a008c36086bb008218743a582e30d8d01062d8804080871aec36584d30e261aa43118041852e22a2011c0350052000c25789510ae60afc1b9889d04d616942d384f908321b3c19a80230a56132427286cb00821d1c35d40418026002436187570099008e0018573057e09ac1b985a706220024361889d08320cd44a880290d9e12bc0558035002608243ab86bf0d8e008c19481890f16012c36540238d9e0bac17c802309a61b2a01ac003006a09a413180410ae60afc1b985a708320cd2020c6c1000a1afc1078009005200d4131813904d213244a88003095e004c36186cf0d960cd42d8855d075e15c438980ab0d3a1aa402386110c06032420c87290eaa169c0928983052a1b1c0d9825a806b211c07f8009000a0952014c4af00121534014800504fe0952014c003095e159c05580470a9a002440f89510026005429587c90412094435f86c70e1e083424240158ace171c00486c30992138c27486cb066a110c1d784190b4e0a5416086c11266085435d86c701e20dc4099893104561f4c2fc85ff0aca181439682490bce118c04981610775000e257895100260024020802d002a00a436580490ace015400184c909d20cd401a85b50622110c19482eb060a019c08181ed056e09f435f86c102660114231403580121b0c009802d0092000c2748335095e010402a856700521b2c02182050a2e1aec2d183bd00ea17bc01a848105b500d649381150c15000e2578041009215342b38029002a004c0168951093a0b142c387c906220ca41a587cd066a000c01a83b708b208c42a34055850e08fc295404992a2002400a86c3008212bc0098049050e16d4295831109920ca4175802280930024361801312a21b3c01486cb0092013635f86c70097083427d404992a2002401486cb00261b0c3ab86c70d9e1aec269806103c604ac36088610ae6127418c81bc80530054009802d008212bc4a880090d861e2c014849d058a14ac29183110d76) (ReplayFast.packedGroup 5 0x3600a800b04a608bc186800507ee129412786bf00e2002400186d10d8a1b3c2ab85ab001a057c2bb80830562049c09c801a801b1134009800f0be9001635c800d002a002c129822f061a12941c08071049e1afc00480030da200740fc844d002e16ec0938004803b1b14203820d0922057c28680a50aee1acc04985e701060abc1e086cf0aae16ac1d8867f01d6102a006c0150d722544365800b049e1afc106830d002a0e040388009000604bc36886c5002e101c00681a507821d9436082b10bf2158c155860501c61e042cd85e709f2022200bc6d102321b3a00ac015002e1ae200dc26f0236049c0fe83cb0f7606e417240178012000c368843900361b3a00ac00b049e1afc36384df0011004e09d85ae801f0aac360400980121b1c1d381ab00121b1c1d386a10016000c368805b0d86093c35f820d04a61aec01586cf03ae00f400580030da2016c36182530d76002436383a70d42123c221824f0d7e04bc0af820d0eb6075c2fc85ff099219c42e1872d064e11f433e8461062e1b12004c00f00121b2a008c335033a0c82007c0030da2016c361800f07960e04005824f0d7e083401586cf04a61aec2ab84a5021a04e419385250d8a054c27c83710612124422088db0a71002600186d100b61b0c00783cb00561b3c005824f0d7e094c35d812f0eb617e42ff87150c0a184439686a30012004435c80fd05220a5434785e70cee038c0ab80310bd6004c2e0897907860bbc1bd86c480270a5400580030da2016c361824f0d7e083401586cf0aae1324295836b06c61eec19a86c1075e01ba008c02b0d9e002c00186d100b61b0c12786bf04a61aec3ad87150d4604bc301800f0796155c3d584c9064e0604362400f870200ac367800b00061b4402d86c3049e1afc12986bb0aae220c38a86a300221b2c269800f0f5603f435c40118016000c368805b0d86094c35d824f0d7e049c252810d06220ac436283ab0021003e01586cf0016000c368805b0d86093c35f82530d76220c38a86a30bfe1cb409384d307420f0c1bd88b70d89002e458800f002600542d580170e761aec20385570af2002c361815f0d6626fc2f986c1022200ec00e818f0ebd00761e5826c802b005439d86bb0026005c45881450ebd006e02886c6802f211c362401581de1b1a009c01d0ebe0084007800b0d861b3c00681b11162042435c812b108e1b1400986c7002a02f435f4015801a00ba009c3b50cda171407d883b0d7d003e00186d08017000c233400989a20bcc1eb896b08c500160a0830e80070014363800b00121b0c009800f0d9e16c400186c5075a1e540e386ca8017004c00280030029)) (q (ReplayFast.packedGroup 1 0x3405885ab1136000436083dd0932006407980c1083a001c1f2803700720042009c00b0012093c35f800d041a003c28486ca801f001416384510d9d) (ReplayFast.packedGroup 0 0xc08380030da2003c002801304520f2c001800b0012094c12786bf002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h28 h30 h43 h44 h58 h76 h120 h122 h123 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 Z1224 120),Z2381,Z3569⟩,⟨(R Z462 u12 12),Z1538,Z2636,Z3820⟩,⟨(R Z805 u76 76),(R Z1760 u97 97),(R (R Z2830 u39 39) u56 56),Z4147⟩,⟨Z998,Z2117,(R (R Z3183 u30 30) u58 58),Z998⟩⟩,⟨⟨Z160,(R u121 Z1271 121),Z2435,Z3618⟩,⟨Z628,(R u27 Z1560 27),(R u124 Z2681 124),Z3875⟩,⟨Z868,(R Z1844 u44 44),(R u120 Z2898 120),Z868⟩,⟨(R Z1072 u69 69),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3257,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1339 u122 122),Z2488,Z3708⟩,⟨Z701,Z1595,(R u101 Z2732 101),(R (R Z3944 u12 12) u76 76)⟩,⟨Z897,(R u37 Z1911 37),(R u121 Z2942 121),Z897⟩,⟨(R u7 Z1137 7),Z2325,Z3333,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1495,(R Z2565 u58 58),Z3763⟩,⟨(R u71 Z751 71),(R Z1654 u128 128),Z2788,Z3997⟩,⟨(R u27 Z932 27),(R u120 Z2049 120),(R u57 Z3117 57),(R u27 Z932 27)⟩,⟨Z1187,Z2359,Z3452,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1229,(R u43 Z2389 43),Z3575⟩,⟨Z483,Z1542,(R Z2645 u123 123),Z3833⟩,⟨(R u1 Z814 1),(R u43 Z1773 43),(R u120 Z2839 120),Z4160⟩,⟨Z1013,(R (R Z2141 u44 44) u58 58),(R (R Z3207 u122 122) u128 128),Z1013⟩⟩,⟨⟨Z186,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2461 u44 44),Z3651⟩,⟨Z644,(R u27 Z1565 27),(R u120 Z2686 120),Z3879⟩,⟨Z876,Z1867,(R (R u120 Z2910 120) u128 128),Z876⟩,⟨(R Z1102 u30 30),(R u124 Z2263 124),(R (R Z3262 u123 123) u128 128),(R Z1102 u30 30)⟩⟩,⟨⟨Z334,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z2499 57),Z3715⟩,⟨Z705,Z1614,Z2753,(R (R Z3953 u12 12) u76 76)⟩,⟨Z904,(R u101 Z1934 101),(R u124 Z3098 124),Z904⟩,⟨(R u7 Z1149 7),Z2335,Z3339,(R u7 Z1149 7)⟩⟩,⟨⟨Z387,Z1499,(R Z2588 u122 122),Z3778⟩,⟨Z772,(R Z1658 u128 128),(R u120 Z2793 120),Z4028⟩,⟨Z956,(R u120 Z2056 120),(R u121 Z3136 121),Z956⟩,⟨Z1199,Z2366,Z3508,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1244 57),(R u43 Z2401 43),Z3589⟩,⟨(R Z488 u76 76),Z1546,Z2657,Z3840⟩,⟨(R u65 Z847 65),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R Z2858 u103 103),(R u65 Z847 65)⟩,⟨Z1027,Z2154,Z3219,Z1027⟩⟩,⟨⟨Z264,Z1315,Z2472,Z3661⟩,⟨Z652,(R u27 Z1572 27),(R u124 (R u120 Z2691 120) 124),Z3883⟩,⟨Z880,(R u101 Z1892 101),(R u57 Z2925 57),Z880⟩,⟨Z1121,(R u37 Z2278 37),Z3280,Z1121⟩⟩,⟨⟨(R u7 Z343 7),(R u124 Z1435 124),(R u121 Z2523 121),Z3722⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u30 30),Z2770,(R (R Z3959 u12 12) u76 76)⟩,⟨Z908,(R u101 Z1939 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z908⟩,⟨(R u71 Z1167 71),Z2343,Z3384,(R u71 Z1167 71)⟩⟩,⟨⟨Z440,Z1530,Z2594,Z3784⟩,⟨(R Z780 u12 12),Z1727,Z2797,Z4072⟩,⟨Z971,(R u57 (R u43 Z2067 43) 57),(R u121 Z3143 121),Z971⟩,⟨Z1210,Z2371,Z3515,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 (R u27 Z1251 27) 57),Z2424,Z3613⟩,⟨Z602,Z1555,Z2677,Z3866⟩,⟨Z859,Z1831,(R u120 Z2891 120),Z859⟩,⟨Z1054,(R Z2168 u122 122),(R Z3236 u59 59),Z1054⟩⟩,⟨⟨Z291,Z1328,(R Z2484 u128 128),Z3670⟩,⟨Z680,Z1583,(R u37 Z2710 37),(R (R Z3939 u12 12) u76 76)⟩,⟨Z891,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z891⟩,⟨Z1126,(R u101 Z2310 101),Z3321,Z1126⟩⟩,⟨⟨(R u71 Z364 71),(R Z1469 u30 30),(R Z2537 u97 97),Z3758⟩,⟨(R u71 Z733 71),Z1633,(R u120 Z2780 120),Z3987⟩,⟨(R u27 Z919 27),Z2022,(R u57 Z3110 57),(R u27 Z919 27)⟩,⟨(R u71 Z1174 71),Z2348,Z3412,(R u71 Z1174 71)⟩⟩,⟨⟨Z457,Z1534,(R Z2615 u59 59),Z3791⟩,⟨Z798,Z1750,Z2806,Z4105⟩,⟨(R Z991 u28 28),(R u57 (R u43 Z2080 43) 57),Z3158,(R Z991 u28 28)⟩,⟨Z1220,Z2375,Z3563,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1226 120),Z2382,Z3570⟩,⟨Z472,Z1539,(R Z2641 u123 123),Z3823⟩,⟨(R Z807 u76 76),(R Z1761 u97 97),(R u120 Z2833 120),Z4151⟩,⟨Z1001,Z2126,(R (R Z3184 u30 30) u58 58),Z1001⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R u121 Z1279 121),(R Z2456 u44 44),Z3619⟩,⟨Z629,Z1562,(R u124 Z2682 124),Z3876⟩,⟨Z869,Z1846,(R (R u120 Z2906 120) u128 128),Z869⟩,⟨(R Z1075 u69 69),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3258 u123 123) u128 128),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1340 u122 122),(R u57 Z2490 57),Z3710⟩,⟨Z702,(R Z1600 u91 91),(R u101 Z2738 101),(R (R Z3945 u12 12) u76 76)⟩,⟨Z901,(R u37 Z1913 37),(R u121 Z2943 121),Z901⟩,⟨(R u7 Z1139 7),Z2329,Z3335,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1496,(R Z2566 u58 58),Z3764⟩,⟨Z758,(R Z1655 u128 128),(R u120 Z2790 120),Z3998⟩,⟨(R u27 Z935 27),(R u120 Z2051 120),(R u57 Z3118 57),(R u27 Z935 27)⟩,⟨Z1193,Z2361,Z3469,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,Z2392,Z3577⟩,⟨Z484,Z1543,Z2647,Z3835⟩,⟨Z833,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2841 120),Z4167⟩,⟨Z1019,(R Z2142 u58 58),(R Z3209 u122 122),Z1019⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z1312 u28 28) u58 58),Z2466,Z3652⟩,⟨(R Z646 u69 69),(R u27 Z1566 27),(R u124 Z2687 124),Z3880⟩,⟨Z877,Z1869,(R (R u120 Z2911 120) u128 128),Z877⟩,⟨Z1103,(R u124 Z2266 124),Z3267,Z1103⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u57 Z2503 57),Z3716⟩,⟨(R u7 Z710 7),Z1615,Z2758,(R (R Z3954 u12 12) u76 76)⟩,⟨Z905,(R u101 Z1936 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z905⟩,⟨(R u71 Z1161 71),Z2339,Z3353,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1527,(R Z2589 u122 122),Z3780⟩,⟨Z773,Z1712,(R u120 Z2794 120),Z4029⟩,⟨(R (R Z964 u67 67) u91 91),(R u120 Z2057 120),(R u121 Z3137 121),(R (R Z964 u67 67) u91 91)⟩,⟨(R Z1205 u56 56),Z2367,Z3509,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1245 57),(R Z2406 u39 39),Z3591⟩,⟨(R u43 (R u27 Z509 27) 43),Z1547,Z2663,Z3841⟩,⟨(R u65 Z849 65),Z1818,(R u120 Z2886 120),(R u65 Z849 65)⟩,⟨Z1028,(R Z2164 u122 122),(R Z3232 u59 59),Z1028⟩⟩,⟨⟨Z287,Z1317,Z2474,Z3663⟩,⟨Z663,Z1577,(R u120 Z2692 120),Z3884⟩,⟨Z882,(R u101 Z1901 101),(R u57 Z2926 57),Z882⟩,⟨Z1123,(R u37 Z2291 37),Z3317,Z1123⟩⟩,⟨⟨(R u7 Z344 7),(R u124 Z1438 124),(R u121 Z2525 121),Z3724⟩,⟨(R u7 Z722 7),(R Z1630 u30 30),Z2771,Z3968⟩,⟨Z909,(R u101 Z1940 101),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z909⟩,⟨(R u71 Z1169 71),Z2344,Z3385,(R u71 Z1169 71)⟩⟩,⟨⟨Z446,Z1531,Z2604,Z3786⟩,⟨Z787,Z1729,Z2798,Z4073⟩,⟨Z973,(R u57 Z2070 57),(R u121 Z3144 121),Z973⟩,⟨(R u120 Z1212 120),Z2372,Z3524,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨Z87,(R u57 Z1253 57),(R (R Z2430 u103 103) u107 107),Z3614⟩,⟨Z605,Z1557,(R u124 (R u120 Z2678 120) 124),Z3868⟩,⟨Z864,(R Z1839 u44 44),(R u120 Z2892 120),Z864⟩,⟨Z1056,(R Z2169 u122 122),(R Z3237 u59 59),Z1056⟩⟩,⟨⟨Z293,(R Z1336 u122 122),(R Z2485 u128 128),Z3689⟩,⟨Z682,Z1588,(R u37 Z2716 37),(R (R Z3940 u12 12) u76 76)⟩,⟨Z892,(R u37 Z1907 37),(R u121 Z2939 121),Z892⟩,⟨Z1127,(R u101 Z2311 101),Z3322,Z1127⟩⟩,⟨⟨(R u71 Z365 71),(R Z1470 u30 30),Z2547,Z3759⟩,⟨(R u71 Z739 71),Z1637,(R u120 Z2781 120),Z3992⟩,⟨(R u27 Z922 27),Z2029,(R u57 Z3111 57),(R u27 Z922 27)⟩,⟨(R u71 Z1175 71),Z2349,Z3443,(R u71 Z1175 71)⟩⟩,⟨⟨Z458,Z1535,(R Z2616 u59 59),Z3792⟩,⟨Z799,Z1755,Z2817,Z4108⟩,⟨(R Z992 u28 28),(R u121 Z2096 121),(R Z3179 u58 58),(R Z992 u28 28)⟩,⟨(R u120 Z1221 120),Z2377,Z3564,(R u120 Z1221 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z1227 120),(R u43 Z2383 43),Z3572⟩,⟨Z473,Z1540,(R Z2642 u123 123),Z3824⟩,⟨(R Z809 u76 76),(R Z1763 u97 97),(R u120 Z2834 120),Z4152⟩,⟨Z1007,(R (R Z2138 u44 44) u58 58),(R (R Z3205 u122 122) u128 128),Z1007⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u121 Z1280 121),(R Z2458 u44 44),Z3620⟩,⟨Z631,Z1563,(R u124 (R u120 Z2684 120) 124),Z3877⟩,⟨Z873,Z1849,(R (R u120 Z2907 120) u128 128),Z873⟩,⟨Z1076,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3259 u123 123) u128 128),Z1076⟩⟩,⟨⟨(R u71 Z330 71),(R u27 Z1355 27),(R u57 Z2493 57),Z3712⟩,⟨Z703,(R Z1604 u91 91),(R u101 Z2742 101),(R (R Z3948 u12 12) u76 76)⟩,⟨Z902,(R u101 Z1932 101),(R u121 Z2944 121),Z902⟩,⟨(R u7 Z1145 7),Z2332,Z3337,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1497,(R Z2567 u58 58),Z3775⟩,⟨Z761,(R Z1656 u128 128),(R u120 Z2791 120),Z4019⟩,⟨Z947,(R u120 Z2054 120),(R u57 Z3123 57),Z947⟩,⟨Z1194,Z2362,Z3477,Z1194⟩⟩⟩,⟨⟨⟨Z61,(R u57 (R u27 Z1239 27) 57),(R u43 Z2394 43),Z3578⟩,⟨Z485,Z1544,Z2650,Z3837⟩,⟨(R u65 Z840 65),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2843,(R u65 Z840 65)⟩,⟨Z1023,(R (R Z2143 u44 44) u58 58),(R (R Z3210 u122 122) u128 128),Z1023⟩⟩,⟨⟨Z247,(R (R Z1313 u30 30) u58 58),Z2468,Z3654⟩,⟨(R Z647 u69 69),Z1568,(R u124 Z2688 124),Z3881⟩,⟨Z878,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2923 57),Z878⟩,⟨Z1105,(R (R Z2271 u76 76) u107 107),Z3268,Z1105⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2516 121),Z3718⟩,⟨(R u7 Z713 7),(R (R Z1627 u28 28) u30 30),Z2760,(R (R Z3955 u12 12) u76 76)⟩,⟨Z906,(R u101 Z1937 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z906⟩,⟨(R u71 Z1163 71),Z2341,Z3359,(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1528,(R Z2591 u122 122),Z3782⟩,⟨Z774,Z1723,(R u120 Z2795 120),Z4032⟩,⟨(R (R Z968 u67 67) u91 91),(R Z2059 u103 103),(R u121 Z3138 121),(R (R Z968 u67 67) u91 91)⟩,⟨(R Z1206 u56 56),Z2369,Z3510,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 (R u27 Z1248 27) 57),Z2411,Z3593⟩,⟨(R u43 (R u27 Z512 27) 43),Z1553,(R u120 Z2674 120),Z3854⟩,⟨(R u65 Z851 65),Z1819,(R u120 Z2888 120),(R u65 Z851 65)⟩,⟨(R Z1046 u5 5),(R Z2166 u122 122),(R Z3233 u59 59),(R Z1046 u5 5)⟩⟩,⟨⟨Z288,Z1325,Z2479,Z3665⟩,⟨(R Z678 u30 30),Z1581,Z2700,Z3885⟩,⟨Z884,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2927 57),Z884⟩,⟨Z1124,(R u101 Z2304 101),Z3318,Z1124⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1441 u76 76) u91 91),(R u121 Z2529 121),Z3752⟩,⟨(R u7 Z723 7),(R Z1631 u28 28),Z2773,Z3981⟩,⟨Z910,Z1957,Z3105,Z910⟩,⟨(R u71 Z1171 71),Z2345,Z3386,(R u71 Z1171 71)⟩⟩,⟨⟨Z447,Z1532,Z2607,Z3787⟩,⟨Z788,Z1732,Z2799,Z4074⟩,⟨Z974,(R u57 Z2074 57),(R u121 Z3149 121),Z974⟩,⟨(R u120 Z1215 120),Z2373,Z3534,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1268 121),(R (R Z2433 u103 103) u107 107),Z3615⟩,⟨Z609,(R u27 Z1558 27),(R u120 Z2679 120),Z3873⟩,⟨Z865,(R Z1842 u44 44),(R u120 Z2895 120),Z865⟩,⟨Z1058,(R u43 Z2188 43),Z3251,Z1058⟩⟩,⟨⟨(R Z294 u69 69),(R Z1337 u122 122),(R Z2486 u128 128),Z3696⟩,⟨Z696,Z1589,Z2722,(R (R Z3941 u12 12) u76 76)⟩,⟨Z894,(R u37 Z1908 37),(R u121 Z2940 121),Z894⟩,⟨Z1128,(R u101 Z2313 101),Z3325,Z1128⟩⟩,⟨⟨(R u71 Z366 71),Z1489,(R Z2562 u58 58),Z3760⟩,⟨(R u71 Z745 71),Z1643,(R u120 Z2783 120),Z3993⟩,⟨Z924,(R (R Z2034 u39 39) u56 56),(R u57 Z3112 57),Z924⟩,⟨Z1182,Z2356,Z3445,Z1182⟩⟩,⟨⟨Z459,Z1536,(R Z2618 u59 59),Z3805⟩,⟨Z800,Z1756,Z2819,Z4109⟩,⟨(R Z994 u28 28),(R u121 Z2100 121),(R (R Z3180 u30 30) u58 58),(R Z994 u28 28)⟩,⟨Z1222,Z2378,Z3566,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u120 Z1228 120),(R u43 Z2388 43),Z3574⟩,⟨Z476,Z1541,(R Z2644 u123 123),Z3830⟩,⟨(R Z810 u76 76),Z1765,(R u120 Z2837 120),Z4156⟩,⟨Z1010,(R (R Z2140 u44 44) u58 58),(R (R Z3206 u122 122) u128 128),Z1010⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2460 u44 44),Z3632⟩,⟨Z635,(R u27 Z1564 27),(R u120 Z2685 120),Z3878⟩,⟨Z875,Z1865,(R (R u120 Z2909 120) u128 128),Z875⟩,⟨Z1080,(R u124 Z2261 124),(R (R Z3260 u123 123) u128 128),Z1080⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u57 Z2497 57),Z3713⟩,⟨Z704,Z1606,Z2748,(R (R Z3951 u12 12) u76 76)⟩,⟨Z903,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z903⟩,⟨(R u7 Z1148 7),Z2333,Z3338,(R u7 Z1148 7)⟩⟩,⟨⟨Z386,Z1498,Z2579,Z3776⟩,⟨Z768,(R Z1657 u128 128),(R u120 Z2792 120),Z4027⟩,⟨Z950,Z2055,(R u121 Z3132 121),Z950⟩,⟨Z1196,Z2365,Z3488,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u43 Z2395 43),Z3579⟩,⟨Z486,Z1545,Z2651,Z3839⟩,⟨(R u65 Z843 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2850,(R u65 Z843 65)⟩,⟨Z1025,Z2145,Z3211,Z1025⟩⟩,⟨⟨Z261,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2470,Z3656⟩,⟨(R Z651 u69 69),(R u27 Z1571 27),(R u124 (R u120 Z2690 120) 124),Z3882⟩,⟨Z879,(R u101 Z1891 101),(R u57 Z2924 57),Z879⟩,⟨Z1109,Z2276,Z3274,Z1109⟩⟩,⟨⟨(R u7 Z342 7),(R u124 Z1433 124),(R u121 Z2519 121),Z3721⟩,⟨(R u7 Z714 7),(R (R Z1628 u28 28) u30 30),Z2762,(R (R Z3958 u12 12) u76 76)⟩,⟨Z907,(R u101 Z1938 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z907⟩,⟨(R u71 Z1165 71),Z2342,Z3382,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1529,(R Z2593 u122 122),Z3783⟩,⟨Z778,Z1726,Z2796,Z4033⟩,⟨Z970,Z2064,(R u121 Z3142 121),Z970⟩,⟨Z1209,Z2370,Z3512,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1250 27) 57),Z2418,Z3610⟩,⟨Z599,(R u27 Z1554 27),(R u124 Z2675 124),Z3861⟩,⟨(R u65 Z856 65),Z1822,(R u120 Z2889 120),(R u65 Z856 65)⟩,⟨Z1051,(R Z2167 u122 122),(R Z3234 u59 59),Z1051⟩⟩,⟨⟨Z290,Z1326,(R Z2482 u128 128),Z3668⟩,⟨Z679,Z1582,(R u37 Z2703 37),Z3886⟩,⟨Z887,Z1905,(R u57 Z2928 57),Z887⟩,⟨Z1125,(R u101 Z2307 101),Z3319,Z1125⟩⟩,⟨⟨(R u71 Z363 71),Z1447,(R u121 Z2532 121),Z3756⟩,⟨(R u7 Z725 7),(R (R Z1632 u28 28) u30 30),(R Z2776 u56 56),Z3984⟩,⟨Z917,Z2011,(R u57 Z3106 57),Z917⟩,⟨(R u71 Z1172 71),Z2346,Z3388,(R u71 Z1172 71)⟩⟩,⟨⟨Z450,Z1533,Z2610,Z3789⟩,⟨Z794,(R Z1735 u33 33),Z2804,Z4077⟩,⟨Z976,(R u57 (R u43 Z2076 43) 57),(R u121 Z3150 121),Z976⟩,⟨(R u120 Z1217 120),Z2374,Z3550,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨Z157,(R u121 Z1270 121),(R (R Z2434 u103 103) u107 107),Z3616⟩,⟨(R Z621 u5 5),(R u27 Z1559 27),(R u120 Z2680 120),Z3874⟩,⟨Z866,(R Z1843 u44 44),(R u120 Z2897 120),Z866⟩,⟨Z1060,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3253,Z1060⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1338 u122 122),(R Z2487 u128 128),Z3707⟩,⟨Z699,Z1594,(R u101 Z2729 101),(R (R Z3942 u12 12) u76 76)⟩,⟨Z895,(R u37 Z1910 37),(R u121 Z2941 121),Z895⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3327,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1494,(R Z2563 u58 58),Z3762⟩,⟨(R u71 Z746 71),Z1644,Z2786,Z3994⟩,⟨(R u27 Z926 27),(R (R Z2035 u39 39) u56 56),(R u57 Z3116 57),(R u27 Z926 27)⟩,⟨Z1184,Z2358,Z3449,Z1184⟩⟩,⟨⟨Z460,Z1537,(R Z2619 u59 59),Z3816⟩,⟨Z804,Z1758,(R (R Z2829 u39 39) u56 56),Z4112⟩,⟨(R Z995 u28 28),(R u121 Z2109 121),(R (R Z3181 u30 30) u58 58),(R Z995 u28 28)⟩,⟨(R u120 Z1223 120),Z2380,Z3568,(R u120 Z1223 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
