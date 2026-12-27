import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 44535120453701) (lf 16040943787)) (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331913224) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 117110136316053) (lf 12482797626) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 14698569883) (lf 3293455)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (lf 125905692565667) (lf 8560226109437932765320) (lf 139104127639725)) (node (node (lf 5436088337) (lf 116559507521576) (lf 5436088337) (lf 5436088337)) (lf 129204361732267) (lf 981901281160872082) (lf 1007723)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 68725718491165) (lf 3391773)) (node (lf 10805829787) (lf 532539) (lf 1892455) (lf 3490135))) (node (node (node (lf 1237127) (lf 1966215) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 1925315) (lf 1957999)) (node (node (lf 10403094675) (lf 125355869110316) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 990909030104334484) (lf 1139548160517701820)) (node (node (lf 119307280507017) (lf 15435874371) (lf 119307280507017) (lf 119307280507017)) (lf 169328347856916) (lf 794719) (lf 3309867)) (node (lf 35736342700049) (lf 565315) (lf 1908841) (lf 3539301))) (node (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 14832738445) (lf 16175145137)) (node (node (lf 29139004465157) (lf 16107601972) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 48933972287513) (lf 3293443)) (node (node (lf 102814874558611) (lf 15033172047) (lf 102814874558611) (lf 102814874558611)) (lf 135252212596902) (lf 8302034753247350751392) (lf 3277119)) (node (lf 106113677861009) (lf 125907840344261) (lf 15638241449) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 10469212167) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 57729796874309) (lf 1941613)) (node (node (lf 9961593105864873607174) (lf 16107405340) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447385737) (lf 132505178546321) (lf 1126035161941164210)) (node (node (lf 117110136283269) (lf 13893058618) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 68725987057755) (lf 3227925)) (node (node (lf 6936696433977169445004) (lf 16107995236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 13134568224772871192612) (lf 3342667))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 647245) (lf 139104396091597)) (node (node (lf 10805715085) (lf 16107503656) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 12544200349672429731908) (lf 16980598971)) (node (node (lf 18143619768341) (lf 16107700288) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 121510733455517) (lf 3178785)) (node (lf 14966579351) (lf 532511) (lf 13208364209916567371814) (lf 3375457))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 5436448837) (lf 132507192090855)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 1540282755513466902) (lf 2072817)) (node (node (lf 972865490711134356) (lf 16912449603) (lf 972865490711134356) (lf 972865490711134356)) (lf 103915996995749) (lf 1008928926708908190) (lf 3375413)) (node (lf 87045020344130017658339344) (lf 1614019) (lf 57731139051561) (lf 3457383))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 663631) (lf 1007699)) (node (node (lf 83418980840616371454885892) (lf 12214362166) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622125) (lf 119311307448473) (lf 3482023)) (node (node (lf 120409073868947) (lf 15435874383) (lf 120409073868947) (lf 120409073868947)) (lf 1107986125593821334) (lf 6778806307) (lf 3440961)) (node (lf 1335331) (lf 125908377247941) (lf 132506789159081) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 99135164195684672269221896) (lf 68726792429645)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 1044931881915957384) (lf 696403) (lf 2023641)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030800529) (lf 53332555767885) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 16913399932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 125909316706469) (lf 3391829))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 14027071633) (lf 102266124582956) (lf 14027071633) (lf 14027071633)) (lf 1053944579064422562) (lf 119311307530437) (lf 2072701)) (node (node (lf 10330573011789929414664) (lf 1695811) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 139103053717709) (lf 3260711)) (node (lf 35736342749209) (lf 450607) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 7315628109) (lf 1076488969238724782)) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (lf 8707655931444491223180) (lf 6510288981) (lf 1974465)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 103366241173652) (lf 53332690051105) (lf 3506485)) (node (lf 106113677910169) (lf 1613893) (lf 16175145191) (lf 3211631))) (node (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 1712335) (lf 679987)) (node (node (lf 99516339626131) (lf 13893025846) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 14564270233) (lf 3178761)) (node (node (lf 18143888236565) (lf 16912449615) (lf 18143888236565) (lf 18143888236565)) (lf 846779546229620890) (lf 15772459235) (lf 3547567)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 7449976939) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 119310502109321) (lf 132507057873125)) (node (node (lf 2214731785) (lf 13087604776) (lf 2214731785) (lf 2214731785)) (lf 58827831861283) (lf 679955) (lf 1024123)) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (lf 1466419) (lf 53332555702301) (lf 3490073)) (node (lf 270367) (lf 139100905971869) (lf 1062977070778040516) (lf 3359063))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 6641602578041397330052) (lf 1925325) (lf 9298240007368016167084)) (node (node (lf 1543675923) (lf 109962706092076) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786243596) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 9298167940976811344076) (lf 3424553)) (node (lf 53328528777241) (lf 4362477601) (lf 8781695141208057757862) (lf 3391845))) (node (node (node (lf 84122371432581) (lf 109961363914776) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 14832738501) (lf 16175177961)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 909359) (lf 6510288921) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 16107765832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1499191) (lf 12986944727638820388896) (lf 3473719)) (node (lf 123705863938201) (lf 55530236715013) (lf 16175145189) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 13087506460) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929636) (lf 1712209) (lf 2023635)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 6241869907) (lf 3162383)) (node (node (lf 10478164982626875768844) (lf 126458065109076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224218816401005428890) (lf 15772442787) (lf 3424585)) (node (lf 15235080355) (lf 6912811079) (lf 16040960235) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 29140078338083) (lf 57729259987013) (lf 15772442795)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 132505178579145) (lf 1859795)) (node (node (lf 99516339626117) (lf 13087752250) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3326223)) (node (node (lf 121506840682637) (lf 16107962464) (lf 121506840682637) (lf 121506840682637)) (lf 103916399665325) (lf 13134568226422340206660) (lf 3244363))) (node (node (node (lf 4630618117) (lf 1105987) (lf 4630618117) (lf 4630618117)) (lf 125906229436579) (lf 8560262138234951729288) (lf 139104396091621)) (node (node (lf 5436219409) (lf 123156577386536) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 1744981) (lf 1007707)) (node (node (lf 711652314142883974) (lf 123158187999296) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691405347) (lf 105180088500219139439820828) (lf 3440925)) (node (lf 10805829783) (lf 4362526751) (lf 61029942616103) (lf 3539287))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 8412526040113757855876) (lf 1925339) (lf 7449960551)) (node (node (lf 10403111059) (lf 126455380754476) (lf 10403111059) (lf 10403111059)) (lf 103915460059301) (lf 990910679573102740) (lf 1007727)) (node (node (lf 119307280490633) (lf 15436636262) (lf 119307280490633) (lf 119307280490633)) (lf 1387137825643986964) (lf 6510338079) (lf 3457325)) (node (lf 53328528744465) (lf 581699) (lf 57731273498697) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 15906480269) (lf 16174948529)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 1071953480082866342) (lf 53332287234073) (lf 3326211)) (node (node (lf 120407060603027) (lf 15034081376) (lf 120407060603027) (lf 120407060603027)) (lf 135252212596886) (lf 1859683) (lf 3350935)) (node (lf 123705863905425) (lf 125908377215173) (lf 128108474212521) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 792726454291169416) (lf 8265082710607389065360) (lf 2023655)) (node (node (lf 6641530511650192507012) (lf 116560715481146) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 53332555816989) (lf 3211543)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 13134568226422339960868) (lf 3178833))) (node (node (node (lf 10000375941) (lf 1695751) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 745551) (lf 139104396091565)) (node (node (lf 11879456905) (lf 138549740404776) (lf 11879456905) (lf 11879456905)) (lf 129205167022243) (lf 12544200349672429731860) (lf 16846250171)) (node (node (lf 10330320810210796666888) (lf 138551351017536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282405043) (lf 139103053766813) (lf 3359011)) (node (lf 1318945) (lf 483383) (lf 13208337187768711561254) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 6241787981) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (lf 130304812916909) (lf 1540279456575832086) (lf 2072801)) (node (node (lf 972861642219094152) (lf 16913031292) (lf 972861642219094152) (lf 972861642219094152)) (lf 99517816152213) (lf 123160269275294) (lf 3391797)) (node (lf 88521357631641) (lf 1630403) (lf 132506789404901) (lf 3506535))) (node (node (node (lf 6198790635083801870468) (lf 92369446043676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 647239) (lf 1007667)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 14564368537) (lf 3514795)) (node (node (lf 981871590655615122) (lf 15436734566) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 7181492323) (lf 3473729)) (node (lf 6644097059) (lf 117111747289221) (lf 15638012073) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 99135754527523827993837576) (lf 68726792429613)) (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 1044931881915941000) (lf 6107603027) (lf 1908953)) (node (node (lf 1237015) (lf 16107651130) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 68725987057749) (lf 3408153)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 130307766132933) (lf 3424597))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1695949) (lf 130307497500845)) (node (node (lf 14027202705) (lf 105564659515436) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 121510330785989) (lf 1711436586065690716)) (node (node (lf 10330573015638421454856) (lf 1695939) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 121510330736797) (lf 3309863)) (node (lf 53328528793625) (lf 450591) (lf 131407143526599) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 88859811120685952352403462) (lf 14027432133) (lf 16175194349)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486540) (lf 5973385289) (lf 1843393)) (node (node (lf 32437673631771) (lf 123158724870216) (lf 32437673631771) (lf 32437673631771)) (lf 99517749035156) (lf 12986944728738600517712) (lf 3522869)) (node (lf 123705863954585) (lf 55530505183301) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 102265050841116) (lf 42333143965709) (lf 42333143965709)) (lf 57727649128487) (lf 1695943) (lf 1666398938913718322)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 1008925627771322520) (lf 3326217)) (node (node (lf 10477894764999764770828) (lf 16913129596) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1126003273486450858) (lf 15369789603) (lf 3227973)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 7315742819) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 128106595131529) (lf 132507057873069)) (node (node (lf 3288473609) (lf 109962437656616) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 14698586323) (lf 8389615723)) (node (node (lf 84022336846697872777953286) (lf 109964048269376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 68725987057693) (lf 3522841)) (node (lf 253979) (lf 9298023808194401697964) (lf 1062977070778040484) (lf 3408215))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 8412526040113757855906) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 13892943916) (lf 3422724115) (lf 3422724115)) (lf 97318390292645) (lf 990910679573217476) (lf 208915598770268)) (node (node (lf 119307280507029) (lf 15033983072) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 9298167940976811278492) (lf 3457321)) (node (lf 35736342732817) (lf 175926222913568) (lf 9076843046387410583718) (lf 3424613))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 15906480325) (lf 16175177937)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 5973286937) (lf 3227907)) (node (node (lf 87421711769747) (lf 138551887888456) (lf 87421711769747) (lf 87421711769747)) (lf 1396146124410372118) (lf 15101305041) (lf 3522871)) (node (lf 106113677893777) (lf 55531042021381) (lf 132506789388489) (lf 3359091))) (node (node (node (lf 86321394720901) (lf 109961632350236) (lf 86321394720901) (lf 86321394720901)) (lf 89464347790445215167578120) (lf 53331750395977) (lf 2023603)) (node (node (lf 117108525703317) (lf 16107618358) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 16846135515) (lf 3211535)) (node (node (lf 88521223397525) (lf 16107864148) (lf 88521223397525) (lf 88521223397525)) (lf 1126002723126591642) (lf 8634112179769926238370) (lf 3457353)) (node (lf 8338730055520019054755) (lf 927851487757353094) (lf 16846266603) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 40136939708425) (lf 16846250155)) (node (node (lf 918828891648401540) (lf 125354795368476) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 132505178579089) (lf 1859763)) (node (node (lf 117108525670533) (lf 109963645616186) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 1810525) (lf 3457297)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 103916399665309) (lf 13134568226422340206628) (lf 3260747))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 8560262142083443769480) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 125355600674856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204227498147) (lf 46734814781461) (lf 1007675)) (node (node (lf 819742003734659206) (lf 125357211287616) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691405331) (lf 123709890978005) (lf 3490077)) (node (lf 10671579287) (lf 532535) (lf 61029808365639) (lf 3277149))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 1053962173398220994) (lf 7449927727)) (node (node (lf 14161240211) (lf 16107536428) (lf 14161240211) (lf 14161240211)) (lf 130303739125925) (lf 5570617367) (lf 909407)) (node (node (lf 720660063086346376) (lf 1966147) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387137825643986964) (lf 778331) (lf 3522861)) (node (lf 53330676293657) (lf 680003) (lf 57731273498665) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 8892402629997261095088)) (node (node (lf 46732801122309) (lf 102266795671606) (lf 46732801122309) (lf 46732801122309)) (lf 1450033) (lf 15101272277) (lf 3350935)) (node (node (lf 120409073885339) (lf 15301640271) (lf 120409073885339) (lf 120409073885339)) (lf 1107986125593821334) (lf 6913040483) (lf 3375425)) (node (lf 8265006124671624773776) (lf 117111478853765) (lf 16175145161) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 57729796874249) (lf 59930565189677)) (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 1044931881915957412) (lf 8855446076609906966672) (lf 2023607)) (node (node (lf 7822122132367603810436) (lf 123157785346106) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 68725718605909) (lf 3227927)) (node (node (lf 8117414157133615939732) (lf 16108011622) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 128108474425541) (lf 3342673))) (node (node (node (lf 13221601413) (lf 1695879) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 876623) (lf 132507057627309)) (node (node (lf 14026940553) (lf 98967589650476) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 12544182333624451366932) (lf 16846119099)) (node (node (lf 84628054144109948558278664) (lf 13422362691) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12550840499) (lf 123709890928845) (lf 3424547)) (node (lf 35736342749213) (lf 483375) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 7315497029) (lf 1080995317913796814)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 6936768500368374268044) (lf 1540282755513368598) (lf 2072769)) (node (node (lf 972865490711134344) (lf 13422420040) (lf 972865490711134344) (lf 972865490711134344)) (lf 103915996881045) (lf 1843297) (lf 3424565)) (node (lf 106113677910173) (lf 1728707) (lf 15638257893) (lf 3539303))) (node (node (node (lf 7379382255801213173892) (lf 94568469331996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663461) (lf 778319) (lf 811091)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 15101272265) (lf 3547567)) (node (node (lf 981886983952621714) (lf 1966159) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104749883086422042) (lf 6913024035) (lf 3506497)) (node (lf 87650737709102135901454371) (lf 125908377182341) (lf 8855486620552901755048) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 99135754527527676485877768) (lf 68726792233005)) (node (node (lf 927837191354318982) (lf 105564391079976) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747504683) (lf 5704933395) (lf 16510681304)) (node (node (lf 1677910035) (lf 138550948364346) (lf 1677910035) (lf 1677910035)) (lf 8855301943827497320592) (lf 53332555767837) (lf 3424537)) (node (lf 1302559) (lf 103915996946589) (lf 128108474179749) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 1679555) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 11543273516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068262641749675245580) (lf 117112149942421) (lf 208915598884972)) (node (node (lf 10330573015638421438472) (lf 14227767363) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 139103053717661) (lf 3375401)) (node (lf 53330676293663) (lf 11732417493144888000542) (lf 9076870068535266394310) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707747) (lf 14832771277) (lf 16175194321)) (node (node (lf 15944596496389) (lf 12080242740) (lf 15944596496389) (lf 15944596496389)) (lf 8707709974640019669132) (lf 5973385241) (lf 138554573062336)) (node (node (lf 32437539397651) (lf 125357748158536) (lf 32437539397651) (lf 32437539397651)) (lf 846776247694688404) (lf 12986944728738600517664) (lf 3359031)) (node (lf 88521223381137) (lf 55531042054213) (lf 15638257865) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 105563585773596) (lf 24740957888517) (lf 24740957888517)) (lf 57727649128457) (lf 1827023) (lf 2056439)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 11215841098488869093392) (lf 1794139) (lf 3195149)) (node (node (lf 10478164982626875818004) (lf 123159530176596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1126003273486450842) (lf 15772475619) (lf 3375433)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 7315742763) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (lf 125905424130211) (lf 8560262142083443769540) (lf 139104127639781)) (node (node (lf 5435957257) (lf 11274936360) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318601250) (lf 14295916691) (lf 8389615707)) (node (node (lf 100615582834835) (lf 12885549120) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 68725718556749) (lf 3195163)) (node (lf 253975) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 3424599))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 8412490009117514285188) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 116559775957036) (lf 1812127763) (lf 1812127763)) (lf 103915728511147) (lf 990910679573217428) (lf 16980484285)) (node (node (lf 88520954929289) (lf 15301640259) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 1826911) (lf 3522857)) (node (lf 53328528777233) (lf 12953559201) (lf 9076870068535266164902) (lf 3457381))) (node (node (node (lf 92919001325701) (lf 13892780056) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 13758931085) (lf 16175177905)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 53332287332425) (lf 3252619)) (node (node (lf 102815008792731) (lf 14227767375) (lf 102815008792731) (lf 102815008792731)) (lf 100617327796375) (lf 15101304993) (lf 3359035)) (node (lf 123705863938193) (lf 97926681115943859833552900) (lf 132506789388457) (lf 3391859))) (node (node (node (lf 95117487743109) (lf 10469629980) (lf 95117487743109) (lf 95117487743109)) (lf 10920940888539839889416) (lf 53331750395921) (lf 2056419)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 14832853147) (lf 3244303)) (node (node (lf 88521223397517) (lf 138552693194836) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 1876069) (lf 3490121)) (node (lf 1351717) (lf 1035941177349128326) (lf 15906726059) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 57729796874311) (lf 9224444023324234498218)) (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (lf 128104447402121) (lf 123709085524113) (lf 1728691)) (node (node (lf 117110136348821) (lf 12482895930) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 53332555817045) (lf 3178773)) (node (node (lf 121508719730829) (lf 126459138850916) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021045) (lf 13134550210374361710628) (lf 3293515))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 8560262142083443753096) (lf 132507057823917)) (node (node (lf 9731940489) (lf 126455112319016) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 51132995510293) (lf 16980599019)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 139103053766869) (lf 3522845)) (node (lf 14966579355) (lf 532527) (lf 13208364209916567371846) (lf 3318163))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 1679437) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130304812884139) (lf 1540282755513466950) (lf 210014909087838)) (node (node (lf 7969714099905612644488) (lf 1966275) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 169328347742228) (lf 778271) (lf 3309873)) (node (lf 53330676293649) (lf 811075) (lf 57731273269289) (lf 3424615))) (node (node (node (lf 110512261177481) (lf 16107372568) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 1695823) (lf 1007715)) (node (node (lf 83418980732527781374738436) (lf 105565330604086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941189365801) (lf 14564368585) (lf 3449251)) (node (node (lf 120409073901723) (lf 15302516836) (lf 120409073901723) (lf 120409073901723)) (lf 135252212498582) (lf 7181475939) (lf 3408193)) (node (lf 8265006124671624741008) (lf 125907571875973) (lf 16175145129) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 99135754527527676485877828) (lf 68726792478765)) (node (node (lf 1695889) (lf 98967321215016) (lf 1695889) (lf 1695889)) (lf 1044928033423917192) (lf 1728595) (lf 16577781943)) (node (node (lf 7822230218758660702340) (lf 125356808634426) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132504104607913) (lf 68725718605853) (lf 3277079)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 130307497681061) (lf 3375445))) (node (node (node (lf 11074183301) (lf 14227767303) (lf 11074183301) (lf 11074183301)) (lf 125905424130181) (lf 876611) (lf 139104127590605)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (lf 1053944578930204834) (lf 12544200349672429617172) (lf 1135045110511911098)) (node (node (lf 10330573015638421454868) (lf 13423370312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 123709890928797) (lf 3178789)) (node (lf 53328528793629) (lf 483359) (lf 13208364209366475784230) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 5167947789) (lf 1080995317913600174)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 1777753) (lf 1974497)) (node (node (lf 972865490711117960) (lf 13893173320) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366241173668) (lf 53332690051153) (lf 3473717)) (node (lf 123705863954589) (lf 1859779) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 7379454313395251101828) (lf 98966515908636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 909391) (lf 811059)) (node (node (lf 117108257235091) (lf 12214460470) (lf 117108257235091) (lf 117108257235091)) (lf 26941055115281) (lf 15101272217) (lf 3383707)) (node (node (lf 1286173) (lf 1966287) (lf 1286173) (lf 1286173)) (lf 138001260044443) (lf 15504023779) (lf 3522881)) (node (lf 11208532131) (lf 8412670172896167502018) (lf 1925227) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 119310502125705) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 745555) (lf 2056315)) (node (node (lf 2080579607) (lf 12885450816) (lf 2080579607) (lf 2080579607)) (lf 8855301943827497287824) (lf 68725987057741) (lf 3473689)) (node (lf 2214846487) (lf 139100905971885) (lf 130307497435301) (lf 3539285))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 1794253) (lf 9298240007368016167116)) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (lf 11068532859376786292772) (lf 121510599237829) (lf 208915598884956)) (node (node (lf 88520954929301) (lf 14228676692) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 139103053652125) (lf 3408169)) (node (lf 35736342732825) (lf 1581121) (lf 9076870068535266394278) (lf 3375461))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 15906513101) (lf 16175194289)) (node (node (lf 29139004497941) (lf 13893009460) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488437388) (lf 6510288969) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366241058964) (lf 12986944728738332016672) (lf 3424567)) (node (lf 106113677893785) (lf 46734143692805) (lf 15638257833) (lf 3342703))) (node (node (node (lf 9887797121270329483268) (lf 10469531676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920688686960707141640) (lf 1958095) (lf 2023651)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 6376104027) (lf 3244301)) (node (node (lf 10478164982626875817996) (lf 125358553464916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1126003273486385306) (lf 15504007331) (lf 3408201)) (node (lf 11476983971) (lf 1630279) (lf 7449960547) (lf 3359103)))) (node (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 7969930299079227113608) (lf 130307900350637)) (node (node (lf 3288604689) (lf 13892911144) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 14698569875) (lf 8389615675)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 68725718556701) (lf 3277083)) (node (lf 6375596055) (lf 9298023808193998979228) (lf 1062977070777794724) (lf 3473751))) (node (node (node (lf 1122439) (lf 1966087) (lf 1122439) (lf 1122439)) (lf 8412526037914533249156) (lf 1794243) (lf 9298240007367613317292)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (lf 97318390292621) (lf 972894631594852500) (lf 16980353213)) (node (node (lf 119307817394327) (lf 15302418532) (lf 119307817394327) (lf 119307817394327)) (lf 169328347856932) (lf 6510338139) (lf 3195179)) (node (lf 53330676293661) (lf 106115489988768) (lf 9076870067985174806694) (lf 3506533))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427555) (lf 15906611405) (lf 16175145169)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 53332287332377) (lf 3285391)) (node (node (lf 120407194837147) (lf 14228774996) (lf 120407194837147) (lf 120407194837147)) (lf 100617260679318) (lf 15101206689) (lf 3211583)) (node (lf 123708011454621) (lf 117111747322053) (lf 15638241481) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 13892812828) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929608) (lf 53331750363153) (lf 2056403)) (node (node (lf 117108257235077) (lf 105565599039546) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849705) (lf 14967070875) (lf 3260687)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187757) (lf 59930430971941) (lf 3539273)) (node (lf 29139809902627) (lf 1646665) (lf 16846282987) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x287a58ec49109952c6e2b785b49633176c2cc4a9580c22a5258bc74d068129f640e80948e9b1d3453e86b68ca315bc2b88650962b086415182cc96270a8c0fd4b11863a0d1229fc4970a7e131a587c07f03aa064a36bc7e50dae00123b9c7e10ee52c3608984ca881f103c2638b0b8f321dd23cec5550dcf1b9c3ce49cb939612aa584c69f0a361ada3c4c78908612c1e1a0874b02552c16196838306a92c0e34a8b018bca1b52555c13315560eea57fc1350e960d0257ec67909752bee23f841494df2ba453786b695f31aac1214af7897e2bd6343835495e70d4c34384be95e319ac33786b915df1ef42c24aed8cf60e141a74aeb89e217ac034842295d3144c2554ae786360cfa572c20d15c70c6c1a14ae1848a0d92563c3d5158d2b7e33884aa94471e6439a473b94461cea56ec6b915b729bc2554ab787f216aa519c30705f20252512c6b30f7b28cc3de471b89c62ada38cca250e311c563f187148ddb1bb438d46fb8df6022256cc74b02692b5e080835095ab041c1a84ad381060b52374c6e90e751e2e24080890f161f9437c4ad18d0219d405f8362959f269414047398fc61ce2566c22d069d172e2e5859a9597044c1b149a5934a1ce2564c9a50ef11e0e3c18430958f15942c14ab58d4e19f433a85b50b761b2455a4ac589e21a52561c24504f12b0626f81c5025d2abe0618aae957f161c33684ac9577137455d4abd87aa27a255dc3d5095d2ade0dc8ab69573138455bc05502692ad6170864e9567173c2cd413d827a0a2a3d2c25506c11e163d286df88621b7c3c24ab181060b5a158c2df03ee0ac2557c1a502d92ab63d987189557269438a4aa98d72199c2c24aa7863a27024e3ca93045e271a552c32b06c9271e147859b0b3a116c01483f083a7074c4e34aa38b0a199c35a4a9f8d120dec24d8a9e95430dcc1b886ad153f06940b54a9d849e171c13e49ab838a26ac35a4a9b81be0d1a3ccc7f90f31090e1998374847708ec0058242953313f40b54a9786fa28423b0c6ff0fa61d8254ac22f051d1c1e00280e70dae1f943834a93845e0fb42ce4a918c9215d42da4a8f823e0252546c1fd067d2a2e4da8a808fef1fdc3fc874895130bfc04a4a8781fe12fa542c31d067d2a0e3f386d895031a6435a4a7f863a0d144da86b494fb1f8c3f74a7b8922132253cc0df09c20d0433884ac94ef15942d44a758cce19ac2c389a1067d29ce33a869494e30b8416e829094df1fbc3c9c7e30f2507960d181e494db04041aa4a6b8cd61ada534ca65012a299e0ae837494cb0a7c1b94a6387c61662530c1611411297e2b9859a8e4b1e0421846eb8dd61c9252ec4e70d29296e195835094b30a8c1bc4a378666057451b42f783420dd215ac2f701290a7615a82b90bea0a7252bc683097929562a0855694a70a440f7829294a317ac5254a4f84b20252526c9cb0959292e346869494930c141148292948f15bc2cc4a41843e2902390c7ed0e4129161dd8a13068d290e182829294830e5c1a74a3f8d32184c35a49a7934e16aa51ec69f0d6d28ee4d3858694731a2c1fe455f8cee166a0f2c55f03c928de1b1867506e928d63d585568e870ae43a186b494671f643f84a3187c61672517c255066a0d92516c3c90796108a515c9a10b0d28a612c8a2786be19ec1b34a258f661fca511c6e90e9d2886238847308491c9e37687268e871fc43ec8742943f0bf404a47b98fda1ee2120c293052207bc1204a1d84360d3a50dc32f069d286624d84bc88a71094211845307e91b9e37387ac94171a0c2b98a0b097d27a624884ac8e3b1f9c38e479193d21e4250bc33101da0d4250aca1506020c144944a1591660c3c4624a1383ba1d9a39fc7e70e7d26b64d6872094230cb41a74937926e0062507c8d3045a2552506c83112be0252505c0ef0031282624e80c68f771f8c3dd49039206207400c4a078d9a238a502c5e3045a0a3a398c7d30e61280e4ef87a894031a142ce49ff8ae616724fec5790d1127ee04484310df61f9c3c049f9888614ea4fbc67b06a527d61e884be93e71a0c258859c93e314bc25e49ab93560eea4f7c76d0f631ecc3d845958d26165425f49ed89d61a524f5c5550fd71fac4f4c7ed0f55279e19880f506a11f1e3f187c693cb0fb4260475b8dda1d6a4f1c5e10b35278628a81bf0aa9277e3fc87f693bb1f1c3f187fc93b70cac1b149d9893a1a22377c5410dde1e6426449d78a8215523abc7fd0fc61d5a4eac32b13a7096c1b049d18ffa273e3f1879c939b126c34447538dda1d4a3a5c74b0fda1c4a4e5c7950ea1272628f86b6938f078c04a47db8fb619ca378c08900ae1be43f286f0938b041c1aa470380fe0b5a372c0890dca1c0a4e1c51b0aa92706103833e937f075403f80b4937b084c19f49bb83ee09a24dcc5d90c4e166a4dbc20d067d26d64cb87ee8f2b1bac3ca49b3863a0d024d8c491095526be16b82d303e20ac24d6c7ed0ecd26ae3b389a98fda1faa4d3c7b70f871fe43e147558ff21d522bdc1f50af526963f1876882a705e40ba807502aa054c36ec00501121b643f386fa8db7001436e86da934716144d0c74f133f1f643de499d86360d023b7c6ed0edd266e3f687909333001421886db0fc21e0a4cbc6e70e99265634f86b483bb1fb43a541cf83ba073c04a444188820062285c50b0a7e15524c9c3e30975) (q (ReplayFast.packedGroup 6 0x1cba314c62f0c512f06315863516c518be311862f16c725bc00b800d002a0062314c98912ce18a400b800d16c518c63158630977f231431188c0977b0ecc1d886fa977723443c14bb9840216125dbc31f0642082c5dac6db17192ece01c803702652ec62258449095d18c63188988975f1ec42ab4bad879a0f3c3444bab88d211b42ab4ba981e200625d3c46f08da1b1a5d2c2010ad212943ed4787913e1e1a5d1c6c911511e1e0068017002a1e1a5d0c6a50fb52e7e2768b68973b0d440f7802f01e21f8258cc5410d8d0f861f08b188e5f00343974b9b8d9225ea5ccc24502260da25afc91f16bd2e5e48985e512092d360068b4c9657081c595473b8e760a025cac1150db52e4e1fb86410b692e46395874e971f081c5224b8d874e0ea4370426d84da0eea5c5c5650b8a16125c3c73d0dda2e1a5b0c8d716c12e261048584970f0cac140827f03fa09141a983650192044c0984b85817e048a5c1c1c5036e220a5c0c8f1002e003400a87dc96ff269413c4b7d8f321c425bdc1ef04cd2de607887d896ef15bc2e6859a96eb0cac1a74b738b6a16ec170864e96e3034c072899896df14f44e8c6c713a2131a5b6c3d50b0d2dae28385110f112da62ea869496cf093c5b2c5650b552afe2e483d5157d0ae602781c3026901c6177807105712d8e00a87a096c3005c00a800d0f912d7e00b8015001a1f625aec0df06812d6e10f834e96b31c1438b4b57866203c41a84b558e0a104a5a9c6c912252d465938554969f1b244444b4d802e00543d3472f802e1cba5a5cb4912561b444c84b498d9a2d1e3648928968b13444304b4394d221a2596c5cd0ade29fe2ce859b08b60fc2534c6c910cd28b60d280c3024926ee1c4807f0599252e33f84bc8e070e2438142f986fe251c1df82f91466047c1af494786020efa4a1c3ed006618dc16b435f86660d7c1b186750d1e0dcc1518266927f0a8c59c801692770cec5968014926f0cec594853302c20054355837492671ab4281492f8ae21a2248cc33b067210fa475c2c9058a00d2468c31f06421b6a45bc879166e0b4c44cc45d098121e622f845b09810c1e1bf82f9060e210242bc33b1411210604a883d82ba0dc2418c67f097d20a634384c08b7316e433b85bc82d305a421f472f802a1fb236bc3c90981085e36b86db0e5e1e0c3088216904b0b4c166861b0c4e005c006823e9023247c153800d123e0a8c15380150fb1202e34789d4900f0e2451647f98d3e29fa00cc84100311f8e41a87e28fc321143f047df900e1f7a3eec8190fb91f6641087d88f9320543e447ed906224da3d9c83d0f651e9e40587a68f4320e43d04787901e1e1a3bec8110ef91dc64148770888b20b422243cb808a0f2a3f3c47313751526021854887fb11cc1fe43fb88e60fea3b1c82d0ec511164128444802f005c222400d801a111200ac015088900664a380188fc724ec00c47e1929600623efc85700311f7647580188fb3246400c47c991a200623d9c94300311e9e43c80188f4324fc00c4787913200623bec8b700311dc649780188ec724cc00c443f887e00621e5c3cb00310f361e68018886b10d400c43c9879200621e7c3cf00311b8e3b186e28de71d8c37944318f4e10c2044c7a7011100163d380048e1b1f8438647098fc21c22392c7e70e491b663f386d88deb1f9c37a473d8ee21cf23a2c7710e891bf63f186fc8ef31f8c3bc47018fda1c023bdc7b30f411cb63d9877c814b1f64052472b8fb21f22382c7d90ef507b63fc81ec8ce71f7c33947018fba19ca218c787086107b639581ec8dfb1cb40f640a58e0a0292044c70101111b8637e8088800b1b8400246e38dc60012200c4d70801271e00689c6945b0ccc534478188de1e02505c3cf1415114e51684528de300dc3784a6589aa2d0a524c33314c9079605881e4948317745244a0580d22812129c03b04a5094601d8250823700e408d448188d21202323c46f0c8d0f761e083dc80af00dc02b465188ee19424edc68d13b528e61978a4093770f2c51c43f187920fc2037c03f00dd01ae01f806a80db00fc036448b88e2122a246c4710919048e0208122824b0104092454985be26ea133c04304cd0996021826484d3010c134447588ea1522250c3cd09410fbe1e483ee87e70f241f9464d88ee1932327c4770c9d15ee1e7857a8a9711d42a543fd87960ff21fdc3cb07f52d0e248811909910dde1bb808895070014541870a8fa7147c3e94b4186420c7c10586da8dff1bfc1da46d98db2001259fc2a5059d1d763fc875c967b249410688948fb71fe43ed42fb86160bec04a4b3b85460dca59cc6ab06e51f461e884a88f0310c432387810fce1f4256fcadf06812cde22f846105a52cd64da834695b72b6c35b4a7d94fa0254199804100860d7a53ec90914f92cce341867f0c0d2cc6199838916592cbe1998b2d8d560a9c1b94b17841a26223f2c6270b3d1ca62a3854513f51be625284a88803154c20084c6839302240e486f90fca1ca23e9c0e3162d1d8634c86b68dff1d8404443778fa61bfa1b8c3770d020dc2595c20d11812ca627d84fd06e92c9e2a0890c964b1a6418d8b1687eb0f241fa44a58cda12942c34add89222b72527c36306c2047c527474d8d321d32377c6ef0fd1115622c845508392c8e08983669643084c10388a4963f0c6c4e04a1f861a) (ReplayFast.packedGroup 6 0x45c23f85f1074e27ea627cc4310a2071462e86ed026a04bc206811313b6313c4654c358d321f343e287c70ede1bb44d487fd077604d454086c7074e0ea404d87ce979b0fe42d585ad0cda15ac32284c7186a1e8c08b86ed179a27ea639c5eb14b92e5e5a98b9712292ffe0e289d696472c8c63c4b41868e2d041a04a6f8922144c5374b238a822d4c48a854d1886214462e881b1202241c1db81c50daa2ffc59181350a2601544858905188317942738a4a97ff1a6438887130e2a277c4d487690d8e2c2e54085f117cd240e5858412903b2d4c48a8903103a242c5cbc51316a3244c591c54d1886214462e8b53122a1b4447f8b27038a1a644f5c9eb0d6d240e63c8b9716a624546208911188621440e285c117fe224c62e868d10362404483805507f2240c3bf87a30fea105429f847f08f6244c2ec890f15020e9c1d4860b13f5240e3768b23026520765ff88930a9a310c4288c5d0d1a207434a84e7120a0fec02a8c7d0d0a0c641958337066a16ec46589031222171c1fc8c7311fe071457f80c9190620a42828b5099070f441f68413121e1dfc61b8c7f8ea60cfa61ec5750c9d2ffe2a68c4310a231743468b53122a30f434a89130da223fc0e28c7f11962ffc4858b510a0a320c4818c89866e0d82481c90306c1320e6418c8510520d825a8cb53122a1a645a88c878fd61ada642c025005e0a3a641c02900660a3a5ffc49101be2ba43cb83610ea62ffa640c1b9138531fe1958c7d8d1a0d822dec5d70b7930fe61f890c98f7182c5404c4b98961eaa621cc3f188531e647f8c738da2244a621cb53122a310c275890b09e2241462e8c7298ef02e408d4c7587f21052639c491121a144c59386990d6e1fa43f787f30f321e4c634c7b1080212a2621c68d0d2a31a46214c718d661fac2a94c6998d2244a373c6e7098d31a634686950b8224340938c5d06b22d4c48a881b1202241c2f285e70bb22c9c4828893121e1a641fc84950aca242c63885ab18d2141428d8c7310e6123c07d84c709860f441374c6987f21a6435b87e90f3231a42664c738a0a146c25e80fb10e531c63e287cb13521dec540853f099a131c30586110f06067424c8c6f8e1a046a62ec68d099e244c367890d0d2a179462e4c6d8ba21a52635c54d0da9240e19a890298d3044c12788e518cf09145134c658bbe13b434a4c638a361d8261bc1fd041a232c61b8bf693ff17644ff4c2d985a1332630c5650fe1317e608890e93df27bc2ab4c5196ee31442cc4c5d89ae2412570c3d10b311e463c884a88d470c6457046a18d421a8a62dc491098d31663e1877498af044c0a646a38d4627ea62ac5750d11314e07f84bf0052052a5c5c3e5150d2dc61068b8a8a23141c2888b7098a300cc1f8426f8b8615941374c4f8aae1ea43da87990ea6131c3388340989b0c6c4db4c4b933612aa137c79b0f3e1ee4382872b0b0e104c13785aa9893169c3e587c70ef61ff426386691631311e28a8c45892212ac263899b0f35310e4888c418ba2244a61fc6cf12252b0e3748ac2987b179c4894c3b8fb61d2261cc3ed005e167a61bc0f50212240a61ac4c916fa04ba619c32f0f4930c60dc812e985f166c2cf867709721a52616c77b0f9530ae19586bf06a11ebe38287ae934b269413f4c2586a62bcc198832f184930a63e185aa984f15bc2dd4acf959e0eea5a8c90d099e2d42612c3ed0791308e1bd8373070205aa610c5eb0d292a2616f8a8896770ce459d4c1f867605841ba4a8983ee0ab2188c31115113076112832d07060d3a60dc1dd133629e237ac33306c501de0ba8179033601dc37a86fa983314540dc84df13ae145406c87ab13362fd23acc72b0eb1305e41884591295012602480d502692a3e1b0836304c62a3a60ac49709322662609c335066e0f22192c117022a1b72191c323064a1b62608c3e30b3a303e34184be981b137c3ce8a6498170e444394bff86322d725d2c7150f592e4e195839506a22dd410f8be48fe3301c30986e3933e1fc435a44dd8f32277c2638b930d8d1296119839516e9125626e85130d6e1fbc3dd87930fd20f542e48abb17fe124c25486110c1619c424a84a50f122e9410786e2981326d451e4c078c262e22602c39106a1300e34585bb0b6a3006170826497ff0f542e485830cda12a255cc0d9036e2ae2249c4930a1a2fb435b4bfd8bbe13b45254bf389aa144c35987e90fde1fcc3cc87930f622fca5fdc87102061f725fcc1030ee127a626a89e897ef0cac1a94b79872a2de25fac4d513612fce28984910a822ba426481290aa92fc628986b30fde1e4c3dd8bf096f30cac5ba8351005e087c5bc4bf186562dd41a881fd019216143368ae897530cac5ba83510462087c5d44bef89be2ba25f6c7ef0f2612a25ebc96117ad2fae17689aa97d312542564be797aa2f7a5f2c10301e21fb2129c25304f92f8e33685aa97c31e0c2b486da97bf0e9c5eec3a913f52f6e347857704c216da3e7c5f113f5185e30b84310f9d2f6641f894513f52f5e419893913f52f5617981c107751e164418395117d148e3c2852297a70cac52d834f046e08cc111877d01e221b25e8c3310fb92f3e1e283c109512ee62b48bb8979b014409a4bcb83821b825e4cb9902652f1e2b983ce978b020c2324b99973209fa5e1c6410c0d1cbe4b98017001a00543f0462f92be))) (q (ReplayFast.packedGroup 6 0x15cc4ff859b0c4a0fc25b2c5c316c934560e28cc893b327645d64d1384562fdc012829296db170c2b28b6c9a2327ec687c47f0aad34361c4816103212ade2e18565156d342e63d8b229a13179c345822d16ee15bc32983fb0b690bfe149828f05fe197452f8268940300940148a0106a526661e983d91331341e34c86c68f43221408187a08ce7132c3bd86729a0b1dec3df4d0387f2046461685a69a03127467f868706a533fe10d822b079933d654983ed19ea15c467ec5330a52003267dc4bf097a11641f943318082010c1b240f1866203c41a94cf98b8615941ea87930f762aec2c380c903fa0d4a67bc28d004e0a423d2c3350f4933d654981050d061302679c49d017e130266bc4dd124d32c64718af98d922382061c0c319610c36199838106c60d8412c825519ae0c0418680951082069457c82ac99e31b244344c4b837e14546254cef892233aa50ec32f143933860818ce099db0e141a84ceb81b2147c56d4ce987a227a2673c38719cb0e8408b47a18f4203c44424ce38d520cb41c3837499c308ac1ab4cdf930a3376364898294df13445378bf699b7199421083f588b60fd266ccb9b12f9335e1c08c7d077d33564c686d1124d0b8e1df82e318f9334e3ec86d10031334625e84bb01ea0f22667c7ef147d33363698ccb8d9e24a2664c54113d5331e3cc8a7a998b1a642a08cba9897312c2aa4cc394a609a2537c0c914dd330649186d1130532fe4908cbd8da225ea096c719025932ee28d81b913d532e63678922968b2d1426a84d912e92d165a2885e973f10cc2388473173e107265bc6cf10cd32d62f58069052532ce0e28c9a996306940914caf81f613a42614cab81b6012c09a4c3d80de05325fac149004a05325cfc02907e92ad628f8bf487970cd41e54a718b7616e432b8c3c93ab0024009823e882f0a34055828e87ef096c2eb8695099e27546558ab506c2289c3428319066a0ccc02085bb0796045c1fb83fb082e13c46398b9f051e0a44538812303fa089c32b808b062a1b34657884711062204437888b0a82037c2898c44995f260c4708cad068a1d444cb87950fde2c244be8515136132b607180d710bd16ce2d98ca0956b096c2eb8ab50b6d32ae12d8c8899531504653c1bf194b1a64651c51b13d5328612d8c9f8bae2d362dd8ab58d0a0d8220bc41707f521fe43f8b4c8c031b043498ab4818b0ccc345856f0b9a16ec5b985b504c21aac2fc86010d122ddc2cc837b018a327601983cc8f971a2c2eb86948f8f1f1c3fe87cb0ef6131c33486c698930fe426b85411892199c33689d099370154271813499331aa4356872e9437088c50d4be1915e081c4484b3f8c362cfa4e2c39513890d0e1068321019a0d0a1b3c56717c10bf618682fd012a047c1b34c9795de28fa593c50f164d1b8e1a3833f01a20384335831f14d61b6c35a850f0a421b8a64ac2130c260cfc33586b4951f1a3c5474c93823e0532648c14f0346052a515c4bd097603241e88a2b068d323e0688340991b0cfc33785869917081436d4c7d83b631f2641c305156131f60e6809488c306340c48461010931e604e80990aad2f8e5f184c698eb1a6c30786b498bf07141dd4c5d8a26137c37e4c4f8a2e310e32189fa8497170c63a42478496091c36e4c3f8f32133208bc11718f11d662e3811909b60fe461b84cb0ce219b41ad87590b5530de3d1879f0eb61cac1ad866f0b55045e08b83a511c930d60e284df0a261552614c68b173d033e06780dd0db1301628689fa95eb041c57a89f097cf03ec26149118d3a14fc48886b6979b178434a4b9783ae2d4e07d814896a319e425f4b278d3a1ada591c6b70d6a114428487829617172410683d514ea125256cc1ab077d293634585cd0d29277617981c70775272e3f4866d185124464d4879a8dcf1b9c2a9490f8192241e0fe8bf6920b190458c490181ae06dc458cad9068d21ce1a3833f103b036c468481b8df61b8436c88d1019a0d0237ec0df0dfa1fd43f787530f262b7a37ec0df14d61adc5ae866913951b8e30587828bef23443ed45f58a0a1d822bfc7bb0fde2a02252c20d0b1629d43714117822e30fa13fca4d068d045e08b8c7884ef0cac602411796462074122854d1886214462e868d16a6245440d8901120e07145a885050a12144c08b890b01922c9c34c82771126096c6398911120a0fe413f8bdf0c8615ac58c89dd0b5d09fe23f80510aae1ea43d687990ef2131c208848f07a2130213bc9130a9a2c9c5918b53122a2d4428481170192144c485851b10e6310c42881c5103a091462e881b1202241c5858557094a2f9c3b3876913521ce454083a7075227ec179847f013a241413b827f09ce17940fe857f18bd129623c8b53122a1a6448982451036241c2528a8113561fa43f782e505d60bcc17689df0f7622c458c83a90c82190c2fb86e512221e3413085d109021994313890f0b9230dc2c244a596a6245434c881b1202241c2f8860f0c1617cc2fa8b191162243c40187fd094a1dbc4658bd5019a036c5c686db11a207fc37e4b0b8d321ea43da87ab13be1dbc4d48b0b16312c8e5a989150a2e2d4208bc81d048a1534621885118ba1a345a98915103624044838b231126096c4888b97121631cc48283f912261b4447f8b27038a1a6461a8bcd189e1e8c3da87f5100613342ab8a810d8e) (q (ReplayFast.packedGroup 6 0x7ec16d831684bf20941c48011001624641518b150c3e262431085bf04be20942db860911f62a2c6264af195e212945518c4d068e129c4794aa38e9e265c4cf87ef154516de3458b1505460e2416a81ef0b6d2096589833d162a0a8c008800b12320e246b2882484bf097c58985bf162f22543a5c3a5112116fe19c868f1a6d097e36986210d32097c00888410016004c1518389162a0c1c166821f1232188435885bf0326043c17c80c91626209430f82d30c1223ec4c4897b11c222a44c185131a822b922dfcb370a71097e1c4801100162464151830716262c54166821f104a187c42082d30c12097c19c86210356077c0eb8b3b06e219d434b80c306d223842df886717e625ea2dfcb4512fe228c4ba88f510c2037c08c8ae50e9604ba2dbc38905462c5416985b7162e0a8c0fa85bf05a52f6e3dd85848b7f16fc59782dc8b7f16fc5ed4b1785462c541c482d300220c1c21385b783ea174432b85b68c432c541518011001624641c48b170c420b4c6b2c83d05f531de3468c268b7f16fc2ea83fa962f2c5c4c842dd85ba193a5e7cbcf01a61b62310c6211a592c5e3548d6095072a0c63b4b158022002c48c8389010624fa589c25716250c0e17d88a8856b004458a8303056922de4548b1711c1210639d833905460e242738d631081109e6af8928883f109c20f85d507f9187e110861f05a91cee19c82a3071222dc275873b1ac719fc1b94af18d761fd43a9833f06362bc447b4d6186720a8c1c48372916f0ce44e282a30022002c48c8389127e0dc4041815d116e0bec58a8824916f0e24008800b123224fc59d83391ac20a8c1b880c30cfe057445b892906c6357e1d288fa916f28cc45b817b077d187e30f8d5e8c4318d431080169ac319e43488840904b0b4c3168824938b087c4e24d5f8c66005a420c011001624641c4873b108224fa6aec8f7074a249260bc8a9131217144c641818976060425f473b85460044005891907122cec49f8371182e14cc041815d019203ec08384bb08b60fa456982d303fa086417282fb11521cec6adc9890b92256239dc86711c2256402a873b068d26ee1a38a45132e06d40e381c50fde2154402885b10c60e9c69e484187be14cc25d425f83de07dc12f89bb108135661f28105097d355e06b81b71489355627883fa95f7014c57d4085831a0644054808494d707744d48a6b0681354e196835093f310e44fc4d5187760d1c19f82f3171a296607088d092330e240b286ad123229624c9c4e71325353e36888fa999f265c6674d4d95160d1a6a5c08105ad2f461978bd085b30b643634d498386013c09942cf83fa186c1674d478d0a181a6a2c6190b35350e2998529170135064da86b89a7f1ab4656c16506e9242e2fe8b388497135c2a0860b13f6014423f85570f521eb44ef87791632092c3c0469d874a23da03ec93512ba20bc106807d074734ec3b383a707522f543708d3d0fea06563a9887280fb08342be826b038a049c49a895d105e19ac34b869f0d361a7419f890b0ea2265c37587690fde317c5ea82e505d60bb44bd88bd00fa27ec30885170d7501f619e81950746066c4798333195a22041c48b3106e60dd40b2862f00fa18b4558407d8546275403e87ec995b146c656817480fb0a7c50682a70c5e121403e4d3d8d3231ec54086b70c2214244fd4d3b83ba26a41a3833f103a342a69cc51f0922134c56d46af975a110421f86ae9a6f09841b04ced81f233b269ac5e514b934ce10581ff0db534c631286190e5d34be1d288fc99c32d5c50e8ce10fc12c4e19c857704322c4a67ec4bd19fa33ea5c8c5c50aca093c5728b910b5534b6316861b0e5d34ae0b281909a530a9c30d86490c0d24ce0b289329a071a0c2cc4cc1981e166264cca6307c613a460744178d16105a4a1c3eb12852d660288b5887ef1a3c1fb463f88e611dc2dc44018a261a6435b87e913be2c642688799092215043f7879309521fcc3d8840105b229ec0ce846f007215542a980a108921e2a31cc639087218fa17fc5dd05fd250e016894296b3138c5ac49998782266260ac4db1a0529c63478a70848f00ec123432580720c92394c46d0e512f661e28c14952b25b45ec48418702210249fc339127d271e54a89c6990718b46414ba9872a2ea2249c69d09252b1e2e18ac6973f2e7c51045cb8ade172a2dec68b0b790f8631283e097cb33346604bc1820e2f925dfc621178118c63188bbe8fcf1aac64c4045808a1f9a1fec04507f91efe0fb82668e5b134c1fc84910aca170c1ea85870f6e1efc3cc872d0f2a132c20984ad0226011c064814a94ff19dc53f4d2781fa08ac1a94d2589d634925acc47f038610545ac81329a4b0024346867901fe01746298c910249348e33b85df146127d606489f49a430a9c1bc4d1f803a1c1a0f2c069029e10940f2814a9863046426c8c308eb3093c3ac4d1d8c121aea68dc9b50d7534660458063024a0532628c3d9042a161a161c5130df90aee2b285c30b0901f603e80090066009c16182bb058a0dd405a846502fe05aa2e7c25b0d1e173a613c33306c12a562f18a94816302c423245cf8b9e309a20bc56f0b6a2dcc21c85f918a10fee02283fa851f105c036828e9a2f0ccc12c83609a13002c0128c8500620a4c2ce82db0ade09a2500c5e7045a342417f8a010bce01b4046841704d2) (ReplayFast.packedGroup 6 0x1544d28c5e85ff1a64346808f12de17943678a5d173e2b144b1895f099e21742898d148127023c4b3889f12d617142b286990fe222ec34c868d113e023c4b3896f126220ac23386cf12c612544af82ff0af5023e047806d12de11c423b85d90cca024c36885b706260acc44f86c912e61a6448f86cf12c60b942bf896b0afa24c423383a511e21a3434a84cf0802257c52e84eb129e21742a085c7038a26ac62489eb08a217c428486168b6f25bc23b847100da1764368891f0d9225cc332830511761b3c4b182e50802257c2db85410d3224c441584670d2a31cc26784eb129e21740e28c5f135627ac1d383a90eda183c30a85090f6234422dbc96f0da2247c34684a6883f096c20f4597865a33b2239c38706a1115e1138d4a888f089c01582d687eb314438343039a662c8a13bc10704ed09962a08ad90aa901b6036860912de10ec21e826512ce18a43138d31060623c41d2835f8da2247a181c8bb0d321b4448f82ed0d9e258c181833307ea0d7a210c40112bd0fd621d843d08662a044d587f510ba1dbc67683bb037e21fa1afc2ed126220ac23388d7040e2a043a187f50ede1d4c1d383bb067e0d1c1d481c7063e0c8401086dc86070fd448f426592de10f4219857d04ca1b2431e42658afa01b4135860912de20b4239843b0126023c2388477177e34b4223869908ae25ac2e8868b0b6a18fc2b186850aee099432e86cf12c60c0c2108a4b0b2e08c41a885c9079e0d7c4a780f519b510860fe857d04d611cc238823f1502009c01987ef08421eec4a785c90b09165e342882d16ea292c11883510d9e133c1e7896301ea2fc44af44578c1217142b284570cf61a34478824f0b6e165c4a7875907f221742d587c50f722dc415d88d703fa29b22cbc26b08e611c42f284e70b2e107451083d1008e160c3e0873d0ba62b5c46b45d3841a09f22dbc57d0c12257c2e985b7129d174e2b283f9134e2b1a2dbc5e50d222e7a22bc5c50d3209ac18b88d70da2247c22b894f0bca2b14367885d12c607142cb895f09be2fc428988f10a8230322cbc473011e11c4273841d14420f9403544578da2247c18b88d70b421a642be845712be129c2bdc82d087a2dd419585970af608c410f89e7079a1a2222bc4570a26289456345978d022dd4118821f06a22b443b14447887634b4304844708af1b3c4b14447926220ac233843b087a10cc54087f50ede1d4c368891f05fe235c1068a85022e0e2443f81bf1aa10bfe1c183f480db18244b7843b113e01b43138bbf1a5a259c36786d112c6247c17f8a810fd21f0c12283a511e2096c346896b083310044af8c73156e253a1fac3a112110bfe18285e70da2247c253868d051a33dc10c8c890ec501b6036889e84d30bc44fd406d87ea25bc03681438d9225ca036c6d1123e10f421986b10c7a179c2bf882d0126111c46b822d08ae09a4005832f13fe0d4c0a182ff045a023c36789630802257c691810100d9050e1168bcd05fe12e420c8143140115fe23984770d162c6a22bc22d0bce095432e86cf0526344c4b184570ec5111e21e84330d6218f42f386091502197436787f512c61bb422382930afe0e9447882550ec60174014885d0b3a0714342868d008e2f342678acb026515fe22b84a7874a23c222bc009011e1a345e6840112be34d4275806c888f182454087f50ea61fa43cc847308e207f40f78283045e165c5738763084223c44a7825b0d1a0cdc4b58bcd099e15041fc8acb09990fd6304896f087a10cc22389730c7a115c1fa81fd043a08b4117876311ae2a043fa875315ce322447843f5887a10cc31e85dd07e9115e32e86790cee1774239808f08e21b3c3488963138e0a441468401043a165c4af8763083a12fc077806c888f1b244b7441f8ba618fa1fac65d05190d7e0a1802500d50c0e34c8473012611c444f826516ea235c10686b50fde1eec2c285890b920f444a7841d09ce13c44af8bf310b90b8e2b9821d13c50ad652e83fa84bf13b41fd41fb8132097c2bf85b70c5a23841c4833916b502661c48303084e0262057c19d025d0266310838905460c0c0088b150afe20f449f84390c9a0b8c5898b3b0d2e19d400589190c3e0ad42238841067202bc04c845f15e20b52057c01105460e240058919162a187c181883d056a15fc49f8b13108210e432682e3167619f419c801303fa0b540fd83f508be115c04680ab015e064c087835f027629cc20f85ec81330b9460b88a9125207a44b6883f128a26244bd88e1074e0ea42538099148a0eec56780c9003a034c3b381930db626a40ec8d0b130502660d5819301920d1c3a7899715461ba43f7860b05021adc04c8c04894f002c009810f094e06ac0c944a79252238452283bb0ece07743dc89a9067e1adc3378b370b0e129c4bd4b3792ee037c4314b1387120a8c58a8303167619d419c82cd15e307bc1b0493f85f618b41694427843e2dd2181c57f08720e2400882a3162a0c0c18382d30c5a1934171c2a307122c540088307059a07bc1714303884e15fc1c4801105462c541b8815d056a0c0c169862d1151109e1518389002224fc1b8815d05f6109a49fc26b0afe188442083890022002c48c82a3162a187c16982cd0c1218b40fe821f182e262457888e0904b1d644ac45bf8eb2246a2bfc3890022002c48c893e862f15fc5b841fb859a)))) (q (q (ReplayFast.packedGroup 6 0xee44a98cdd130a1a644c185d114fa2f3c4d788be87730ee434c87290802315445e89af87123392394c40111410ee634783b919ca195e199838d071202ec46343b9974622aa11acd5509e21a3c1dc88db1146254c4918cdd130a1a644c185d114fa2f3c45f82350d0a0cdc19985b50fc6192432b86530c9602044d742358d1e35542e88a7d0d3213ac4ba84f112a620cc49c85a1099e0cc4255823512fe08342e483d5094a124c305861107e2312c1d3836306c21ca408f8263012e0252625c2d90f021b1a1f8c8030ff61d4c3dc8c8c846b17443138b77148e08d43f180eb07e12f3e2e888a311b60acc5f3897f0ade312a1dcc4eb07722a3e46c840119610ee627583b90d4f24845a38539880224aa295c4910ff620044cd877b18d1105e2e68416877313ac1dc88a11746100445543b987723392255c13f06c50ee63478333066213ac27884cf0a722a341dc818908131b2446241898d520ccc3478053100e06240758a8e831301fc0ea80530d522c3c0c4852b0a6e05842508bad0d4e00321dcc95b118e014c3478bf119121f84040801b12fa12444b888430a820ccc19884cf074e0ea41b183610226047c09f824504c629ec0c980950f461e6c3cc8505012e1cf44cd87a90aaa1bec25584a9179e154c1dc81ff081209e25f8c0eb01ee1f82546c3330d1e0acc54680bb8a822524421897112fa02ec3b28799159629ea05dc2ed0a820eec0e383630176044c6634a8d8d520ccc3478c1f12e60d841b9816517e22a2229cc4eb1aaa13c434c840118aa22f40298539141b03ac07b87ec8a73014c2758401105e24d44ae86990d620ccc3478c890fda006c040836306c2047c09f814104c628340c980970a0a2ca45c686b70a7223443fa84590ea62a3401a4c89866631f608e836298ab254434782b317ce25dc2b785cd082e29f4625c5b50ca62ddc52380330471309e0df82ed040e0eec52287670eda03840ee87b11382155c468847f171930162488b3697e7126c4994bf189421a9a05dc2070e9202ec4e04be7840e17245c74bb5866604745304b8f8fe2184c337894e809b01344684adb85da2e3a072c0e30d321f4c3388ada81770d1c05d831f01ca2ed25eec68f04c60da25dfc353045633ea5cfca4b0ba21b525c0c5290a662d82353c6a718a929f62bb8a7c966f038c6254ad9801a005c56c47d18a0a1f423b1c4450ec52a1e1f68a869637096c17e4b1584b60bf41484aef95de1ad21f8c3f1010611640c94b1383c2074404a4b0b805233ea56cc0150fbd2b5e1f687d895a314d45f34a8f81ee2eb253ec2610b7529b6117807b006929664978966949f134426b8950946703dc510c059029d01960328094943f26a43b04a01961e201a498c9310fe9278e556812e934f14ac29b8b80861b0c340218c2687971a1412d85bb19ee0f2a4d1c2590129264e2998529002902a60c68191034602a40f34973871a0dd21e5c337079525be00a800d002e1f8a4b5c3c90b39259e1f683e912c7111400a80170791257e1f486330b3d1f1629987c4929f2a8c19f493f820a130249dc0410086289a49bc19d0265140e0898c6682c7058c28149318ea6270248fcb211656223248ccc7b13f507ee1f18d031325014e02981fa8133014c04c490980a633f2478c053143d1cee029873a8c43014c310484180a6210217ec05305f90c36029830c91af014c67a460180a6180245dc05318f9227e0298a8e8623014c188400d80a6003200ac053002921fe029893690bb014c519430780a60c1a00bc053002d0be602982f8907b014c527482d80a629f217dc05305f5074e02981d2900f014c403409580a602520e7c053039d20ae4d1833e8f8b04141f584c28ec7014c597893b001a2eb23a6c3d109851d0e63d8205042d1b7606f8ac08d030094261464d897600c425e463f815a02cc148463d8e9a0cfa318c5750d5634a230fc5d514b91856374827c8c1f010c2dd45dd8d9217544ac45b78ec214144c9457f8c62231c31389908af7155422585568a8b1aa436045278a4e14c64be888b0a6614a4397452799b214d4293853110fd129e2f3898c88ef175c34589ec87330e6420f4471840a206a125c22b0495119e1fc84c6887b0e5420f443b83ae0efa219c54114f5108652c8346883f03e452d4419820213ac4f68c250b2a0d7e1118237062712741e642ff89aa33ba125c0fd06ad050e39486c6811f1514263405392de014c1af406d8aca1a643f84053811e259c036896f08e211dc02985e70cca0c1436486cf117625cc4b18a3f074a0e843f488f1022e1f0c346841f066625ac1b082450831014e4b780530285024e1ea84910a820fe413784c680a7129c44f868d0d32024c46b896f0d9e258c029894f0bca2974210405392de1b3c4b1808f12ce0834498882b08ce1724585895f0a82135c125885d09d61a542e8896b07f231243218645062610cc56789eb00a60bfa219c541126220ac233843b087a10cc0d581c7037e06d443f8d3d01f61fa40a48799092b044c26643138a820bcc17f83b913d50bfe498882b08ce142428b8bdc8497135c2a085c9041a24c4415846700aa071456789eb074e0ea417985090a2e2e341258aa310e5024e34c868d113e023c4b3806d12de24c4415846708e211dc17f894f0b92024c2e8863f0cca091417286cf12c612544af89ed10ba) (q (ReplayFast.packedGroup 6 0x45c1998d17012a1e941b08245188e10043e88491156e316c00c807b13211f464ac86c912b501ee4c4838d00f629b43e8819298b70c4414986c90fc208bc4c54c478b8217842f389890aca16ac1fc8958944713ac278868d017608d42678a2f14462334493891b124215041fc85f510ea072c02e8b6b0fb117d60718c46839705142fa81ca96d70cdc1b14ae191a62364437854116d526be46f8979135e221a511cce513471a3437a470b86220a4a350c0ed01fa1f8a334c0f701d61f8a28cc21b04561f621bbc21b04561fb20bbc7990f86131c3368c670b55046e1fc8541099a273c3fe81bf0a820fe435084cc80e715041fc807310021dec3d883a9099a131c62d8c6e80e706fc2a083f91346133429f84c70cd212641d483a71632046c321870b0e1e1c74392837702b21464039857b02ee1c9c3da49a3837e1504350c7990f520ea42858c5b0af60e9c4fd86a10c862c6236bc3cd0dad17d603181d50289072e0e5893b1346289a072cc89073902ee07280bb144613c4275895312ea2b844c286990bea2fdc06480f91a72220a2faca2315c2261434c80bb0bea08d44c084f112a60fe42758975099e352c28f878513b6044c08e8b1d0f3626a451f897f046e088c3f14d4b93020fe435b87e90f322c7408989da95c31ac45118cde8beb1a345ba8a5b01da03f409d85f50fc5288e05d8235099e1a342758ae114461504673897d0d3216e4651888095c313c42678ae10a8216e4200898f12b6222c5b5c3f9037e14543ce8abe95c31a34255c4ab19c92a3e1c28ce494470cac1a8834f01da03f4080813b0fda17d60f78aa489570cac1c38351069e04ec55281ef191902ee05d80e5924613ac35340bb846a02ec46d898111461a3427884eb12a625d41fc85c719ba261467284cf1146039444183ef095622fa072c51f01c912ae19984cf01320e2425586f50226047409d8b1d0fc61e6c04089a90bea064a386cc3b150902ee05d84eb151d1b9e20088e28d370f5413740bb846a352c05d465785f60b5a288c911098e1b9c3cd847b13521adc35d869b0c2d0fbe19982ed040e0d8c1b08113048a0fbc58e40bb817613c42678359024e1a3427588a112f225f44ae882f126a25442a083f90b8e329c62488810c86191402688bd036a14146728333095614420dac6990a821d844f589110fe606d40e387b113f615fe23d8552809b150434c82ed040e0ea402684c7099a19c424c811b067e1c344cb87ef1645013610387a30f361d4c39e89a913820a040268b2287df288c13c40bb89461ca4278826719ca02ec1f742678802263a05dc333099e124434684a307f2171c55f8c490f361e7c23786430c8a266c3828afb080202ec1d48949108623ac4c888c70dca09fc32b8b6b1316099c254857f0bb219f45704d4b8d62352c6b284eb19b13596267854109222cdc5a74d5195be1eac4eb4adf83ba266c56f4d4b846a33946a0c68d1a531aa41c68d1586660dcc1b08d1385be1efa133c3330132292413383609a230b642aa85530332343e05081c898df12646378b8c99fb341c321861713f608341798c79050133b61e183c50a82131a288c3890a2130fe1fc8c3e99b733b466d4cf5910e0fe443d4cef807200f42664065807e0192676c36903ee0dca66dc36906e60b7c1334cc78a82328e0df8ca2996310cc4be4c9f85da0eea646c32b06620e1c3548a5b01da03f45d647298e5222aa4d8c51501c626c262dc1bd1a1d06ee1798b8c835b06b40dd86e0884334cc21045078aaa15ec283872498ab1e342404abf8a82316a55dc32102351086210833e8df30b644fd451180a62834644819301021fb213fc3d50f72266c106858704fe2afc2b385690a2109fe1ea87b913361be455d423584fe08d22dcc32b19da339220fc0270b7109fe275841f04fe1b2462a892318d314e44904c558ba21b242758d5509e21a3c2678c5512a625d4441898509221a6428f86b70fde1e4c25483d107aa25fc2b78a470ca616d262acd550d9213ac2678c5518d22204654897c98d313c426787918a821244200888b12b6262c0df851507aa1e442aa4c558ba21a3c53e832b066215bc2da865316ee291c11b8601079109fe494898309d625ec5e7827f0656339c1a84bcf8276276a20fc4eb083e0e146728bce94eb1ef42c54601823a276a2dcc08b00dd0fbe200895a84ff10044c8423584fe08d216ec5bb0b7215d416e427f84b61a3c6aa8c9e846b1a3c26784eb046a09fc46d88cd11b221bc2a081bf0a2a15543d4879914f60e8408986f5119509fe11a84eb179e13ac6aa84f1099e0fbc451895312ea220c24880e304fe25fc20b86c9130a0fc634c8d3884ff08341ea827e87df13ac26783ef0a821004653888087df133c2758c551aaa13c447586c90742105c1f7811707160fc44ae8935105e25444408c6911790fc66ad83f10c0123ae475897c87df13ac6aa84f1082e25ec27884cf0c020fbc475c9af111518064d7887a87df133c27884eb18aa0e8408b8d5b07e21aa43478333066213ac6aa84f116760d8c1b98375023a047c09d814102d62a645d684370c020fbc47543f1923e32341ea83f114ea2e9c4628945107e31a44444c8d92ca20dc49e88c1110a31a62a08c2698ab228443589af8a82301211ac4eb1aaa13c42678235179e26bc54788da979f1a9c49149af8d1e) (ReplayFast.packedGroup 6 0x9fc28285090a2e130c25e89fb07a2123c23f840e84ff1a6451e87eb1a2106be34689ed0ba2249c2e0892b1a6a246c624864509ae1504410881f123a0d641b5805910ea32940de81af0dfd01663468d3513da176407d8bb504fe0162210c92b027f1fc445940598d1a201c6b081d500b2053a05ac04d18d2024e5a4804d8d1a01ec04989ed0b8204fc36a85d10bb234d4330865f009a227444b880d111e22ac45388a511361a642a0856509ae31241fc8ca70c8619140da886b0a0a142428b80fb097a1e0c24784c70f361ee43808c5111a1013634689ed0b82013446f88e311ba234c2b286990a82135c3f888ad194621bc51d88150d1a03ec5da873b04fe1f244038059010202d2026cce50d1a27b42e083330a8201341fa85450566164c210836106c6091408983b912b6209c4a6892d0539164e10685411116221c404887d10ee21ec67a856509ae31243218645036a141428485171456123c26387a30f361e644e7873d0f721ea43fe83a919fa2dc22a2c333073e0d841b18d15023a1aac5448aa087eb262c4b28837127a0a74442404d8d1a0ccc19889ed0b82128c0b780fb176a013413f83f50e76201c02c89be87eb08342a0868d024e0d841b182450226151417682790e6e07743dc89a913820d1c64a866f063e0c844a4884307ea256a2a2c8c311720ee655b84d707f230b213fc67f0d56242202cc333100e01645d640b583aa02d2026c0fb06b2049c4c5898712ca20dc49e895509ae31241fc86430c8a01340da88c10a0a0e244a58a00827f1b2445486c911c23394346809313da01ec09f86c906661aa42a0827f1112177441f894512da135c61388c506c20d8c1c583b884ff0e3413f43b986ea16c408e811f139a05aa13fc68d066627b42ea8a4d01f614d456884bd0a8a126c22d83f31216003209fc13f19c9062645b8a84827f1a344f6813f0bbe1b242e08d290d1a1aa419988b7111206fc1b08d15048a0e2c46282ed16fe327a09fc6c90d1a27b41ac85ed19ca049c1b5813f12b2263441f894512da01cc444413f8d520e3429a8ad10b261b02049c13f0e5201ec049868d031231b44bd418980f6024c09f868d16d21b9c1fd8a4f149a0624200884512e2252442183a112b623ac08b85410922172413f83b906661e6c54684c9118e044c3108bdd146e2fc404a81d50291099e63686d4812704fc394807b0d1a1a5409f8b0101250626200898a812701ec09f86d519ca293c2ec818911be236446e809311a506262ec8a4f0b820624417893512f225744bb895112fa31241fc86990c8619145f381b5117a141413387911101099e34683330662014c1c486f5141a047408f8b0f0fda0bec04a8081053e1964169418984ce10044c5895b041a1cb209fcba300f61cfc67286c911c21a3434a85d50d921ac40c48cd90a82293c09f41898d1a0ccc19886950baa293c36486b1071a062454688c48e7f1b246728d4111c21b243588cd909a21f42280c79915961322250c1f10d120de428084a0853b318c0ddc7f500431dbc3a981ba8007081c1768c9f038e1bec39f80030fea31d414e400380061d4c3a28021068d10864c78421144528ee1d088ca8f2325f43c88a238fea318a3c8c7530ede25744178935037510863a9876f107625044b481bb835a10841908c8e835b0e9c0d681bb07751a9e2bd850b13f51a862b285c5180d176e1f185db083919a64a588068c030e1c1a7429d947e12aa010c021053912ae1d483a70d321d8435a85170a12185c4fd81c7193d01ce26b807286ef176c64c4235838e0eec051c0a30aad00de176820713820a041a3831f064200dc68f41cb8666336a05dcc59082501ee05d82350d1a13c4275807b1302254c4ba8377145e072c552824509561a845fb44ab83fa08b44bf85650b860f5451d8ab6839702ec346807b046a26041bb8a2f09d625d4278895311b6072c06486690956220a0e5c4eb00f625d405d823513020ddc27889530396220c07184ab87e2337a1bbc4f112a60fe42758975106a133c089811d023e050458e879f0e5604ec1bb831113050dde529829105261f8c122822f156e25fa0e5c68d16d602ec3468a2f00f61f8c02e81ca8277179c4c1407b89d602ec11a807b0d4e2f3c5fb813b043608ac30087b28277150427584f1099e2fdc11685b9027625441bb888112ee0fe42e1811d037e05dc3d489c319b104ee278868d099e12ac3c8407b89d613c434680bb046a133c03d813b145e288c4668927123624842a089af07f217d443a4a2389d6133c51188df12f212442a08b37110e03dc07587b2944713ac27884cf0a8226bc5708c5b1102329c623897a935f15040648a0d01ee03ac3b883f900323114364851317e101ee27584f1017608d42678a230226010408e811f028201ec493891b125224842a083f90bce0c4453d8a5305220a4c3cf87d9048a08bc3958b65124901ee51184eb046a133c03d89af022613ac27884cf15c2316c4a8895d105e24d408d888098b710043e88c478d9223aa536c5e712f61f462a0813f89222cdc444407b89d608d403d897904ce1b244c6407b9446050408f811d0082044c27584f10176133c2a0807b12a20fe44bd84cd0bce0c443cf8a5305220a4c39587ed048a08bc55b897680f715040a0813f023e0474020811309e21a342678a7b0f361e7c4cd872b0742))) (q (q (ReplayFast.packedGroup 6 0x23a440b88af17c2270400180e7068d16b61d2804d0b7116962ef8a6288fb191c3c087d708fa1b92071c5dd009a239c1d588ff1242038c2ee892912421a6c49585130d32013447383b10766207c48e812706361f4c2a084d1092216b43d4879913be1f6c55f8d070ac61694493868b0ba21372394c92b116624c435b40e381c623322eec3a50bb91c364d48c628bbb0134479804d0bb91c2e0f887dc8e0f03e40a445f58676058469080148a731aa41c682a7058a269c36044a7849e29da17ac0890e8e0bd2229c4530066108a1ccc20f0731028e275804d014612a2239c3a511e9028e25384cf009a1c1c473892110ea13c46aa8541014623341d588ff01c714e419686a9070e11cc1a7837301da03f40f887d88147246c490889511ce26c407185f50f2e0fe43a9892715ca028c4924707894e133c02686e70e0e0e9465488fc8e0f0e9443846e7874a16e232fc233069d129e27584a68a57259c26043f3805a0fca253c04d094e12a647a83a51245129e0268b171aaa13c40b784cf009a049c32f891d122e207c4738921123612442a0869b12561a64289852b1a22129c3d589271336028c25483d512491a6e0268b490cbf0e9432f40a38d16173405146678d92256232fc8f30bbb16e420088fc8b731b2447d45ad8aaa343c2a94545865a11ca283c5bb0b6a07bc60044ad846e1f8a253c3b10766150412783f90b8e2afc3cf87990e0a1cac3d48afb0b5a07245de86430a0d028e2b78c030b76002c0f78b2c813f027c05143db84620d521ccc3db0b0d0c4e1d283a111c90a1e67d8033097d039e18f83210e0d01ee14f87be80b31a7c05a404d80f6013402c813b0d1a30845e687cb1496179c49486d513121ac41cc8cdf0bce22242538cd90a820cac28a80e70f5a33e44ac413b8656075409d814a83ab01a402e803f02020d4c10d822d062633ea0cfc0c91579052e080814b06a6349c020821b19fe0f2425f413b81da04740a54059809a01ec1ac868d179a1f2c02c8927122e207c4668925033e248409d804700d204e448d419f8d1a27b42f3892882771a3461087cb12421a345e68925124e24a448d872d03fa084c08d88b282730fe42e181270922134c1ea872d0826081410a87750eee1e644cd8b1d098e12b40cf80b91505016603d804d0f960164346813b0d29046e2f38a4280b3013402c813903aa046a09cc68d13da179c470411b80b20134346893b00f6308446c84d10d1a2f3446e88df11a62384570872d0bce15140fe811f0e150166026868d00f62f3408d805d00d201644f685e7050e16e409c849919f516e651783650b630cdc00c405980f6013408d806900b21a3452785b082370164026868d00f6046c2dc89ed18e6179c26b89588b731a345e683fd0bba293a08dc059009a1a3403d85b918e627b42f3865f0226129c4448959107e25144b6811a8cbf052c517862181de17de07f80188bbb17ac57581e50062114a2dcc04d0d1a01ec02c85b194da1a522c9c68d0bce1a5202cc04d00b2075602e806300f60134346893b03aa047c2c941d58d1a28bc1b183371496179c00c405980f60134346893b00b207543468c21149d016603d804d0d1a24ec02c81d581f632440a781d50b27164c04a405980f601343468c2100f6013449d8545023e01642d8809503aa053c07b85b90f660954049898c8b731a343d289ae8b631a342c9cd1719c9024e2f380928a8b01641fe868d029628bc07b87b307922bac4d744a190de329c47144998d0e0d8221ec3e30bc6108a049c3110521016608e80eb0295013603d868d009a228c41a8093130a1a6402c832b14962e7c58185c10daa26044a985d912fe15943f888bf087a220c24c897502020d440fa835289331cb44878d3880b3024c346807b04ce024c346807b1606016224ac883035f147c01087f50ec102d618e870c80b301344c08953009a228c2e38093130a236c4918699106624e44b0868d00f61a5436a85d912fe08345c785650e5a22fc02c888300421f043e687f50576314455b8b270dc631ec30882490f061d245ec85f680b325d441a805907422432049c04d19b901b6335866710550136346807b009a0cac52583310b82024c5cf86d50bb2179405a810106a20d4c0fa81af116622545a5892700da24920d7ca4b0b8204042a085b9092a1a640d784991946135c44d895718c222e224cc86b110e318443641af92aa22140d784d7037e1e643d489c2892b15044c7898b12b6103e195868d13b60d8413fc113048a0ee20fac3830462087c67d849d0d5d06be4c3895507f2135c26384cd091e044c6298cfa816b02d45a58921124e249448d869914de07f439640b5949e0cac2dc8541016a329c4be898f1316256c28a80e719f21eb205ac86b1102221c442887b19ea1a6c05a409380f6013435881af01262d2a0d7c68d06560cc40808c2b06a6130c25e8033093a2bc41e64093809a024c67240e789a2278205ac88119ea2afa049c32b0d1a32341c386a900262dd40fa84a0809b1a3403d804d123a245c40f8895119a024c4958699016a27b436a85c10ba2176469a8927124a246c10685650a82135c62483f90c86191421081af11fe039c43a8b090fd205de3cc849502ed039e18e84a30d32049c0b780fb04fe200c3fd87530f7226a43808b1118a2342c24c870901cd09fe26b8541075e) (ReplayFast.packedGroup 6 0x145c2848269117a12541c48447017e043a134cc7504d112564ae882f117a0bd41c4809701520574416445990be25d40e2895d126a20bc439833f171a19c45a2854109921e8c3cc86ed0f52102663c8132814b25f434c895d126a20bc3c8807d00f21d244cb89df0ed21fbc54084ab0be22c6203cc699038a21cc1a386f7171a036c5ea82f3009e1d943b3876b1356277c4d487611646145c63a85f100f21b1c2a780a487cf083410386168623051c18880df0812258449c8833130a260c1d283a107520e9c47a81170d1a0ccc25481fd092a228c1b181130a5622fc1098203042225fc5e684cf0dfa14741f38713025e070422c881a87cf26a463a83e68a571a3419983630226037c08d8047098a220c5c1851f025629ac38944c586660e245988c831a7e25ba24ac1fd106a20cc49c8961041a081c4bf88bf0bb2189c2cd867d08421252254c3a511ea0e8408b83330d1a037c54d8751155a11640e08a4501362b2c0954459932e1fbc3b0851f1106143454084510c121d443ca87490742045c1d383a90d3220cc49c896101be2e345eb8c7518f617cc45f897f00a60e242ec849113d21f6c1e888d10b32006c33e8c1f0fc51086403830b0e0510260a3831118ba137c1d08117074a23f4346833306c6044c36e87110f3232c2188c04d06210f9e0ee8a6b068214345dd435f8e561c5a188c86102cb100443441478d62336466e83a1022e05941c68147169d05961d2824b038a0e8408b84df01be05946a88515169d059626f80df058e05943898ac10226268c2dc41658d52037c0ee8adf16ba2a6c282831904261b044b9890b02ca18a2163c5b90812079635481e500a61a341998b3112e605943b1428d8bae096c146424b809a29a20f2c5370c6a1b020eac4df17fd06162ef859f0b360f9c5e34183937a184c68d413f8cfe1ab4355852a81c70f8c57b835f097d028e2eb8577027d01360518923009a11ca059c68506a5028e00180e3014620840c181011a02092c26284eb097a11dc05983fd0cf6061425a41838006038c05188cd098a0134473847707fa13ac18d88210842075403485eb18e612a40f2843d029e32442128679124a024c188865b097a165c2a4818503060b4a0eac0e30146233402688e7098a108400184eb12560c6c49485e713da29cc33b867b0cf2349425e84bf19f6141422c83ab11fe075429d863d09fa2ca40fe837b073e0b1c2cd41d583aa24aa2cbc92b1166144666789bc898b2d1c051c0e3000616b4051810109d611dc1fe80b30cf619e4148c351096a061425e40b3816627b20c2c0690bd607940c2814e84830e9446440a3874a028a0eac67909d603ec67d84bd097e1414294863d12ce07f430c855e8147038c0018477009a23e42d683fd09d61b542f389ed14e619dc33c8d2503aa01a4212843d0caa198c32d8cb505220904051854901de181c25e8d4303c907562a088fd0d3223bc474881711da135c1fc8ca310e203ec25e85051a8617bc1d381b4829704040ea814b093a12d61a9822d177d12a6275808d80d217ac575842507be02321bbc3a511e502ce2f386d4811b123404680b3198618fa12bc05d0031093e2b8861d0b35092e50e8a1704961f62069c0d317d1051e2a084d1180904fe12b85ba8147089c10c87dc80e7086c11587dc8007013425480a3028e071c001814712561a640718895009a239c051892700e623340808377097a12fc22c824f124a17142b2892b0d320eac47f8597065a14ec5948383027d093e080892b0d32249c1bb84bf097a116402688e710422a1c1f18c250446246c3ec84d70b8e0fe412744b3943e1e6a127c5410202093c1d588ff0b2e14ec27e8857022630dc2664377820224ac41086870cf20d441a989ed160610642e0892503ea159409f40738006225402688e7124e093c0a380e301460c6c0398421097e0f441bb84b2884324ac07d84210a3621d2259c9250a8224ac34c8917123a12f425f850507c61ca448d82b309ae171c1fc876113961442210c0c9164901ce495804d11ce0c6c4938699075623fc0398925125212cc2ec80fb096a21d4681851b098901ce1d588ff091e24ac18d86991042207c48b891d041a17142b2807308421d243f480e70dc621d2259c49d093619fc341892712561a6441089290bb2177425983ed07c6259c36b891b0c320aac2e38bc3189117762618d030a0a13163138728894f0cec3444377841a17142b285870f6e1d543e1807306b613145b3426789ae171c1fc8be2828f000c5a440738b8a15943e187db0d86129a001c04d0e9616b407180a3009a000c0a383a5024e205c47488ef11fa23244388101037e146c1d08313065a0d441c188af05da0eec3b389a90d7628fc30488f711f629341bb88f900e623b20a3c003009a0e940a341c78d16099a0a3c8c90b2e0c4a001c5ad009a000c1d28037902e23a447788fd053a21c2001c5ad01c6128c051804d024e05bc07d83a507420ea41d3831311d223f434c8541028e22bc00187650ece1da44ef81dd13521ce4683803718ea1adc35a8a3f0a2e142430488f70f0223ec1bb85c711d9051e40c80fb0712210407384bd097e350c43f82a707920dc40148a2d02fe051a073c84107121a1c33f849b093a0f341b987c5054e0032001c8ef11d2205c4578003193e265c0e387ef1a7a31d4255400391de)) (q (ReplayFast.packedGroup 6 0x26244ac8d5b09c20f5424f88c5175222240db851f00462ae207cc94512da20fc454805710ce13bc07c88e1035e22240ec868b07420e9408b88fb066624ec1b0836304c6098408f811d012a28cc00c40f980ae13bc345852b0d2a30a44c485c112b20f5424f88c501f2339212fc68b149a319412f841687330e9447743298fce32b4397412b83822f5402787690e2a1ce45cc812a82b7037c34c86b714d61fd43b381518ea62f545ae8bb7153504362fa86ab0029016602c8d5e81fb0cb41c2834f06a22d5c50d810c81f30cb41c18351069e285c07e80f881330cb40a840599152263402c868d00ae264404c88e102b631944ac8ce509c201544b6883f128a037c37a811302621c4c38a81dd18361da41a083d717aa23445c6415b91c2037c34c8c17131222dc1a3899715461da43f7860b0c220e9c1d48bd50d6e143454a40998d323394093868d0946026446282ed01da2ff44ac84e10b8e01545c387f5139222241c28b751436296c5ab810d805e0062076cc1718c2262204cc68d17520e0c5ba8a5b005e043405f86f480bf0ccc02f815110da0e145e9405f910a23041c280990f42296a02cc8a91322263434c80590afa03b4346805710ce20fc4b6894511c213bc0d78695111217042ef81d912b2017c0a4814f0226011c24884d307f22c743cd879f13521c141d08a810d6e105408b85050a3a143423c83ef0c2e15842f88b6e80bf20fc4a2896d035e2224433868d019203dc0758019066a017c0ad88c480bf0bb4103834706c22b0c3a74059915226444c68699182e03b402b8867107e25b44a288e1131222dc27781af171e222446281d902b605240a7811d0aca1244396805912b2045c02f80530031056e444886701ee03ac00c805319c903b60768bf702b608dc119822314b6015c1db886701cb1a3400c848101c9056e45480ed06561a344338363023a264460b8bf7131a1a644c485650fe2231411880f9843e0062076c05702b603b45fe895881db22a460b832b0d1a219c07c80fd01da0d844c8898d06522dd40f7801886531a6441f896d128a262444480190aca27240f487f10fd21fd43f788c50ede1eec1c181ad0732045c36d849106521f6a0adc0c910ce03e44c883f111110486090815b018d0c56642828e85b7098c13081d3047a009c0a742cb8d9e13bc11685e1179a10cc65a855f0cf601140348a0505b62b3421282cb090e0c52219c22d0bc22f342198d0913ed152651f86130fde1eec5634433845a1784219453980c6053a128c56507f212441ac87c30fb614e45b283a7063e1c3c39882508a8f1f0c2b28b650d461f6a29cc49106b21e640bb87db163a151c55d45378d2a1b3c2f6452b89de293226fc6cf12b112be34684ef179912a627786cf149a263224fca3f0c26082453a4495931222241ea851f17da2722240c6cf09de076407c870717ee047422cc223046e0062227c49109a6119a16ec25b0bae1a343e5825f05ba0f2c1b044478d960b0a219ca7f17990c4616f8aa085ff1b3c47042c38d9e2642127c893070a21aa125c6cf115108ae2b285c51711078e49d883d00c6078c0a7421b8d1e274a0bcc8510706212a02bc057076e128c03e88db009a21840bc83a1121a0e1c1c2898511061a6417f41d58446297a0c2c1610152343406380830cfe127c2fa4179876e128c03e805711b60e84486832d074a23d45ba868d13b6296c1b0802f017e07bc3f141658f622eaa0a3c32d0c0102961c28ce080af0edc251805700fa051c052804d10d20e841d2891511fa0cb4346836306c2044c0b2888b01b214545608ba503a905961968385173a0d3a0a8c3830cbd02961db84a302a202942898a1f0f55054602b804d02c9051e026884d0742045c1d288c906661a3426f83630226051c3d487990865051e47180a58a8230d204ec11706561aa41c38ce3028e0dca02bccdd013a339c02b40778456086c00c40578496071426f809d014a0e941d0811719c605440bc80d90a2a01dc0ba82ed0e461c8438a87930f5604d402b84ae828f296c060814682f30cb4354837319c61514060814717f607c41a740a5813a01341d283a1022e1aa41968ce306e602940b785450182051c08688af04620d3a052c32d0d520dcc67180a50182051c4578b3b17f5051e3468b75127600bc0f88bac814b0cb452d8355115e14e44384077877626b40ba401d803a1bc202bc01f00ad008e06c87130e2a1c844cd876902f212bc1dd83a717aa008c22782ed00ed027657c807d809a01f442989231242137c05282c31255015e26f84af0ab204d404e8bb10816120402b86f30f19043e2f0824e814b2d2403ec04d028e0c4442f8975105e24d44ae897d038a1a641d283a107520e9c47981170d1a0ccc4bd80a503fa01f44508d1712760d8c089810f117a084c101821112ee2f342678185171a206c36d8751019a278a0c2c68d022e0ccc1b1809705e220b44d581210c120614279410f8d1a0ccc1b181130236011c087888101ae318c38c812a821f0ccc5988389190634fc317407d83fa0e94479868d0742045c4be826b0f2201f4103888112ee22f42ec83890c4e172c2cd867d0842010602081ca814b217c4ba833d12fa0e9447983a1022e0ccc34683a70752257449a882f014a228468b8363022611644cb87690fde317c6318a810ec20b9444086090a0a) (ReplayFast.packedGroup 6 0xfe424e833702420f2c1d088511a2e058404a8a09012e044c266879b139e26a43fe83a90ec20b6462786c682f3007c42f84e707f61a340bc8ca110c9061612d8b4c82f3007c42f84e510c215042738859099e216c42a880507f2170c0bb8c490eca1ea43f48645075208d469e40b181622d0a086c4d7028d01061c4867f0082039a058c13b109a1ac4086801f10be0edc3468695196e2c0c36a88590bb202c20a3c3a70b8e0fe462481470c86145c0da40c58c1e0312058c861100a215442d829d108e1a641db886317ce0e84433884b10a20ccc058833307122cc469f8ad88163014c0a583890c5a14cc04181850322064c3ef815d07d602c40f3414b81e604143ef414787f231241e5864317be2bec56489dc821b2d0c4268147003e217c27288610a820e94427868d076e219c2ec880510aa216c14e884709ce21641fd84cf04d60e844288333021a0d84425824505da081c0a588650ade0ad42da865316ee16641f682388297171c1fc827902ee1cd20a3c86719e2007c42f84e510c2218c1d0885109ce216442d8855100a0edc14e83a50d32211c4278be70d1a212c086c389066634fc1b18b3101862b6429980830152063c0d18b84808b061429985290219000e0bc833100060edc02684eb02020edc36788a908320114639814b0d0e12f40a3855d029d011627581010cf619e4022829088332f3411689f6828f01a402e8cfa81cb051c697400384d605e41db800301ca0fce3678d5e8663007c16d817981ca04ee1d2884e81cb007c0bc80e5076e0b6c275813b05d307d445442db876e0134367897a82f3039400f885f168621240bc81bf9496179c43341798656133c272817910c103960df826b076e0394365800281cb03940df826b076e07d44c841bf9686039613583b7037e1a3407281f58d9e000a072c1bf04d60edc00181bf01ca1ac400f83b703ea0cac19882e9083225e20fac1bf01ca007c4bd832b09de04041a9835106621ac4135898d185207d416d8360837f0394358832b003e0edc42f886510ce1b3c5cf8861099e05e62a08699194606fa072c3b702f2013436780e487e317142b285870f7a1ada1c3c5c518c1039634683b702f20134358832b003e0e1c1f8835106a6088c119823701c90fc600f8179070e0fc419588c517ee08c410f8c7d00310fc62d0869904d603b21c3c10112f505e6195801f10be05e40dfc84715aa0e141d0885082f31a3434c88671a6a21642e386cf10c206fc28d838714b60fc42ec886318c20e840bc43f19496133c1fc85410aaa05dc3d443878d32042407a87df07e2218c63083a1070d0fc62ec8a4b0972088c4ff4387909605e4213403d807a00ec2d5409d874202720a3c3a50626338c19686a9070e051c2a28373005e030438541cf839e064a174c52b0da906d626b81b484d30ba413441f5846607d21f7c68f16290ad634782b486932eac35341f5869207d21ebc46f08f90f5634785b28797142448842dd8d9e0b72163c38d058d0d9e1e38366862b08bc68441e5871a0792165c68f16350ad619a8d36851f19ec1e54121866e048212fc33314cd09462748b8a821b0e2408641fb8d5225ca0ecc5df03f5028e34580a283631a3c53e41af808a0ad2098c62b1a5903c63118d3081bf0cbc4e240d388ba0fca02bc32b17a1008e1908340803f015c36784a300ae034c00f825f1319007e02b86cf003e008c1eb8056803f06c427080f101be0e841d283a7022e20fc4b6894511f61a34199849107f20d8c08984cb0f461e6c3a986ed18362d74098812f003e06ba0d8c3a50046034c02b819f833e23ea078c0570d9e015c36580570046034c0d881d90922135407883a5062623f446488ed0d3208b46328ceb15da21c20ecc0f111c2128c1db82cb10cd03c62f0857d0d1a105c52584af12b6234c42c8a0f099e1a646198bf7092233ac43d80f117f102ce2f0822d051e0c5405989c6836312440d884e101a60e8408b899111c203f434c8ceb111106c601180d300ae128c1db81b110ce0b2c47041b18046034c02b819f895e219a069c0570d96034a07cc38b1189034e07c80d282730fe43cc8b0d0a8d034e011805707e226444c488e10272034c4c682dd1abd034e6af8565128a25b441f802304d6015c20b83ef12b213842e183d5092606c453c80d30e9e265c4cf87ef158e31443a1858682731a644c48945107e008c02b886709de1f2c4c68565074a23ec20b819f12b2045c24883f909a604e418e84950ce6011c0ec8c56833f008c02b886709de1f2c4c68945107e09ac1ac868d1276345c20b8a4b03a625642e084d302720944023878f033d105e2768a5087e3264467289890046307446283ef131a202c6af43ef8046015c2a483d792b213b45288d5e842f1d2424887da8047015c365802283631e5c3c987530fde2d7454d8a81147e31ec18f8321042a085a0cfc19f029d06be468805882b71a6431e86b70cde1fbc3dd858682a311ac237846d13a102ee05d8b6681f31b3c02b407b86660d8468a83710d5601ec544402380ae1b3c011899080b306c45e5402380b222a407c802311c2037c4a2896d107e22a41d383a902b6147428681af0b9a05443cb87f5150218246748a4682a31dbc0a841af91c225144b6883f1152262445b8a9b132e1da43f78bd51231008e02b8d5f12da20fc251825f1852))))) (q (q (q (ReplayFast.packedGroup 6 0x21c68084b4810f042407a8018807700ec46980bb03a60cac00184df12a61364654803d864221ea01dc03d0006074c01d83fb010e0fcc107820103fa08241d288c910e222bc0838b050625083e1d288e8840301542e482011abe174426d826f074a09ac34c88ef102e23d443881c503ce150456788af13d60bac17980df0752145c2848d3d180627ec3f785630c162f6a100c3a511f1021e02a8d5f0d9e136c043812b995224e2043cca9106623d408c896104d900ee2e4803d03a600ec04383c1119e21dc24f832b084e22d2043c00309b60fec34685c900aa021c46a881510de237c13781fd0412083c10088ad11c2174454886cf1702236c0e283a1074e045c19983891a7e2d84316808315a62ac4210836f05ca064455580c902560c92137c8d51026136c2e480550d32238436788db038a150456789eb05d60bcc1d485170a1234f45ef87ef0c16159c5ed40878d1a0cac04381fd17ee042407a810706c21e9c1308886810f24ec195826b0006021c190880910fa09ba190ca8f15a909be26d85c900aa2e0c4418acf13b60bac179811302660ea438989a91a79021e34684e50d9e14dc44482b5020e14bc4f88bf70986127464e403b8d32000c01d89450d9e136c66389388077000c0db816f0b92015434c84db009206d4567803b05d60bcc2368087085210ac216896d19461b3c5eb41b583fa08240da8bf71186042407a82b50ef900ee0db85c900aa276c089826d026600ec0a3c6150e2d012647086cf11b61504250403d83a600f402480bb874a23b2024c0030d320e1c2e28565028e02ec02487591192205c40c88af10e20434083839501be23d427289f115ea127411883cc817701542e283c3078223a426d80ba828f11bc2368c1511dd012602486990eb2205c1374049874a23bc4748817009100f634c83870006074c01e81fd028e234c0da88b884db06dc34c8aab02660bcc38989a906421ad20a3c00303a600f434c83870b8a0f6426d840504da111c1fc8541007211f40a3426d8b8a10140018699036e09b46318833127209be1fc84db0402083c0db826d0d6a31ec59385810c221e0c5ec826f0db60454265426d8fd21fd43e1876f04da2ada01ec699070e0f6401e88d31172254c195854109b2328c213887a807b015434c83870b8a136c202803d07f2111c0e2854118920f2c56789eb0c86145c01c82f317be11f61e0845d84de33b201cc03900760ee2223c8db11061e141958ad4884f0e5456a403d8b8a101426d8699007a0f0449c851b07e110162378c4912c100f60db85c50aca012401e835f17650f6634685a104d6139429b432198f62c9c3088bde849313dc24b84c680930fe426d80550b8a15940db8acf05d60bcc190850f0a420f643888735009204cc13e824906490f663e185a70c862f7a190c1b709b6015434c83f10ec20f643f487f50f861dbc3768ab7035a04cc1248b9483a70c840e943d38c220f4a09cc6990c7a1d8433881390fd10c861db819f00f9094e3168bc4800b1724106863d02b61d8418f832107b21fd4002873d0e660e9c12943e990e6234461d408f841a1724198805512020f4c18b860b07f2023c29184f7098e1e8c3b7875317aa21cc5c6408f8b9208340ad863d0ec20c7c19087e913321e6404743d38ce2253c31e860b09f2148a198c5c907a6184425241d383a60ba600f88d883a7074c0cf8003003e25444be897712ea138c0e283770006007c17488bd044b08940da42e986561a3400f8613147e1fa43fa87ef0f861bb41b087bb048a096c4bc89db0aca170c5b281130b06101409941d38006067c00f88d912fa25dc45089750d32079c45e81d306ed079e3098bea83a7000c4a884e312fa1a645c98cc7110106fe3098c96833f1b3c0cf41b596ea0e0c672419f803e25ea0a5c5711a8904ee01983c881631b142d34003876e02c40e98003009a1b3c1d2819e8007074c0588003076e12a402640038162000c1db82e88007000c058814b03a604ec1db83f3009904ee0da83b7009a04ec3468c650d9e27b44ac83f9037d06ee41f894512da1a640dd41bf8b820edc49d85a1009a0e84489833306c60d8408f811d048a344c13c88c5037e2a1c0f3833084f30bb410382790e6a1cdc3e181dd0b5619bc19f4331950e12f425d80fb07d216341e48a9f0d561ab400b42db87420d8419988ca83c7277c16c41d383a6078c05840b5816a0a462478a2a83c70edc223804c83a702c40a581d3076e0134367813b1abe0edc02686cf0d1a0e843d2891306660d8c0f1811d0bed074e05883b7009a074c11ac6cf1311074e058814b076e013411a86cf076e013409d898d074a1a2c47d893b0742244c199836306c2047c08e826104c600640e98095047303fc5104235800602c40a583b7009a1b3c2d081b50d320edc026813b182e22a445b83a5070e23ec462868d046a14da0ddc5050a5e1adc0dd8888846b0edc49d85650b4201341d0891306660d8c1b0811f023a344c0df8a2b04a2079e292852d0a5e2a6400c80170d560dea0dfc6830cfe039c54f41b5876e0bfc026414b829602c20bcc01f1735052e00f82da827713bc02640b18006052c058813b037e21220a5cb43003e217c27288610a82139c42c83fb099e02c4424885b10aa201434c8ca7108e04ec346817912761e94431814b0bc2173c46b88650fbe) (q (ReplayFast.packedGroup 6 0xec002895b0006074c16183a10176045a072c2db097902ee6978985132201544c5820d09c624040e285c9067a0ccc445826b108a128c56782ed118e014c1c48b311a7e14c419481310106073a058ca3f05e21fd40ca86e0803b0f041e3815b0a0a28aa002c005003a1a744aa800309b622944b2893d106e1a64346823512fe07142a089eb07420ea41d385170a12045c199821b06c6261c08983f9099a1e8c3cd87990ede26a43d4808f98be09a401cc09f05e9007601d8003003a0fcc05d84db02721a641d283a9074e23a440b88f5038a15044f585170a1200e410a8205023500e6047814301110076002803b0d32000c0e9868d01ca00e444d894d125a209c4a981c509b215044f583a107520e9c28b81170666086c1b189570226159400e89a91a76342c63d8215040a23445ec8700803b07143b387130f56317c099812f013e007201cc03903fa084c10a82050006136c09c868d0742045c19981ff016104e634c8ba712c220040e2816481630ccc1d383a90d3202c409c81c50a820e1c4f585170a12046e08d8c7b0c161fd43f989ab0ea61ec404f881a81631a642b283f90b8602c40e28541079631244f586430a2e0e1c08dc78317be234436d8051019a2bfa058c8a3130622fc08d84c5008e2e0c44180d7016100e6001869909b6054434683a1022e0ccc01c81ff912e24e4676879f06c2086c3958245156e25020a8cba702a2200c3388c7e80730ccc26d8039027207142a08387011e022209cc8a304362602047c1c10d3234ec2a0847f146900e604788330a8200e2047c5c30aca06fc19984db0d1a128c09383b70286228c45f808f0f4a240409c836311061414061838906de02a20a1c5c307f21a640e28d3b0a8231241e587ab0af6155c321847f17bd0396002803b03a6137c072821300060e8408b86cf028502c609a8aff0e2219c43cc87c30162131a0a1c24b0666136c272868d014a06dc06b836106c609140898ab706be04ba072c00302860e84072811682871b3c4a240e589b607fc125856507f2170c072846f08da1f1c2d34089874e0ea434c8b8d011221cc3ea8749132e277c3f78a8118f61844323814283ff1b3c41f40e589ca153425185650b8606fc04789010d9e029646288890a5e0292047c5c30aca06fc1d383a90d32012c02882f5171a355c43983e907a62a8a002c03b03a6000c072869d094602ec1f98055041a136c480820f06620e641d2808f102e23d42d08079000a14241e240e580761a6400180e5106e24f44b2895509b608d44bf81c5053a04342a089eb07520e9c28b8509078a01e410581ff1036277423f89ee878b150434c8749132e277c3f783a39632312c2f88a80835b1c54468876903590c86567828100b21cdc0ee887281cb00ec34c800303a608340728321129a24b441383a312a50dbe07981050fc50c860018055041a136c48085c906621a6425183a107520e9c08b808f0b420c840e28acf05e615044f5850906de0e1c136808907860f1421787d50c8e27421c3cbb316fa33ba1b7c46908d60b72136c20d04da2f7a190c3330b921a645f3820d06b209ac19e8833127220d445f888313060014598838900a6141469f896f010618b40e7c321047e00cc0e784650cfe121440343218c5a020c1c4842105ae2b4c1b782e5031e06ac56741cf847e00cc49f408f80aa083426d89010b921a6404781c50a8227ac2848321039e10144b4432187860f0422e8940839f17241068055038a2b3c17983a707520cc40e7883b13f609b603c860b1545073e2a08039070d023e26d883312722584047898081cb039426f41479aae008417987f5164e2f7a072c1d301ca00ea052c38900a6029433f849d1492006400381050102073a072c00300aa1a645f384e5041a0e8408b86cf0376231426d89011112014c052849d01ce001c00c40a5897a19340798018807700ec47180e50076238c0a388ab12b6262c13689850642222c0528ce4864315040b783f7081e263a136c14704da074a0a3c03b1a5e00ec4c588e303a60c844c2814712b506d61768ace828f150400181c506561a342e4805509b6276c2078361022606d4122814702650c86161803b8076237434e800303a608d44bf895506560f64190888487b3136c65443958c9a33421c3c05509b215040e285c5064b0fe4624864305ba11ec23f8bdf05d714fc284879c85bb155c3d7841485b712ec32680f3079100ee01d82db03a5092e12584e50d9e1f2c4c642db80060fcc16d88d312a600f626c803c85b7000c26d8241007b00f4127426f8756045a127c3a5062621c4112c32d04030e1456a403d995211ca01dc03b03a6089444d88d3007a255c1fb816f049d00f619586990006168410089530a821364651803c844b1a3401d81d30006089413684db04de0b74127888f04b60b6a127c32b043621ac56a83a1049d0b7646f888706560c82137c16f04de0fdc65488a284df32a44c0426d84da0b7412542258d32000c2d085c304da136c202822504de204c46788db07f2150462481c5079627ac0bb86430a2e1d943d48bdf013e317a137c5c30aca09bc2a0840e84df111c44181bf020e241a112c00309b6089465488da844b000c26d8ca90006136c2e188a307f209bc11288be84df159451f87e90f8602c40bb426d85fe0806272868d065624ec29b86cf0f4a) (ReplayFast.packedGroup 6 0x30c4858a8906d1027600f83b711b2023e365807c80f70e9404e85b880bf030c1b14059842606fa021c3a7075228fc10987f501621dbc3a983bb10e6016201dc209036900e6199803b06c500160018005007201ec0218ce51a5e007c4be898507f6256c421894912e2211434685cf06661e944c781ad11c601461fc854109c607141b08363048a044c26687a30f3e1e64376872b0f5204cc0978cab0aae0144066840d171a16ac2b686da808700e44558003007201ec0028ce5003e25f44c283fb0086263c69783b70329010e2a0895b00aa138c0e28843129225c41fc85c70eb20b74624899111fa11e423d847f0c82190c2ec868d066607145ef84f50a7e03c43d186650dda1cf41728bc880730014001811b00f6017c67283b7011e17840938131027211cc0e28039048202cc11680e90daa010c61280c9185e182432e8293008e04d438989a90d76146c127403984d6128c2be83a507520e9c05188ed11d2205c345803911f1028e0e283fb0bc209ac25186990afa0e941d483a711da23a440b8541195227ac438850511ae00e447c856f014616d40a887dd0c92127419d80f302c2031c0628cf280731a6401c40e98bc202cc116832d0daa010c1a984b9062a03d42ce89ff079d023e2f083b70d1a292c36a81af099e173c04781270f4a345c49d833306c6044c0748a9313b21aac35689670b3218243128a81002a1fa42a087b3187e1dc20d6c5e1149608b45fb84b9021203d41e7859c811f049c2f0868d0f4a345c199808f01d319f42b8865106660d8c1b080c306ea0dec54482bd0452189c520895f0cca02b4245408f95261f8c24e86890d561ab44b3896f0c4a166202fc07b02360014001805f19ca03a41db83fb011e1a2c2e6856f0b6a141c36a865316ed023e0988139074a0ea41d3889111da23a440b88f511f201540e2808e81d30edc1fd819501d222a42ec8a4a832b0ccc34685cd0ade16d436a86530c92291c0b2c967021b1ab44e640e98262128c074810c8263136c26c8952821b043426c83a7075204340e28139026215041c38165119e234c46f8055011d0596525815b0bb22222098c16f035904364a988db0262136c0ad81ac80bf01ec08d8005000633941fd84cf00be04e409581650e9606541d2810d11d9059602f816482571a2c2e6856f0b6a141c601859b0b3a27cc19c812a832b254c47a875913010596267813907f60e941d483a71122232447688e9102e23d41968055038a023c47c868b0b9a15bc2da850716ee27cc2ce812b8bf2031634480b98d5a259a047c54107f2171c17582dd189211ec23f8c4280bf017c26780b902721a341fd84a30d320ea41d380e90b9a15bc2da8641018a203444b88a3038a150458c89eb10061fec40085170a121dbc4d487b1011d031634683fb0b9a15bc06285b50c92190426781390d3204ac0e28541070e2c64401880101fa1dec676412b899e04e434c88331272220c07e87f510062a043b086c70c12141429e8a47096224cc4b340e9874e0ea409c86990afa03a440688971136228c4538039838a15041fc89eb0796145c09586430d8e200c3fd88010ede26a43d88c5f18ea00e2095c78313f61dcc028847f0aae1ed43d686ed0ef232ac1ee841081d302e409c86990afa03a40e28541070e27ac28b8509021a24b44ab80fd0fea200c5408b190c860f9c2558a1300f1043634c81c50a8227ac2848517070e015408683c3078233b44a0879f0b8e2d52086c5410d3203f408687f510060e8a074c139106624e44a9898101fa01542e383f90efe1e8c3e687f508262a043b0844d0492148c2f8856b0b4d02e609c812b195220cc4a988a30133015405d405f8d1a0fec02f85cd0ade06c42da86410666133c2518699032a04c40e2809902b6204c46a88d3111e01542a08b191006200437687b1196604cc2ab80c90172044c23f8b8d0e1203a400d8a610f910266267886f10d602644ed816510d906560b781b7032905960898164836f1a642a08b191406320202fc4cf0272017c0b78131038a056c40988cf11a6223c46f80550b8e1504192415b8666080202fc333099e15f40d6813110de21ac02f82ed02b506b6654819482b72e0c346815b0776044c3b289db06d21e643e188d311be09142a08266832b236c45189db0132044c45f816585da056e5c183bb15561d9c02a89a912a6318c43d41518d16028c5b987dd0d56056a03dc00502360544672807b023600141f984e5149a0592062c56f0b9a1a34062416589ca1b3c00188a9131a25644b68945107e01542e384db07f202ec052820705da09e4126832080f7046c002815100f5056e24e84a682a313942f08a4b07e5050e41288fa80f733941f9811b000a0bfc272868d0d9e0ccc52585c1115201ec122836080f7000c03d805512b101ee04c807b118a06dc17689a50775046e1db819f00fa067c00280030236007c46c81270bc2050c27984328287049c2798a4a8237067c002800302363392098c8db11060e145ab8b75143612b208dc3a5003e254446c8975114223cc02a89db038a138c04c8113117a0bb455540fd8ede1d4c5ea8b8d10e634cc0668b40817706dc06b890115fe04d410581ac80f7238407e88888077030c03d4005800a00ec45580bb19ca262c697895b130a1a34199854104360d8c1b0827f131d02ee00282c28077))) (q (ReplayFast.packedGroup 6 0x1a6400181270742045c02081c509b215040518139070e27ac28285170a12043c03a84bd019226ec45882f304ea007413640758cfe12740e5825f024501061068833127225844c080fd00860c5c2e2856518f61d8445f86110a0a051c51580411105014634c8003102a236c46e81c503ce0e8426c8541115a045c25089eb00a6141402080e4807f000c0028127033e1b3c61483fd132200fc27685df07c6108c20e80ad00d6156c340403f8d320014001819f0d9e13b401e82ff182e22a44c68989116e06ec2b280a5016a045a01ec005076e0144273803d038e0edc002805109ce00f405d80030002049c1fe803f1a5e1d2c34e83a50d32000c47a8819038a13642a081e7074232a44f588af022e21c428280df01ce0e5201ec003024e0014000803d07e500fe2ef83e30846107401f80ad01c60424035403d8d1a2dd41958a5b18520d8401e8b7a80a303a4000868d16ea0cac52d802f06c207bc00f87ed017e276a025cbc1011d00f60488b8513b5000601e809d000a0ffc001805104d603c40258079048203b423981c5074213642a083a5022e0e1c47b88ef07160e34457887104260ea41d380d71202355c1a3809b0ea21bc437d86eb0f62000403a871d0a1605640b940f1800a014401e809d14a2139c673807881db1af435f81d880a300f407680f10d9222a400181c519ca0e2c1c688c500a22222078c04b15f200f2076c03d0d62027466f4079876e01f4174404b99ce00f600280790bd600f406284e701d900f600280790bd6012c2738a4b0d32000c04e83ff007a02cc23987e90fea1fcc0e289df0ede1ec45d383bb07520e941d3881709b215042ab857b013e1e2a01ec00500f217ac02584e71496000c04e803d048211cc0e2869d09b215041d28139070e3294474804310e222bc1c48312807b001403c85eb0096139c5258003013a00f404e847280f301e40998991018a00141f184e70bbe000c09383a1074a045c47e868d066604bc1fe856f148e0f8407887e7139903f634c87e913be2e9c3fa88a3106624e407e4133800a012c27380790bbe000c09381331abe06bc097413389ce177c525412f87c6176c21184890cb601ac61c8cc0809702740018127076e2d1400f897500960e8408b8385011f32a44404079800a023c03c8991074a310447e40f98042013c3da86e50aae15ec62a40998a822b6c64f80c90eca1d9c3b681dd0f620cfc2aa866b0ce2141452b84dc80f3026404e80788147318c06b8b3480f3000c0518079113a203444b88a5074213640218117195222341c4886a80f3000c05181c501f220dc49e896507ea0a741d081170712247c46080791426327a07cc003038a1a640f3820d0742045c26c8541027232a41c389eb0a2e1424097811b0b4203e2097c877071222d208dc4d90d3207142a089eb0a12145c1c38ca9078a01e207cc20d0d32079c0878389116a03e4461410f841a1a64443887701f3171469d826d0ece2772051c8a312fe08344b089391066000c1d0804301fa045c45f87f507122a0463d80a311050266002809d011e139c1db86d50bca0264076ca4b1a5d026604e80030d3203b446e888f11b6079c00183a109b2045c654809881db001404e83b70daa179404784e71496000c3a584730d3a33941c1869903ce0e94457408f813a0edc03e809d000a0edc36a85e5011e292c074c01f06ed023e26780c5003e023c46c40c5803e25f2047c09d00061a6400f897712ea22840f383a11952023c08b40bb8d1a2c0a04ec6cb013902c6064899c813b001404e841707e502760cf8003013a001436780b11322251441f896d115202cc07e87f481672a043b086090a0a0762058c0050006067c367809d067a13b44c888a9131222dc67280a5928a20fc4b683a511f603f402187f5014a2a0463d80a38c22051a04ec6cb033e0bfc00284ed013a0f8c051834d16a23192051cd2318c9027667283830d9e231400286cf13221a641d288fb082e30a445480ed13190266047886f071222b2047c385070621b203dc68d186606b2025c07d11b100ee00f8974800b001400183a1074a045c01d809900f616e41db8af9011e178435481270d1a0ccc05187a51a2e292c36483630d962e0c02584cf1112044c06182b301ae04bc1bd8713055a077408781fd068d026600180050742045c1d285b900f6027457c812701461b2c3648131115225644a2883f111225b404c405181ae2b6a01dc667074a05e4093803b014616e201dc3a5007601ec57c86b10d961b2466f88fb128a20fc4b6868d06660fdc028898c80971b24354833306c6030c07c837480770e9403d803b0cce2be416380b11746138c0258b4e8163136c059804b0161028e34681e5014502ce36588a28097015402540b18d96220a025c901041a20dc49e8965017500ee1d2804b11ee224447685c900aa00ec0e286cb11e9012e159807b003e049c346804b1136234c4a882ed1656028c6ab887a8097049c159868d00f6136c04e80a3074e0ea405881c50a820e1c0598b21018a229444e889710d6035c6ab8901068e0bc402587510e9e2ab43d8899f025e15ec2ab850b069204541b3840b0c1a1622062c05505da240456785c9110902ce44788dd0b92015401d40b1824e0acc346807b013a028c365897f1146172402a8b830075028e19986a90a6a0e340fd86c106e6) (q (ReplayFast.packedGroup 6 0x16541f18a4b01d104d63ac89268087010c3c981338fde318a097c541099904a61c488bb053e0dc200ec613147e1fd43f787530f76007419f412380a6011408287d88237177c562410d999a0132085c3f9172103f607388cd01fa2494494802f03fa043411d823f13aa2d2408d81f50215046e49581e905662254064881f123a245c0b780fb00a6214c47f8b110e92265c3ae87ef19721d8463d87f908a2043e34c831d075a0ebc28486df08621e2438f874105361b941b6804f0386055c05e8b06821b24a40878929197203f4492885301ce23340fe810d01e621d40518b4a821b039c466802f019207f43ec821911662d2c3098d4c81fb24a401780fd043a1f6407988750d92031449540fd92521b2449580e7119a03240fe8347132e1fbc07e891b021a043e367804c821b22544298cb90192039c46681fd068e1d44556802f103e247448b84e319361c6c15c81b310ea03cc3ec82211166265c3f7874913be1a64540876118ea114428485510df103f649486c9125603f42db810387c61a0c24d8d0307c218645af40fd8bb224a207cc67d0ae20dd415740e783fa039c01780f50fb2088c10f834d069607c407c88b281e306e407840f9924a03d43ec81e9112a041c43a810110a6032440f891d122e332c49181b901f223fc5a4892b01e3146c07840f990a6248c5a588750a36184c0dc83730d2e1ae4002c7f30f620012078c6130d3e1ae43fa87270e8a01c40a980ed852a0b9c15b40e9924e16fc47340e781ea1462071c10512522d2c34c80e30fea28fc54086b7124a182428285d907da340c26040e3819e22541038699020a006c40f891d122e1d4c4e0801f068e19c407287e90fe6038c3cc87b11236139c1f284c30a0a00142a084d902521322072cc751645038e02a84e3040e1d4c57388e70d1a270418f866f06321cf4376801b103e247448b87ef0f76035c49283ed01be249c2e3827d0502093417780991035037e2ec856f148e036630c8625021a2d7a06bc5c9180d033e2f388d7124a184c51f82130fd21fd43f787990ea61eec4de8ae70cde19c447381bf0b121a345258d35099e246c2a08403098d01160798044818b2f94666851b18c601343f988530f6202fe0dc80048177249449588b311fe184c4ca40b5846e088c1e640af834205b2052c107093a13044978992813b068c091409b83de07cc1b04099833224da047c6030d1102262588d0280f3089c0408457190601d430d800c808b0e2419d804480eb14a469540738452235c1e7896a80d717a411483e30fc9016e51e89b51365014622f863a809714a45b1401f91a20d04066801e80932b9c1018ae70422206a01ac05b044e00d2021c0d91569010616b82cd0c360ac201fc199015d00ee067832300761c0201ec103046e0d5201dc1eb06b500de3558d20803f1b6c4688203067d00763378588800b13644eb40038a0a0102000c005003a00043458c73006d00061d28001003e16e2000c005006e139c1fe801f000600742f5803b000211cc0e283a511fa00f426c854107c602cc20e87f308f22eba01ec8f511fa206446488ef102e23a447b81c509b2150434c8043195227ac18988af011e21c2000c00509ce007c00e800113ce308433d834f074a01ca01dc01f07e500de074801f800a00743468c73003e05e4062401f803e001400e868d18e6000c09387a50002105c01d8079168a012c52d401d803a1b9c01b868d000a187c00e868d0002000c09383a1022e1aa419983750186072a012c4e70bbe009201bc1790039009e32684bb07be258a010c019043e231200ec03f003a2614455803d11c6000c093800500f2009c4c5820d0742045c2a084d9038a210c4a48971108a139c00f8001074a23f41d483a70d1a00842ea8099118e2cbc01b888b0a4e014201bc003038a00141ff80f912010086455820d0742045c00183a511fa0ccc421894912e20014093898f0b8a1594010888b00ea3564515887f0a621f8435589fc80430e9c1d4854109b207144808d570042013c13887b50f9a16a43218348803b000c0938005007a00fc03c801d004f139c2ef81af004b0f8c211841d015a01ac01380251821007634c8005007a00fc03c84e7000600041db801d04821d2c2398b031aba079c33d86790cea0e94189837506e600dc4578161054635643ee401d807a1a6401f80790006000400283b7003a1b54024889d101a225c451888f114a07141d084d90a82010c08b8ca513d62234199863110d6141469f878707be120c1294049807e00f403c8005003a168434c84e700060124044893d12ca25fc41c81c507ea0e8426c85410236045c4f5808f123d0226106869900060e8408b8089038a079c26c8541014604e44f5811b0a0a208c43b88b500a3014c0284089841a20cc49c8961106a03f404480430ec2025c17981c1117e14145228d57019219a4441404980f2001434c84e70006205446d88dd038a079c1d084d90a8222b408b804913d6023e029850500a3039c072401d8d1a00f434c8005007e01e427380030002049c00e889d101a225c40788a3111e22940e283a109b2150408b8ca513d6010c4358505111a01d4020c05301c90076346803d0d32001401f807909ce000c000812700a200744bf8839038a0fd41d084d90a82045c4f580750a0a12f407280c900a62b6c460401d841a) (ReplayFast.packedGroup 6 0x214c34c881f123a245c02f87c306c60d840618245008202a455b80830a52249c5488b5e80bf0c743a487e913660cfc68580db1915016e34688530fb20cd415a87a506c2249c44a824503de171c1fc8055009205dc49287350ba500f65bc88cd11fe0c740b782b3103e247448b803d019203f4079805b06821f6428b8749132e07a43ae87ef0092249463d810f0b262252024c573137100f65bc88cd11fe0c7401e808300fe01243ec805f16be126c29484bc80bf1a64152861b00be18f419f85050e9212f44ef89051665017e2bc81fd167e26e41828b3c8093208424e84bd0242141429482fb012a18f45af82a1059d00f647f831d104200f424e84bd02421414294853305f618f45af81fd0c360b5a01ec8ff063a1f6402485050a5214cc31e8b5f03fa0a9430d82d4803700145bc88cd1252333403e81050102006c01e4049897a064c0c8849b015d00f634686c91a6a071c34a85e70bb2196433082d705a60a1c68984988037006c0028b79119a24a4666807d007623fc18e804d17ca2d2c34688530d32207c48e8917099e1a4c27381af123600f430486270d6a24943fa87f30ea61ec41d783ad067e055c238403d810204144298929104200f4024889500aa017c006849b0a5213040c8803302be195a02fc541063a24a448e89170bde2a4449383f90796171c0bb87490eea1fa419f8415147a2a0422583e680930acc50a8456807b041400483eb0a6620a40c9809d06c500ee346804d0666014c1c4804502461f640408075007614cc02f8190807720845af88110d56186c169830b100d007649085130d3215042488119181a29941d983b103861e8c3cd86fb0eb6266c5f780dd00750016002803d11cd001600e8ccd009a214c05d88b317ca2d2c098815b10ea146c0dc807b009a214c4928005147d00fe1c28874807b0074666804d10a602ec4598b4b17ca00f4492803f10ea08940a3403f947e1fcc3d8804d10a6146c05f403d86b23334494804d10a602ec00e832d17ca2d2c2ec803d044a21d401f80e909ce06bc1a9891b045a22540958134807f032401f87f50dda30c201ecccd009a214c05d801d065a2f945a58921008621d41c2803d16ae286c3ec403f820e042407a88750fb2146c68e81d4803b22cc6668929009a214c5a58be5119a01f400e88e70636144449285d9007e139c05983e302061fd425f8753016100fe08c831b0d32207c48e891712360fec00f89270d1615bc2da85bb0c82091458c875706b5007e1d883b3023213642a0831b0d320fe426687a3139e1d4c3ad87fd00920d6c58c85a316b100766668929119a01f40268be50d922d2c42980bb11661a6440f891d122e0ccc34680f901be0e7c0718541003a246c1fd80cf124a035c49383f90796036434185730fb203cc0b080c7022613343d1879b0f32273c3a986ed13521ea43fe86b701ca31d40ab82d90a2e007c4fd80db007d03e6346807d009a214c2718d351235037e3468ccd125201f469a80f8803b139c5288895040e179434686990a82037c4928613147e00743f487f50fde0f443a987bb067e0d1c11586710192249c60784dc81bf139c528868d066600941f180df07f903e66668929009a214c05d833317ca01f44598b4b0d32246c1fd8541019e249406b892707f2036433e857301ce21d407187d902c203e41bc40e78372329206cc5d90d1a0ccc07380d90b31039e346833307da02e434489cd091e12744b389d10fb2186415586411665035e2ec868d0666037c2b78a9102c9033e3468613147e084c3fa87ef0ea61eec19f82bb0cde249c06b8ca1112902ee0a9810d12521b2447f88b316961a645f28ccd103e247448b80cf112a04c407388cd040e2a9c18e863d0e921d3c4cb85170a12277c37487ef075e0eb405d8c7513f60bbc059804f0502246c2e381598a82312a0abc1c31a6a246c271847f14a904c60a38b4a819f033c490807d0086233443a8b7516ae1462067c1270d1a34d409880cf119a039e5ba80e714b5033e3468d351236179c3d281af018a21d406787d9066e03cc1b181850226030c49380a907f21414259812e82a7054447f410d91fe04340a8c3ab11cd043649486c9073622cc5f28b4b0d1a02944908d3500f6246c4928153147d029609c8b4a80f71a3449485d90d2a133c5a586990d922f94195810d10a6208440f891d122e34d40ab81af02b2246c459807b17ee296c0a88541112a07f41118237014a01543ec83d10b221a2405c88ff073a04840b68927152216d42dd89670c82192c12284f5163202541b188030ff6200404b81130e7a26a43bd87b1025e1adc63a851702e609ec203855703660eb44fd4173935231d417383af13f505b61fc85c7082605dc3ba40b98d5602e2052c223046e1f642a0832b098205b42cc8a470cfa249c05283f90b8e21d40bb87a9190105b630c88790b1e2d7c27d868882b303f408480f5097227fc3ec41578466189c6178bf682a71504086885309c61a3419587e90fde1fcc3cc87bb0f62320443a8363081e2de408989271166132410d866d01ae22520a8c147091e1a0c34984cf17ee07f4346832b10421394273849d1a02248c48d80b506c2225449281ef0b921f6411888b30d3215040df8a3f0aca335c3f44147924204e62008be481d3106444a810d10a620846128a4d044608dc3ec849d097e)))) (q (q (ReplayFast.packedGroup 6 0x242c005c33906760062004c03506e224a401a8009169217ec03f88fb0c12002c470831b00560f441f68033005a0f944c48639059a0c0445488b71ab60cfc4d0858a805718242fd807f11f6264400588e101621a642f7802b0096141429789830d661fa43f9879913be1ec448586870302264434c84cf002220fc4a284e709d6256443381190a8204bc58c83b10992154c1fc849707ad012e414890a80572ce43438829097e13944fc4009806a24a4366837100a200ac0178009086e059c025863a801300d449486cd06e20144082800902d6069402f807f0cea1bd202fc9910c1206c2028c37100be0144343882910f213f45b1405186e619fc0a9400b80160024196808706aa11641188638809705ec166403592521b342fe892900a200d4048845f00950246082805111f617f402f89910c1220a42618d3f099e2d8c231819303ae077c43389830982123c54081190ddd01462fe805f0666051c028405f87da116c31b40518012017c26184eb00a1017e00480ff00a317f43468c770dea2a2404e82c1077d00d64c885fd00160024304892911f600d41f6805f00a218ec1568437012205ac09f81b18362042447041b191f602c654580b0827f04fc414837480bf0fb447d85fd0c120b14160863314222d8c470849b15021fd43f987530f6202c426084bf0a0a14942678265130500d64c885fd0c12262431c8637053e0b1416082c9128628444708a8b08be313445480b1105221e401a867f012a0bdc1df4007800e017a03cc00700f1016e003805a816b001c05a4129800e04a209dc0070275024e0038092835b001c36b4133800e04ca0d1c007162504ae003812a8343001c478419f800e1aba0cac00705f9061e00388ba830b001c60940e5800e03920b4c00702d105ee003885c82f3001c1e44173800e10fa0b6c0070881059600383cc82c7001c183415f800e10d20adc00705f10566003883c82af001c5054095800e02520a9c87916c618dc59489e4829721e45b1414788be2ca45b141038312238203dcd4f11cd00462a181990aa9003e36886930205001e0088007001e0004669405f8b4201ea020c04100bd00e62d0803882870a3402f41358a0e017a099c2cb00bd04c6147805e82570fbc02f412388ee017a090c7cb00bd04561ea805e821f29c402f410d87ee017a081cb7300bd03f6523805e81f316f402f40f1949a017a074cc0300bd039644f805e81c72ddc02f40df84c6017a06ec26100bd036612d805e81af16842f640cf8b9a017a066c68b00bd031e2eb805e818b175402f40bf8b76017a05dc5b500bd02de2ba805e816715bc02f40af8b420ff2054c1c30811008e0118302811f00043ec408d90ce050c454407f86660dca03ec5410a0101ee63b86f506660be41bf8d13023a075c550407982f604a2002c005067d01d640e834680e70e0421d406d863a0db2035c20901e1017e02f83b719a9017e000892680b70e24094818e809b135c23f855280931a643b081e30fd101163dc89a91551010e29983df195d008e0668022808315bc559403d863a2e8201dcbf51879007635086131449005e1db8be4802b11dc2758a51011900362228017001a00541e483cd0975006e4a7806d0cde2bba002c9970265000e48b891d103e2d2c5f28ccd009a214c00d88e7003a006c0028003119a054c1c1832d007a00ec08483da807b0cb41c18b5a80770e0c4f387d88007006c0a9804109ce24a45a58ccd17ca001400d803b124a239c18d804d10a6208401e8895041a34d4051863d0cf2000c43a404192522d2c6668be5000a006c01d892511ce0c6c02688530d32245c48d815111fe00f444a820d0b920154626863d129e1d243a785170a12182c4ef86e9153a056201ec00505663334494804d16962854062887500a60e24022812300f21f6201dc04d11ce1b2441085d90c4e00ec01e80c505c621d40398045075623fa01ec91b009a214c4738895035e0eac3ac88ff124e04ac0e3403b8bb201ac0d7802480373334494804d10a62d2c5f2801b10ea010c49081b90a361a3434c8d351236138c664401b92522d2c6668be5000a1a34159804d10a61a6440f891d122e2de4466807d007623fc00d804100ea133c34984e71236150402d803d03fa012444a8a1511ae0a3467b8925124e09142e183f9077205dc08a805e80eb24a45a58ccd17ca001400d804116f2233403e803b11fe01343468593119a2254024803d10a501260fe820d124a17643f2804915ad01065bc88cd00fa00ec47f804d0d1a214c410849d066e03cc09082fb007a07f402084bd0a52061c2998b5f0c360b44302808e80830134429868d16f2233403e803b11fe1274079803d03fa048419b80b70d32207c48e8917099e1a4c27381af0a96246c02087e900be28f449285050fca052c03a89b880831a3434c879913be2c643208363022604bc1fc8927194216d444a856f041a249201ec31d0d32207c48e891700f5006e0028b79119a24a4666807d007623fc18e804d17ca2d2c34688530d32207c48e8917003600f4267869309ce246c2a0805b093a03cc090854b008207f403dc63d067e145c28487490ea2265c4ef87b10fde0ebc1d68b1902ae1f3c5404041904203cc24e812105f60cdc05b84e7123606bc5bc88cd0d1a010449287e5029626e425b807592ce19f40b1404191fe) (q (ReplayFast.packedGroup 6 0x4ac00a800d0056068c09b82590d1a2f34049828713121cb44bd401580260a24525400d8046047c0d08013029e00bc1df8017069a1b4434687a5002a1a34009802f0046047408886cd0f4a05b40b9815f018a0032011ca29034600c40a684cf006213ac011802c8063004c1418a26804728a40d181450da225ec3468a2f0256004c01780151112145406483f90a82311200ac0eb0031004e00b80650046095412c801500621a3406483b70da2188465f84d10922004c03e878e802b068c02f80150291008e011828b00c600c4346815880cb019408f814103421a4c149406580621a341b14031826200c41458293010e0d74349814c806306840e88131023e05140648c930cf606541428685026603fc07b80310b3a0cac26783010666050c46588dd115a23644378065140d050e1878333063204ac1db8913142a25ec4c486a50426159410b834482670c3c19a85b082631b4419b833504ad04ae0998143026604ac031828902620392095c0c70255055e24e816480171a1c128800a80a3222446280511225028605081570aa900fe0bf837d007d05fe60588fe81431554050855282df184c0b740db8416036c571417782fe04a20b7c213003505ae2f18a3082d325ec3688001124105560808287029e2c2c57940c189fe0302065c155019605d20b3c32b0d1a1a22042c08511320642058c6d112b101ae058806a82bb02c437f4157816207220a9c0b11331052e0588246828f02c45de413f816227ea09ec0b10dc9048605886fa821f02c43c1410d81621b82081c0011165016e066805a81cf14a45f940c58a9a14ea061c54d091903062a68474817315342a540418452010205ac6d1015102c605486d112d902a60008002813b1a340a8409787c613a40ab409186fe058c16640878346096409e8a2880ff04041a940658c261a7c28f8adc80bf078429c405b818a1a52028c16302f60afc0ae805a8097285c08084eb06a20d5c343832f027612fa01ac49d016a27ca016c00117c900ae33c868703c20562011c1a1023e289a00ac11f01290046251801109d6139c272886712b20fec3498113023223ec34686f5122628a41db8b4b002a09dc470802101b2043c0988364802b260c4448015021900464bd8113076e0484008868d11f604644338b9711121b4c5a5801517c900460898121076e1a5463985c112b22d2c6668be507f2135c2a0801511120044015817700590056057802309ce0054528802d90ce046447d40238a821a644ac83f90046277c16c86c70c8600b2011c7e918c500463f487a912b20fe45f2854116961a644948011089e04bc29f87610d6a145c02587ff0e5600d445485c704ce31241268022806b044c4bd816f0056219c08c803511f6244c346830c805713ac5cb401196961a645f28541139e1ff4363864312521ea400887e912b20fe4057813912f61adc2a08699139e1ff416c87a90eea1414284851700562a544338c7908fe13ac07d874d082100861fc8be509b202bc2a08b4b0d32039c4448139079625ec01087a90fd228f435a8517006a04bc4e787fd075e0eb43638643005500d644483f90a82044c08c88fb00961ffc39583ad144e00d412286430be616ba025c54105b21b1c011c643006900865a5813912f62f942a084d901ce222419e83f912521e6409783ab022623ec51381770d1a008412a85c10b860d8c4c4833711ae0062010c8e1063a1a3426c8127015e150434c896d107e2514454802312b2139c52e80250b82262445b80210aca18f43a487db0a0a0a42011c4d90a821a641fc85c7189205dc32187490fd2008c19f402b8a821e643d487a30dda24a44b689450a12145c3928a950ebe070c2ab847f12b200ac27381270f461d4c1d588fb04ee29444708025031100ae1da8119015100461d983af002223ec48985130d1a0c341c0897b0056049c01c4035928a25b4392897b09ae00d42ab847f033a2a5201ac11312da20fc0d581970df6070c43384eb16a500b628d84d70a82329463183cb033206f43f98a950f6215fa015c68d0dea31dc199886709d60474016802b04aa056411c8018805b0ef40eb8311034500ae3468867076e2d2c37a811f023a13ac4f68c7706661b4c4c1802b04ba0b7c00c80ff029e00a44188c0f139a308a015c5410dea047c08e836b06b20edc4b6883f012a025c11c801901ba07e40fb802b019203ec444851b18c601243fa86ff0e4e06640cd817480571bd408f8095023a0ccc0a780ab00ca01cc06b8a9f017220c2010c103003f09dc65d888880272d2c5748be48013244c5a48929001200ac0098019003e2d8c31d86ad1675007e4c8800900160084470892900260064015896d107e25140168035099e139c27584e512b20fec43380c313061504073888900a6231431c857300960334346801f11f5012e4b6883f128a1bd447d801f001d00d622d845f13220024005802111c224a400980190c1212ec261867f01922a043fa8753133a23ec1b981f718ed00b622d846308be26443048a810fea1fcc3a987b1005a133c27584e510ce260c2a08c8106e222241548187031d00b625d84c30cfe0324121899d11f5004e005802b002612740168991093a051c1ba86ad0da62d8c4c1845b10f212ec07980ef099e2224662886680430d3c4f3845900420acc31c402d803205a4060814a8057) (ReplayFast.packedGroup 6 0x184c10480710fde1eec39387e90a3606e402583af019601ac06a86d901da0482068c4010015030e0498007008203440b4800d0c261ac406183170b82010c0668a5c81a3024c02080010006005c62e80c7800a0162062c09701060062039c07306e100ee01d8b62818702d40b78990817302d447d40b7808601a203fc07f010902c603c807f009102b60598166805f033406780b9005d02ae1fc84db0825019e211841d00ce030a026c04d0205029e2ff864e814302cc06780cd016a02fc05d80e905c2193c2fc81d481230634048409b839a0242040c0810121025e0828090811f076c048408d87220242041c0f3012101fe041809080f314cc048407382fa0242037c1610121011628b8044801f1a44007406d819e023a028c0b100a10046008808c80271aac0094065816a2562031c0b5107d016605a886680a702d44a2404d80a60242009c0ef0025012e1048569052e0c9c5dc81ed04e60ada024c1930121011e0458372808b11342248c70808702d46ad403d8b8e256201dc529012100de2b3860d0b0900a60838090800b00045f2800508020102006c0b51311002e05a8990800b00140204007816a01a2002c0b5000a13ac4bd4005805a000465f86b1016a31ac34c809d00de011c2be8069001a00c42b28005022e00743b080210fd21fd404988b7007a1d4c58883f1091e27d2002c0310aca02d403485c5013a01140498059000a001c47d4005816a01a401885c50aca01140498059011602742be88b7001600a40318005006e02440218d3f16c5003635880b518d6027401d800d11f60eac08b80298052024c022c37d009500a605a806900de083418d8183000a022c04881d70052039c29983bf16c603bc07e400d816a01a42be8d5b12b220fc4a286b118d60274037868d13da035c0068093116e150402487ab135201146318a3d0122045c0eb80f88093135c1ac86990002049c026855503321d8402487e90fea0574050813d021a1d744ef875316221f5c58c80e101a205c432386db053201b2006c0310096040403983bd029e0524006868700ca107c03f407380960ef40aa40478d6202d4635809d00de1a642a08069128a20fc4c480f1015e011c048807907c601cc4ac407981e202d403c89590236025c2d285df0cf2044420e8423015a030a03cc0b5107e251403485410d3201ce2e384d707f23124322864300e604bc29f819d194a02dc0de847b027d01ce386879a808f03c42a0806f016a03ec0eb8b97029e044c0238073097e2d44247811b0ec225643f484d700f101ce03483d107c625642e384d707f2240c097402981f600a4261406f8a0a026c014851b012100a607d81d7172e053c25e8a19005219e44f6841b00de02ac053818b00e62aba04ec0b50021026e282851b098603ec048405d80ba024605a8888811f033405980f1001e02e4071400d819a0034010832b14b62fdc07283bd0136288406340078d1a001a022c2090c26011203bc3b7063601ea034c01111510086010805f8002015e00186cd00061b4400f402180ae00840628091011e042402f835680af1b34010c00100ae017c03480a90042279c669405780ae0cb403b834e80af045c04e8021022a0d5c08483ab00ad027608e8001022e02741958150813b045c04e80f506a50476000832f00060456010834e81eb042407a819e8223116c22f84ba808300045a5402b808200aa003c007005500de01b802a82072cec01540ff82f600aa07ec163005503e60ad802a81ef2cbc01540ef854e00aa040c08100550366151802a818f0acc11e408585a600aa041c083005501de1c1802a80d3087c015405f846200aa02ec3930055014e1c4802a80430e3c015401f92f603bc4c84011815202941db8cbd003e045c01088fb00be238418d8b4b002e004401188890702002402982b30a2226242f082e311ae00640ab80f302c221fc042405387020edc0158a1500a60efa008ccbd002e15041db80210022219c02e8123111202bc07b80690fd225643cc83f909ae133202fca9706fa279c03b4021803e045c346800d0d9a0c34433899100be222200fccbd076e0eac47d868d001a31cc433895909b61a945a580170042150400f88e080431a3463983fb12b2008406380d901f2045405f405f8046005a02ec867001a23ec02e838104dd01761db801716961004433800d03ae32f407d84eb00be05240a78947145a017423040f798c62d2a052c001014903be000813881d70a7c01540978d06094404b40c5872e00aa048ca39005501e63cc846680a7014c0bb8187025201e414f816102fa024409d88291ac6130201fc117007e354a002c31b000903066048a8480d3139c2f58aeb00d20f7c21280c303c23464077805e811f279c04740938126238205cc5f90175021e1d9814b010e0d6a05bcc870aa502c6184802a81170dfc015403b8172022c0e881a90075024e36880011199021e191814680b7087402d407d89ce009a032c49d0249018e0d380c080b715cc0b5403189ce016a017c0cf01f900ae46286d10205008e26c8cc4802b06e40968c62802702dc303400d8026003405840138d1a004c09580690bd631cc08d84f1015e114a006c023023a004c368800d045e087400c400d80460034368812b09d6133c089801303fa26244bd83f9163a34145b6400d8046047c1ff801303fa))) (q (q (ReplayFast.packedGroup 5 0x1b34054801701a205a405486cd015200040668025016a00a40d78695006a02ec007802f088617e4001801d0066061401040018002002400580150126182434c86b50fea1d4c0038b1f0171002606680250052009c04e802c800300ac0548001016a02e41d5811701160022015c025019a00a4013802b005b06bc09a4015804a02d400a8a4b035e00b40178038802b02a401281af006a005401b402f8d1a00a405f80bb01be029a001c02f000500e60568002806f0284001403580da000a015c02b000500c602d8002805b00d400140298166000a013c0e300050096067800280432964001401d8112000a00dc0250005006621e8002802b08b4001401387c6000a006c5df000702a4366800500b2003400180210126001c1068013005a028c00540138152014c366800b0026031c001800d000e0054010801901260834060811704d6049c001805d0d1a00e200cc00d000e000c0108093041a00542e2801b00c6000c0108093005a145c2848505001a001c00a85c5018e0174304860b0032045c0288029077d0066006810f00321d3c37487510f62083401683af075a04fc02785410502136404f4015814a05a400e8007001a004c0018021012608340608117000601741db8015016a002200ac00300ba03dc01480b518ee005406e80c4803b003400380030042024c10680c7004e006c031802d0a820072013c0130d1a001c05285c1008629740b4401d805a145c2848699001a182c0878c4b0fee00661068075136d004e003800b00be000c0098031076e01ec006820d00060c6c03183ab022e02d401380c9012e020c085801900ca18f402684e70a0a0072013c003018e0eac1db805d016a00240148015000603bc35580270c82351c02340138006004c018c0210125004e063805f000601741db800d041a02d403d807700c60eac08b80090052004c04b8083003218f408180d90a0a1ab4355805100fe2d8a009c013002900a602e809b011e03fc04a80eb00e6021200ac0b500060054058803a8027000c0098641004f00b434c800d09b2046458c88030ea61bb43ad80db06863524043401580060054048804909ce01bc04080d3035a009c260401d8d560072013c67f0205007e0ab807c802b252c0268014803b19fc3568026802b01242618091010201bc0bc4003805a030c00680010006014c031800500b202d40348209005206e402086b10c261a6428d804b003e318c00e81170fea1fbc3f9803106fa354c39387bb0f62019405b80c900aa138c01b8bb90b1605d400a850b017a054a014c0c3016a0004001808d16961ac400f802914b600fc1d580b88097003451f87f50e8a) (ReplayFast.packedGroup 2 0x28f2006c00107f215043cc87c304ce140c2664009800202d400880038d9a005c0028003001a21a40048c1912f9003600180090046100442f4009801a06bc00d84e70026003405a806718e6115457e4003800a005c00083b7015e015c00680b50026139c00d801900ce00c40308437087201e400f40018152)) (q (ReplayFast.packedGroup 1 0x2405a83b7000e219c4ac803d00020fe42a084e3000e015405a883f06b2002c62486990c8a190c00687110eea1fa457d80ab008a02640ae8a950a12) (ReplayFast.packedGroup 0 0xa9000a005c36680010006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h31 h43 h56 h58 h60 h63 h64 h92 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,Z1819,(R u101 Z2742 101)⟩,⟨⟨Z290,Z3971,Z290,Z290⟩,(R Z996 u28 28),(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨Z482,Z4051,Z482,Z482⟩,Z1219,(R u101 Z2320 101),Z3388⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,Z1529,Z2560,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3910,(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,Z1867,Z2788⟩,⟨⟨(R u7 Z343 7),Z3990,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1053,(R Z2112 u107 107),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z531,Z4070,Z531,Z531⟩,(R u57 Z1245 57),Z2349,Z3452⟩,⟨(R u71 Z733 71),(R u63 (R u31 Z1557 31) 63),Z2594,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3932 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,(R u101 Z1899 101),Z2806⟩,⟨⟨(R u65 Z418 65),Z4011,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z581,Z4093,Z581,Z581⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 (R u43 Z2388 43) 63),Z3524⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2647,Z3783⟩⟩,⟨⟨⟨Z183,Z3953,Z183,Z183⟩,Z958,(R u101 Z1940 101),(R u128 Z2903 128)⟩,⟨⟨Z457,(R Z4030 u56 56),Z457,Z457⟩,(R u71 Z1174 71),Z2238,Z3325⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R (R Z1389 u92 92) u95 95),Z2483,Z3610⟩,⟨Z801,Z1750,(R u124 Z2688 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,Z877,Z1830,Z2753⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3976 u56 56),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1012,Z2056,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,Z1223,Z2332,Z3415⟩,⟨⟨Z699,(R Z4154 u56 56),Z699,Z699⟩,Z1534,(R Z2566 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R u37 Z1873 37),Z2793⟩,⟨⟨(R u71 Z362 71),(R Z3995 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,(R Z2138 u58 58),(R u121 Z3138 121)⟩,⟨⟨Z547,(R Z4075 u56 56),Z547,Z547⟩,(R u57 Z1254 57),Z2362,Z3469⟩,⟨(R u71 Z749 71),(R u63 (R u31 Z1563 31) 63),(R Z2616 u59 59),Z3758⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z921,(R u37 Z1906 37),Z2833⟩,⟨⟨Z440,Z4017,Z440,Z440⟩,Z1112,(R (R u43 Z2193 43) u59 59),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R Z595 u92 92),Z4099,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1319,(R Z2432 u127 127),Z3563⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2663,Z3789⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,Z1184,Z2264,Z3335⟩,⟨⟨Z644,Z4122,Z644,Z644⟩,(R Z1393 u95 95),(R u57 Z2497 57),Z3616⟩,⟨Z811,Z1755,Z2692,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z881,Z1840,Z2770⟩,⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1021 u92 92),(R u57 (R u43 Z2067 43) 57),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,Z1227,Z2340,Z3432⟩,⟨⟨Z703,(R Z4163 u56 56),Z703,Z703⟩,Z1538,Z2577,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,Z907,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨(R u71 Z369 71),Z4001,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1075 u69 69),Z2145,Z3158⟩,⟨⟨(R Z570 u28 28),Z4082,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),Z2372,Z3503⟩,⟨Z764,(R u63 (R u31 Z1571 31) 63),Z2624,Z3762⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z938,(R u37 Z1913 37),(R Z2858 u127 127)⟩,⟨⟨Z446,Z4021,Z446,Z446⟩,Z1125,(R u43 Z2224 43),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,(R (R Z1337 u92 92) u122 122),Z2439,Z3569⟩,⟨Z790,Z1712,(R u124 Z2678 124),Z3820⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,Z976,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,Z1196,(R u124 Z2269 124),Z3351⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,(R Z1494 u95 95),(R u121 Z2519 121),Z3620⟩,⟨(R u65 Z843 65),Z1760,(R u37 Z2703 37),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1859,Z2780⟩,⟨⟨(R u7 Z339 7),Z3986,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1041,(R u57 (R u43 Z2080 43) 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u43 Z503 43),Z4066,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1235,Z2344,Z3437⟩,⟨(R u31 (R u7 Z713 7) 31),Z1545,(R Z2588 u122 122),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z911,(R u101 Z1892 101),Z2801⟩,⟨⟨(R u1 Z389 1),Z4005,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1102 u30 30),Z2158,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z574,Z4089,Z574,Z574⟩,(R u121 Z1279 121),Z2376,Z3510⟩,⟨Z771,(R u31 Z1614 31),Z2643,Z3776⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,Z948,(R u101 Z1936 101),(R u128 Z2896 128)⟩,⟨⟨Z453,Z4025,Z453,Z453⟩,(R u31 (R u7 Z1149 7) 31),(R u43 Z2230 43),Z3319⟩,⟨⟨(R Z625 u5 5),(R Z4110 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1341,(R Z2461 u64 64),Z3577⟩,⟨Z797,Z1728,(R u124 Z2684 124),Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3967,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z992 u28 28),Z2011,(R u121 Z2937 121)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1210,(R u37 Z2281 37),Z3382⟩,⟨⟨(R Z678 u30 30),Z4135,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1498,(R u121 Z2532 121),Z3654⟩,⟨(R u65 Z853 65),(R u43 Z1773 43),(R u101 Z2729 101),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,Z869,Z1821,(R u101 Z2745 101)⟩,⟨⟨Z293,Z3973,Z293,Z293⟩,Z999,Z2049,(R u121 Z2942 121)⟩,⟨⟨Z483,Z4052,Z483,Z483⟩,Z1220,Z2325,Z3390⟩,⟨⟨Z693,(R Z4149 u56 56),Z693,Z693⟩,Z1531,(R Z2562 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3913,(R u1 Z42 1),(R u1 Z42 1)⟩,Z899,Z1868,Z2790⟩,⟨⟨(R u7 Z344 7),Z3992,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,Z2117,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z541 u107 107),Z4072,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1250 57),Z2351,Z3454⟩,⟨(R u71 Z736 71),(R u31 Z1559 31),Z2601,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z916,(R u101 Z1901 101),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z424 65),Z4012,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1107,(R Z2169 u122 122),(R u63 (R u31 Z3226 31) 63)⟩,⟨⟨Z587,Z4094,Z587,Z587⟩,(R (R Z1312 u28 28) u58 58),(R u63 Z2392 63),Z3531⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),Z2650,Z3784⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,Z961,(R u101 Z1941 101),(R u128 Z2905 128)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,(R Z1177 u95 95),Z2241,Z3327⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,(R (R Z1390 u92 92) u95 95),Z2488,Z3613⟩,⟨Z802,Z1752,Z2689,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,Z1831,Z2758⟩,⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1017 u92 92),Z2059,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z487,Z4056,Z487,Z487⟩,Z1224,Z2333,Z3424⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,Z1535,(R Z2567 u58 58),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,(R u37 Z1879 37),Z2794⟩,⟨⟨(R u71 Z366 71),Z3997,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1067,(R Z2140 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R Z567 u28 28),Z4077,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1265 121),Z2365,Z3477⟩,⟨Z758,(R u63 (R u31 Z1566 31) 63),(R Z2618 u59 59),Z3759⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z922,(R u37 Z1907 37),Z2839⟩,⟨⟨Z441,Z4018,Z441,Z441⟩,Z1117,(R (R u43 Z2194 43) u59 59),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R Z596 u92 92),Z4100,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1322,(R (R Z2433 u107 107) u127 127),Z3564⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2674,Z3791⟩⟩,⟨⟨⟨Z188,Z3960,Z188,Z188⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z467,Z4037,Z467,Z467⟩,Z1187,(R u124 Z2265 124),Z3337⟩,⟨⟨(R Z647 u69 69),Z4123,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,(R u57 Z2499 57),Z3617⟩,⟨(R u1 Z827 1),Z1756,(R u124 Z2693 124),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1842,Z2771⟩,⟨⟨(R u71 Z332 71),Z3983,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1022 u92 92),(R u57 Z2070 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z493,(R Z4061 u56 56),Z493,Z493⟩,Z1229,Z2341,Z3433⟩,⟨Z704,Z1540,Z2579,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R u101 Z1889 101),Z2798⟩,⟨⟨(R u71 Z370 71),Z4002,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,Z2148,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z571 u28 28),Z4084,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),Z2373,Z3505⟩,⟨Z765,(R u63 (R u31 Z1572 31) 63),Z2632,Z3763⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,Z943,(R u101 Z1932 101),(R u128 Z2887 128)⟩,⟨⟨Z450,Z4022,Z450,Z450⟩,Z1126,(R u43 Z2225 43),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z602,Z4107,Z602,Z602⟩,(R (R Z1338 u92 92) u122 122),(R Z2456 u64 64),Z3570⟩,⟨Z791,Z1724,Z2680,Z3823⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,Z977,(R u101 (R u71 Z1997 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,Z1199,(R Z2271 u107 107),Z3359⟩,⟨⟨(R Z673 u30 30),Z4129,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1495 u95 95),(R u121 Z2523 121),Z3635⟩,⟨(R u65 Z845 65),Z1761,(R u37 Z2706 37),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,Z892,Z1860,Z2783⟩,⟨⟨(R u7 Z340 7),Z3987,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨⟨Z514,Z4067,Z514,Z514⟩,(R u57 Z1239 57),Z2345,Z3439⟩,⟨(R u31 (R u7 Z719 7) 31),Z1548,(R Z2589 u122 122),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z912,(R u101 Z1895 101),Z2803⟩,⟨⟨(R u1 Z395 1),Z4007,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1103,(R Z2164 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z576,Z4090,Z576,Z576⟩,(R u121 Z1280 121),Z2379,Z3512⟩,⟨Z772,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2644,Z3778⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z952,(R u101 Z1937 101),(R u128 Z2899 128)⟩,⟨⟨Z454,Z4027,Z454,Z454⟩,(R u71 Z1161 71),(R u43 Z2232 43),Z3321⟩,⟨⟨Z626,Z4112,Z626,Z626⟩,(R (R Z1365 u28 28) u59 59),(R u128 Z2475 128),Z3579⟩,⟨Z798,Z1732,Z2685,Z3833⟩⟩,⟨⟨⟨Z284,Z3968,Z284,Z284⟩,Z993,Z2022,(R u121 Z2938 121)⟩,⟨⟨Z479,(R Z4046 u56 56),Z479,Z479⟩,Z1212,(R u101 Z2310 101),Z3384⟩,⟨⟨Z679,(R Z4136 u56 56),Z679,Z679⟩,(R Z1499 u95 95),Z2537,Z3656⟩,⟨Z859,(R Z1813 u107 107),(R u101 Z2734 101),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,Z1822,(R u101 Z2746 101)⟩,⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1003,Z2053,(R u121 Z2943 121)⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,Z1221,Z2329,Z3395⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1532,(R Z2563 u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1869,Z2791⟩,⟨⟨Z360,Z3993,Z360,Z360⟩,Z1056,Z2126,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z545 u107 107),Z4073,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1251 57),Z2356,Z3456⟩,⟨(R u71 Z742 71),(R u63 (R u31 Z1560 31) 63),Z2606,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z431 65),(R Z4013 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1109,(R u43 Z2185 43),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R Z593 u92 92),(R Z4095 u56 56),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1313 u30 30) u58 58),(R u63 (R u43 Z2394 43) 63),Z3534⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2651,Z3786⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z964,Z1957,Z2908⟩,⟨⟨Z460,Z4034,Z460,Z460⟩,Z1182,(R u124 Z2261 124),Z3328⟩,⟨⟨Z635,Z4120,Z635,Z635⟩,(R Z1391 u92 92),(R u57 Z2490 57),Z3614⟩,⟨Z808,Z1753,(R u124 Z2690 124),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,Z879,Z1837,Z2760⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u92 92),Z2061,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z488,Z4058,Z488,Z488⟩,Z1225,Z2335,Z3425⟩,⟨⟨Z701,(R Z4158 u56 56),Z701,Z701⟩,Z1536,Z2570,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R u37 Z1880 37),Z2795⟩,⟨⟨(R u71 Z367 71),Z3999,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),(R Z2141 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z568,Z4079,Z568,Z568⟩,(R u121 Z1268 121),Z2366,Z3481⟩,⟨Z761,(R u63 (R u31 Z1568 31) 63),(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z924,(R u37 Z1911 37),(R Z2853 u127 127)⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,Z1123,(R (R u43 Z2195 43) u59 59),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R Z597 u92 92),Z4103,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1331,Z2435,Z3566⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u124 Z2675 124),Z3792⟩⟩,⟨⟨⟨Z189,Z3961,Z189,Z189⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z469,Z4038,Z469,Z469⟩,Z1193,(R u124 Z2266 124),Z3339⟩,⟨⟨(R Z651 u69 69),(R Z4124 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1472 u30 30),(R u57 Z2503 57),Z3618⟩,⟨Z833,Z1758,Z2696,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1843,Z2773⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3984,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1025,(R u57 Z2074 57),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨(R u43 Z497 43),Z4063,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1232,Z2342,Z3434⟩,⟨Z705,Z1543,Z2583,Z3713⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z909,(R u101 Z1890 101),Z2799⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,(R Z1097 u30 30),Z2152,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z572 u28 28),Z4085,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),Z2374,Z3508⟩,⟨Z768,(R u31 Z1574 31),Z2641,Z3764⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,Z945,(R u101 Z1933 101),(R u128 Z2893 128)⟩,⟨⟨Z451,Z4023,Z451,Z451⟩,Z1127,(R u43 Z2227 43),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,(R Z1339 u122 122),(R Z2458 u64 64),Z3572⟩,⟨Z795,Z1726,(R u124 Z2681 124),Z3824⟩⟩,⟨⟨⟨Z264,Z3965,Z264,Z264⟩,Z989,(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121)⟩,⟨⟨Z476,Z4043,Z476,Z476⟩,(R Z1205 u56 56),Z2276,Z3373⟩,⟨⟨(R Z675 u30 30),Z4133,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1496 u95 95),(R u121 Z2525 121),Z3652⟩,⟨(R u65 Z847 65),Z1763,(R u37 Z2710 37),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,Z1865,Z2784⟩,⟨⟨(R u7 Z341 7),Z3988,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1049 u5 5),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,(R u57 Z1242 57),Z2346,Z3443⟩,⟨(R u31 (R u7 Z722 7) 31),Z1550,(R Z2591 u122 122),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z913,(R u101 Z1896 101),Z2804⟩,⟨⟨(R u1 Z398 1),Z4008,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1104,(R Z2166 u122 122),(R u128 Z3199 128)⟩,⟨⟨Z577,Z4091,Z577,Z577⟩,Z1288,Z2382,Z3515⟩,⟨Z773,(R u128 Z1648 128),Z2645,Z3780⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,Z954,(R u101 Z1938 101),(R u128 Z2900 128)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,(R u71 Z1165 71),Z2234,Z3322⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,Z1381,(R u128 Z2477 128),Z3589⟩,⟨Z799,Z1737,Z2686,Z3835⟩⟩,⟨⟨⟨Z285,Z3969,Z285,Z285⟩,(R Z994 u28 28),Z2026,(R u121 Z2939 121)⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,Z1213,(R u101 Z2311 101),Z3385⟩,⟨⟨Z680,Z4138,Z680,Z680⟩,Z1527,Z2541,Z3658⟩,⟨Z864,(R Z1817 u107 107),(R u101 Z2736 101),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,Z1824,Z2748⟩,⟨⟨(R u7 Z315 7),Z3975,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1006,Z2055,(R u121 Z2944 121)⟩,⟨⟨Z485,Z4054,Z485,Z485⟩,Z1222,Z2330,Z3412⟩,⟨⟨Z698,Z4153,Z698,Z698⟩,Z1533,(R Z2565 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1870,Z2792⟩,⟨⟨(R u71 Z361 71),Z3994,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,Z2135,(R u121 Z3136 121)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,(R u57 Z1253 57),Z2361,Z3458⟩,⟨(R u71 Z746 71),(R u63 (R u31 Z1562 31) 63),(R Z2615 u59 59),Z3756⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z919,Z1905,(R Z2829 u56 56)⟩,⟨⟨Z436,Z4015,Z436,Z436⟩,Z1111,(R (R u43 Z2191 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z594,(R Z4096 u56 56),Z594,Z594⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 (R u43 Z2401 43) 63),Z3550⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2657,Z3787⟩⟩,⟨⟨⟨Z186,(R Z3956 u56 56),Z186,Z186⟩,Z966,Z1958,(R u57 Z2923 57)⟩,⟨⟨Z462,Z4035,Z462,Z462⟩,Z1183,(R u124 Z2263 124),Z3333⟩,⟨⟨Z641,Z4121,Z641,Z641⟩,(R (R Z1392 u92 92) u95 95),(R u57 Z2493 57),Z3615⟩,⟨Z809,Z1754,(R u124 Z2691 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z880,Z1839,Z2762⟩,⟨⟨(R u71 Z322 71),Z3981,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1020 u92 92),Z2064,(R u121 Z3040 121)⟩,⟨⟨Z490,Z4059,Z490,Z490⟩,Z1226,Z2339,Z3427⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,Z1537,Z2574,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,Z906,(R u37 Z1883 37),Z2796⟩,⟨⟨(R u71 Z368 71),Z4000,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1074 u69 69),(R Z2143 u58 58),(R Z3155 u127 127)⟩,⟨⟨(R Z569 u28 28),Z4080,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),Z2368,Z3488⟩,⟨Z762,(R u63 (R u31 Z1569 31) 63),(R Z2620 u59 59),Z3761⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z926,(R u37 Z1912 37),(R Z2856 u127 127)⟩,⟨⟨Z444,Z4020,Z444,Z444⟩,Z1124,Z2223,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z598 u92 92),Z4104,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1336 u92 92) u122 122),Z2437,Z3568⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),Z2677,Z3816⟩⟩,⟨⟨⟨Z190,Z3962,Z190,Z190⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4039,Z470,Z470⟩,Z1194,(R u124 Z2268 124),Z3341⟩,⟨⟨Z652,(R Z4125 u56 56),Z652,Z652⟩,Z1493,(R u121 Z2516 121),Z3619⟩,⟨(R u65 Z840 65),Z1759,Z2700,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1853,(R Z2776 u56 56)⟩,⟨⟨Z334,Z3985,Z334,Z334⟩,Z1028,(R u57 (R u43 Z2076 43) 57),Z3105⟩,⟨⟨(R u43 Z500 43),Z4065,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1233,Z2343,Z3436⟩,⟨(R u7 Z710 7),Z1544,Z2586,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,(R u101 Z1891 101),Z2800⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,(R Z1098 u30 30),Z2154,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z573,Z4086,Z573,Z573⟩,(R u121 Z1277 121),Z2375,Z3509⟩,⟨Z770,Z1606,Z2642,Z3775⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,Z947,(R u101 Z1934 101),(R u128 Z2894 128)⟩,⟨⟨Z452,Z4024,Z452,Z452⟩,Z1128,(R u43 Z2228 43),Z3317⟩,⟨⟨(R Z621 u5 5),Z4109,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1340 u92 92) u122 122),(R Z2460 u64 64),Z3575⟩,⟨Z796,Z1727,(R u124 Z2682 124),Z3825⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3966,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z991 u28 28),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121)⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,Z1209,(R u37 Z2278 37),Z3375⟩,⟨⟨(R Z676 u30 30),Z4134,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1497 u95 95),(R u121 Z2529 121),Z3653⟩,⟨(R u65 Z849 65),Z1765,(R u37 Z2712 37),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,Z1866,Z2786⟩,⟨⟨(R u7 Z342 7),Z3989,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u57 Z1244 57),Z2348,Z3446⟩,⟨(R u7 Z723 7),Z1552,(R Z2593 u122 122),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3931 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z914,(R u101 Z1898 101),Z2805⟩,⟨⟨(R u65 Z415 65),Z4010,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1105,(R Z2167 u122 122),(R u128 Z3200 128)⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u43 Z2383 43),Z3519⟩,⟨Z774,(R (R Z1653 u92 92) u95 95),Z2646,Z3782⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,Z956,(R u101 Z1939 101),(R u128 Z2902 128)⟩,⟨⟨Z456,Z4029,Z456,Z456⟩,(R u71 Z1167 71),Z2236,Z3324⟩,⟨⟨Z629,Z4115,Z629,Z629⟩,(R (R Z1388 u92 92) u95 95),(R u128 Z2481 128),Z3608⟩,⟨Z800,Z1749,(R u124 Z2687 124),Z3840⟩⟩,⟨⟨⟨Z287,Z3970,Z287,Z287⟩,(R Z995 u28 28),Z2029,(R u121 Z2940 121)⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,Z1215,(R u101 Z2317 101),Z3386⟩,⟨⟨Z682,Z4147,Z682,Z682⟩,Z1528,Z2554,Z3660⟩,⟨Z866,Z1818,(R u101 Z2740 101),Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
