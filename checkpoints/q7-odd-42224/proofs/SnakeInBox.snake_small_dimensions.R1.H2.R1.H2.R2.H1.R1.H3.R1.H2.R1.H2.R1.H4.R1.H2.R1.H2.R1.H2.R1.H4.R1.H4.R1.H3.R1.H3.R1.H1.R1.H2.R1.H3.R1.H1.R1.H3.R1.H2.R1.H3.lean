import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2468413 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 8855378520966094717072) (lf 974951)) (node (lf 1695919) (lf 132504104607889) (lf 140202833862815) (lf 3211529)) (node (lf 396334361072549908) (lf 69823350956087) (lf 9076843046387410583718) (lf 3277151)) (node (lf 106113677861009) (lf 119310502125765) (lf 1080994218402152620) (lf 105564391079976))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430763) (lf 122060287819926) (lf 8523833435)) (node (lf 14027202705) (lf 3422855189) (lf 9445746397715736690848) (lf 3244315)) (node (lf 102815008792731) (lf 140200686117023) (lf 57731139051561) (lf 10201653272)) (node (lf 6778298403) (lf 1794253) (lf 140203907735783) (lf 1695916))) (node (node (lf 1122313) (lf 12819243183) (lf 15101272217) (lf 69827243663423)) (node (lf 1677893651) (lf 9076653869361651925142) (lf 59930162520101) (lf 3178801)) (node (lf 4228112411) (lf 9445602264933327044768) (lf 1080992019110232232) (lf 10470227992)) (node (lf 56627600613411) (lf 15906513101) (lf 508967238281003056) (lf 139650191573046))) (node (node (lf 110512261243017) (lf 11215908654132681310224) (lf 1567305453124927564) (lf 141304358904033)) (node (lf 10268893331) (lf 12550758555) (lf 1892455) (lf 3260747)) (node (lf 35736342700049) (lf 8412634141899923931268) (lf 1941613) (lf 1409180)) (node (lf 127005875364007) (lf 62128917192781) (lf 811059) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 15034081376) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 14564237461) (lf 7986798647)) (node (lf 3288473609) (lf 450611) (lf 1843297) (lf 3211535)) (node (lf 88520954929301) (lf 34638576148511) (lf 7047274597) (lf 3342691)) (node (lf 1335331) (lf 128107668906181) (lf 62129856929895) (lf 13892911144))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (lf 8707655931444491223180) (lf 1777753) (lf 17114816731)) (node (lf 1812111379) (lf 294932) (lf 7181475939) (lf 3244321)) (node (lf 120409073868947) (lf 140200551866543) (lf 7047028777) (lf 12214919222)) (node (lf 10773348921001831055364) (lf 1794243) (lf 140203773485231) (lf 16107536496))) (node (node (lf 40134926016521) (lf 12819226791) (lf 6376104027) (lf 572024230804963390)) (node (lf 10268876947) (lf 106115288719529) (lf 486445941139456036) (lf 3211583)) (node (lf 12819112095) (lf 1613893) (lf 7315742819) (lf 102264782405656)) (node (lf 56628540137507) (lf 15906611405) (lf 9445818464107210014928) (lf 12482895930))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 15101305037) (lf 141304291786944)) (node (lf 100615985488019) (lf 12550774941) (lf 4353927054535982596166) (lf 3211601)) (node (lf 10625756950164884619280) (lf 15503794375) (lf 7584194661) (lf 1597596)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 2007267) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 15436734566) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 134155184308372) (lf 2023655)) (node (lf 5436219409) (lf 3959873587) (lf 436900847076180000) (lf 3326223)) (node (lf 7969714099905612644488) (lf 96114251527134608856825886) (lf 7047274569) (lf 3211631)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 69826438324327) (lf 131952670539816))) (node (node (lf 11074183301) (lf 4228259887) (lf 5973286937) (lf 1144052309766652090)) (node (lf 5570224147) (lf 531458844581576726) (lf 13060772241828668530722) (lf 3326245)) (node (lf 981886983952621714) (lf 7084410014100092207262) (lf 132506789404873) (lf 13422878792)) (node (lf 95119098552453) (lf 1679437) (lf 9372022478413690945710) (lf 13087719478))) (node (node (lf 9740205152083120300036) (lf 1450033) (lf 16846135515) (lf 140204578824383)) (node (lf 10268876933) (lf 105565532897432) (lf 130307497681093) (lf 3195205)) (node (lf 14966579355) (lf 11953940561512800755716) (lf 8255299691) (lf 10201194520)) (node (lf 10847144912193109418018) (lf 778319) (lf 9445818464106941382832) (lf 126456320278586))) (node (node (lf 385055) (lf 106114751766697) (lf 1826911) (lf 3195139)) (node (lf 1253401) (lf 12886311068) (lf 4353927053985891008550) (lf 3342675)) (node (lf 106113677910169) (lf 57729259986953) (lf 13429734148749317144652) (lf 15033663584)) (node (lf 468400752277372964) (lf 132506252353741) (lf 2023603) (lf 15302418532)))) (node (node (node (node (lf 1089541) (lf 17047347326) (lf 1089541) (lf 1089541)) (lf 129205167055019) (lf 14967054487) (lf 1040507)) (node (lf 11879456905) (lf 12282388627) (lf 9445746397716005191888) (lf 3211543)) (node (lf 7969822190145161560200) (lf 106115691372719) (lf 62129454227529) (lf 3342703)) (node (lf 12013854883) (lf 876635) (lf 110621361574202983892762670) (lf 12886310976))) (node (node (lf 1122439) (lf 4228243495) (lf 15101272265) (lf 999516)) (node (lf 12013723795) (lf 105015642841239) (lf 15772475619) (lf 3162411)) (node (lf 2214846487) (lf 4362584112) (lf 132506789388457) (lf 15301927012)) (node (lf 774711505958748292) (lf 7315497029) (lf 62129856716849) (lf 123157516910646))) (node (node (lf 110512261111941) (lf 35737416572945) (lf 1126021967399051418) (lf 9445881521099733975230)) (node (lf 30238247673875) (lf 549473243359494186) (lf 8707908163813707907236) (lf 3227975)) (node (lf 1318945) (lf 15369576645) (lf 16846282987) (lf 126454038577176)) (node (lf 127005338443943) (lf 1827023) (lf 974899) (lf 109964048269376))) (node (node (lf 1433745) (lf 132503030833297) (lf 15101321435) (lf 3293443)) (node (lf 18143619768329) (lf 35738356244511) (lf 131407143297191) (lf 3293533)) (node (lf 106113677893785) (lf 3837319124235667931144) (lf 132507057823949) (lf 17046929534)) (node (lf 128104984289447) (lf 123709085524113) (lf 1126035163149254834) (lf 13422420040))))) (node (node (node (node (node (lf 141839281831940) (lf 131954818023496) (lf 141839281831940) (lf 141839281831940)) (lf 8560118009301034123428) (lf 6107586579) (lf 974903)) (node (lf 927837191354318982) (lf 7084346957107568115856) (lf 17114587355) (lf 3227913)) (node (lf 396330512580509704) (lf 69823350956079) (lf 9076870068535266164902) (lf 3318163)) (node (lf 123705863905425) (lf 128106595147973) (lf 1067481769849749676) (lf 13087604776))) (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 1053944579064422562) (lf 135254830153878) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 409636) (lf 9445746396616225063072) (lf 3277083)) (node (lf 102814874558611) (lf 105015911309487) (lf 7584161865) (lf 1278087)) (node (lf 2751766533) (lf 1925325) (lf 132507192058031) (lf 15033794656))) (node (node (lf 40133852209157) (lf 11745452199) (lf 14564270233) (lf 69826438225983)) (node (lf 1677893637) (lf 9076626847213796245654) (lf 59930430971941) (lf 3244337)) (node (lf 4228112407) (lf 1614019) (lf 1080992018976014504) (lf 92369177608216)) (node (lf 30239724216359) (lf 14832738501) (lf 508967238012370992) (lf 105565599039546))) (node (node (lf 6198790635083801870468) (lf 11216124826914795094032) (lf 15101305051) (lf 141304358904001)) (node (lf 100615985504407) (lf 9224227823600260169882) (lf 61029942616103) (lf 3293515)) (node (lf 53328528744465) (lf 1630279) (lf 62129722712165) (lf 12215091254)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 549504032302579762) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 15301640271) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 16443449493) (lf 17114783975)) (node (lf 5435957257) (lf 483379) (lf 53332690051153) (lf 3244303)) (node (lf 101715094462613) (lf 69823216705591) (lf 57731273498665) (lf 3178861)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 69826572574823) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 6510288969) (lf 17114816699)) (node (lf 3422724115) (lf 1499191) (lf 6778806307) (lf 3178789)) (node (lf 837756402579759250) (lf 140200551866527) (lf 132506789404901) (lf 12483354682)) (node (lf 95119098552483) (lf 1925315) (lf 140203773452463) (lf 17047060606))) (node (node (lf 40134926082057) (lf 16040452263) (lf 6241869907) (lf 141304358985951)) (node (lf 10537312403) (lf 106115288719513) (lf 468429893160960036) (lf 3277119)) (node (lf 14966595743) (lf 55530505183301) (lf 8255283307) (lf 105563317338136)) (node (lf 56628540203047) (lf 1695823) (lf 9445818464107210014896) (lf 13893058618))) (node (node (lf 918828891648401540) (lf 106114751783081) (lf 15101304989) (lf 141304291655872)) (node (lf 12282159251) (lf 12953428125) (lf 4353927054535982596134) (lf 3244369)) (node (lf 10625756967207516225552) (lf 8486430125394151096454) (lf 62129722662989) (lf 13423050824)) (node (lf 26940786663461) (lf 101553901283135817486237712) (lf 2007219) (lf 1597519)))) (node (node (node (node (lf 1597587) (lf 16107044943) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 134154915709076) (lf 16577781943)) (node (lf 9731940489) (lf 3691405331) (lf 436900846807679008) (lf 3178773)) (node (lf 7969822190145161576596) (lf 96114251522628260181950494) (lf 7047274537) (lf 3244399)) (node (lf 11476967587) (lf 647245) (lf 69826438291503) (lf 139649252048936))) (node (node (lf 13221666949) (lf 7449485359) (lf 1843417) (lf 8255283293)) (node (lf 10134659219) (lf 531454995955236886) (lf 15504023779) (lf 3211559)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 132506789404841) (lf 1105999)) (node (lf 125905692598437) (lf 6241787981) (lf 1974385) (lf 109963377180726))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 16846151899) (lf 140204578693311)) (node (lf 10537312389) (lf 105565532782744) (lf 130307766132933) (lf 3227973)) (node (lf 12819095703) (lf 1459221259950268420) (lf 7449960491) (lf 13892780056)) (node (lf 100616656707747) (lf 909391) (lf 9445818463007429755056) (lf 131953878499386))) (node (node (lf 1216014783430770704) (lf 97318390276241) (lf 69825498701915) (lf 3227907)) (node (lf 18143619768341) (lf 1564735) (lf 131407277777095) (lf 3178845)) (node (lf 123705863954585) (lf 44535120437257) (lf 132507057873125) (lf 15302099044)) (node (lf 468396903785332744) (lf 123709085556881) (lf 2056419) (lf 15436636262)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (lf 129205167022243) (lf 14564253847) (lf 1007723)) (node (lf 14026940553) (lf 12550824099) (lf 8302034753247350751392) (lf 3227927)) (node (lf 1269787) (lf 106115691372703) (lf 62129454227497) (lf 3252619)) (node (lf 8338730055520019054755) (lf 1486246157188972620) (lf 132507192090855) (lf 1597612))) (node (node (lf 1237127) (lf 7449468967) (lf 15101272217) (lf 8188166236)) (node (lf 12013756563) (lf 105015642742935) (lf 15504007331) (lf 3244331)) (node (lf 4228128799) (lf 4362584096) (lf 128108474212521) (lf 15436144742)) (node (lf 1026915284114751620) (lf 7315628109) (lf 62129722695729) (lf 125356540198966))) (node (node (lf 92919001391241) (lf 62126769446953) (lf 1810525) (lf 9445881521099197104318)) (node (lf 30238650343447) (lf 549473243359494170) (lf 9003056068993060733092) (lf 3342663)) (node (lf 35736342749209) (lf 13490495621) (lf 16040943787) (lf 131951596797976)) (node (lf 127005875314855) (lf 1958095) (lf 1007715) (lf 12885549120))) (node (node (lf 1695889) (lf 106114751733905) (lf 140202833862875) (lf 3326211)) (node (lf 48930482233367) (lf 69823350956091) (lf 9076870068535266394310) (lf 3342685)) (node (lf 123705863938201) (lf 3837319128084159971336) (lf 132507057823917) (lf 11544100904)) (node (lf 101716168335497) (lf 132505178546321) (lf 2007269) (lf 13893173320))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 185823505571858) (lf 8523800679)) (node (lf 1187857) (lf 8855301943827497287824) (lf 17114587295) (lf 3326217)) (node (lf 396334361072549896) (lf 69823350956063) (lf 9076870067985174806694) (lf 3228003)) (node (lf 123708011454617) (lf 110514274869385) (lf 1080994217999302828) (lf 109962437656616))) (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 11611234469) (lf 135254427353238) (lf 8255135803)) (node (lf 1204243) (lf 409620) (lf 1859683) (lf 3326235)) (node (lf 120407060603027) (lf 105015911309471) (lf 7584161833) (lf 11275395112)) (node (lf 6778331173) (lf 1794255) (lf 140203907735727) (lf 15302230116))) (node (node (lf 22541666230281) (lf 12819226795) (lf 123709622395033) (lf 572024230805094494)) (node (lf 1243006692703223812) (lf 9076653869361651826838) (lf 59930162274341) (lf 3309873)) (node (lf 6375858207) (lf 1630403) (lf 1925227) (lf 11543969816)) (node (lf 56628003282983) (lf 15906480325) (lf 508966138500743216) (lf 13087752250))) (node (node (lf 7379382255801213173892) (lf 11216124835161333678096) (lf 123709890977949) (lf 141304358772929)) (node (lf 10671562903) (lf 12953542829) (lf 61029808365607) (lf 3342667)) (node (lf 53330676293657) (lf 179225630408775) (lf 7584194667) (lf 12483526714)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 2023669) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 15302516836) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 134155184308420) (lf 2089207)) (node (lf 3288604689) (lf 417827) (lf 53332690051105) (lf 3260687)) (node (lf 88520954929289) (lf 69823216705583) (lf 7584161895) (lf 3244397)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 62129856897071) (lf 125355600674856))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 53332287234073) (lf 16846250171)) (node (lf 5570207763) (lf 34638307581975) (lf 7181492323) (lf 3227941)) (node (lf 981871590655615122) (lf 140200551833775) (lf 128108608659657) (lf 12886007872)) (node (lf 125905424130211) (lf 1925339) (lf 8855513644349823500462) (lf 102266795671606))) (node (node (lf 9740061028098951421956) (lf 16040583343) (lf 6241869851) (lf 141304358756543)) (node (lf 86321931657349) (lf 101717107875993) (lf 486445941139210276) (lf 3350935)) (node (lf 10671579287) (lf 55530236715013) (lf 7315742763) (lf 13087473688)) (node (lf 10846928735012546469922) (lf 663631) (lf 8892402629997261095088) (lf 123157785346106))) (node (node (lf 253969) (lf 132503030849705) (lf 14832738461) (lf 141303352131776)) (node (lf 12282224791) (lf 12886425772) (lf 4353900032388126785574) (lf 3227987)) (node (lf 88521357631641) (lf 1646665) (lf 7584194637) (lf 1278031)) (node (lf 22542605918217) (lf 101553901350691461298487312) (lf 2056439) (lf 1695939)))) (node (node (node (node (lf 1597603) (lf 16107823216) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 134155184144532) (lf 2023607)) (node (lf 14026940557) (lf 12550856883) (lf 436899747296051232) (lf 3227925)) (node (lf 7969822186296669536392) (lf 106115691405495) (lf 57731273269289) (lf 3285391)) (node (lf 15235063971) (lf 745549) (lf 110620845065368920025317422) (lf 12215222326))) (node (node (lf 13221798021) (lf 4228243499) (lf 1777865) (lf 8188166236)) (node (lf 10403094675) (lf 105015777091735) (lf 15772459235) (lf 3227943)) (node (lf 1302559) (lf 1581121) (lf 128108608430249) (lf 1695879)) (node (lf 125905424130181) (lf 7315529805) (lf 62129856946257) (lf 12214460470))) (node (node (lf 92919001325701) (lf 62125695688745) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 702645114753925252) (lf 1531963) (lf 9003074085041039229124) (lf 3342661)) (node (lf 14966841503) (lf 13758963909) (lf 16040960235) (lf 123155503644696)) (node (lf 127004935774371) (lf 1712335) (lf 1007735) (lf 139650460008506))) (node (node (lf 1187975) (lf 132503030833321) (lf 69825498701855) (lf 3252619)) (node (lf 13745439023113) (lf 35738356244535) (lf 128108608413863) (lf 3244381)) (node (lf 123708011454623) (lf 3837319128084159971396) (lf 132507057873069) (lf 15436316774)) (node (lf 468400752277372936) (lf 132505178579089) (lf 2056371) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (lf 837765199746654370) (lf 14966907031) (lf 1007707)) (node (lf 11879587985) (lf 12550824083) (lf 9445746397716005191840) (lf 3277079)) (node (lf 1270064574955216914) (lf 140200686117047) (lf 7047258185) (lf 3187075)) (node (lf 1351717) (lf 1695949) (lf 140203907735787) (lf 13423181896))) (node (node (lf 1368199) (lf 7449600047) (lf 14564270233) (lf 884828)) (node (lf 801725406134829203) (lf 7010591510958326464662) (lf 15772442787) (lf 3309867)) (node (lf 6375612447) (lf 4362469408) (lf 132506789159081) (lf 16107233392)) (node (lf 1368103) (lf 14027432133) (lf 62129722499121) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 62125695639569) (lf 6510321755) (lf 9445881518900173848766)) (node (lf 1252030385236402194) (lf 549473243359428634) (lf 9003074083391570215076) (lf 3195211)) (node (lf 53328528793625) (lf 15369609413) (lf 16846250155) (lf 139648178307096)) (node (lf 100617059360931) (lf 1712209) (lf 1007699) (lf 13893107776))) (node (node (lf 1302663) (lf 132504104607913) (lf 17114603743) (lf 3350935)) (node (lf 18143619751945) (lf 35738356211759) (lf 9076870068535266394278) (lf 3211615)) (node (lf 123705863938193) (lf 3837319128084159954952) (lf 132507057627309) (lf 100066832859176)) (node (lf 128105521160359) (lf 132506252353681) (lf 2023543) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 15033172047) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 14832836805) (lf 8523800631)) (node (lf 2214731785) (lf 1466419) (lf 9371954918371161129118) (lf 3162383)) (node (lf 396334361072533512) (lf 34638576148527) (lf 1908841) (lf 3309923)) (node (lf 123708011454609) (lf 119311039013061) (lf 1957999) (lf 11274936360))) (node (node (node (lf 9463472261) (lf 139653278580836) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 135254830006422) (lf 17114816747)) (node (lf 1543675923) (lf 3355738132) (lf 6913040483) (lf 3178785)) (node (lf 120409073885339) (lf 140200551866551) (lf 62129453998121) (lf 1409159)) (node (lf 6778298373) (lf 1925327) (lf 140203773485287) (lf 15436447846))) (node (node (lf 40133852274697) (lf 16040452267) (lf 1794139) (lf 572024230805094462)) (node (lf 86321931657363) (lf 9076653868811560468630) (lf 486445941139456068) (lf 3326257)) (node (lf 10805829783) (lf 1859779) (lf 7449976939) (lf 100065759117336)) (node (lf 56628540153895) (lf 13758931085) (lf 141303419363565) (lf 109963645616186))) (node (node (lf 95117487743109) (lf 97318524526761) (lf 14832853149) (lf 141303419248833)) (node (lf 12282175639) (lf 12953542813) (lf 61029808136231) (lf 3178833)) (node (lf 53330676293649) (lf 179227241070663) (lf 7315742821) (lf 12886179904)) (node (lf 8486322024707295297670) (lf 62128917192721) (lf 2056437) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 1342130966160039970) (lf 120960776175764) (lf 17114783927)) (node (lf 5436088337) (lf 417811) (lf 436900847076180048) (lf 3293455)) (node (lf 6789122479188201341064) (lf 69823216672799) (lf 62129454243881) (lf 3309933)) (node (lf 6644080675) (lf 8560262142083443769480) (lf 69826572574767) (lf 126455112319016))) (node (node (lf 13221601413) (lf 3288719399) (lf 6510288921) (lf 16846119099)) (node (lf 1812127763) (lf 531458844581576742) (lf 6913024035) (lf 3309861)) (node (lf 981886983952629915) (lf 140200551833759) (lf 128108608659625) (lf 1597575)) (node (lf 125905692565667) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 105565330604086))) (node (node (lf 9740205143287027277828) (lf 8781505959783715651750) (lf 14967087323) (lf 140204578824415)) (node (lf 10537345173) (lf 106115288604825) (lf 128108474425541) (lf 3178821)) (node (lf 12819095707) (lf 1459208065542299652) (lf 7449960547) (lf 109961363914776)) (node (lf 10847144907794660253730) (lf 647239) (lf 9445818464107209818288) (lf 125356808634426))) (node (node (lf 385041) (lf 132504104607919) (lf 1008927827197264028) (lf 3162371)) (node (lf 6715326495144419672198) (lf 12483657884) (lf 4353927054535982366758) (lf 3277139)) (node (lf 123705863954589) (lf 40136939708425) (lf 7315693645) (lf 1695900)) (node (lf 26940786647049) (lf 123709085556937) (lf 2023651) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 17046683727) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 14967054535) (lf 2056315)) (node (lf 10805715081) (lf 12282388643) (lf 141302345490641) (lf 3326229)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 7584161893) (lf 3309935)) (node (lf 11476983971) (lf 745551) (lf 110621361578709332567638062) (lf 12483657786))) (node (node (lf 7231862348606289805445) (lf 7449468971) (lf 1777817) (lf 999532)) (node (lf 10403111059) (lf 105015642841255) (lf 15369789603) (lf 3326247)) (node (lf 2214846491) (lf 35738356162593) (lf 132506789388489) (lf 15033491552)) (node (lf 125905692565637) (lf 6241755205) (lf 62129856946225) (lf 13893025846))) (node (node (lf 110511187370117) (lf 62126769446959) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 1237015) (lf 279255615845777434) (lf 9003074085041039229092) (lf 3211591)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 15906726115) (lf 125354526933016)) (node (lf 100617059377319) (lf 1695943) (lf 974947) (lf 13087801408))) (node (node (lf 1302673) (lf 132504104607917) (lf 12913288357382577569822) (lf 3285391)) (node (lf 48929945346069) (lf 35738356244527) (lf 127008828350631) (lf 3277149)) (node (lf 88521223381137) (lf 3837283095438648967176) (lf 130307900350637) (lf 16107405424)) (node (lf 468400752277356552) (lf 132506252353737) (lf 1859763) (lf 17047249022)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 135254830153926) (lf 1007675)) (node (lf 14027071633) (lf 837769598262853778) (lf 9445746397716005126304) (lf 3195163)) (node (lf 87421711769747) (lf 140200686117039) (lf 7047258153) (lf 3219847)) (node (lf 2751766563) (lf 1679555) (lf 132507192090799) (lf 1409103))) (node (node (lf 1630343) (lf 11879702695) (lf 15101272265) (lf 2089087)) (node (lf 1220629) (lf 9076653869361651925158) (lf 1876069) (lf 3326251)) (node (lf 2080595991) (lf 141300197744817) (lf 1049465172316979368) (lf 17046757502)) (node (lf 30239321546787) (lf 14832771277) (lf 508967238281003088) (lf 131953610063926))) (node (node (lf 110512261177481) (lf 62126769446929) (lf 6510321741) (lf 9408965512754617893054)) (node (lf 100615582834835) (lf 549471593488007194) (lf 9003074085041038983332) (lf 3244363)) (node (lf 53330676293663) (lf 15369543813) (lf 9224444023324234498218) (lf 11275567144)) (node (lf 127005875298467) (lf 53331750395977) (lf 1007667) (lf 123158187999296))) (node (node (lf 1433735) (lf 132503030800529) (lf 15101321375) (lf 3178761)) (node (lf 48930482233365) (lf 35738356211743) (lf 8781695141208057757862) (lf 3244383)) (node (lf 123708011454621) (lf 114912455614661) (lf 130307497500845) (lf 102265856147496)) (node (lf 128104447385737) (lf 8265082710607389065360) (lf 1040503) (lf 125357748158536))))))
set_option maxRecDepth 524288 in
private def p2468413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec47040638072018a032c03900c910061ea840087ff0f541ff40ef807603ba0f2c03d03c916b61ed85ac83c700f40f141e7807a079a243c3d9090d0d861a183608b5f0f6c2d745b187b616c21b5c34506d522fe1ec88be816f00ec05b49bf87f2020a4dec31d0cc60d024ddc4a709d526e62ea8638936f19944dac47d093926ce308836909f524961b489248d1b1a3403948c38006230c34c49b18c1e18ac32f49af851e0a340d18674935b17bc2f284dc8ce319c400149ab88e224da029c053040126a62c58646934f071c0f942418a3e1494412409d813a09024d2c4b70335268e2f984fc934303ac160466f800606a4337871d0d55267e17488510f85267623e83f7087212624cdc27904d2020a051c05d0145266610a819a8ce7047400186730d411b761cd85950dba1c7c38849978c2a03b4160445188a2113c32c4995807600f439f860f058d264e2fa82be9323039c210472b8f961caa4c7c45b112926362ce865687931d0c0d28756877f0efc1e485ce9317069441249898af613624c3c2e70f3126162b085ce9307198c2d085ca930301cc343871d0d4d25fe2bd81b309b125f64af87158e2a25e43b0497b8b4e195a4bcc45b12e125de4a2881892eb0f641ea84a08e2b116c17582e5112a1d92346c7150d19241e2ff890692e706943d24971912a25be173879687f70a2442b40a387f6028a4aac289055d25364a6895492db14c42d085d092d70a244294969833a259e14482a292cb08542af4963834a0a9a4b0c5690c79257e22d889512bb1f0c4adc79905d21d9a4acc0e10845255e22d894491430b0415f80e3114125562e885d3079215541d74953889e107a47fc5ff11fd25461e183bf0715253e17980d705890c6618d83190105219643285290a221e3a4a6c343068a0e2a432c8650f09220613d88808cbb0cb419780828cb719742f6865a89bf0f6c1ea85d089b3137c2f484d892970f8c2e2494983b216ac27e49478bb20a924a2c6190c71250e25989328e571cac041494181ae24fe2388422927b12cc25a85b09277084c0cd45a38bca17a40ec85a309f924e645b82a4919b17942f488cc926f186432449358e3a19bc00146d38e361b4a341c71b0d0524ce30585a109f524c630584bb0bf11b96372839a8a37069428d81f6925f0a24159492d87ca0dea443c2c305820924443492b85e60b1a494c7e7124f0bac3d5492580c20e32491c4ad095e2102490c0db01b2212248fc3e306f920e60d2882684c3098441c80728d131a24039491d894e13a248dc9150fa9246620a8917817e0a92489c5e7122524560d288469227128c1de840c92230544098490f838e0a4417a8603055d243629584d692170f8c24a490981d60b0a483c6030f811b7e36f839a920b039c2124903808207da480c04b020d23fe300882a91fb14bc26b48fb8c02180c41587c111f3039c44b48f783a60afa37bc35d09b91b8637b8677873619dc37048f583860c1c15748f38486065c11148f1809610c4081486782e6219a477c52707c60dea476c0e70585215e304885691d714bc10148e98992239e2ed86368d97071c28a81f2862701cc189868d0e2a1b2a472c5690c6d1a4e00180c50cde1c7434948e386ba1032470c4b306b214b426d48df8ed6148c3bb48dd8bf606d41af84da91b7039421148d988f2107a46bc0e301052356180833891a7116c31c48d184da020a467c573096a1352466c1db0a01232e0688412919316840ed84fc85030a041378082918f0fec04148c581ce0da421248c38e3e19c2460c6190c6d22fe0a88455090d022e1bc808b06e9009e1018205059a009c0498064917b188c16c48bb8b4a09b42e848b98c0e0c2c15848b78bbe18e245ac45b082922ce1ac84d486571b741cd432986520cac04148b188fa183432c48af86161f9a456c1ab040122ae19382c091530c7c1908082914f08240c8820a914b0c5416048a383a60b0a450c1d70105227e13a81b30415227625984d49137076c10348998c560b8a44bc3690c22109244ac61f0c71224e2fd835909b522460e982970585223e18e860f0cad223625385090995222e00b8343068a0e32442c885063222262f882c484830904443c1490105221618c82bc910709ac0eb8208910309ac04141bb841608240c881ba90ef17ec25b8877082521fe306842290fb0da4280469f8e3e1a7a138c87d04e209d43f2487d8f3209f43d4487b836614ec10248798886032408a48778192005a3e2c7c50e56005a43ac7850ffe14e4401487382a204b2438c30b0c9121be039839b0d121c7c36e486d88d610420a6c4b30a5e13f205bc14d016e03ba435c1c709d521a62b0863690cf060c04148658a262002431c07300a21a1c38e867e90c3182427585e10565217e2b0885d88b618f242dc09b04091a4636d867d80e619f434840a380d2028a42cc175030e020a42bc1c7055d21562bd84d690a70694151485185160a92427c165067521361fe849e909714e413f820b0136174a424c00300e619c438f86888ceb000c339c6750ce5211e14582a2908b0a24152484385120a9a420c003073619cc38d86de907f0ff413f85d0907b187c31b483b80e6098c41cc6870e3a1b0241bc17d02de020a41ac53303b608221d5c3ab002d20ce0e5858d09d520c61ac840c905f20bc411850d104920be28b85091051) (q (ReplayFast.packedGroup 6 0x2aca55bc565156d2ae612b89cd10de2ade30d8636935f0aa44d782a4929f0cec4a78104956b00a40188206955b2ab43cb4ab38b1a170a558c5db0c692abe0118692955b06bc0db87c495570a5c30981df058d15ae1f184928ac7158c2b54aa9869a1fa2553c4b90bf10f9e0688413005a04521f0c3e707c127fe0d289fe954b0f8c29385c295470d7c01884d8954306bc0db83aa953f12cc2804a9d81ae11c4210412d85c60b9c0964a9b85fe2a660af833a952f09241258656843f090c10f4a95834e0a9a549c6071525087e0cb821e91a309fc4684a9385120c0415848a5852a2292548c18b09d52a3e22085eb08d62a36067841095171034208803306c12a2623483f109452a1e0cc81e2937f12742518481137d2a16231847b09390f0e3cd83c313a5235e1658319057e0b040f088d6950718544824a818436066a53fc29705320d0a53ec5fb06b229e426d4a7b88fa107a4c6c62d0cc20c9c307898c94f317a42094a778602181c3244a758496078a539c7a305d61dc2538c0eb112d153e2a785e2860f0c24183867894df15e42b989e694db0bcc32d4a6b900e21ba09bc2f9067604dc16d4a6984661b72533c4a9098d23d614888f494cb1674313865489571b7c2558674855b0ab40fa4a6384a60c0c19c4a618c2612ec0ef84fc94bf19ec3474a5d85f624da52dc30b0c8d1c3e2b8839b0e1d296613281f494af096452ac1610679294e412881b0cc2209a528c18f0bc51b863708460949f012c1bd4a4d8ada18d2525c3cd07a2123a524c0f503e5291e1e683d30b7d29163cf886e94870bcc19d4a4185f60cea51fc25f067928f60b08678947712dc26e4a3982b60cea51bc1f7031607d251ac1d103e928ce388859894630f241514a2f82ca0cf2516c25b0f3128ae0a18100945306941544a1f808a287a513c2fb144b096c19c4a2383e200740fa4a21895e13b250fc161020d28761e683d30b85286e0b28a1694330d1c2fc4a17879a0f44249469f84aa012c1f181f50476170a057c0af01ba1a6434f811c942b0594509c25b067928460ad82f90675283e12982f70671230e46180dc941b04ec09e864894170f4c1e886448b1f188c186858f0c8d1c163c487049413161c27e456b8ad61b7a382c00b002a004c38249f785f627da503c3eb092528162c586050c89280e098813293db1f744f649e38016278a4fcc9f90849280618183050cf127fe253850b099127f605f80d7020527ee3db80150016004c39149f981da121c20f49f78c4626a24fac349099527ce1b18374935318144d449f18c12071c28584a709d9279e00589e693df01140b1810693d3002c4f449ed802a004c005871e87c30f8443749eb8aa6000e00186bd041d27a600980150e05279e00a80130f89279602588ee93c70054009871a93c3012c21688ee93bb12942f141c3838627724efc4710cb127760df89208d230f3c348836693b7181c15749d98c16169c27d49d79036147c3c549d58bfa108a4e9c5e7082127464038848939f0ff433084a2939b095c2b2886e93970ff433085d283f704440fd81129393169c25c855e938f17a420849c5852a084c0d581d3033617bc16182bf01c60c8c041805b04e608024e1c7fb085620224e0c7b9085e1d1a4a6c75d085e208247dc725085e1c8244cc62f08b120c63d984310e8d1fde3ae843110091fd63a7875508621ff23a7c42f08561d3a210c421084618441b547f38bf61fc625a85f88fdf0a5419388988fdb0a7414d83a88fd717ec41847e9851a0a3c33a47d78bf613723d8c29d01791e6e2f384128f0710dc08c47698bd610523a6c75f034a1dca39ec289056113fe27f85ef0a051ce609483a88e6f17ac14d873586861052398c9350cea1aac36f856f03511cbe215890a8e4f10f447d40178e7a005a392c7370f051c86390874c8e471ca43b4471f8e5a1c7a38ec73b0e391c6e391871a8e131ce438447078e7e1c1a382c7250e091c0e39387028df31cc437c43af8e6a0eba366c7330d990d1601f834486d70f5c1b546f18e6a1bc21b3c3cf06cd0d961e78364875f1cbc1d74015802a0eba005c00b075d004e00983ae802f1fd400b47838fde005a3a6c74d002d1da63d880168e3f1f5c00b471d8fe6005a38dc769002d1c263f880168e0f1fdc00b47058f06005a381c79b002d1be63f480168de31fb400b46cd8fd6005a1d4c3a9002d0d161a28016873f0e7c00b43438686005a1a3c347002d19ee366867a8d8f1b3436346bf8d9a1afa35bc6cd0d6d1ac636686b08d4b1b3435246978d9a1a5a342c6cd0d090e6e381839a80e71c0c03940038e06000a377c7030df11bb638d86ec880b1c6c20246b58e361ad2356c71b0d591a6e38d869a8d2b1c6c34a46d98e361b62195c71f065519c638f86708da31c7c36846878e3a1a1a35cc71d0d7112c638384b08ddb1c1425846e38e1212c2202c6ed08091a3e37884048d171bbc202439b8dc60e6a039c68f00e51a1e34380728cf31a2c03940038cf2000a33dc67b0005228616688a089bf137c4a646dd87a61b7247dc5ff11f521de1a38876922711a448948338c1220ca4a4c60b129122e614888b8913f14e444f48838592220a2cbc3d30b2d0fae1e683ea8b2b0f4c2ca459987a6166223bc3d108ed0fa61e683e887db0f341f645a38a66168a49ec3db127926c619389b091c3) (ReplayFast.packedGroup 6 0x206415187b7170e0bcc306865e970f00841e589550e7a2ecc0c580a70e6125de5c38976976b0f2c5c388190c320c0446a86490c8e23044a2833b0a8e08cc1dd8449141a023443742bb8bfe0aec3308818970f2e9440a83d507b20f6c33085cf0cb609445c3467d82ce19f25d9ca9b07ae0f2c19d833910ae059c129881110de250c2b7880c976309d43d04baf87962d1c3f482a4975b117425386010796265c5a384ab0c6e1fa415185e3034202b43984bab87ae0f6c2f985ed0a092ea61eb83d90c2210dc20f4b298fba2c5e1d283a7073a1dbc17587a085770f5c1ec83db0bfa17fc3008603103220443db865b16522c5c2f982bb0a092e9e198865e974b1e842b083a5074e0e7431b861f1747279c5d0c2e90edd2e7e31b8b9d874a0e9c1ec839d07b6187c30c89e7136220625cdc615083d2e56300860317292e6605382b2972f0f5c2ff86011032250c4084b959022076c3db4b9385e60bd457d865e9653183c5944b918526036415949db8522276a5c7c3e30b7d2e360d288228217184c0ef8aab02160afa5c5c5e10bae0aba4a0c9410c912e263018ace9277075449d4b8785e60ce24c5c98b0f212e16235849a8def06bc2bf86f6970715dc2bf801497030d6c069841296ff175431b492d809224b24edc30b13b518860658b73082916d6044810688e7188423986450b6a123a5bec3bd081d0f062e883c10b952dee2fd841496f3192411e864496ef01cc38b4b758ae6135a5b9c46d08ce27ea4acc47d12b12dc60d2873096df1a3434e80dc96db177c1514b6b8ade2da622f863c9687186425588c10c7215bc22e886e95830aa41518ac1168d09165a182bf033609141994b678346067c33a42c185960b024c0c98102d124ee14d84bb035624ea304c2890c12071c15949038a16129c0d289ff099615841a485d3072209444814b658b4a172a504c1bd1411166e10b85750b36157a5b1c12711312d862fd8a7909a92d7e4598359088629e25a7c5e9169d271600789c4918b18544624a81897a2a0257dc62b0c4e18a44f34ab9807a00fc27f458587ae0f6c27f45818b020e8c2c249bf84be2ae24baca1715f50f861e683e08d3f25d44df45278a4e1a7a02fc2c900bd2ce63b6886e93f318544fc49c5859a2712443cb37110d231621e88c4911314bc44448838bf62ce2287c2c91105095612a850e8e6f0a7439b405384e6014a595c66316552cd63078b3495cb1834572490d89662432540c29b1501242630a8908969718545a54aeb8a622baa4e4c6271391276625c89d893d31e844f449e78f96279a1b5c03f06d52d7619c833d05ee059c33c487d9032002c43e4197832e07925adc09b00c52d661ac841296af0f8c1ba4b5588c611a400a4997869a069c265487d90320054009870688030ef4200426b8bde179426b40538362014a02fc5350c26076c1b4805f0a0209ec135899680bf076c29a887d0bee17bc0ed853500bd2d4e29d84d4953f14bc54f49978bee081a441c88303ae09ac4cb802b0405265e03c80651105081e18c89970105026604c8065040d2d4614a81d706460afa5a7c40d082200cc0598346969b12ec0ea84fc969703ac2134b4987ca059c24a4b4789562b4a5a2c34b069a21025a1c2c302a60afa5a0c6190c892cfe2e585d10782027c1ff4b3d8c560c9c32b4b3b8ec60bac3ca4b3991ba0d7c59684b508da119c0054b37807600f41614b3583ae0cb415f4b33840600ac10448f7852e23da596c0d30829017e59682bf0412017c18c45938c0a0c0c2c98646966318644d44b2f86d20e32596c039007a0822595c31f0b4a195a594c3db07b21952593c06104152c960b3833705b2063411688489647033c221840e9643030c0218106963f11ec3148658963b044c014811693c70a5c1a2409984060264103490985322422444c4b3036a06b41a285008edf1dbc4f142bd91120af2281c6110a6a0da42814b1b809610b40834b198c5218342fc4b1787ae0f643068426853f005414f4b158026002c06a429f8026002c1d7829f14312c4e0d2828f01820a9a255c61b0ace18da254c4a909550b16167827b04d60c6404180e305892c4606f8878961f039c30a84370849235e30988d6961b16744474b0b926a1b3c1a74b098ad22302583c8b70545226e166889a960b0da453d4b03837a0812580c14509252bfe180893695fb0b34071811695f708c424a84910122051433c4af98d6a19e257bc47d0c1a107a57ac233045e13aa579c5e110a52bc615185e109952bbe0d0867495db06941314aeb8b3612e44d94ae38b3612e427e48c792da2b8c4634ae9803e0d4a4a1c52b12852b9e563863695cb11f43308654916717ec4594ae38b42182c32a81550cad29be3e58a6e95c309d42e549cd83160a8a360c2fd05fe1a1c36089cd08ba117c55c8262939b1a1c36086390c7a18744e6826295bf06841514add84be27362b689cc95b7117422f832a95b3058c0824ac5854a2b1431c42ad855a041256bc3010c0e2552567c289159e0ce256ac45d0c3a18e2569c6390c6e0eec568c45d0dbd2b3e15781eb83d60a8a566c339067a2a6c17e8acb82ce21ba564c25902ce0cf2563c5db098d2b1605f845b08212b0e15482a31583030c3f44abf8d1219e433887e901820a9255ec19d131113360d284cc957702fc1544ab386060c14437450f8a1e))) (q (ReplayFast.packedGroup 6 0x2efe00a86f8977b18042ec852900960cf4152825904a602fc20a833b020a0d240a1869106f12cb62fd87b30ed60a5c14c86f906be2cb25ddc2950bf12ee62fd8359086a1bc45dbc41308b602fc49c4bb58ac206743eb4bb38baa14b4259886911652ec622d8918929f2e34151494d8a521494401483981e20b4c2ff87930bfe25342ec8433165e0a8c2fd8838929b17fc3f3881701e21764410894d02ca253c21a880500960414590833d0546295c19d825313c3067c0a18abe929f17fc3f3882102ca03c44a688ff120e17f45d888050a52012c08280d7084a0d8c33589e106f60cf44a7882d07ba094427a84f90ba12ec62ff88ff06d2208448388170baa17f420f89f9089e1fac5c38826975f00ec5d5c03f08492ea632e86590cae12145d2c5a501051a7e41b869e974700ec01e82bc974317644294b9f83661e9a5cec14302092e6e0a2856a972b12cc0d984da972708c455f4a55833a29525c1c12508b12da60c881e296ab168427e4b2f8baa17645624b2992e61dea58bc29d0e492c5624a844908ed29562b084d6947f17641518a15131527de2f981b309ae15845bf4855836612cc42a407b88d61bc202fc07b00bd220603d8880938b01ec5c1499b80f62d52162c07b0589258e03d8b14853f01ec14f420780f6081a441c07b1105231e03d88c691af01ec46b48d180f62342005c07b0015004e03d801291d701ec4e2401580f6005218cc07b0631027603d809c8cbb01ec32e432980f60ca2454c07b1151228603d88a0910f01ec4cd486780f6221a140c07b0501216603d8866909301ec42c408380f6020a41bc07b106d2066259857b11650d5e02c8357165d2046315829b126120360d28569099120261a4840e8ff7222447547dd89561f2e0d087308f6f06c4102802d0052103a3d0c53506d223323c4c52f041100ce206803308210cfe03d8881067e03b415e42098966222446e80988143026c05082088ea721443bf445388a617e22cdc4b90c5a166a378c4350fd518c62ec89628b0b230c082449f8baa23921edc359081d0f6624883b309250f5e14a82c287ab0bd419c43cb84be29521d2c167147d0a1606080c30cf501ee03d8b28850718dc2b6808185b60ce409b8639089a26fa03dc28301021f2c30f8ba1050a204403d878907ae0f6c29784b30b0a2e5427d81bd03b6182c3db881906022552142c28501021f2c30f8283066a16cc1ec83db0c6e18e41d282f305ea1edc5cd866d0cb50e9604087cb0516187c141813707960b6c19c844d15b90a1604087cb050627dc40c4081810220641d28301060a0c0c3db881907aa20444608819050615b42b282850c320a0c1e58a05067a18e42248adc850b206419a83cb02b20a14404816710de11744a243a58102206430c828300f61e244d4881107aa1edc30388c112aa15a40de83a510190f56141807b0f120f5c0ed8613153e2c2440643a58a5e1612142c819050616cc1ea83d90cd2255c24f408185060f6c1ec89b10f6e0a1412b825f074a259c422808100420f2c19d873d12aa029c09c83a7831621221d2c3db07b226c430187b6873b15b45b4428581020ce203dc28300f61edc58b87dd04b6289446a8819010318345c9407b96520e945d183a7073a0b54318807b03d20a0c2d98081066a0a1412d85f3173e2e743a983d507b20f6c31b85610ad220343d08339067a18e43fd84d709ba0bcc0ac845b0cb619b424d843f0a822eac0ef86f104462b2e0178228873b0a0c12d833517462e742d983cb07aa0f641ce8afb103219a431b856d0aca0ce419e8a630c720c140ac845b093e202422e8aca97470e941d3839d0f422e8c58b87dd05060f641ed8a25144e0bcc5d28818973f0a0c5cf85690bf620325d0c8e510191d4e1d283a7073a1d4c4f38ba10f411d4e1418ab7014a0f2c30f828b1752225431b82a3089a15b43a94ba98c3e0a0c145885105be0b6c55b82a30042063411ac23500052be657c81d0974b183c32f481585220aba3a9cb670dbd0aee1518ab715a603045b3428385060f6c1ea8ba5102a0aec2e68ba90f4220243a9825104ee28bc3ee4ba9974a20541ea83db057617342e486611032199c3ee825111aa2ea2141c2bb175e2ec41ed83d5174a20542e486670fba01ec2e680810506198440c8251074a0e9c1ce833905f62e8a5d8c3db07aa2e9440a8bb10b992ebe3d0881505762e941ea83db0b9a17245d787b704a209dc13a87dd0cd61e2419c8b9312d6259c406819d04d52e4e1ec839d07b62e4a5d7c3d7161d2e563008b950b0a20425d6c5db09d51fee0db81af0de10aee3d08b29102a1fec15d8bb517531edc5cdc3d707b210cc5cd4adf8fd22b7c33a49c3926e0bec4bb47fb874a0e9c1ce876f0ff6187c4bbc2e913cd1fee5948507102a20244bb89c30f1214e4299853d101a20443fd84a7132e2eb45d749c39652205440489770c6e117c22e83cb175220444e18537101a2d1c0d282a3055222345cbc0230fd1270e40881e9102a20245cb83350a0e0f5c1e587fb138614fc25f870f0a92151c27581bd038e1edc58786150ea60b4c0b2804b129d2ea62838809079614ac298880d0ff62d1c0d28af3132e1fa41514b97879617543008b97102220342998ba90f121d4c5c3c1a5158125de4dc8977101220541ec83db127218f431c8945116e185c30e861b173a) (q (ReplayFast.packedGroup 6 0x127c3c886630b422f144fa865b0bea18ac3148485132a1dfc3828281116a0f141de85ce8e2b057421c85ff0f2618043c786030efa29bc3c884b30ebe03c42fe85fb16b62eec38a877e94df0c7433185a1128614ac5e289f50cb600fc31484850e0a0a041e0471582ba1e143c5842f0c021e1c2ec83e30a460a9405f8895156e116c22f845d0dbe105436c834906430d9c1ba415d88721c540ae429f88d210cc4cd800b00260d1420f415d8872057414f866506420c7418f86030e5211f4424843309390c8621c815d053e19942fe8b1f01e211f445884330cb6189c4db8baf13a605fc4b1847d0cca10cc48983210b5621224fac627150d0a7e14f815d0bfe209c4fa846b0ef127d6219851f034a176415385d7017e27d4207429f88720cd44be829e93fb11a4235843317a2263e4b18412853f05744c7829f0c52189c2f389e493df21443e849e58866275e5e8840c853f10e40ae898f01e217f414f4321883e12641f7836a853f10cc23e887f175e17ec33288b1063a0c8418b831f01de212405c89b7150a1fcc234829e931f05744c785ff0ef210cc2f3886d137302fc4a3498f82ba253e2ff88ff0966241c2fe85fb086617e414c82970e0e0d7c5db8032922710cc489494d8026002c00a87248a4f1d34151415d8c02149c0ae82bb9742208a0aec52713de05742ec8a3f0bce17cc3018439085e2ef45d087bb0576172431585d50f9e20943ff88b50cc61684025863706921e942b0837d04ee20361ee85ce8b9314a428f87fe8577149440682ba8a4f27bc0ae86290c4e18ac3008bd10a4e22d43e8452793de0574313862917a218ac29388b50f99149e313862917a218ac3018bb30a4e22d43d64527885e189c3148bd1097e18ac2f385f308720aec29388b50fa61f1c3318a6f0096172245ac5e70da3214444a8543817e22d2293c507129a136c26a85a10af215ec530800b03710aee21786010baa17642fe86d10ff20aec293415d8c0205743ba898f02ba253c4f786030a861d8a4c5c8e51035253e292880d0ee505764c789ef0c06180421c815d103a1ee440d89d7178a203440f415d931e18042ec894f131e27bc301843902ba2cec2a1c4390bb22f144c582a282bb10bc4c789ef0c0217f42d98525101a26e42a187ff00961b444f2815d0bd20d8c1b380c30182140436b81bd0ce2067c0f949b98c06149440687bb0baa17f421a8369175e29c420f8483137217a44fe80bf165a234c2074b2d86aa0d6c1a181df002a169c28249fd8bb2214415387cf05d22ca24dccb810e120a5c498498f93de10e44dc87710c0618043ba876309662f143bb8bb3131d26e62fd89ef0c0618042fe89b9103a1ee425985f917760a6414b87cd13fa1c924dcc9ef0c0210e459689b917992f461af835d075e2f3e009801506852f3617587a6937317ec30184390baa17f425989b90bf21efc14c8297002e0d7c0698bcb916a18e2596c42f0bf612fc3008b2d0da22ef44004b2d885e17ec25f89ef0c0612cc5d9898f0da21eca4c7c42f0bf612fc30185fd0da217e45dd8b2d131e1f1a293c85102ba2eec3e3415d8a4e05744f24bc58cc616844474b1b8bb20a8a582c013002a002c38e4a878b4e223a4f7c4390bfe249e49387788da3012c29486010baa0f8c29389e506fa0d9c1a486d70da2057405f80c3082a0d4c22d83b90c6905764f78b1b02ba1a424fec89506be034c45a480d8bae20324f0c4b70bf126e659586630966168429585f909fa223c543483986ba15fc26c4809884a27f42094439937220e421c847d0c061df4300878f0bfa10cc5d788090f2219842d08ae50cb6189c314865d0e0a0ff44f04809887226e421985d511ca2f1c3c644398c0226e441c85fd101210a421884390fc62c143ec4809937220e421c880891570a54455480988fa18043f185fd0866107c43f836306d2035c40487d893c311a424c4809809614a447880bf0ece11ac4048378887326e441c89e108722f1423e85fd0866107c1b585a117932b942f38b2e978f17ec5974bc58bb210cc59782a30bf6262a21cc6010baa17f45e2866107ee11f421c88d309312f16414843f1609278630186010bb2096c2928a1d144a0cf41528a57054604ec07e819f03ea08e457c45c98b4214ac4a185c906c60f741bd49b98baa17644dc87870f1627843c68bc3854a030c0608b8795822bbc5a349e18c061df4300878f0f0205943c388390baa17642fe85fb09662eec3bf833d026e0a8c31c8b7f033a117c22e8561137e24343c849b98bb226e44f088530fc127864dc85d913c228fe429881a93c317542ec842f02ca28fc4a380c3170e012c19e825904a60cec1518105142e27825c3c7ff0ff22e1a5e0c0d7020928fe2ea8601178228fc41c4bc1971a203c5608822947f2ef42f48369147e14c44994bbd886a2cba4dcc6030c0220e42ea85d90bfa17ec4dc87df103a1ee42598bbb0f9a0a9406180c1026e295c50782a3033e27424dcc5fb0c06180441c85d90bfa26e43ed87e30f5e12cc5dd87c3112a21441518b7f08be1174060819d16ce158436f890d156e1f925ddc62b17752d6e2fd83590a5a10d41b4838d07162e045ad49b9885e17ec300816517722f0440089b908b62ef25e0cbb909662f0422d89b89783059421785fb0c0617f45de8b2d0bf22c643138947017e10541af835d0026) (ReplayFast.packedGroup 6 0x15cc55a809d021d04fe29788dc81db015458e8115013a00c4100405f8a8e29a2029c5fd02ba087402986010c06017c33280ed0f7a11f418e82c90cb2196c47b85f50c4e04fc10340ed8c0617f40ae805300be0874332847d0412137c3b1405f80a608740ae85ff01e217542fe873f120e23fc0ed805f04f60cfc413843311ca20b42998ae30a1e21240768a8908f221f2076c05f0a66143c42482c903b610840768881106a2ccc032809b09410cfe16481db1212017c3c4427b920e0b242fe88ff03b6242439f85d50cce0cfc41687fb11ca209a103cb35040e16b4424827b1379137e219817f08d626da104c1db063a0b244c9865880a7014c30086030f7a087447f847d02ba17f4219841f175e108c1b580ed0412198429e83f711a2126423184de8413014c30082091046127c414420980a6180430187bd043a23fc23e815d01e217f421985fb083e108c1b580eb06b201ec29d86f1082611a423180d512c612d446e405380a6241c07882d1043a05742ea85fd0c0611f421989d5083e0da427b82090f7623943df82218b420882104c52f09660824008824c89ef180c23e85fd0866107c4ea85d503aa13e427a84f7049a1eec4728bc90f7d09362fd88dd0e4602e405985f916320f0c31389fa844314cc3974053906e17ec2f3822102ba076c10e85fd08fa10cc43f841f175e03ac07688ad0b42093424f8052849b08740ae8773049a1e92456c5fd02ba088441b821d0bce2b9445680538f52014c3bb48ad8baa239441b85e7043a08840ae85fb0bfa1dcc02987a4906f08742198b2e86af10cc23e887f01d6107c46e886306ae0d123eec52306e90a7e231829e8f6f14cc2d084fe8e5f268c57243578c52266c4f242218bfe1cfc0ae81db043a03c42fe843306ae20143fb872f0a5e12cc4a785fb044213f42ac842108f227f44f2472f83b617542ec88270a3a23944168b2f0f5614cc13a82a316fe23340ce84c506c61cba1abc4330e7e14d41b488970a02236425c84bb10fa11a45a7405388662ebc23e8433083e0d5c0ed842101d603b4126865f065a197415a883704e6014c5c28345013622b2126c46b0b5613cc041883704e62e143db809b068a06ac102413f801a001438e40af827e02ba10ec21d049a1804328cbcd0ee90936301821d049a194459d479b8bf61a762ea85d90546295431b465182ba17542ec85fd03b60c7416482bd057e00ec0768881054a0a8c31c80bf033a116c1008769005a29fa2b9c5f703b614045998438843b09340ae81e90bae17542ec85fd0c02180c10e87db0fbe1f8c3d783570fb215cc3f0851d132e0a9415186370c7212ac06081a108ba1cc2310c587167915ce25985fb10c62eec31386290f8615765e888b4843b180c300824d02ba17542fe821d0f7a20744078775085e05942b988290c420dac4a380bf018603045c388230bf614e444186510e3a074c14b84b7035a066c26d85f9163215745e846518bf617542fe82991696120c31c845b082a2f44327c6270fe5188621781650ae6180440786030f7a05742fe843517722ebc4118947017e030c06089e28ae7180440785d511ca208c5dc865110010876301824d02ba17542fe864f0d3a1ee43da8763128e02fc06180c1170e1eec2fd85a10a6612cc4a188551106252427e81d50e4608745b9862108222f4420b86291705087631387f30ae6272414e821c8d3b093432785a102ba14cc07885d50bb217f40ed835709fa13fc3fa85e90bee12cc1b1869d0ffa206c28e87a304ea0a8c31b819d098a1cbe102804106f11a762fe8165165e0cec20d892a8c9f180c07885d50c9e27043dc87b50f7e059447287bb17661ecc328c72f067a117c22e89bf17360cea327c66d049a05740f480f10baa17642fe83570fea193c2f385fb054a030c06082a30c6e18e4328898b103d19460b28a2f08ba0cec50b82f30cb211c424985bd0f35193e07885fd02ba09341ab87f503b61754328881f11ca193c40d46518bfa05741ab81e90bfe17542ec81650ca229bc152833d017e030c060833b054618dc31c8a1708b6117420a83490d3a1e6e3ee88248ca305740ed85fd0c9f14bc2598a9f10c613f42fa86270c5219444a38bd1058e02fc20d879a86af076c21a87a114e20da429a8503175e107c28089d90906193c2fb84bb14320d5c005438188220e0420a48638a5e12cc46e89f70bf11a761188165085e285c301825f150e051434687010d3a11dc06e8449020a242c4314a878bae15ac24987ff0b7a131a537ca6f104a14744014a85864e0a541634a6f8a46145c3ff49f783b610e454f49f58a9a0b7a4f1c43502ca07a42ea85fd145e0cec31b8639168e12ac17982310776116c22e86750dca104420781890d8e17ac1ad834304c603ac05e8085058e047c4cac1d70105244e314888997a2136a38ac483169509362ff88210bfe093441388170baa17645e1424d8bfe23fc25985fd02ba241c0ed852f09fa2a7c2fd88dd087217e42ac8221058e09342d788550f5508862fe88ff096617ec483815d03b62a7c29788dd087217e427e855901d627dc1a288890336136c1238bd10c5e088221cc29913c505762ff85fd087205743c986010c061e3c3be831d0e2a199423e8b1f116227d432d87050bea16ac4ca884912251c562ff815d0f2610e4301877d063a18043c787150f1a)))) (q (q (ReplayFast.packedGroup 6 0x1b7432240538c460a2c17d82da804f180401385fd00a61d6430187bd0116057616680e7086e2c3c1b5806110f20454068843911461c72045c0270c021e3c04582ba82571f4404ec2e90f4d022e3008603004e1ef4029875911fe17f421b8b0f09ea17ec5d7836b06b2104c43b80bf177627ba013c60300a617f404e815d004e022c3a3877d0e5210ec0dd87bf02560cd416041bb887611f42d085330cc2088441f865b0492236c041412b8c06022c2d982070c06022c04e80530e8e05743be8027096614bc4a485fd0876256423e86030bf6275412680e5035a204426d833106ba192c095408b804e027423e81bb01ce022a0ddc5fd013a009c0dd81db0442014c3ad805303f6127c3ab41fb8bfa06ec013809d03b605342d3852f096617ec1ab41bb804e057404e80530e86039c23e808b887621fa013c15d013a180c02985fd004e1d1c3be8729071e07ec167808b05861efc33185a104fa14cc4c183c1167e174427c89fb06820ffc04d8627097215d418f820b0376212401887fa8587180c013808b093e1eea0fdc603004e07ec04587ba8447048c05e41fb8c06009c2fe809d00a61d1c0ae877d071e17542ec88e50f7e1e5421b85a10a6609d459782a30c6e17a42f385a3033a1d8c2b0893309fa07ec2e6408b8c06009c0ae877d096614bc3cd40278116076c2fe802701ce0b3448482c30bd60a5c1f340278116076c04e80530baa17642fe84510eae23943ad85a10a662b8c28184ff1572298427e85f30bee157432e8745064e0cb413f82a30c6e088c0ce8561004e08a22aec65f083a0b1a228c55d0d39022e0ae878b02ba1e1c02987430bae17542ec88c50f0a10ac228878d0a3a2c3c1b182a3132e18dc5a384c50d060de4045804c88a3057404e80530e8617f4228438f887a0da40308535124a27641c783bd13f6120c20f43e781ce10dc58783e7068904fe2fb813f13ed146e0ce884684f702a413d42c1830a25f44db415d8c061764416815d0e4e10dc5e3415d905a057404e85fd063a0b2c5d180e70582146c41ac0e7086e2c3c58e843888a310dc228482d83d2014c2ec882d14621576029809d0c561d2431486270ab920b6029809d02ba180c3a385d5178a1d6c47287570d3b12cc02986030e8e17542ec85fd0bf617e414c8297054a1c8405f835f1795087600580151069057610e8433043a014c0ae84370e950f26174879882bb08741e4843702b90f2610e860300a60f2421b87468793087421b80530eaa014c3a884b3013a17542ec85fd0bf62eec3a4869d0a5604dc50786370c721d6c2b2856d08ba0e94437415d83d2014c0ae421d843a0f2430185d9178e1c9c04e847d01ce21fa325c6270c520052095c8110bf2197c54785a7025600544cd8458843b2f1c10e8ba10fc108765e383c90c06176439385d9147e07a42ec88c50a4e039c10e80530baa176415282a30c6e18e40d289730346067c22e845f10161a4c174870f015227d43e7421d8c021764325821c8e4f214c3dd465382ee0442325c42b04b60a9419e80bf02b2057c0b38a25154a044411e80410d2223ba228c4f50bf612cc0738b0f084610e42fc86270c96194c2288aab119913d62fd88ca879307a40298bc702bb0f2458d409d8bfe014c2fe89070eba1cfc073815d09ea1e4c16681db0c622424161809d052e1c1c02a820103621eaa27ac9070bfe014c3ae873f01ce057428d843709e9146e16588ad03c2221227ac5ff0fce05740ac84f51326284c41644f58bfe05740ac851b105a17fc50987e682bb17fc029875d086e241c2ff80530eba057407382cb1372044a0aec5ff00a61d7448385fd09ea20b40ae898b0f250576073873f059a076c299815d0e4d262e2ff898b1379264e2ff80530eba241c073873f0bfa27043c982cd03b614cc0ae8992938317fc4decba1104d268e3ea82e90f55262e2ff84f5105a146e29584b30f3513d62ff80530eba10dc2ff87e700a61d7448380e70bfa13d428d8793059a076c58e872792120b0c14b87068a3717fc413825b0a3513d627a82f30bfe014c3ae890701ce17f43938793059a076c58e898b153d1c9e2ff8726932710944c5c43905851c9e51287e689eb17fc029875d120e039c3188793086e13d2318c2cd03b60af227ac5ff0fce096c27a88270a3717fc029875d120e039c31880bf0222010428d44f5920e17fc029875d0bfa1c9c4108b1b033a1eac25980e7161e17ec2118479131613d4163843911970d7c465498b8bf620e426b857710f91c9e29285ff0fce096c029875d120e039c30085d90e4e201421583e3054a284c05f815f02ce04445128aa5008208f4348837a8e4f17fc02987270eb90b160ed82c488a317ec209841108a22f424bdc62712f5253e20e865e928f18a44a1c4830cbd23661af81b70fad23360648344915b06040b88082914b0f741be488181ce2292424c655082e13ea41bc53315c113e631484830ca907ee06781fb07fe11b45be41fb80ee016c0bb84f9083a07ea0ecc1d9010513e6139820505d213e45d3483580261c823fdc1130232039402d80828f130bf412b83388e5f05dc041427988ce2f42051c27902ee028a287c62717a113de3148bd089bf2cdc32e88a0867f1fcc5e8427b82be2c9202ec05d0105087624f87fe8413096c55242078f76127c3df415d80aa0b340ed82bd0586) (q (ReplayFast.packedGroup 6 0x137e16684de858b184c16245738be215ca110c60d0441249621e892482bb18540ae4881804e24ba074c29901d104fe2f8813e85970b2c44048558a5621524afc60f1775256e2978b94903314ac40c46f7896e1bda4acc03b169d1cf6013873c92ab009c4aa483f8c2a20fa4a3c60d128d13e630684f89283183c54248ab8c1e22aa1e3c60b12f500be1e3802e927f177c152492d80b60802495c28f0549246e29281f487d317042e183b507d11c9e3d687270ec5241e3bb890585d21ea2481c77311ff1e9417487ce91db1854476488582b6221247cc01300162efa09ec13d1301236e0ad8a3c91ab28dc51a411f809607d2074c0e9023e02f2466c05b0231232e1b58990915b10ec4c848a3816a0b8a442c1610d1121e64ed8a090c8d21262bd85d2907f03ac211482d809614a40fb47fb848e16c23cdc23909d51df62c385cc8e5f1fa420285e283c312d426b403983c21f9c01c87c110421de41448817054a2a6c4b3827b05ea268a264c62f0c5a132213dc0210e7a029c13d43a781a221da13dc33906762554046822f074d07860f087df00721ee430c8301100e03c432388d5067602341198a0d1301078601c81e10f5e10dc13d830b12b909ee30c827b0bca1a7213dc32312be10420f0c03903c21ed43b1827b0f5a1c9e174879483c303c414482a315ae2a4c42280a703c11b76284891c86ff06cc135424384860dfa34ec9410e7919f654e8648864702fc42242438072090c21b87810f5e18641448ac50bf625ac3f04243807210dc191877d0c320c044a2824314ed0c8e19187b50c321d8c067867d0f76147c0d28af30c6e159c56982a305522e5c265467d8bf6255c20845fd853a17e22e4ca23009d088e06382228a4f057c33e44c997a21052017c02f06c10dfe3ef80390f721e2c191c301159d088e14e80e10445091614e8222841b140427d8191832229d2085c08f130100f60468526807300e43bc8039086e042c166873f019e00f430981db041a037c07187ab064601543838297097624ec0d5824486470b3439f811902ee0c8c04141e18042062c349414b95b61a22085c0390f2610dc0a5877903c20104067882111f22c3c4028363085614a41bc87ab0692103c22d810a83c300e421b81e08667069457982a30552132c264828d051e008c15d41e1819e184c3f3873f01ce0444211815902da05dc2438083089e0784208833b0bd624aa0a5c039086e052a161c2a305520a341478aae82971de43c987ab019e052c17485fb05850cc642889a28647075c17482670faa146c100410b912a042a161c91b104d042e17487d480af239440f403d8c2a042a01cc039059a10dc01e8056841b033c166811502260f9c02a88670bd629fc209405780720b3421b861501ce015c482889106d601840fdc87901a20d1201ec613007a076c30982cd01ce24144848631112203b41a2410b859a015c06382cd01ce015c4828891019a0d1201ec03b007a01f403f8ba307ae0cca049c0df018e0452035c09300d500e62fe810b0e5a00e43f18781086e03c44ad87c30c460a2c4288895054602fc010845b033a067c0d289c7081e1a4c3f0835f014a02a453f871f05be077c106819a821707ec01c837f052a033c06880c90eea1c6c4a2810b05e60b0a0fdc1fb0f0e09ec103c3230efd07ee34e8039086e1854073842308e20cc447c81fb08561f1c3fc827a83f71854073842308e210941b18a63040e0cc447c894508b610442fd861903f6282c3e387cf16861724496469d807210dc34e87750eda184c073820714c62514212845b06c60da4208876b0bf610ac294892d16861dca34ec039086e1854073809d128a116c207842506920da420885fb05d21e9459485c90ca72bcc2654039807217f62fe87de849b09343b845fd8f16201c07887a30ee2017412445d5834a1c3a02bc61501ce109404b811500ae0daa2d1c3590a6e0e2a02bc0570871025e30a80e7022a044c04b8866807300e42d180cf0ecd168e01c878109c210dc2d187c305160a8c0d287e10bf6052a2d1c03912b5052e073814a870714dc5af42bb87722c2a01cc03905760dfe05f80cf10a21d9215dc039086e19ac15d877f05f6185407389ab08450aee21b80e70a26138430a842502960d8c1b585fb0baa251422d81fb081e1f3c3e9838306fe240a0a5c615084a0dac21184110826113c1c284870296044201cc0390ebe00e415d45278122124a192c5fb16b100e601c80bf019e298c10382a505521db4146828f034619c456486888073039c14a84370072185428984e1084a0d8c1b5842308e224dc17982c7037a13b42f08bb90a4d00e621b8513052a138430a85a305d200e41638945084a06f422d83630fd613b425387a4807318545d5803886470aec3af4039864a0c8c04180390ca5176643484d88baf10e454145d58b16185427485db127e19122d1c36b1505157638885968a0706ac100826704e6020a24fc1d70401114633886b3039909ee14582a50546008414582fb0c460b6c520827b06710f9e02d8177021d0e3e0b6872e86af2e8c4ca82bc866329743e842c3926e090e246833a832f090c0cb42c1810e260202ec62305162904507813713020bec0468338807300e402e42bb85d21dea126c2e90f45092617487cc840f0c1454c41fb85f6290424689368377121c213408b96f2) (ReplayFast.packedGroup 6 0x406152828d05520594080810706760cf40a18089003a2e4a051cb3b0f7a10a4217875901ce057443f80a3017e033c064885110e61fbc3e840a38eea2cec3de842f0eb21e9c21588010e761a3c0518afd0cba04ac2e38a8f15ca208a59dc775165a04aa59bc53711652cd630e845d0c6921c631188709667183432b492d81ae23c20e9c2cd052e074c49684de965f0b3406f829907ce137a4a3c02705ea2a6c13d45c78c1a15d42be8b050906251c2e38658965b203c58fc61f05ea0a443018b1e964b0a4458fc13712ce09ec1524b1b8a861e3c30b85e70be62c6c3e889bd0c6e15845cf84dc96372c6c1ae88b496372bf44158aa7160f19443f14afd8c52189c58245438a860a8c1458a5f95de1f422a1c7a715c617cc2f38543004e185c31b8561033a137426b819f0c720eec25f81e9051621441ac85410b66297c2f185490dda1c342b84a5f833e068c056844b14bd150e411851f171a185c2f38653055218e41a4854295df02743ba49c5938a28ea572c42b07062002571c7d105d21dd2141c28b0c3e0a0a570c2e90fa12b065608774931f118c4c74ac180be2aae17d812a93bf11841cc8570933f18645a38a551581148652a8ac28a33280419d852106710e262b48519098d0e1e2088415070e0e22348c691038e2dba347c46d06aa2c8a264c60b13bd0f263cc84c907920ba43f085fb0fbe1f0c555828b0c3e214444a81a3033e18dc05f845b08be117401387db082210dc3a5892b0cf6210434785490bc521b60cf828d054513263cc84c9017e267a264c3c90fc217ec219886c85b717ec2644235912a187c1458ab7125618dc2b686e1089a0b7c11a82da9257030449546218c1e18821e4c1a507922aaa56dc61f0516009c44a84ab0c6e0eec37084c115b3112c2f148fd896623f20fdc061086e0b3430a80e7161e22440fd81149223116c58348bd88aa24422a9c0e1084908de11b8021117a0b6c3238553031a02a400149eb846e008418588b913b622f432380a7031627aa56bc35b06aa2f3a1d7c3af002a002c009834308192b3e0108abe84bb09740fa467d861619f252dc62314b52ae62d08b3c956b011c56c4aaf833a09c41054aab908e1f0a28ac515023d26f631689bc954f0bec02fc6190bfe24dc3238339118216dc02f4a2b8c1e28aa552c13b058126de31b8639077626dc3874a9f8b8217142c6810a953b18f4549c45f0dbd2a3e013828b0c3e211c4288637034e068434984c1053d2136314846508f621344fe47ef8fde065c4a0430d8ad22a1211bc30d05b208dc3234a898a662a1e3058b54950b2db431b4a7b88661032281c1d30a05212629c88489193183c29988c8947305942178491028a285c346870108ed24ce29989328c9f0d7c38144f7882a193c27b85f89417187c3cb49df8c4e2a9a4dac62908b1020630f80809163187c16c8137067208b441d422182762e720ecc7950c1a076419a879f116219b43d185b302ca10bc19e884f04420bcc17a86c101ae1e5c01e862b08e221fc2138435136922c6330847d08661ea443f80d70f3e180c1e588b10f121a2414482a512ce0acc06180c1031619c24dac60d082e282c1b5499d87a62ddc2cb41d983b21e52458c2ff147103ee19d80fb0e7907660ec88b1085e1e8a458c60d0f461e7c4278a2f05e60bd43608797007a18ac4ef429f815a178a110c105067a0cec04482fd05fe20ea0ecc79503b20bcc17a88b10c561e5a0ecc33b0ec2056423589b4828f10cc23e887f0c1a2ebc52e8a65053e26d44ce8499028e0dac1fe81d9044109e62098279082107862bb81e091470a7445149a18532268234dc09101ee037401e84950d36112437f8476936b10cc4da469f8a7a0fdc21f846b0d3d212e29e81b306b22622032c1b30af614e444f884b09b20d7c03249d597a227523dbc1db0f6d244e2fd85f3122529d62368467129929c62418bd094df1b7c30e8ad294d3062c3374a5d886629ea34fc8bb0d3d29560d38aee91a3234413a800d000a003c3814a3f85d21f4a4e7c9cf13f928f6117833893fb183c32e89fc909b05f44264a3585120a2c3d649d78906275a4cec66113390e261c485d2946319e44d5883a94570c9c15f4a198a1a13aa2adc7cd05ea1ee2123c55b048e16b2506c24d0f99282e2d0865e941304ec515437189e213ac1b8836493fb198432c865709022e92439c45510e527de2b488e88b6b16d419e49f589561e924f7c619141527664ec87c693cb17fc505477d8efa1912483c9070fa5278e00680050e410b0e0d282c30ca7069432949d985d21e72031c7490e8a0ba43a0402b86b20e341c5809b00c600ac0148a7c93af109c05b845880bf23044a283bb0892017a3f9c62d0fe527562bc84d4938318bc2fc49bd8c5e2f424dcc9ab11b526de2a384ad09d121e6303887893572b0c4cdcb67018226ba4c9c9930821265606580d30e4919f6311867d1171264e206803301960d0a290c25711b51336290834b0ade13324c8c4b516e9262e1ac853b074f224c1d38a7c92fb05cc57e4035806a0d0a38cc62d0c5e275a35bc6b70e3125ee0058015143109160758244924b033438e413d86760ce4046813c90c717ec43144df8c1e137a29ac53512490b2e30a82ca8def17ec37b469d804e1a72085c3cd021503b600280ec90c7184c431492f8c1e2ea2281c00f0a05))) (q (ReplayFast.packedGroup 6 0x1401a4865800a25ea431c00513252166002898a8e6b001439a42c5800a0b1242ac005125d1cee002873a9003001453f47ed800a2a8235bc0050d6d1ce600287388f9700143f64737800a1cda1a1c00506850d1e0028346875300141d44723800a222a210c00508410c6600283188cbb001432e4329800a0ca2384c00511511be600288a08d9b00144434281800a0a0221dc00510b1102e00288768107001404143ab86ca28821cfc435083d0d2e1cf834b0d9a10ec49c80bf0ff6225438485fb0e450e7e1a580f10f962514383434b800a03c41a1845b069610a420780bf01aa1c0c002839f07520eac42889768697001422d834508761c1c20587350bca0d2c22e8a5d0e490d2e002892b08b610ec20587350bf61c2429084ab0d9a2a4c002845b0876102c39a85fb0e1212ac1a1840f0d9a1c9421f86f90a3a1b841a5856f15cd102e36680bf10a2040420587248ff712ac49588b70c7218f415180930c3a06845b847cb868a10a457b88fa8e4700141d5839f0752279c38383470d9a0d0c39a895f08b61c8c49c8967125618e431e80c3033a186c30e85610fae1c244b587ca887700142ff839f0d9a0ea41d5843b0bf61c2446084ab0ade251449587030e36267c3708449138510ee00286cd0686251422d8a7b0e6a1c9405f810088171c1c38d800507560e7c1d489e708d62bec05f8347054a177c144872312be17ec20587091002239400b41bb8c2a2a0c073843b03750c7e2d2831f0cb5138627087fa848f1384123405d95720172426c93300b920de47e805c8fdf13843f744c989920172417c8c900b920ae544805c90532a1c02e47b78f6e0172411c87900b920765a6805c90331384465420d841a0172162c2c500b92046462805c829b053402e413f827e01722b9c57300b9203e41b805c8fc7215402e46318c6201721e3c3c700b91f4644e805c8f8b218c02e47bd978a01723d3c95b00b914d629a805c8f431e8402e419789c2065a3c7c81100b91dd640c805c8b37166c02e473f9276017239dc8c700b91cce4d9805c8e5b2bac02e472b921a0172394c89b00b91ade46b805c8d3f260c02e469b94c20172328c9c900b9184e27088648c23252402e460b92da01722d8c93100b916b6470805c8b57225c02e41d583aa01720efc1df00b90da61b4805c8b4f16ac02e45a18b4e017225dc4bb00b9076e0ed805c89e713cc02e45998c1601722a1c61100b914ce299805c8a5f14bc02e453f89c214fa2a0c61300b914b6296805c8a6314c402e41e589c20792295c4e10b59079e27081e68a0b141402e44ff89fe017227ec4fd00b91406280805c89f713ec02e450389c220ba25cc5a100b912ce25c805c86d712cc02e42c189c216c2032c4e106d500ee295805c801f13842a0400d82720cea002c065001a0c8c002400d88660b02002c2c1000a0034007871b08d600ea160c065051201940078005001a1c9439982a505461c6c38182eb05d21c7c4a387c4813b012c4d3409381862a5203ec5690b7d00fe3318658807700fc01d84250bca104203ac323074d0196394807d0c1e1cfc03a800f001a001403282370e3d01960078005001a019438d407f88fa22b203ec0750e5200fc0078005007600342128b0f085210cc4f184270e4a11c438d870300fa0bac396407d8c3e18e422e86370e660a2c09b884f145e2b7417b803d146101d603e807500fe1cac0078005001a1c6c174870280cb0bac381405d960e019404e881d08822bbc3e8889508b60b044148aef0fa22cb43de80930f1e150c03280f1013a2074407873b0eea0174400882a85832bbc3e88b2d01261e3c30f806501e20274407823704b61494141863705ee0be42b2833d02160b042e188d50d6e1662049c065013a20742208aef0fa22cb43de87a7154e20ac3ba809d103a01940bd82cd0d36024c4be81190a06249213fc5c10b8a04ec11e810a84d309a45b2423785f608d6311828b004e214411b884680cb1dd411a88290ca21f8c03282d105a6027440e873b1216208c58d853915821a7c415861f0cc227f43e8884d04fe272c4c685791609242e3d38ae1013a203c3acc28b15b60a8a032c0650f1e1d6440786510fc626ac52b8aef0fa2283c5088678846b1e9c11a8ae280cb019452f469f813a207439d8b1b0a722b0441589fd04fe21a44e5406580ca20a411ac7590516187c15280c3013a009c40788470c6e18e455b856d0dc2112c2f1818f0469019632887e3013a2074553882b0f4e203c39d86610eea211c34f8adb00ca208a400c9fd02fa273a397c62313d51a6e02d869b0532137a04ec775179a027238ecb35156e230431e845f065628ca04ec09d1052203c3f187a7074a2adc38e8ae302970be417b814b11291c7604e88290fc61e9c407828315c51a8612b8337121615ac22e814510dd1a6e30782cd0e76015402d871d0cba23da347c061059e082a2e3ca550dbd0e9e21b8410813b0274583415d85160b7a095c0270e5d028e1ac8443074d027604e8489066a18fc01380390eb2213c5558774813b2cec2d9880f1056028c095875902ca24ac080833b067a08c43ba809d0fa2284451880890d360412095c775013a1f440ae815f0255057619d82f9025721444238021051603c42d98027101e187c31c8637151e117c22e870f0a9215342f182df015a047406286950d41) (q (ReplayFast.packedGroup 6 0x250406b80e702061d52064c7a30ee2032412485fb0f46093440f857b108e21440ce80bf0fae105425a8a74819310d43fe834906fa101c20484370eaa24ac064806d011e2c842c240c992560f743dc835f100218542fd87a3049a207c2bd88070192030c55f8935026a1b9c36683ed0ba60ed426788c109ee2082064c107020604e45b740298052183430a88210f72276c506402980ae1e2c01484350ffa10dc3aa804b0072144c300842903e6067428a825104860d8c2fd87a3049a207c2bd80c9084e09cc1c684eb0b0e091c2048a3b07e90e3602b878b005210d43fe84370eaa012c01c8513085207cc0ce85150f46093440f857b094a17842ed84af0fae0d241be8091054a029c01089350dce0fb41da83b30c7509ce02b878b0072144c12183630192109c2388029086a1ff421b87550096180421481f3033a145412885fb0f46093440f857b020602fc123858709d6218425285db0f721f5c1af8407100213dc1c642478ffa015c3c58755009617ec3d1824d103e15ec2e783dd06fa0d243eb8415096a0efc44b40c980ae1e2c01484350ffa10dc3aa804b0072144c300842903e6067428a82510bf61e8c126881f0af6035c20c8103017e032427585870b9e0f741be83490fae10542f9845b0caa091a064c029086a1ff402b878b086e1d5402580390a26180421480d7020602fc0f9819d0a2a09442fd87a3049a207c2bd84a50bc21f5c159834906be101c3dc837d100203ac1ee84f70bf21c942e7855909c20b0412589a48053015c3c580390a26090c1b186010bf61e8c126881f0af600a43fe80c90eaa1fd4025851503e609440ce827306920d7c1be83dd0b9e174c2c384cf09d617842ed84cb01ae0acc08187b9017e1854400841112a617e428789f88997108421284710c1a0e36322882084e717ec4d68808805314dc1ac8b37071a00ac5b0802904e5090e01c86010f46093440f857b04861ff459b84a509d9090e02b878b06da03243aa804b0f46093440f80390af61fd4277851506f6161c128880c8193019401c824d103e1e8c58784370f7213d40648725045212dc0d7857b0bf628ec3068243083e167453842438dee06bc2fd8a3b09f2192c4b28bd084531e8c02b88210486276c11440c9886e154c07080c90be2183405e88bf08410fd64ca877087ab211c506427386b2110c205403984e601943fe881b094e015c3c5850b049a207c40386010a7e069442389ff132e132c3e685610ade159c14187b9007207dc0f982510382172c2e98587161e1d545898841088e18741ea88210c8a11243fd43d5849a207c315859d10aa0fd44a6403980ae1e2c40d82730ffa069428584a709960a0c3dc88470f9a1804025836f0eaa13a4310803885071b2c1b789f084e7015c3c5881b04e602fc5144273903610d402b878b034a22341a48911081d00e6539803884d715a40d28a84849b09ac12687cd00ae16cc403878b144a0bdc30f828b11ca206c2fd8027108e2adc31c8637033a067c2b0856d0dc21134225815d0bc6083c25286bb0fae135c3768359001d09ae53987de848f2514410422985ca1f3202bc0570ee1082e04a809b045223cc10240578f46015c17587de83f324fc31b4069859a01a20e9c5fb0fc50036144802712ce0a9400682b080af093402b406981be22aa02bc7cd0c3e24bc3aa8807004e015c16687b90ab62c9202bc335113e19b43e6861f0c6e158444f80571036009c40f80690f4609cc133808304a224cc49787550f9a0cd401c894707aa0ce43dc82f301c60af40fc826a80d324bc3aa87cd0c3e227c02b881b103e18e431b83bb0ac224cc403820b0a5e01a4100805b03a61ee42ad8291010101a6300881f066a24bc3aa80390f9a187c02b881b156e18e422d86370776158449987a3100e06f440a81d703a6021403b828b10a20a0c09b80bf05ee29ac3b88447071e01a45978a0283a70cd4300803903a6183c40f87a3128e137c32e85f70bea0a6432b84dd0e4a091c56548158f9a1ee42ad8814928f1f3440385eb128d082e3e68335100e080c105805b04d617ac0138039128f0a0c26f855a84d709ac41b84d70c0217cc2fb84b70072137c54b81e6913f1f3430f892f0eaa18dc2b08933066a1e8c4038275004e24ec3ac881b113e14e402d8203007214e413a85fb107220dc26b83ff0bee12dc2e684df0496079a49dc53d164d24ce28d87cc925f1dc43d1892f1036201c17487590f9924c628b8569061a18dc0d381a10bb6131c49587fb076e2c2a497c771125e207c3d182490796201c30f885105062844423889512620bdc567844d031a0572498cab70796201c1418a11107a0bdc2b68a6a925f17ec3d181b30a7226442bd898909ae220c53a8bd10be617dc25b834310c6265409280bd08321162492c36b166d243625d81d51055242e20f865b00ca12e247ec181119908fe11f8b6891f70a5451548e1847a165a42cc2cf02f20d02391c3590bf6018442c81ad036a1c8c064841291af2c645e848cb80760dac41448c98bf60d6420a48c78b3212e432b48c5886e025a456c4b90ca922a629984fe914307ec44ec065161d226e3078b3c912f113c4a6488b8e121962443c8470f9921e64b387b88dd31ba41f4427b85362c5a006c00d04f5028e2a185f8800b00140514877800a2b5a1c7c005071d19f6002867c806b) (ReplayFast.packedGroup 6 0x15a428b85be88fb01ec00f87f908f7150c1b4839e813f0fcc04f83f088f3183413d8a6488ef17fc322446f84f61952235c6070e5d0f3e1e7869088d307a40ec44658c3e2392231c3a113a911162218722885b10b455a4441859e23f221fc60714b510ee3038870863f198c18f443388ce2d8a20cc53912fd102e244866a87ff122423743fd891219b21fcc48907fd0fde24484868053128401443f5893600a21f9c49d00510fc624c802887df128c0144183830600a20c3c187005105be0b7802882e705cc014417582ea00a21f6c47900510f7e232802887ab118c0144185830a00a21e8c43300510efe2228028872f0fcc014439387fa00a21c6c3f900510c6e1fb8028857b11fc01442a7892e00a2141c481005109f623d802884f711f4014427987e200a2139c469005109a61f78028849b198401441ed88d600a20bdc17b005105f60be802883d7199c01441d3888200a20bfc6650051055e0bf8028828f10fc014407d8a860da4280407b80fa148c03d8787003e291c2b0879f00fe15a4405407f8bf606cc41b407d80fa00a403d8787102607ac40b8661028d01f601389ef08560f3c1e6807d069201fc3ee881280ff01ec3c3801f00fe147440581d30f3d01fe03e834908560f3c1e6837480fb01ec3c3801f00fa202c2fd87a70f3d01f61e983cd0a3a01fc03e881280ff10ac03d8787102e1db403f87db04f207b43a8407f803e14cc13e82e70d3e1f242b0883c80f70db41e783cd0a5201ec3a8815706ea0d240f5881703da00a4220807e83db0f441e68437091e116c20780cf0ed907ae01389ee82af009c1e683cf00f61d44294836d085210ac014807f13de205a03fc027003e150c23e842101ae039c3da82890e7a0acc179807f102607ac50e407f88fa1984485407b8a5207b200fc3cf079a01ec2f084a7095e01fc01481570ff21444215837506f6007c1a4842b10160e4c1e883cd091e116c1a985fb081a1b5420a84370d6202fc3a882a7009606a20abc157102e01ec253880b094a0f4c1e783cd004e17ec1ac824d1026143427785bf0ac22d4c26e8787033a071c3da884712be1f22126c24d166d01fe244807b094e202c25785db0bc209a43ed807f072e0e4c15182a5004206a435786ef08c218e2134c79f05d61db2124c845054600840d4415780f6176c4f2407b804e01ec4058509049101ee013807b10261434124407b84d21e1c1e983cf004e09242788511037a1fe429c815704e601ea0abc02902ae1d4421782790fb600a4525845b0eda0b9c3e4885106b202fc5bd4279885e286a0abc27904ea1e7a090c121090a03940ab427980c221ec3cf42738a721114391407b8bf601ec1ac843f08d2103203dc5fb06b210fc46786f100f6263a134c0270a260922126c57b0f3d01fe28980270492129412688130a260f3c1e6879f0af601fc3a88b370ff207b62188a4e80ff0934409879f0af6144c1e7802707a613bc0e387b50bb60f44322881703da00a4134806500fd09a6330857b07ee111429b85d304d21b3421d8481094107b625281ed166e1fe20f6c5e1079e0f34215837b03da0a8a126c51307a60f3412d85c284930f3c1e984e882d7285c4ba845f15a104e62178165142e0cf409c863d0c7212543fd861d076a16f4387413982ca10bc50b833d109e08c422f845d026a19dc1cd87010d8a098c0368477007904d621783a508ba117c0b28a17067a213c0808a6f0d4226fc061868300a20882064c4ab153902761ef845f092901c6185882280af0ba43a440398b8e1c3a014c0c900721e8c2fd824d103e00a42bd872b036e067413d888680731e8c2fd824d103e00a42bd872b00761f440ce8039137a221a01cc7a30bf6093440f80290af61cac0ce836b0bf2150443c40298052093402b878b0c02207c01c87fd00ca02741558615161e04d43aa804b00e206f40e081391642041408380d7014e109c4618471044224dc41086630c9a0b4c15e413980ae1e2c03881c50072019404e8b0f0eaa201c53989b90fbd01c602b878b049a00e43fe8065013a2c3c3aa804b0a2607cc28a81350556201c0d1819f00e223c408381391256230a038c19f034603045b386a90d8608a4046824700e2094c0b54247811a1b0c46d826484530414461807100da088419d8264813b00e43fe80570f16144c30087b9038e091c4aa82890566050c11487550fea012c04e851501b2068c0cf8231126a2744367809106fa0d4c1dc83b70c7908a630087b900ae1e2c0e382890566035c01c8065086e10943068228848f015c3c587b900721ff40d282438506223201cc4350072032640d83d500ae06943c54039849a207c3d1853706b22af41214029849a207c02b878b0f4600e42bd8029037a071c3dc8615019210a409a85370de20d6459b8b61154617dc25b840b0e4a02cc41f8909058e113c169831b063a121a09ac065161e1fd2064c0570f1600a40e387b9007203240f6813504861ff4032804b161e1d52121c7a3049a207c2bd853706b22aec5b0413580ae1e2c21a84370ffa012c3aa40c980ae1e2c01c85130052071c3dc81c1038a06f42fd80c9026a00e402b878b0a2600a40e281c1038e03243dc8615037a17ec3d1835f06b220040328b0f084a1d5406b80eb02061c943b880bf035e12dc4cc8278826b104c20680bf08b621444a287cd1042))))) (q (q (q (ReplayFast.packedGroup 6 0x185407382cd163a03b40c182b710cd025e07388a10c6100c6166861501ce22440188097018e1c7c0668766818f00c404b80c70ecd025e166861501ce224401881150e3e0a6448489a1012e075c0ed843d00ca037a08ac0e7059a015421b811481bf0b3404b81d301ce037c05e8b4b029e115438788ab025d06ee133849e83031804286858b175a26a2087c061077e045a03bc5fb100e1cd2018c8a1059a076c16280310402016c0fd4031858a0b34018805b03fe15cc35b403183b60b3447681fb030201dc1668299052e039c318810f063a00c421c83a9037507ee18c80e70c6106ae31182fb05b1005e40681ab03f620942ec88030fa61e442ad86390c6e1ea440786d308be1efc1a787290986005c561875a8e531cb4578434f804a0d3a2ecc6390a3a117c31b85670fb61cb429a41fb8bf6176440b85df0c72116c15480bf03f60e9c3ad41fb83f6200c3e98791004e06ac21588170bbe18e431b85610e52144422e828f051a0a242f084bf109e05945908a2f04621c8c22884ea83f7205c14487bf0bbe17ec3e9879103560d640fd875b085e18e422d8101017e105240bc2a30bb31764406c61f120d17660ce87d30f222034401853b06b21762406c19d0eee17ec25f87d30f2206ac215863908b618dc2b088370a2220343ad8815819e0e9a406c0270c6e06ac31c845f08ba1f4c080892b01861c8c337847d15211f4e3d487d30c3e20323e9c7d3054a20540d587a90c6e18e41dd845d0eee050451f48158f52211c40641ab83561ddc3d485fb03da204c05f8851147d204e1e88410902301943acc3d10c1a1d623e9c77705161f4a403c5fb06be10523e9c9050fa51ca629785fb106e1f440ce884712ce1f4c3df89bd0f8916a60a386ef0aba201c25a896304e61faa281c3b9076a0dd20d8c1d303da2a320b9c18302e6020a0d5c8250f521ddc3508a3e802f141c2818061059a1ca458881b10356005a0a4c60d04f60fcc04f8655029216a4041480f8f521a1c406c7d305d21dda3dcc22f0bed138e0de85070b0e138c2a187b89017035c44045038a0e11142814809828e0c6c1f748078a7629f23efc7df0ec91ff6180805e87930f243b347fb8a8e18da3f0c7e10ee60bac3d247f986d6135a3fac52f00761e423f8c587171d1f7e17287608fbb0c0400647db950a159c1518af115521aba3e6c7ab05ca1f523e4c1a30186210a1d5c0db092e115c36c83aa8f730dac27e425d808a09723dac31b02f60efc1f7455d8a76224a1f3c1ed0ef10e4629e831b072103a6195855c81bf037c06383e701d2020a012c02500460aa23d1c56915620e223cfca9b1592125c12982fd06711e2e14b82990e0d1e1e22e84f08ee3187c16cc28b05b20ce419d884710a224ac116818d0c0e008433a465d8cae0e4c32e469f8b3a299414181868b0711c41ee83f082fb05f40414029828e00a21e0c4d70b96092c49e41918d3e12e41e085d10b060e4c38483c680530c6c13d807b063e0644014476d85f22a623acc27b083d1d5625c880e8ea317fc49b41878d9a173a0bac175030e020a398c30101f51cbe03c83f88bab183413d8658828300840cf85d50a9a057416c8141015219ca1f0cab7166a0f82396c02714aa130414785e3015a0a92392c027093a26bc3f4829e829b15040a6429f87361984258829e8e470eec2a384ee8e3b0d640f68b228e1f11541fb47018bf6264444446ef87aa1faa298c3590de2233c13983d510f912662a18369073e14c424c46ed8b3222b2372c60d0dc3189c3f846df88be1b2e1a786d309391b0612682510d9a0ce41418a6c8d7719d424b40c98b0e13ea00fc01f01911abe00f8a6e8073007c01c4247803e091a006c01f00191a8600f87588d23007c498468d803e28c228cc01f0a311a2600f871c8d0f007c58f4679803e267a0a5c01f0295040600f81008cef007c57c4563803e158a336c01f136d19ae00f8ada8ccf007c5524665803e22c2040c01f0101198600f88408c77007c5594621803e2212303c01f11b504f600f813c8bef007c41d45d5803e17522f8c01f16dd12a600f84a88a4f007c29345c7803e2602130c01f04c116ae00f8b5c8ab7007c5a34559803e2d1229fc01f137d14d600f8ad28a2b007c55f450f803e2b32285c01f0d810c1e00f83068a03007c50044f1803e21ba277c01f0e1d138600f86e08737007c1cd44cf803e19da195c01f0655132e00f86e48993007c34644a3803e1a22039c01f00e5128600f86868387007c0e1449d803e1b7a24bc01f0cf1122600f873088ff007c56e447d803e248a22bc01f12410c4e00f8312889f09e41f7414d83b605321e6c8510f8d0e3622b85f8832305d4041407b871a061c014401f804e12240c883cd00f6204c2f48435082610342fb85f30bde007c23e84b306d216ac298844f12a202cc43243cd886a06442f7801f097612cc1b485ab12b2254c43b41918322122203dc07b079a202a0c8c07b10160f34409801f13de205c29884b90e6501ee03d87f906b2007c2d6852d06d6125c23f842f0ea201f439985351022064223fc07b0ff211fc24dc45b0de111fe525849687a713241b588d6879b0f4c1e6847e89330c6c0a383ed06d21cb443b838a889f113c206449788fa12644f78496893317fc24bc27b102d122603d87f8890f09e413983f0890314b41b588b288ff) (q (ReplayFast.packedGroup 6 0x104a043c087009e1ea40da87a50bf600643a2836d116e18f41518561033a2274395408788b606d400c87a50bf61d1440a87608033013c00c879901fa1e5c04382f905ee295c4d5849681fb0b543cc804f0f5206d43d285fb003207a407882d3004e0aac0438a5713561bac28087ab01fa09342178165145e25d412981fb0d1a117c1f58b0081fb0a5451581bd0c1e017444d85130b0e13ac252895e810f0cec19c89ab04a6091a027c799003228b42928a13144a04ec02781f503ee28dc11c81a3010e023e52b8514810f00643cc8a2d0a4a013c51281f50472284c09d81b50f4a1d14043879d011e125c4d780bf0bf60d642218412811f284c0b3871d0ec1021e00c8799145a149402781f70346067451281f5047228dc509813b0b6606d43d281e905560db404386710d66128c0e88167011e2a7c00785c30ac2139c26c834906ed021e3a28799003228945168525009e07d411c8a37142604ec0da87a505560a3c15280bf0bf61d8404386770b8e10ac47784e70411021e0b3822c809f1e640138019144a284c09d8a2d0a4a06d4043822914c6140425080730d061a544d786a7003603f40b487e9018a013c00080ad0412252c2a3858b0c8212c42f1422980321e645098087144a04ec5168525055608a41898239047a07c4511819f04ce24ac50a804b0ce21ba2133c799003228b42928a251426021c09d82ab04520c4c11e85c10ac208e40f8819f033a288c0da87a50e8a099c3ce804f0d0219c414782a5017e17ec221835914f21372133c74500321e645128a13010e04ec1558229062608f40da87a50412099c354816884cf26bc3b080bf0bf608b60f683a684531e6400c81b5145a08a45098087144a04ec2928a0f108e214424b81a301fa1a0c3a2804f0cce0f8c215837506c62c3a114ca13010e289409d8525004a08a424b84a10da61a0c4d786a701fa05a4027842b06de252c2818ae88453009411c823d03e217042e1819f07720dcc1a886cf0daa24d4342892b009d06d60da801903ff147c16141b580321e6428f81a5036a194c52b820105460094218804b105a0a343f48253048e14545ce833a836b09ac00cc1ff0e8a00643d2822d0f3a1474255892b036a239418685690bb618740d08559098d06d617682ab0f3207fc3a280190f4a06d4116879d04521eac31583270c1e009c49585210e2612ac28e877b0f520b5c16c894104ce0b743db84b9129d0b7625384eb15ea08e419c42d9837a26ec0ed42d7848a165a114c0271256148438986f50d8612ac30c8b091182251433c856f08c21124225864516f224dc2ca86070a02129c19e8b210112178c1468228858b0f44206422d86da00643d281ff0e8a0bb43bd879905561a443d4853d12561484116854103b6099c1628339145e0bcc18187ab030718ac0c142c584a208c4427805f06361eac15dc24d0c15099e36181b503fe1d1417682950f32181c19e833b04c60bcc0448bc1058d08b6013892b0a421c4c255836d0d2214242538201034e068433886b3045a13ac2c382450c0e165c19e88c10cf209442b0831b0b99091611e8233067108b60e68239147906d60ff874505da10bc11681b507da2d8c3b0422d885e087e0f68760836b06d40ff8745086200643d282ed0556087c34887a8843f10c43ce842f0ef6126410f83490457129c2848431004e22340d381a1125619c436b86b306ca048e274812309d9087e21784310f3a12642538509063614f42148799004e103c1c8838b00b20d8c3b080cb09da08041a581bd033a2a020dac1ff0e8a10c43ce842f085200643d2877b004e0aac4f4887704e609a4207840d0d2202fc3d087a90a12129c29e82a5071624ac100828d06c6069c33884e909da1acc091c23b039900660ff874505da0a5400c8429085e10c43ce861503690066176801902461dec29c85fb1182158410f85f3137a135210fc2ed052a00643b0894508b6087c2fd861507a217e425b8862843f1e6400c82ed03fe1d1409188c1128a116c3b086190b6617ec25f8295004e11740808723017e1914238861516c60cfc20a4123803207fc3a287a90f3217ec3bd861911820f2c2b0856d0a32048c561852f033a1fe2091c6370aca28144a28449026a138200cc2ed0f5618ac193860f0bf60a5437080190246087c122412385c6048c1784019845a1ea43bd82ed0f5618ac0ff87c50a1a17ec4af84a50c1e0a5437082670e8a0aac3818019045626c444d83fd04f508ae01385870a5613ac11582b79256114414689cc84cf17ec133422d8f5617ec176822d04cf12dc4af424581d62502116c1ff0e8a1e643bd822d06960bb43b080cb048908b629c888305e108061518af111d20a341478025057507fe018877a819b284414582a50182030c16c862506760ce40b085150ce603320fdc23100960964110831283af12dc2ae41b58dde1bc43f9827313d1060e12688c682ab15a44738388816302c4202412f82fe04ba0a7c1eb025f05d41a0411781d604561e88424821f0d040ab82ee81db12cc2af40df84ea24ea01bc35f036a00da066c22d05ae177c16e4031886e025c0668159148600c2066c09701ce0b3408b8b1d00c2016c2eb88ed03ae076c06f8082818f025c30a80e7059a074c06385d711da075c0ed80cd10ce020c08780df82aa2062066c05b0306045a063c1d3012e) (ReplayFast.packedGroup 6 0x2bc425585d9003e1e642ed85dd001a08e4133405d8f5201741fe4185800a1e54096836d0842107c06b836300ca1cf41ba82f307c606143d441c18f5618642ec41858972197a007c185001e0fd40bd8760801f00143ca847104f61eac30c8a77001d061600287950c060fc41f7847104f606143d58aff0f3104b611681c108621d14215842906da00143ca8603012a1eac30c810913a610444e3840f0bd617942fd87a50cfa1a743cb82f306021e640c283f307de11c41f682bd077a19144f483610b0e001c004802d025a1e0c0888219059e10740f1877b1652090c28241c1838208b604a89570f5507062158429000a1e5404a87ab0c32042420885e50bf61e9434e8301001f1e640f5800e821300141918794812b10c43a2842b08520db4002879504f6183420f8065038204240bf87990d0e1d843cb81ed02f6033c219840f07ea10442008095072e17ec09989e90b020b84328410984f604242d385a102e60fcc139822987aa27a2084c60d04f6108c27c86550c4e27a413983c302120fca0e0c60d04f6093453284b9090e13e44f4401f834200143ca8289038210ac00f822d05490706002879506da255444082f301ae08a403281c08453093425c827b0cb5007e0ce80050f2a0a2430182a50042043c4aa82f304521e944b989f50342176452a861d0912007a114c4b90b3217ec01d836b1322244c4a1870083231e74002879505120a8c0c880bf0452166412381bd12aa0bcc46385f30bea179c30b84f70bb21e92123c4b90f3a232c3d28b290bb214cc415861709fe271c20b86ec84531e7400287950c060a241518191004202fc03285110c1a08a411681c703961dec12387450d260e9c21b80a7015a17ec2078425083e1cf43d289f50692039423882f311a221643cc84a704cf178c30e84c70ade18cc26585270921091e3bd8021000a0304234866f0f3217641738a0a845b144414486030546008408788810d2619d4079809d029e1abc31b84ad0a8e13aa114c19d000a1e5430181a10316063c0cf87a512aa13ac3bd85fb0a720bcc2c389911226195a0c8c0bf000a1e540f6824d0322086c03281f705e61cf406b81c0843707b40a3821b07b62ca210dc24d03da00140ca87b50f3211a43a241f7817e0f444e985d48323093405f85990972064417988c70cb617cc2fa85e713a613dc5948417109906461268021033a16cc002879512aa1cf40de818b014e232c3498b2901e211a413885330406064416841c18c1a04520dcc0050f2a0a242358846829f186c30e849c827f006c01081f2821f0a4c5cc40fd8b8207dc2df40778c06144c435401985e61752007c8e50f51001600c800f000a0c543cb82f3046a1eaa02cc51f0401003e00787a900321eac00283350c3203f413880590f3a00141648615134223dc03b81eb029e2d4408740778e0600143b082e701a61e5c44a85d908b601dc3d24059800a0cd43d482c90a7a1d8430a89a105ce23dc3cb8703108e016455740fd843600643d5800f027e2ca442380fc832b07ac0ab81ed101104fe3d485610ef618642fd813f045a070429b8359166e13640ca81b915462f2a0e0c5fb097e1ea42b082290c32009c3ce80650c2a2c3c3a284310096070415f84ef0ae2111c38682670f2e091c3f9819d03462d9c5e887e90806277426e42bf87720ed41be41c18c2a186401385490a8e13ac3238645037a07040e2814508e20b1c20f80d707a223c421680c301821aea133c99b108d091e00282cb0c2a1d14218804b105a07cc0de81c1038a0b1c06b88f1020a030c0608675048d08b62fd836b00761cac26a819d108e1e5c4de80a2845314a428f85130f3a24943d2421b803223043d541938436064c5e889e90af21372007c0190f56003c58487a4801f006409f8615001d07de048826083a30eec270413f8bf60a1c14c8297052a1c0c3cb835f17622252007c13f0bf6009c3d5800f03a2162c0fb81bd09d612942fc41f78bf6001400782c70ec203ac043870306be1b444b741d18bf60dac051413f800a1494286877b0a82076c164813f057d021e14b89e0801f185c2f385f30b66009c043877b01fa0a2c2c78465116a211c44a883d158a2adc3d28359033a068c0cf85610ada135c007872508ba11340e9815d0e8a000e495800281fb1d843cb82e70009021e2f680868033006407e80050f52183c18e8087810e1e5c30f828b000a0b2447b8637054a15a405f87a5112a116c4d0807681fb03f400c8005009e1ea43bd860f03a20eb431384650f4a06d41af8801067d07463d489e9088e0a2c30780270c3e09ac15286370f4a02fc2b685650bf606d424e8847158a0d7c5b38407100202b44ee84f681fb00641d183a10f5203f43d28bd1010e1e5c0dac5fb0da103f6002805d8ad220f4027c05d0f2d006600c800501fa27a40da804f0f4a2f4404386d10f2d021e002805d85ce1d82027c3b1000a198c2d9860f010e1ef402e85f30f2e20bc3bd8af3009d03f633186271619021e25385b3076203f4315808681fb001418e80fc836b0014331831d0bce17ec44787a50b3a27a407ec7610762198c46384a70b660b9c043c797009f187c1458027054a18dc2b385e3015a211c44a844b0071006600286630c1e0c7431484830cb1001602787a9036a1e942fd80190e8a021c3ce853706b2110c002819d1576))) (q (ReplayFast.packedGroup 6 0x1743cc82a3108a013c55b807102fe025400787450182044a04ac05d012a1e62038c05d0f3201c404ac09500b21d8204ac04f000a1e543ce812d08b618f42b4828905462114010856d156e18e430e849d0da60d4c3a28095043d01c600287950f3a04b40278ab7108a0a24151806b0f56003c3a280c100e2044e04a8349123217ec3d285d90213068430e8558812b180c288884501820a24151802102e6247c07a804b14d20aca038c0bb07a207dc3138148809f00143ca879d025a211403587ab00ba1e643d48663003e116c02e8799112a013a035c0050f2a01743cc88450372013a030c6191182159c2b782a3128a1cb42608ad909390176002879500ba1f743d5405d80e21e940898797000a1e5419a862b00d604240c282ff05fa01743d483fd0ad2145c599858707c216fa02ec1130f2e1d8402e80950f3a0424217874500d601c43d280050f2a180c42289670042067459481a10a7a0184349810f037a081413688d1071e04820b9c5690a2e2b9a084c06b00ba02543ce81130f2e18ac03887a5000a1e54301860d04f605cc1cf865f0f520d8c1b485870a2e2472035c2f303090176002879500e227d4035810900ba117c22e850e80bb0424035807113ea1e9402e87a911ca15a428b861d0b8a0ecc270405d8212116c002879500d60cf40ac818506021eac19a824d10120172084c0050f2a01ac19e807113ea061418087ab05fa1d843d286390c7a18742b785690656143c3d48621049a07b43a287b5001e1e72035c1850ec20cdc0c9809100d6116c24a81ec80d700143ca818506021eac0c982590ef611a43a2825f0f520cdc128860300e227d43d2800f0f3a14f4084806102d621144b38a5500d62c0c0874193800a1e5403889f5030a0bf417f87a5032623942b485170bb6187431e84c7076e29120c9c0050f2a01c40c282fd05fe1e944b585f6830b0014006879482e710d418d824d04f60274243822907e1042618d824d117605cc40440718ec217ec03881ed0212204a04ec24d08f101c62fd8071085210ac3ce8359033101c6002879503821e740c28071001e15143a28165013a213c35783010f5626ac0ec4185800a1e5422d8a9b0c7a18e40c2854b0c3a1ea423f856d0a1d06162d9845b03821e742fd8185097e044c3cb863d128a22dc31c85610a961eac30b861d09de0ec404e89e907fe05942ce84b50abe1d140c981e306be088c38141e3896a1f5c0ce82a283831bc422d8359000a1e540c2876108da27a425a8967176a18f20c2c3ad030a158431e845b00e21bc43ce41998212104a0c2c3ad030a1e7403884670ec106160c287a9000a1e5429b835912d213620c8c1470ddd0616223818502261e5c00287950fba1d843d583df04fa2d8a0c2c0050f2a2a6c3c483a5156e0e7452241798aa2153a0b8c83303960bf45c541318b92246a089c0050d0e1e52003c007026101ae00289690f290166067817100d60b3c3bd897108b6003c207879d06b21e944b9805881c3168432f406b92f205e406781710226038408c800f081e01ac1d3879d070a17941cf82e7117901ae067800f081e04cc3ce835b06aa01aa0b8c4430f3a25e40074155862e1e5a0a8c61f0bb102ee007874500e21e9428e80bb0f5215a44fa88e511d224ac2ed861d034215641c440bb800a1e54144800f0e8a180c03887a50a3a16cc05d856f0ace024c49582a315be130401c814f01cb178c225863881771e9405d86370c7a0edc56340bb93ea18dc31e861d09c101c605d879700e206d205dc76101761eac31580710bf6183420a80d301961c0c064c4b7053617e205dc0050f2a1d8417387dd0f3101c65e880bb00e2150c3d580c901ca1e5a064c00501921e52072c005001e1d141b680e502a205944c3876082a300143ca812d0f5618642238603013a1d842198471126e2de43228493061e16441f28a4481cb0f441f68421016e2262038c34906be02ec3d580e5088e17ec25f80050f2a180c30c80710f2e26f42fc836b096e1ce444c84710c7218dc3228a050e4501c60028795001e1d14096861906da276c45c843f0876035c2388423084e138c1e8836300ca0de41ba836b00e2012c1f187f481cb00143ca87cb0f2e03261858234817700143ca83230bf610441e8862906be0d242fd8005001e04b41b684830c1a11644eb836300ca0f4c05d87030332232c3d4852316ad01d62f58410805b158426984d1019216fa00fc1910ec1003e0028795001e17ec03a400f886e1e9400787a90212103c1a48154801f04b43d2843706da0544084840f06920d84016800f003e017407281790ec10396002879502320b3c4b5877a801f0db421b812d0f4a14740a88a8b0212103c1a480050f2a180c2f2800f07ba0e4c1ba8363084a107c06b80e504f60a9c1f688810e7a020c3d5805d13d206f4179826f0b3e093c33e82190f2d054621b81510212103a0a8c3b107420db409687a5086e0d2401783c5077a04244e984110bca003c00f81710f5201740a88421083e039403282810b9e13cc2e941718a3a1e8c2b4838907c6117453384a706ea127436c836682a301740c283f702e205440998760830b00143ca8485165625ac04184410ef50176002879505121e6415287dd0ec206443d5401f800a1e5421b812d0f4a147408484110512179430189d303820614238805d0cc6) (q (ReplayFast.packedGroup 6 0x177c262863685cb17ec29842e195aa0b76145861f108e214444a814110790a76495829c85af0bfc17e85f6853b1484127c55b16d6053a094c9bd053a1ec4094833e841708ec0d9827703ce0a9c10583f883c715340ae40ad815a1a2a055c509094e131c31e8637076e053a038c0270a12129c038408d834a06840d384a70a12009c14787e90ce21b0c38986b3004a01c619c833b15ea0234576402591c201c42754015804e142425584a712ce223415482a3004a0a3405587e90ce21c4c349820105ae10c416e81e309d618841b782b7067604141108a57079d002e00a800a842b1674167824f0b9e0e4c31385b30cae0524179832906720cec51a808d0cca00343d641d9897a08542af40138a722642005c01300160d2c390400583b200120ddc1bb0009037e06f800485b3236400242cf8d820012165c7550009082e105800480ff01fc00242bf8f4e0012159c73f00090ab62cd8004854f212400241e183c20012149c41900090a06425800484ef20e400242758fc60012138c6f7000909be475800480cf019c00242118422001210ac215000909962bb80048427084c002425d8afe0012127c5750009089e1138004836f06dc0024225844a001211dc275000908ce306846e83e717ec3fc411382261dda0e5c3d110fd05e600b87e48227005c09f87e481f308ec11e895481d310ac07c81a70a12129c25580e90c7a131c59a86de81d3009c215842f01f212ac0d381a1051215a42b7869300c21abc08786d90e5a072c1b2861d01d2078a07cc509040103d634b80c481e714ec22240bb8f5e00c43c040b18162180c0e380f1049d02c63018513038e07cc148885706120acc4ed88f5121e01dc07c875d085e187c07981790162122c11986350a8e26740228091055902c607a849501761bfc37e845f0162044a079c0f310a108ce0e3825d0b720f8c13740f9921e03e41194179838e0c2424983d904ca09c403984a10d8a1b9c1f5804b14b103e630181c705220acc06b80f908e2183443f8427086a019207cc1f30c06071c148885706120acc47a890f01f2144c148885703e610bc13283d90922180c0e38b9111ea01dc22e817884cb011401e82ac82f30c24148830709e210140bc40f9879210bc03b81c70a26058c07c807303ea1b1413285890b7216dc002848f05d62cd422f8b3884e3071c12e84930ad616e4137ca230755093e42888470346067c12741f38c060a4442b81c713b609bc49381f284df071c14882b304db035c1e8860d04f6108a0f9c2f5115d06e6366800481ef271400240f5962a124a06dc4370c1a109406cc32500c9029e1a48877098e167c4c24077814e071c289828912d60fec30482a501b6036407a80f301ee0ab40f98077037218e41188b67095a18dc1dd84970e1a09742b8413f85d60012053c289038e144c30482a5014e01dc09f84af0d25099e422825f827e093e0878692842f085c002404d8b7e170c2b186d90d060d9c1ba837b069a0224026405780ae1d2a123c2990bf1090e1d2876d0b56095c24b4149829200120a0c45f028108d62be800484671d2c00282eb0e8104f6126827b0dd9015e30c813d15aa18e44608741000a08cc11a8057067508d62ff8337091a1922119c45f0bfe0ce419e8167091a18ec2a38b40827b001430c822d0e8204f402bc2fb00ad04f62ff813d0c9108b630c85930606017a114c1470fd5088e460856d0aca28144a2844909c1087e30a812084372adc278421991820cf42b6856502ce057c5318787128907de3e585f8835b15a428b83e3035a08cc2df41e78af600120f1c6010db9061e0c3800483b314e41bf41d78eea00120d7c1af0009070600a800b00260d1203dc17f0c5209f403d41b383660012050c3f9014201e404d88a703cd06e63008bac835b148c4a5419985d200120c9c45d08e62cd20c2c45f149905f613b80048293167432e814882df0b9400241558c3218d42df864508b6160a0a4c5750d3d01ee03d888a825b187c472877282430f4420f411382f20caa05dc4950892124a051c15f02ce128a04ac23d0f3501c611c81cc80d70f4433e405d82de05f202cc7ed0009013e0d681d6803f1854043400f828e09ec2ea807b0e11001600780050f2a0a2415280bf0546067400f87a9009e18f42b085690f4a17ec1ac84dd086a29e2027c0050f2a007c3d48ab705120a941518021001e01743cc845b0de21e944728173034218743b083b70cc201640608744803f00143ca82890546067415280bf001e007c1ac85371192217c26c401f8b6600143ca82890546067415280bf001e01ac3d5805d0f321e944fa8b2904e214f4347874501821d8452a82e70436282c29a400f80d61eac0028795051201743cc879d025a003c3d48663009e007c152404f80d61eac027800f0f52234c02e87990cc6185c30f8155118d003e03587ab009e1664002879505120a8c0ce800f08b6225431c863d0f2e185c2b085690f4a17ec1b585f90fae1e3c14e864e801f01ac3d5804f0b321e7402e8799001e05fc05d86270b4211ba007c0050f2a1e74422800f0e8a030455b80bf05120a8c0278ad500e202543d281a10ab205ca04ac61f0f2e185c2fd836b01461da41af873680e300143ca8ab705120a8c0ce804f0c6e239429a85610f4a2d9c2fd88370ef5013e3ce812d00d61eac00287950512) (ReplayFast.packedGroup 6 0x79c0338a5700d1019e3bb80370ebe03343b3804900961d8c03382f3052a1d9c3af85fb00921d0416989ab0a021de4315860f11f6065c17189a1010e21cc0f285a51361019e3bb81e700ce1d8a066c767009200dc3af804b0ec6289419d83390eee094c12c81e700b601a63a080678706227202dc15b0d19012e2898601108a259c0e3800d0c120bf40cf81a304be295c22b4037819a012c3b181b303d21d9c02481290eca051431f8ab7006e1d0409c85a9102100de14a826f00d2137c02d871b00ce00da0b8c3e308560df20a2c76700921de455b88c10c3208b44a28b310ada088c502845d028a05a61d284f08253012c3b180490ece08dc3bc81b506b20d7c40080650c1e17ec3708bd10c52021c38a871a819b012c3b181b30ece17ec02487770502079c29c80130526019400284d717a20d7c25b8347019a1d9411b87150ef103360758128809706cc0f487670bf612fc024804b0eee079c29c8293000a259c42284d706be008425b83470d0e02943b2866f02520724405404b851207a43b384bf009214340b8800d054a259c17f8021156e012c22d86390c7a18742b6847f029e13c419e86950d5a0584062c1a9009b0004062404b8ece003455b81e90bf610443b3830107a210dc09c8740809301240258773009a259c3b180cd0a3e14743af87a10ed5033615188b708b60aa405f85df04022bc42ec806f86920aca026c04b0ee60124151896705520c342ef88b70ec602fc3bb863708b61584208841506922bc428f851d0ebe1dac11d8381070e051c3db840a8097012442387650a8617ec1b582a305520a1c45b80bf08b60b6c2fc4049833a012402587730bf616b413888de809701343bc80490096141c3b384bf034a145c28e874d0eee1dac11d86370c7a20f42ef861708b61d941528169017e1d8c03789c7028e110c14e874080df009c30888290e7606f4126810f14aa093a026c0491182012e283819d0ac2130c0f9877280931d9c024875f00de17a42fd8773009606840d38763009a1ddc0b4882f0eca2a9c3bc406f819a1d8c025c767108a0084024875f033a009c3fe804b001a1de43b982f305fa06840268777030e01bc12740cd80921d7c0ce876703b603343bb8533047609c41018773059a1d040b48765053a1a820b4c75f03b606743bb85330476080c16687411256295438981a7034212ac14e81690ef20c9c0c14169804e186411688c1128a16541748488819b01243af819d00961dcc0d381a1009901be35a8a55039e043a026c56911ca12ac0b9863d0c3a0edc33084e10d9624ac0d6842b0d120f8c026404b8bf60dac297807f03c2237413b85610ede230431b883d0ef2185c3b2859903ed01263b3819d03d21d342fd82710eee096c2d6876b03460124078804b05a6246c03780c1144a284c5b382390c0d01be0de843110a223c450f876501ae070c3b1854107ad01263b3819d03d21d342fd82710eee096c2d6876b06d6068c0cf80cd03361d9c5128ab7108a0a944d7833d0bbe0a3c3548535027619c40b486b300de012446a419b83d21d340d1819f0d26029438d82d90ac2079c3bb825b144a284c4a5827e819b1d9c0138189097603343af81ab0eca0a6c14b87770a4a096c1728213033606f40ef891b03e21d8c3a685ad0ed6012c13342e5833a03343af82970eee14940d789f70ee50a5e066875f052e06740d7877305460aa428f8201099a2bc445b80bf0fb60d2422d82b387a2103a14bc767019a1d7c0d58765053612ec109819b03be1d8c4b3874d0bf609c20d5c915108e1dcc0ce85fb03561ddc138c1e70e5506ae48a877304e217ec51386870ef21d8c32582970b6103363b381ab0eee0acc3b2884710a200840c486870ec600c43a08a110796033417b851483571d9c1728763121a1de4018874103560acc3b242e988921912172c90d0fba1de2039c6190bfe08b44a283050c7601cc22487170b2a19120c3c24d0972231c1e3865b0c521dbc141823504f2061a162c18f095219ba0cac16f0f8d048e39785cc80bb0174091877902ca24a2091c123032a209a091c3e702461de207bc1af01ed048e09180bf0661048e2fd8812814f0f4416283ef0692229202ec7791252029c02e8793066a0cf414e840b04a2209c2fd853905020a4c0d982a703ce0d741e0885b07f10176053805d0b662b5409187e7067a213c129825913560b8451c84970dd61e7c22f814503f6281a091c1230f9a0506145883d0c3e22540a08846814f065441385fb014e201402e85b3124e1f9c19e833b008e02fc3bc81ed1025011e1188901020e282402385f68557249c3f3412390a21f32053c02701e20db418d80a7104e0b9424c8509094e24ac100819d034a06840d387930ce208ec36b86b306ca13a427681230b0e06f415585d1040607ac16842e586da141c29e83330f2506563bc86a113450176078842f0fee0174053c53705c90176413805d01e21fdc2178499104e16cc42282a50ef206543f382a90956023202ec0f10fee10bc24c84a70a120b9c18d8429017e1de40ca81ed0fce20241f8840f067a01741f68251014d0b9e07887f7085e126421485b303d61f9c17380bf064a1de441380150cd6268a173c0f10fee10bc17389390552116c0d28229104d0b9e21781eb0fce03c43fb84990b661e4c29e82e5104e005442282a50456)))) (q (q (ReplayFast.packedGroup 6 0xf5447c845b001e1ffc00f809d0081007e4ab8008801f03c400789450081003e2fd860d04f61d640e586270dca019403d80e0801310bc00480f11062003c02087310fb20654008c60300d5003e0788009106201a4217800f0c1a09ec3ac81cb0fb2019405b89b511f2189c07082f301f50026029842f085200243ff85fb003e103402589bd079900260298009002203c40348429097e0d8420780bf019e0352029c06901b217ec3ff805311f2027402080db00310276217809d0d22200a06dc0d90bf61ffc01489d880a703642fd87ff0bce185421783ed08b2048408d80650032049c3e3861f11ca200c09e8041027e014c3ec40d381a6006206cc42901a3218c00c406980d21f640688429085e02e43ff827300321a444018279090e0fd412682e702b2066452087c680d310a4217800f008202e413986190ffe2394401827903d601a41f740d1885e09ec02086190bfe0af4238842901721ffc3488731100606e411a827901a206943c2877d034a14cc31b84c50455034611a86190bfe19142c385cd0a0e080205cc5fb0171033e42889d8817309cc471409f80960a9203dc153057202e4077400f886210bc214817f04f6003c3ac806500f6027c1ea827311f1027e0bf809f07e61c240ba85a70cb501ee31385a10465003e217827b0c1a05fc214800f00f6179c313841f019e09cc0e040cf87e209a41d7400f82fe003a066c0ad0de1031e1e48780816b10d419240a786b2064407b409786360aea02ac0550689017622d840f0093033c00c4043833e06fc4218a491101010600c89290082012400c40418f8201043c9804300621d72021c06f0fce010c020805d02ca213c08983cb067a2b541188a39156e04d2021c0970eba017408980b5100a24ac55b8043104e0c340b9810911c9010e2fd8019097e010404b875d016a1fdc402804b00860aa2025c01903da012a021c1ed00ba044c4958523054a214414687d502de19bc3348b210086056405340b58032025c3ae805d02260db4348882703da08a2059c199003102b60f68018815305ec00c409780821e4c06387c080830aac020875d0032021c4d1404185561f0405488270032025c12d833d02b2033c02081990faa17ec1af86d0808300644d1878b01e2211c42881a3033e010438380a50d25010604b8847033a096c51282f3015a02cc04180e30c2a0b1c0de891b008210dc08840b383ba08444d240ad84b603c400c808503321f54507833d144a04ec55b814b0b8d02a6135809781e2025c0ff8826812f006404b82e11345025e2fd807183620062037c13f003101a60ab801880931a1c4d140258a12145c25c8112803300943bb8019009204b43ef403381f21704117823112a9009601980490ee600943bc80298bfe0a2c0304025805201243b980250eca00fe423861f0c6e1cb41274029803200fc3b1860300520bcc18b8765052209b4158402984f60064331865b005212e201fc27b00d2183c00c831d00920c7c01f812f0c560b243b2874d108d01a60be801880531d640148064805b0d244f9802c809702fc4094049803205bc3b28027009217ec4288895017e116c4094049803205bc3b2861f10d2012c024876b097e1d7c03f85110eca187c4288847107a22541458ad500420eec034847d0cde178c0c584eb015a151c2674069804220f430f8001015206a40f186ad0a69012e024876b097e00943b288510c3e211c41e828b15aa21b40a08021030a15941f1839b0cc20a7c35e80a904aa083c0ae40498bf600641ac86d10fbd00ce3b2802582de006601987730092129c28486010ece01a402584ab0032093c56a8b6b0d6a132c19586c70e2201bc4a288b70c7a0a8c2b481a5034201c404a80250a4e143c074849501220b5a037c0330ee60a743a0824f0092142422d806f0c661764047c72d040101be01987730092129c28484c7069210dc207401980661dcc25580690092129c284806f0032131c31e83b709c10066034806f00661dcc3b384ab009215a42b7877709c2132c4a286390d8e1de400a861700e2093400c406f809600cc3b98049094e180430e863908b6112c2f182a100de2232034c0bf00971d9c01987730092211415282a90ec6177c147874d11ca2954361807105e6012c04b87408097012401987730ece211415482a50956177c472808d051e295436180710a0208b431b84c5034a08ac01bc6070b6900ce01b80bf006615840fc403380661d8c1918036806700cc025406791821864323875108921c8a025c0670ef200dc05f87670bf612fc0248601118218644a282a9028a06743bb804b09ae14e43af40678ef200dc05f8767097e012430085ef096e01a44608619128a05143bb804b0ebe0a4c140840900ca2564212404b877626bc37a870d0ae20e642a384610c8e2b242804033806e02fc3b385fb0092012c2f984b710a21d94033871b01a21d040348033085204041e8406988b624e2033c3270c1e228c05a80b3044a22ac4a087ef03fa13641ac840900ca1092025c0bf0bf621444af8764806f1d9c01b875f0092012c3b180670eca08dc3bc808700d21d02043c8470346067c5078a11011d01a607380da80cf1d9c02480370ebe012c3b185130bf6180416a80cd00ce284c0a2813b0c7e257c252809506260e941e880d90eb1019e3b38049006e1d7c02587630eee) (q (ReplayFast.packedGroup 6 0x3062418040817b193402040a78b3a010204fc4b9008102561938040811b166402040898c520102036c627008101a6306804080cf183c02040618c56010202dc525026101462ff8060808f0a24124403d853201a201cc52302e100d631785fc804318b401c40178bf6029a00ac23b054d00160f3800480130a2c0008243054a0a8c34a86ad00420312001c53f0a1d0006001884f15aa28bc118800107962adc50a839d0c7604d451c40018006002449581010186006400085fb097e0cd400b81e7002a141c01a8513007a067433784d91322135c0c4835906be2f442f983430c26119c0cc812504161164241840a807b005401a85130006002449581650202030c517884f04622b0c4b382a30d860a34131867100da022434c80c0806b00542838001000600240b28101002e079c05f8019145e213c2fd827504e20dac3e8819d035e00d456182a312ea05ac143845b0a8a218c0238bd0802b0004001800902ca040400b81e7017e0064517884f0bf603c400a8ac3054625d40b5828708b6151401e827504e200ec1b581b7035e118c3e8873510c6002c023c1250a8602f4034841b041900f601380091256000c0b2810101860054151828d0ce21acc14286db000212fc56a884f145e2b0c4ba85df0c6e1c8c2f08967108e08c433684eb039a01440fd8364802b005c00180091256040406180010bf6067413880150bb612bc25686750a6900560018027001224ac0b28ad50202030c00085fb002e06741388a2f109e12fc00a8259012200f43378495031613ac39186430c6e186c09c40158006009c0048101018600042fd8017033a09c4517884f046212fc346806705fe08840f782b7027213ac30d87fa8007009c00085fb097e0054001801700960a9442882a9108a17840ce82710a22011c19e833902c2056c04a808d0625011e00a8027000217ec001804b054a005c154819d04e214442f08af5008e058402d4047801200042fd800300960054023833a800700042fd8003013e2adc2ef88b70c6e15b4270407b80f6225200ac0010bf6012c00a40878196006200ac3d1015a00042fd801510a21f1c38c82a50bbe18dc2b088450f660aa40ce8287010e12dc06840af84fa0102043c5fb097e135c4af85f900821504028822310e900560568229000100260008431085e0334004400180320054000892b03321f3c30f828b142221440438847112a20f4061866f0776063416f844d08c2047435286fa8003005400c88ff002a10bc08080c31256059419e884f04622b5430f876d0516021c42382f5000219bc346818d01120b7c057810481830374082406780a208b403383050bed02de2fd83a308c502ae2578a18812f0abc11780a281270e7455b8ad5153605a2046c6190c6e18e41dd8067060a1284379870b13bd019e30c85ff00ce18e2028c22d14ae26ac3038501067500e610b80ec806f093402040258bf606440a38359063614dc2d188cf0172070200ac027053a00542188009066a00dc2b48179004a159c2b7892b0a420aa41518201116e1c4c0a7849d01fe142401c8449067a19141288097008100de14e8015086200dc3488016806f00dc31b86170c3204f40204039848a165201bc6370bbe0a940608521015500962d981a5002a10c400480270ade159c26084c51256126429080390456053c14480e4802b00540128018802b12ac07883350bbe0a34144828b116e239431b81790ac215bc01b84e1088e11240288041002a09342cc84b9059e173c13c8afb001605241568a3480a31d44182822d0552030c49585210a2a181c19e80890b0900de2ef8637116e0a34255892b034a069c15085210912111c2248051008208b43a880370a0101462ef8637034a158419a88e502f20a24255863f049a02342cc84b90596085416785cf04f21c12012c027095624ac35083350546024c00e85db0c32187402080510c7a13841db84c702e61474284802502f20b3c04b89d880a306840d28488803b12ac31c86370ade130456c84e0800718740138ad511ca000c49586370ac2033c00e80c3016e03540288245047201fc50c85e1095e19bc15140b78c3a009c31c801d0186112c1e583390676095c0ad86070a2a2b0c3f48a50803b2b5430e88e5000602dc067892b07960a941548845051a19bc00e81070206056c06c833904ae17c206cc0270c3a23940018637054a17842b080d500a2091411c8a1900fd014606c80d515aa18744728003016e033c31b85610c72112c1e5839500a221145048313044601fa028c92b004e0f2c06180db0bc20a3414482b7126a19fc36783530a2a19ec0ad82210db60cf402885bb0b6e16f41b8832081b7009c2f182a3031e19ba06ccad50c3a23940678639089a0e64145884710a20b7c17b80c3031a06a410786b90d55035656a861d11ca000c06780190bf6012c0cc8752819f0f2c12d8525144a284c4d586eb0c0e091411c811f07d102de21880090c3a126c31c406b84f60102001c9030ee2211c17b83990516187c0138639089a112c03585e305be063c001409d8d7e1b8a000c771108e187c000806b8516030c1524001800219bc060885080030bdc17c828b0002063403582de80f7074441e406b823a1a8c1e584c880d303ac1c68453017a102441f4053847e048c5b4401f852a2702007c46700310026217800900d2) (ReplayFast.packedGroup 6 0x5e404980c1018d024e3c48092818302f406580cf010a026403e81d5001f022400783a901ba030422c40c9806e1042008c619002200b601b86390047116c07b401180de015c01180570002004407980c68023000405e80b30021008e0008037085e031c072811300fe039c2a180230fb20f8c291802c80fb00dc03e80a5012102e6066802d00f9022e31780c8810f038c11380bc807f00e401b81c1068a021c01f400b8122002c039808a800703bc001405980b2000a05bc0b70005009605c800280330094001400980320022016c02d0005004e009800281ff1f1400140b5816a000a00bc017000503d60db800281e706cc0014005800a000a03fc07f000503b616c800281d706bc00140e9864a000a073c2bf0005039613a800281930324001404f809e000a071c48100050386138800281bf053400140d181e6000a023c019008d033e2978002819b20dc00140cb86d6000a062c52d000502f62d680028153075c001403b8076000a00ac015000502960f08002813b0a4c001409b8502000a015c02b0005025e27a800281232f44001408f955a000a045c7d70005021646e800281070994001407d89b6000a039c25d000501ae1ae800280cf0d7c001405f89aa000a02ec4d70005015626e800280a712dc001405183ce000a020c539000500e61ac8002806f17ec001401f800617ec00f4029800602341b585fb0076079c04f8271016e014c27e402380060dac240852d03ae00da00cc4bf0007010403780390006019c014800100ae015428480670986150403380190002008c2b785670ad2000c02f82f300e60a8c4a28085050e1be402840558006251400c845f08ba000c30c80670ace020c047849c80a3006422f845d000618642ff80670ad2159c041808b0f0a11c423d40419182000a01fc00f08290076070800f04390066033801d003200a60378028803b0074001803f046e081a01fc01d00de1e0200ec01d0073000c0338051016628d200ec031003900a6033800300522572008c7af00221f0a00ec06f0166000c02b80670002007201bc733020e01f412580d0805f02fc4288062801b023425980cd09f9000e0378002800f00043a34003807e000401f802f000e019c001800d007200dc261884700c500e608980490a3a142428380390986259c1518847050e1c9c16688c4807300e441e86370bbe0a8c0ce80408073009c11d8967033a069c0d088450d26023404f881d014a043c0de803900aa0812006c05d00d60034100824f0e5a187c031400d82260174035800d0c66023c127400d912a22dc151819d001a010605987ad0f8e0b3406f400d80d615bc2b381e9004e22dc15181a1034e24e456a824f06561a4c006850f0d6a043c17e850b0082073c04880e9092901ae542863d0c6e069c22f845d0bb6186c075405d80ba0544031405d80ba020c2158b490ade159c44a806b016600c43d6406b95aa2a6c08282fd09e1017601b863d11ce131c1a4843700b9010619b8096800700fc003806700d616cc1fe85170ad22a140b9863712c2000c41e81a70c3a186c22f87470e921b2c3f8804080d710dc035403f800e00fc03340838c66176201fc0b3007e1f0a010c0cd004100be017807b8002031a017c007005e019c01f8206800723944b0800d0c3a186c22f82ff000500be00380670047147c0d28a850ace15bc42982a915e22b54147802301ea132a003c06f005e0004003407580ca03fa003c067000e1a84031406b82e623944b083490bbe116c48b840e806f20f4031402f80ce02cc00ec0270f860a2c30f801d108d001e03381d3000e03b4089834902e5006628f8100800f074c0768049015a02a401b8809089e0fcc0178361019e02bc059800700310106030804080cf1f84000875700ce009c03580750fba1eec30a843701ce108c23888c11682251456a872280eb00043ab87dd0f76042412d821880d701ac3f080010eae01ec07180e50106019c05987cf00ea040c065884705c206743c68357021a06ea03dc0b30f9e1f840008757009201ac03d810280eb02cc3e787e100ea019a03dc835118901d630f828b0c722b54004845f026e0e94507821a80d702cc3e787e100021d5c033806b02060b34170878c80d702cc3e7861f0fc200043ab806700d60b343c6825b144a18dc19e856502ce052a035c0b30f9e040c3f040678fc202cc3e782370fc200043ab8049015a074c03a80b30f9e187c14580a900d6009c52980370136040c03380bd0f1a090412d8a250c6e0cf417c82f70cce1594085891b146e225403d85c3089a112c16f85e3041e139404e40bd859a233437c409b80021d5c05480bd07ea040c06280cb0106026c08882b5023101ae3f080010eae02a405681d307e602cc3e7823700d50426018878c820f155c2aa8732820b2e244aa87b90671016625a824700b1040e34387ba8203000416140ff80d601a4090404180ce0102005c00b13d903ee04685f3011201b40e084fa8073027c454401b8046006c01c40f780920e9a077c5610366135a069c08701a61c7a04ac00f0821010604a804081db0124056840e81d71b2c263401982660062072c16d0031038e0bb801881c311b400c40dd824a006206dc63f0815036631f866881ab18fc16040d18c7e16ba020c6570081033e1418040819b168402040cb865a0102062c32f0081))) (q (q (ReplayFast.packedGroup 5 0x109c1f180d70b8610b40128260802701bc02780d30169001e0018619085e0614302858b0a1a11dc23a8193003e159426586b100510016037800700ae004c002800100de000c00c803100ca1e0430a802d005500160098007000616cc008801900ca00dc028809d000a008403381170685004e037805701b6004c00ac00100de031a009c0030b66004401b8051002a0274079823b013601ac00985cb07f201e406a4007800e01bc02b8619000200be03783d1006e1ebc1448ac4800f01bc168805701b600bc019806f085e1ebc0038780806701bc0008056806301bc00087d8805f000c2d980110136005404e823b077a0282016c037009500ae49681148053000c3008047039202aa013c61f10a2211c1ce8ab715aa24ac29a80c3058a04aa003c0030162001a012c003045e08c40c0402180a603ac02e401f806603f200bc0370072051c056840c801b110c02480e8800f000c30085130f92010c0e3807707f618245c880f90286115c3388675008a058c36481f502d6164418840038006001c005c03700e1000e037800b000600840bc800d002e031c04383a5156e0e7456a80250516007a012c77f0f8e2894509832b041208f40514021811a00dc065809f007602dc02880e10d3613ec07d80ed00b2009c1a24017811a00dc065829500c217e2001c00b000e000c0e98017146a0a9405f80ad0191005e00381d3011a00dc065801700421584039808310ba0eba010c0cb000e02340e98017006e00840488055033a259c01289fa802f00dc01a808b012e0ea2001c00b00de005c0bc80b3146a000c06383a515aa2adc1ce801f0efe1eb412d850e803f052c0404003806e032c0678003107a1f0c00ec0930f59005e01b80e5015200a2006c031000d002e30c802d000f002c00385410196007c00b80070a8200dc06580ed00f617e40368089005e007404884148017000403780c7002e001c06581db019e03fc079800d0112002a00bc01700f9009e2a08037019600f402f4017800201040138007006e005c03787d9018e037c072807f0226161c06c85610a460f440aa4017806e00e407180c5017a051c00b80e700e6020c07a803f00550106020807c803f15840398083107a087400f874880fb01bc02b4041810e1d3c0038541006e000403787d9018e03940798041022500f601e809080f70a64400829500aa146c047404187c6148c06780cb017100460208112800f00440ce8967000d00460038011018201bc168807d00f61d2c343806280fb02b405e80cb006e033c04280e7013201f40ea8089015e0d0c06e845881830304003c00700de1eba060c96900de0b44008803701c2) (ReplayFast.packedGroup 3 0x4006806500a200dc0348437012e154c04a841306860244053806d03b10016078800180060014008800f000e00041d28ab700261d0c512814b00c5004e00781e90012018a003c06f02f20004003874315aa02cc16e874880030004007400780a200dc003400f801e00140018011802e01d2007c06f018e01bc0f4874b001e009c4ae400f80de031c03780370fca0144003c005002203cc04e80a50042019c0078090800b01bc02b8015000601bc02b800502f2001c00b80650002000c2c5861908ee11c410f802e800f01bc02b800502f2000403780030b161864286847708ea11c40f480070f5e185400980650062)) (q (ReplayFast.packedGroup 2 0xc0028a1302be0e9456a839d156e096c35784f10d0616340e2820900b5003603783c88013001c0068003000202d40328b0f001202cc00e400d801a01bc0008005156e0e7456a84cb0d2e1ac405d8845008e006c0264007800201240378179000e000401b80231289003603780010f0203443ec40078006) (ReplayFast.packedGroup 0 0x800b000201240038009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468413 : (runProg 6 (evenMask 217) (s2468413,get4 s2468413 0) p2468413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h62 h64 h94 h106 h107 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468413 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4109,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,Z2060,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z332 71),Z1228,Z2418,Z3352⟩,⟨(R (R Z569 u28 28) u140 140),Z1560,Z2644,Z3754⟩,⟨Z801,Z1846,(R Z2801 u126 126),Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1073 u69 69),(R u107 (R Z2218 u105 105) 107),(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),(R u26 Z1296 26),Z2486,Z3445⟩,⟨Z628,Z1589,Z2663,Z3896⟩,⟨(R u26 Z873 26),(R u101 Z1891 101),Z2837,(R Z4007 u22 22)⟩⟩,⟨⟨Z141,(R u71 Z1163 71),(R u106 Z2262 106),Z3226⟩,⟨(R u26 Z443 26),Z1390,Z2548,Z3545⟩,⟨(R u7 Z719 7),Z1657,(R Z2698 u124 124),(R Z3939 u14 14)⟩,⟨Z921,(R u101 Z1934 101),(R (R Z2881 u64 64) u184 184),Z4049⟩⟩,⟨⟨Z187,(R Z1203 u22 22),(R (R Z2351 u14 14) u42 42),Z3298⟩,⟨(R u107 Z523 107),(R u94 Z1481 94),Z2594,Z3666⟩,⟨Z775,Z1761,Z2753,(R (R Z3961 u14 14) u22 22)⟩,⟨Z961,Z2025,(R u57 Z2927 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,(R u106 Z2158 106),(R u57 Z3014 57)⟩,⟨(R u7 Z340 7),(R u57 (R u26 Z1239 26) 57),Z2435,Z3384⟩,⟨Z573,Z1565,(R u60 Z2649 60),Z3774⟩,⟨Z811,Z1858,Z2807,Z3989⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1125,Z2223,(R u121 Z3143 121)⟩,⟨(R u1 Z392 1),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2493 57),Z3471⟩,⟨Z644,Z1594,(R u60 Z2667 60),Z3906⟩,⟨(R Z887 u22 22),(R u101 Z1898 101),Z2847,(R Z4013 u22 22)⟩⟩,⟨⟨Z160,(R u71 Z1172 71),(R u37 Z2278 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u106 Z470 106),Z1425,(R (R Z2563 u58 58) u178 178),Z3608⟩,⟨(R u71 Z739 71),Z1712,(R u37 Z2706 37),Z3944⟩,⟨Z932,(R u101 Z1939 101),Z2906,Z4054⟩⟩,⟨⟨Z287,Z1212,(R u106 Z2366 106),(R (R Z3312 u124 124) u126 126)⟩,⟨Z531,(R u94 Z1534 94),(R Z2615 u179 179),Z3690⟩,⟨(R Z780 u14 14),(R u107 Z1799 107),(R u62 Z2764 62),(R Z3967 u14 14)⟩,⟨Z970,Z2033,(R u121 Z2932 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1050,(R u106 (R Z2166 u105 105) 106),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u7 Z344 7),(R u57 Z1248 57),(R (R Z2458 u64 64) u176 176),Z3390⟩,⟨Z594,Z1577,(R u60 Z2655 60),Z3820⟩,⟨(R u65 Z840 65),Z1870,Z2817,Z3995⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1137 7),(R u60 Z2243 60),(R Z3155 u126 126)⟩,⟨(R u1 Z402 1),(R (R Z1364 u28 28) u155 155),(R Z2511 u33 33),Z3496⟩,⟨(R Z651 u69 69),Z1600,Z2679,Z3916⟩,⟨Z902,Z1905,Z2858,Z4037⟩⟩,⟨⟨(R Z164 u3 3),Z1182,(R u101 Z2310 101),Z3252⟩,⟨(R u106 Z481 106),(R (R Z1443 u90 90) u124 124),Z2573,Z3633⟩,⟨(R u71 Z746 71),(R Z1735 u33 33),(R u37 Z2714 37),Z3949⟩,⟨(R Z943 u3 3),(R u37 (R u7 Z1973 7) 37),Z2910,Z4060⟩⟩,⟨⟨(R u7 Z314 7),Z1219,Z2382,Z3319⟩,⟨Z546,(R (R u94 (R Z1552 u90 90) 94) u126 126),(R Z2620 u179 179),Z3706⟩,⟨Z790,Z1828,(R Z2776 u22 22),(R Z3973 u14 14)⟩,⟨(R (R Z992 u28 28) u148 148),Z2051,(R u121 Z2938 121),Z4092⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,Z1064,(R u107 Z2203 107),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z366 71),(R u121 Z1277 121),Z2482,Z3424⟩,⟨Z598,Z1584,Z2659,Z3825⟩,⟨(R u65 Z851 65),(R u37 Z1885 37),Z2832,(R Z4002 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1146 7),(R u107 Z2254 107),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z427 65),Z1379,(R u121 Z2525 121),Z3517⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2686,Z3928⟩,⟨(R Z911 u90 90),(R u37 Z1911 37),Z2869,Z4043⟩⟩,⟨⟨Z183,Z1199,(R Z2325 u105 105),Z3260⟩,⟨Z496,(R (R Z1469 u30 30) u157 157),Z2590,Z3645⟩,⟨Z758,(R u106 Z1752 106),(R u101 Z2740 101),Z3955⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57),Z4067⟩⟩,⟨⟨(R u71 Z321 71),Z1224,(R u107 Z2409 107),Z3325⟩,⟨Z551,Z1556,Z2639,Z3747⟩,⟨Z796,(R Z1842 u164 164),Z2791,(R Z3979 u14 14)⟩,⟨Z1003,Z2055,(R u121 (R Z2945 u105 105) 121),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4110,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1018,(R u57 Z2083 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1229,(R u107 Z2420 107),Z3353⟩,⟨(R (R Z570 u28 28) u140 140),Z1562,Z2645,Z3756⟩,⟨Z802,Z1847,(R Z2804 u126 126),Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1075 u69 69),(R u107 (R Z2219 u105 105) 107),(R u57 Z3118 57)⟩,⟨Z386,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2487,Z3446⟩,⟨Z631,Z1590,(R u60 Z2664 60),(R Z3898 u14 14)⟩,⟨(R u26 Z878 26),(R u101 Z1892 101),Z2839,(R Z4010 u22 22)⟩⟩,⟨⟨Z156,(R u71 Z1167 71),(R u106 Z2264 106),Z3231⟩,⟨(R u26 Z454 26),Z1391,Z2554,Z3547⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),(R Z2699 u124 124),Z3940⟩,⟨Z922,(R u101 Z1936 101),(R (R Z2884 u64 64) u184 184),Z4050⟩⟩,⟨⟨Z188,(R Z1205 u22 22),(R u106 Z2356 106),Z3299⟩,⟨Z525,Z1499,Z2601,Z3668⟩,⟨Z776,Z1765,Z2754,(R Z3963 u14 14)⟩,⟨Z964,Z2028,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u106 Z2159 106),(R u121 Z3036 121)⟩,⟨(R u7 Z341 7),(R u57 (R u26 Z1242 26) 57),Z2437,Z3385⟩,⟨Z575,Z1566,Z2651,Z3810⟩,⟨(R u1 Z814 1),Z1865,Z2811,Z3992⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u60 Z2240 60),(R u121 Z3144 121)⟩,⟨(R u1 Z395 1),Z1341,(R u57 Z2497 57),Z3488⟩,⟨(R Z646 u69 69),Z1595,Z2674,Z3908⟩,⟨Z891,(R u101 Z1899 101),Z2850,(R Z4016 u22 22)⟩⟩,⟨⟨Z161,(R u71 Z1174 71),(R u37 Z2281 37),Z3240⟩,⟨(R u106 Z473 106),Z1426,(R (R Z2565 u58 58) u178 178),Z3610⟩,⟨(R u71 Z740 71),Z1724,(R u37 Z2708 37),Z3945⟩,⟨Z935,Z1958,Z2907,Z4055⟩⟩,⟨⟨(R Z296 u69 69),Z1213,(R u106 Z2368 106),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u107 Z535 107),(R u94 Z1540 94),(R Z2616 u179 179),Z3691⟩,⟨(R Z782 u14 14),Z1814,Z2765,(R Z3968 u14 14)⟩,⟨Z971,Z2034,(R u121 Z2934 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,(R u106 (R Z2167 u105 105) 106),(R u121 Z3040 121)⟩,⟨(R u71 Z361 71),(R u57 Z1251 57),(R (R Z2460 u64 64) u176 176),Z3412⟩,⟨Z595,Z1579,(R u60 Z2656 60),Z3821⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),Z2824,Z3998⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1139 7),(R u107 (R u106 Z2250 106) 107),(R u62 Z3166 62)⟩,⟨(R u65 Z415 65),(R (R Z1365 u28 28) u155 155),(R u121 Z2516 121),Z3500⟩,⟨Z700,Z1603,Z2680,Z3919⟩,⟨Z903,(R u37 Z1907 37),Z2859,Z4038⟩⟩,⟨⟨Z179,Z1187,(R u101 Z2316 101),Z3253⟩,⟨(R u106 Z484 106),(R (R Z1446 u90 90) u124 124),Z2579,Z3635⟩,⟨(R u71 Z748 71),(R (R Z1737 u33 33) u42 42),(R u37 Z2716 37),Z3950⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z2911,Z4061⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1220,Z2385,Z3321⟩,⟨Z547,Z1553,Z2626,Z3742⟩,⟨Z791,Z1831,Z2780,(R Z3974 u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),Z2052,(R u121 Z2939 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4147,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1067,(R u107 Z2205 107),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z367 71),(R u121 Z1279 121),Z2483,Z3425⟩,⟨Z599,Z1585,Z2660,Z3854⟩,⟨Z859,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2833,(R Z4004 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),(R u107 Z2256 107),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u65 Z430 65),Z1384,(R u121 Z2529 121),Z3521⟩,⟨(R u7 Z713 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2689,Z3930⟩,⟨(R Z915 u90 90),(R u37 Z1913 37),Z2872,Z4044⟩⟩,⟨⟨Z184,Z1200,Z2329,Z3261⟩,⟨Z499,(R (R Z1470 u30 30) u157 157),Z2591,Z3651⟩,⟨Z764,(R u106 Z1753 106),(R u101 Z2742 101),Z3956⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),Z4068⟩⟩,⟨⟨(R u71 Z322 71),Z1225,Z2411,Z3327⟩,⟨Z553,Z1557,Z2641,Z3749⟩,⟨Z797,(R Z1843 u164 164),Z2792,(R Z3980 u22 22)⟩,⟨Z1004,Z2056,(R u121 (R u106 Z2980 106) 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R (R (R Z2086 u33 33) u42 42) u43 43),(R u57 Z3010 57)⟩,⟨Z334,Z1233,(R u107 Z2427 107),Z3359⟩,⟨(R (R Z571 u28 28) u140 140),Z1563,Z2646,Z3769⟩,⟨Z803,Z1848,(R Z2805 u126 126),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4154,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1107 94),(R u107 (R Z2220 u105 105) 107),(R u57 Z3124 57)⟩,⟨Z387,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2488,Z3449⟩,⟨Z632,Z1591,(R u60 Z2665 60),Z3900⟩,⟨(R u26 Z879 26),(R u101 Z1895 101),Z2841,(R Z4011 u22 22)⟩⟩,⟨⟨Z158,(R u71 Z1169 71),Z2267,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z462 u14 14) u42 42),Z1392,Z2560,Z3550⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2700,(R Z3941 u22 22)⟩,⟨Z924,(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184),Z4052⟩⟩,⟨⟨Z189,(R Z1206 u22 22),Z2359,Z3300⟩,⟨(R u107 Z526 107),(R u94 Z1528 94),Z2607,Z3670⟩,⟨Z777,(R (R (R Z1787 u3 3) u33 33) u43 43),(R u62 Z2755 62),(R Z3964 u14 14)⟩,⟨Z966,Z2029,(R u121 Z2930 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u106 (R Z2164 u105 105) 106),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1244 26) 57),Z2439,Z3386⟩,⟨Z577,Z1568,(R u60 Z2652 60),Z3813⟩,⟨(R u1 Z817 1),Z1868,Z2813,Z3993⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),Z2241,(R u121 Z3149 121)⟩,⟨(R u1 Z396 1),Z1358,(R u57 Z2499 57),Z3491⟩,⟨(R Z647 u69 69),Z1597,Z2676,Z3910⟩,⟨Z894,(R u101 Z1901 101),Z2855,Z4034⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1175 71),(R u37 Z2285 37),Z3247⟩,⟨Z477,Z1428,(R (R Z2567 u58 58) u178 178),Z3613⟩,⟨(R u71 Z742 71),Z1728,(R u37 Z2710 37),Z3947⟩,⟨(R Z938 u3 3),(R u37 (R u7 Z1962 7) 37),Z2908,Z4058⟩⟩,⟨⟨(R u7 Z304 7),Z1215,(R u106 Z2373 106),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u107 Z538 107),(R (R u94 (R Z1548 u90 90) 94) u126 126),(R Z2618 u179 179),Z3701⟩,⟨Z785,Z1818,(R u62 Z2767 62),(R Z3969 u14 14)⟩,⟨Z973,Z2035,(R u121 Z2935 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4125,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1056,(R u106 (R Z2168 u105 105) 106),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u71 Z364 71),(R u121 Z1274 121),(R (R Z2461 u64 64) u176 176),Z3415⟩,⟨Z596,Z1580,Z2657,Z3823⟩,⟨(R u65 Z847 65),(R u37 Z1875 37),Z2829,(R Z4000 u22 22)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1143 7),(R u107 (R u106 Z2251 106) 107),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z418 65),Z1373,(R u121 Z2519 121),Z3501⟩,⟨Z705,Z1606,Z2683,Z3920⟩,⟨Z906,(R u37 Z1908 37),Z2862,Z4039⟩⟩,⟨⟨Z181,Z1189,(R u101 Z2317 101),Z3258⟩,⟨(R Z487 u90 90),Z1447,Z2588,Z3641⟩,⟨(R u71 Z751 71),(R u106 Z1749 106),(R u101 Z2729 101),Z3953⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57),Z4064⟩⟩,⟨⟨(R u71 Z319 71),Z1221,Z2392,Z3322⟩,⟨Z548,Z1554,Z2630,Z3745⟩,⟨Z794,(R Z1839 u164 164),Z2783,(R Z3975 u14 14)⟩,⟨(R (R Z995 u28 28) u148 148),Z2053,(R u121 Z2941 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1070 u69 69),(R u107 Z2214 107),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z368 71),(R u121 Z1280 121),Z2484,Z3427⟩,⟨(R (R Z621 u5 5) u14 14),Z1586,(R u60 Z2661 60),Z3866⟩,⟨Z864,(R u101 Z1889 101),Z2834,(R Z4005 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),(R u107 Z2258 107),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z436 u105 105),Z1388,(R u121 Z2532 121),Z3524⟩,⟨(R u7 Z714 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2692,Z3932⟩,⟨Z917,(R u101 Z1932 101),Z2875,Z4045⟩⟩,⟨⟨Z185,Z1201,(R u62 Z2332 62),Z3262⟩,⟨(R (R Z519 u3 3) u43 43),(R (R Z1471 u30 30) u157 157),Z2592,Z3663⟩,⟨Z765,(R u106 Z1755 106),(R u101 Z2746 101),Z3959⟩,⟨Z954,Z2011,(R u57 Z2924 57),Z4069⟩⟩,⟨⟨(R u71 Z327 71),Z1226,(R u107 Z2414 107),Z3328⟩,⟨Z557,Z1558,Z2642,Z3752⟩,⟨Z799,(R Z1844 u164 164),Z2795,Z3982⟩,⟨Z1005,Z2057,Z2999,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u106 Z2154 106),(R u57 Z3012 57)⟩,⟨(R u7 Z339 7),Z1235,Z2432,Z3382⟩,⟨(R (R Z572 u28 28) u140 140),Z1564,Z2647,Z3773⟩,⟨Z804,Z1855,Z2806,Z3988⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4157,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 Z1120 94),(R u107 (R Z2222 u105 105) 107),(R u121 Z3142 121)⟩,⟨(R u1 Z389 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3469⟩,⟨Z635,Z1592,Z2666,(R Z3902 u22 22)⟩,⟨(R u26 Z884 26),(R u101 Z1896 101),Z2843,(R Z4012 u22 22)⟩⟩,⟨⟨Z159,(R u71 Z1171 71),Z2276,(R (R Z3233 u64 64) u191 191)⟩,⟨Z467,Z1393,(R (R Z2562 u58 58) u178 178),Z3551⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3943⟩,⟨Z926,(R u101 Z1938 101),Z2887,Z4053⟩⟩,⟨⟨Z285,Z1209,(R u106 Z2362 106),Z3310⟩,⟨(R u107 Z529 107),(R u94 Z1529 94),Z2613,Z3689⟩,⟨Z778,(R (R (R Z1791 u3 3) u33 33) u43 43),(R u62 Z2758 62),(R Z3965 u14 14)⟩,⟨Z969,Z2031,(R u121 Z2931 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1046 u5 5) u22 22),(R u106 (R Z2165 u105 105) 106),(R u121 Z3038 121)⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1245 26) 57),(R (R Z2456 u64 64) u176 176),Z3388⟩,⟨Z593,Z1572,Z2654,Z3816⟩,⟨(R u1 Z821 1),Z1869,Z2815,Z3994⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1135 7),(R u60 Z2242 60),(R u121 Z3150 121)⟩,⟨(R u1 Z398 1),(R (R Z1363 u28 28) u155 155),(R u57 Z2503 57),Z3495⟩,⟨(R Z649 u69 69),Z1598,Z2677,Z3914⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z2856,Z4035⟩⟩,⟨⟨(R Z163 u3 3),Z1177,(R u101 Z2304 101),Z3251⟩,⟨(R u106 Z479 106),Z1437,Z2570,Z3632⟩,⟨(R u71 Z745 71),(R (R Z1734 u33 33) u42 42),(R u37 Z2712 37),Z3948⟩,⟨(R Z940 u3 3),(R u37 (R u7 Z1971 7) 37),Z2909,Z4059⟩⟩,⟨⟨(R u7 Z305 7),Z1217,(R Z2379 u126 126),Z3317⟩,⟨Z540,(R (R u94 (R Z1551 u90 90) 94) u126 126),(R Z2619 u179 179),Z3703⟩,⟨Z788,Z1822,(R u62 Z2770 62),(R Z3970 u14 14)⟩,⟨Z982,Z2048,(R u121 Z2936 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R u107 Z2201 107),Z3105⟩,⟨(R u71 Z365 71),(R u121 Z1276 121),Z2469,Z3420⟩,⟨Z597,Z1583,(R u60 Z2658 60),Z3824⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),Z2830,(R Z4001 u22 22)⟩⟩,⟨⟨Z87,(R u7 Z1145 7),(R u107 (R u106 Z2253 106) 107),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z424 65),Z1378,(R u121 Z2523 121),Z3506⟩,⟨(R u7 Z707 7),Z1614,Z2685,Z3926⟩,⟨Z909,(R u37 Z1910 37),Z2863,Z4040⟩⟩,⟨⟨Z182,Z1191,(R u101 Z2322 101),Z3259⟩,⟨Z493,(R (R Z1468 u30 30) u157 157),Z2589,Z3644⟩,⟨Z754,Z1751,(R u101 Z2732 101),Z3954⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57),Z4066⟩⟩,⟨⟨(R u71 Z320 71),Z1223,(R Z2408 u43 43),Z3324⟩,⟨Z550,Z1555,Z2636,Z3746⟩,⟨Z795,(R Z1841 u164 164),Z2786,(R Z3976 u14 14)⟩,⟨(R (R Z996 u28 28) u148 148),Z2054,(R u121 Z2943 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),(R u107 (R Z2217 u105 105) 107),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z369 71),(R Z1282 u90 90),Z2485,Z3443⟩,⟨Z626,Z1588,(R u60 Z2662 60),Z3868⟩,⟨(R u26 Z866 26),(R u101 Z1890 101),Z2836,(R Z4006 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1161 71),(R u106 Z2260 106),Z3211⟩,⟨Z440,Z1389,Z2541,Z3525⟩,⟨(R u7 Z716 7),Z1641,(R Z2697 u124 124),Z3938⟩,⟨Z919,(R u101 Z1933 101),(R (R Z2880 u64 64) u184 184),Z4046⟩⟩,⟨⟨Z186,Z1202,(R u62 Z2343 62),Z3263⟩,⟨Z522,(R (R Z1472 u30 30) u157 157),Z2593,Z3665⟩,⟨Z768,(R u106 Z1758 106),Z2748,(R Z3960 u14 14)⟩,⟨Z958,Z2022,(R u57 Z2925 57),Z4072⟩⟩,⟨⟨(R u71 Z328 71),Z1227,(R u107 Z2415 107),Z3351⟩,⟨Z559,Z1559,Z2643,Z3753⟩,⟨Z800,Z1845,Z2798,Z3983⟩,⟨Z1012,Z2059,(R u60 (R u57 Z3000 57) 60),Z4108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468413 ok2468413)
