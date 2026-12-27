import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2449825 : Store4 := (node (node (node (node (node (lf 155653) (lf 828755251310133384) (lf 6376087639) (lf 3490135)) (node (lf 95118293049477) (lf 101717107974297) (lf 827433) (lf 15301927012)) (node (lf 118207768879251) (lf 936859236700815496) (lf 2056403) (lf 125355869110316)) (node (lf 88521357631641) (lf 1761367) (lf 3326211) (lf 15301640271))) (node (node (lf 1409392645) (lf 11068532859376786292772) (lf 141302345474257) (lf 3252619)) (node (lf 82209907429036952849055752) (lf 1126003273486385306) (lf 16846282987) (lf 10201194520)) (node (lf 10330573015638421438472) (lf 1925315) (lf 206716307161176) (lf 1523894)) (node (lf 29139809902627) (lf 66526426882121) (lf 3457297) (lf 138553498501216))) (node (node (lf 1122439) (lf 3288703017) (lf 8634112179769926238370) (lf 3359103)) (node (lf 945840594210685075) (lf 21475229728) (lf 130307900350637) (lf 13892812828)) (node (lf 981871590655615122) (lf 778319) (lf 16846250171) (lf 1695930)) (node (lf 125906229436579) (lf 14967070875) (lf 3522845) (lf 125906229436579))) (node (node (lf 110512261111941) (lf 103916265447573) (lf 1071983720075411622) (lf 1491079)) (node (lf 99516339658901) (lf 15369609413) (lf 909393) (lf 117659019165736)) (node (lf 8117414157133615890572) (lf 6107619411) (lf 1153060609606910140) (lf 15435874371)) (node (lf 100617059377319) (lf 139103053766813) (lf 3522869) (lf 100617059377319)))) (node (node (node (lf 548899) (lf 163834346430498) (lf 1004422578034032798) (lf 3440993)) (node (lf 1302673) (lf 136901614297241) (lf 991305) (lf 16644104312)) (node (lf 118209782145171) (lf 647245) (lf 991351) (lf 12215287860)) (node (lf 123705863938193) (lf 103367511432038939215052822) (lf 3482023) (lf 16643981391))) (node (node (lf 13221568645) (lf 103915460059301) (lf 1153045214564941984) (lf 3449251)) (node (lf 14026940553) (lf 139100906021045) (lf 1941613) (lf 126454038577176)) (node (lf 720660063086346376) (lf 6241787981) (lf 140754200477880) (lf 1491023)) (node (lf 55528357437477) (lf 53332287234073) (lf 3227927) (lf 136354877866086))) (node (node (lf 1122313) (lf 401449) (lf 13134568224772871192612) (lf 3506559)) (node (lf 15944596496389) (lf 811075) (lf 130307497500845) (lf 126454307012636)) (node (lf 10478164982626875818004) (lf 1827023) (lf 208915598884972) (lf 15436562534)) (node (lf 99517145063557) (lf 68725987057755) (lf 3457321) (lf 99517145063557))) (node (node (lf 110512261243017) (lf 103366442524820) (lf 843877) (lf 1597447)) (node (lf 12147957909) (lf 1630279) (lf 1007735) (lf 136350717116456)) (node (lf 14966579355) (lf 1728659) (lf 974943) (lf 16912449603)) (node (lf 127005875298467) (lf 139103322218701) (lf 3440961) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 129204227498147) (lf 12986944728738600517712) (lf 3539297)) (node (lf 1187857) (lf 136901614182553) (lf 1925227) (lf 92369177608216)) (node (lf 7896026205551422750854) (lf 12175328519692063703106) (lf 974935) (lf 12080242740)) (node (lf 1335331) (lf 999917328870719638) (lf 3178765) (lf 123159664394326))) (node (node (lf 11074183301) (lf 6936768500368374268044) (lf 6778806307) (lf 3219847)) (node (lf 1543675923) (lf 103915996946589) (lf 68726792478765) (lf 94568469331996)) (node (lf 828750302635262088) (lf 14832771277) (lf 1024123) (lf 15302312036)) (node (lf 55528894341157) (lf 6376104027) (lf 3408153) (lf 55528894341157))) (node (node (lf 40133852274697) (lf 97318457409680) (lf 125909249589412) (lf 10469212167)) (node (lf 10182728842672787832836) (lf 1859779) (lf 1135037413930401964) (lf 98967321215016)) (node (lf 103914386186389) (lf 6510223433) (lf 141304224768237) (lf 13423370312)) (node (lf 125906229502117) (lf 53332555702301) (lf 3391789) (lf 125906229502117))) (node (node (lf 1155085) (lf 101717107859607) (lf 991335) (lf 13422878792)) (node (lf 12147925125) (lf 7896134315035445444742) (lf 811091) (lf 12483657772)) (node (lf 53328528777241) (lf 14832787653) (lf 17249042680) (lf 123158724870216)) (node (lf 8486322024707295297670) (lf 14832738461) (lf 3547567) (lf 8486322024707295297670)))) (node (node (node (lf 1597603) (lf 1053937981860438178) (lf 12986944727638820388896) (lf 3285391)) (node (lf 3288473609) (lf 1116994424494424216) (lf 16040960235) (lf 12483493912)) (node (lf 48930482233353) (lf 1925325) (lf 16577781975) (lf 125356405981236)) (node (lf 15235080355) (lf 9076798001593970114710) (lf 3211535) (lf 138552827412566))) (node (node (lf 1105927) (lf 11745452199) (lf 15369789603) (lf 3441021)) (node (lf 10134659219) (lf 851282596235411612) (lf 8389500973) (lf 10469531676)) (node (lf 102814874558611) (lf 15906611405) (lf 1007707) (lf 1523779)) (node (lf 99517145063587) (lf 16846135515) (lf 3195163) (lf 99517145063587))) (node (node (lf 92918464454789) (lf 169328347856932) (lf 7449927751) (lf 11543085063)) (node (lf 99516339626131) (lf 112713432342661) (lf 7449960551) (lf 13087604776)) (node (lf 6936696433977169445004) (lf 123709085556937) (lf 141304224653501) (lf 15033172035)) (node (lf 8412490009117514285188) (lf 15101305051) (lf 3391797) (lf 8412490009117514285188))) (node (node (lf 9887797121271134789636) (lf 135252279746710) (lf 8121016361) (lf 14362402902)) (node (lf 1252013892092182534) (lf 44535120437257) (lf 2056439) (lf 11543371820)) (node (lf 2214797329) (lf 14765670548) (lf 3195139) (lf 138551887888456)) (node (lf 101716168335525) (lf 1826911) (lf 3260747) (lf 101716168335525))))) (node (node (node (node (lf 286725) (lf 828759099802173576) (lf 123710025195735) (lf 3539287)) (node (lf 112711552966797) (lf 136901614297269) (lf 8121000009) (lf 15435874311)) (node (lf 100615985504407) (lf 110514207752328) (lf 1859795) (lf 126455380754476)) (node (lf 123705863954589) (lf 103367511432038939215151174) (lf 3350935) (lf 15302516836))) (node (node (lf 2483134469) (lf 11068532859376786292748) (lf 141302345375905) (lf 3375481)) (node (lf 10805715085) (lf 137451504222362) (lf 16040943787) (lf 117657945423896)) (node (lf 101715094462613) (lf 1925339) (lf 141303956299961) (lf 1491011)) (node (lf 29140078338083) (lf 48934106505241) (lf 3490065) (lf 126459138850916))) (node (node (lf 1237127) (lf 3288702993) (lf 1876069) (lf 3383707)) (node (lf 1220629) (lf 1597507) (lf 139104127639725) (lf 117658213859356)) (node (lf 1286173) (lf 909391) (lf 16846119099) (lf 14362820694)) (node (lf 99517413531813) (lf 14698569883) (lf 3178785) (lf 99517413531813))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 1108012517094375590) (lf 1523719)) (node (lf 10537345173) (lf 13758931077) (lf 7449747505) (lf 123156577386536)) (node (lf 10805829783) (lf 12470404365078690807826) (lf 1153060609606779068) (lf 15436636262)) (node (lf 127005875314855) (lf 15101305037) (lf 3350935) (lf 127005875314855)))) (node (node (node (lf 9518817198302440767492) (lf 96218878664867) (lf 1843297) (lf 3473761)) (node (lf 1433745) (lf 101716973658265) (lf 991273) (lf 16912449543)) (node (lf 118209782210711) (lf 745551) (lf 8121147495) (lf 12483723316)) (node (lf 123705863905425) (lf 103367511432038389123694614) (lf 3514795) (lf 16644694136))) (node (node (lf 10000375941) (lf 130303739125925) (lf 1153045214564843680) (lf 3506553)) (node (lf 14027071633) (lf 103916399599773) (lf 8389501035) (lf 136349643374616)) (node (lf 828750302635278484) (lf 5436448781) (lf 16712122552) (lf 1695926)) (node (lf 29139809902597) (lf 66526963769369) (lf 3277079) (lf 138553901154406))) (node (node (lf 22541666164741) (lf 401425) (lf 130307497435301) (lf 3539327)) (node (lf 29139004497941) (lf 1614019) (lf 139104127393965) (lf 136349911810076)) (node (lf 10478164982626875817996) (lf 1958095) (lf 208915598884956) (lf 16644522104)) (node (lf 125906229469349) (lf 53332555816989) (lf 3522857) (lf 125906229469349))) (node (node (lf 6198790635083801870468) (lf 101167217803412) (lf 8121016421) (lf 1105987)) (node (lf 99516339626117) (lf 56630687899719) (lf 974899) (lf 138549740404776)) (node (lf 14966579351) (lf 14698602707) (lf 909407) (lf 16913031292)) (node (lf 127005875364007) (lf 123709890863261) (lf 3473729) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 12986944728738600517664) (lf 3391845)) (node (lf 2214731789) (lf 833265998702641304) (lf 7449976939) (lf 94568200896536)) (node (lf 1253401) (lf 1695949) (lf 16712130791) (lf 13893009460)) (node (lf 11208532131) (lf 1108007568553951382) (lf 3195149) (lf 125358687682646))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 7181492323) (lf 3375485)) (node (lf 5570207763) (lf 139100905971885) (lf 8389501029) (lf 98966515908636)) (node (lf 1269787) (lf 15906513101) (lf 8389615723) (lf 15436529766)) (node (lf 55528894275589) (lf 6241869851) (lf 3424537) (lf 55528894275589))) (node (node (lf 40134926082057) (lf 3557187619) (lf 1062975421309026468) (lf 10470088732)) (node (lf 86321931657363) (lf 1613893) (lf 1957999) (lf 12215189544)) (node (lf 121506572230805) (lf 53331750363153) (lf 141304224768221) (lf 1597519)) (node (lf 125905692565637) (lf 68725987057693) (lf 3457325) (lf 125905692565637))) (node (node (lf 24740957921293) (lf 135801968320663) (lf 843849) (lf 1105999)) (node (lf 6641530511650192507012) (lf 8486430125394151096454) (lf 811059) (lf 11543273516)) (node (lf 2214830097) (lf 14161584277) (lf 17249042656) (lf 125357748158536)) (node (lf 1384489) (lf 16980353181) (lf 3227975) (lf 1384489)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 123710025212113) (lf 3457393)) (node (lf 5435957257) (lf 103366643761306) (lf 16846266603) (lf 10201096216)) (node (lf 10330320810210796666888) (lf 1794255) (lf 16577781943) (lf 126455917625396)) (node (lf 15235113123) (lf 53332287348809) (lf 3244303) (lf 125359358771296))) (node (node (lf 73735) (lf 16040452267) (lf 15772475619) (lf 3473789)) (node (lf 10403094675) (lf 1135011022429913260) (lf 68726792429613) (lf 13087506460)) (node (lf 120409073885339) (lf 8707854109071898083468) (lf 16980599019) (lf 1597626)) (node (lf 125905424130211) (lf 14832853147) (lf 3244315) (lf 125905424130211))) (node (node (lf 110510650499205) (lf 169328347856916) (lf 127008828350631) (lf 11543830572)) (node (lf 10537312403) (lf 15369576645) (lf 131407411994799) (lf 109962437656616)) (node (lf 8117288054694580748428) (lf 123709085524113) (lf 141304224522429) (lf 15033983072)) (node (lf 1368103) (lf 139103322218715) (lf 3424565) (lf 1368103))) (node (node (lf 86321394720901) (lf 1107986675685179542) (lf 6912811049) (lf 15033171975)) (node (lf 1252047976952643590) (lf 110514274869385) (lf 2023651) (lf 13892943916)) (node (lf 6509830169) (lf 14094467220) (lf 3227907) (lf 14362001487)) (node (lf 101716168319113) (lf 53332690034775) (lf 3342667) (lf 101716168319113))))) (node (node (node (node (lf 548869) (lf 828759099802157192) (lf 123710025162911) (lf 3277149)) (node (lf 647185) (lf 101717107875993) (lf 8120999977) (lf 15436144742)) (node (lf 118208171548823) (lf 114362699792520) (lf 137455464104146) (lf 136350985551916)) (node (lf 123705863954585) (lf 103367511432038939215151126) (lf 3416479) (lf 15435874383))) (node (node (lf 10000343173) (lf 11068532859376786243596) (lf 1153045214564942032) (lf 3408249)) (node (lf 10805715081) (lf 103916399665325) (lf 15772442795) (lf 123155503644696)) (node (lf 101715094446217) (lf 1053962173398220994) (lf 17181909238) (lf 1597622)) (node (lf 55528894275619) (lf 66526426882073) (lf 3178773) (lf 136354743648356))) (node (node (lf 1368199) (lf 401453) (lf 59930162520101) (lf 3408255)) (node (lf 29138736029715) (lf 581699) (lf 139104127590605) (lf 123155772080156)) (node (lf 18143888187405) (lf 1712335) (lf 2072701) (lf 15033909344)) (node (lf 95119098552453) (lf 9224371956933029675162) (lf 3195173) (lf 95119098552453))) (node (node (lf 110511187435657) (lf 103915996881045) (lf 1108016365720617126) (lf 1523847)) (node (lf 99516071190661) (lf 15369543813) (lf 7315529777) (lf 125355600674856)) (node (lf 14966595743) (lf 1761491) (lf 1139548160517701820) (lf 16643981379)) (node (lf 100617059360931) (lf 16980386013) (lf 3375425) (lf 100617059360931)))) (node (node (node (lf 1204357) (lf 102816082665643) (lf 53332690051153) (lf 3490145)) (node (lf 1433759) (lf 136901614280873) (lf 598057) (lf 16912539772)) (node (lf 6715326495144419672198) (lf 876623) (lf 8121147479) (lf 13087703092)) (node (lf 1008894837821505680) (lf 118211661586583) (lf 3547567) (lf 16912449615))) (node (node (lf 11074117765) (lf 130304812884139) (lf 1153045214430625952) (lf 3539321)) (node (lf 14027202705) (lf 139100906021037) (lf 68726792478821) (lf 138548666662936)) (node (lf 828746454143238280) (lf 7315628109) (lf 17181909176) (lf 14362787926)) (node (lf 55528894308389) (lf 66526426767385) (lf 3326231) (lf 138555109113976))) (node (node (lf 40133852209157) (lf 97318524526761) (lf 129757741859012) (lf 10200743943)) (node (lf 29138736029701) (lf 1630403) (lf 1135037413930598604) (lf 138548935098396)) (node (lf 10478164982626875768844) (lf 1712209) (lf 1711436586065690716) (lf 16912957564)) (node (lf 125905424130181) (lf 68725718605853) (lf 3195179) (lf 125905424130181))) (node (node (lf 7379382255801213173892) (lf 103366241058964) (lf 6913040457) (lf 1597575)) (node (lf 10537312389) (lf 98531217785703672605851654) (lf 1007699) (lf 98967589650476)) (node (lf 1318945) (lf 14430134419) (lf 1720442135784570974) (lf 13422420040)) (node (lf 6715398561535624495238) (lf 139103322218653) (lf 3506497) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 102816082649251) (lf 12986944728738600452128) (lf 3457381)) (node (lf 3288473613) (lf 1116994424628740248) (lf 7315742763) (lf 98966247473176)) (node (lf 18143619768329) (lf 1679555) (lf 16712130775) (lf 117659824472116)) (node (lf 11476967587) (lf 1108003719927611542) (lf 3244301) (lf 126458199326806))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 15504023779) (lf 3391869)) (node (lf 1812127763) (lf 139100905971869) (lf 7315693613) (lf 12215091228)) (node (lf 155037179535378) (lf 14832738501) (lf 8389615707) (lf 16644489336)) (node (lf 88255274378863047984037892) (lf 14967087323) (lf 3490073) (lf 88255274378863047984037892))) (node (node (lf 79791760605864921497911300) (lf 3557187603) (lf 129757741613220) (lf 11274616839)) (node (lf 99516071190675) (lf 13758963909) (lf 909419) (lf 12483625000)) (node (lf 121508719763613) (lf 5436416017) (lf 141304224768189) (lf 14362001475)) (node (lf 125906229436549) (lf 68725718491165) (lf 3522861) (lf 125906229436549))) (node (node (lf 24740957888517) (lf 101167352037526) (lf 843817) (lf 1695879)) (node (lf 1237015) (lf 8486466157489704943750) (lf 679987) (lf 13087637548)) (node (lf 53328528777233) (lf 14832672917) (lf 17249009888) (lf 126457259802696)) (node (lf 26940786647049) (lf 139103053652125) (lf 3195211) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 26941055082509) (lf 141302345490653) (lf 3482023)) (node (lf 3288604689) (lf 137451571470506) (lf 15906726059) (lf 13087473688)) (node (lf 10330573015638421454868) (lf 1925327) (lf 16577650871) (lf 136351522422836)) (node (lf 1017906985415508131) (lf 66526963769431) (lf 3260687) (lf 126458870415456))) (node (node (lf 188423) (lf 16040452263) (lf 15504007331) (lf 3506557)) (node (lf 10403111059) (lf 1135011022027194524) (lf 68726792233005) (lf 109961632350236)) (node (lf 102815008776339) (lf 663631) (lf 16980599003) (lf 13423296584)) (node (lf 99517413499043) (lf 14967070931) (lf 3277083) (lf 99517413499043))) (node (node (lf 92919001325701) (lf 169328347742228) (lf 1108016365720846534) (lf 12080701492)) (node (lf 12147925139) (lf 13490495621) (lf 131407344681134) (lf 11274936360)) (node (lf 8117414157133615939732) (lf 1008921229322190992) (lf 139104127525053) (lf 15301640259)) (node (lf 100616656707747) (lf 16980353243) (lf 3473717) (lf 100616656707747))) (node (node (lf 95117487743109) (lf 135252212498582) (lf 991333) (lf 15033491552)) (node (lf 87421443301523) (lf 114362699792580) (lf 2023635) (lf 117659287601196)) (node (lf 6509830161) (lf 120960373522580) (lf 3252619) (lf 15033172047)) (node (lf 828759099802173604) (lf 6510338139) (lf 3227987) (lf 828759099802173604))))) (node (node (node (node (lf 286739) (lf 1400875) (lf 1008928926708908190) (lf 3408225)) (node (lf 148439304372230) (lf 136901614297257) (lf 6778593321) (lf 16643981319)) (node (lf 118209782161559) (lf 114362699776136) (lf 2023543) (lf 138550008840236)) (node (lf 88521223381137) (lf 103367511405016791359471638) (lf 3449251) (lf 15436734566))) (node (node (lf 11074084997) (lf 97318390292645) (lf 1013431976714698912) (lf 3424633)) (node (lf 11879456905) (lf 103916399665309) (lf 9224444023324234498218) (lf 125354526933016)) (node (lf 6789122479188201341064) (lf 1679437) (lf 140754200477880) (lf 13423263816)) (node (lf 29140078370853) (lf 66526963769417) (lf 3211543) (lf 138553766936676))) (node (node (lf 1630343) (lf 3288670225) (lf 7315693605) (lf 3441023)) (node (lf 29139004465171) (lf 680003) (lf 139104127590573) (lf 125354795368476)) (node (lf 10477894764999764770828) (lf 1695943) (lf 1711436586065690716) (lf 15302344804)) (node (lf 125905692598437) (lf 1810525) (lf 3408169) (lf 125905692598437))) (node (node (lf 110512261177481) (lf 103366442524836) (lf 9076870067985174806694) (lf 548871)) (node (lf 10268876933) (lf 8412634141899923931268) (lf 1657385143260282928) (lf 126455112319016)) (node (lf 10671579287) (lf 1794259) (lf 1153060608667254972) (lf 16644595832)) (node (lf 127005338427555) (lf 15101304989) (lf 3408193) (lf 127005338427555)))) (node (node (node (lf 1335429) (lf 102815948431523) (lf 53332690051105) (lf 3514795)) (node (lf 927837191354318982) (lf 136901614280857) (lf 8120770601) (lf 85772107743256)) (node (lf 7895918115861830975622) (lf 745539) (lf 974951) (lf 109963242962996)) (node (lf 1008894837821472912) (lf 1108007568553951430) (lf 3178761) (lf 16913129596))) (node (node (lf 13221601413) (lf 130304812884133) (lf 7181475939) (lf 3187075)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 59930565189677) (lf 92369446043676)) (node (lf 828750302635278472) (lf 6241755149) (lf 2056315) (lf 15033876576)) (node (lf 29140078338053) (lf 1794139) (lf 3375385) (lf 29140078338053))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 129757741858980) (lf 10201653272)) (node (lf 29139004465157) (lf 1728707) (lf 1067481769849749676) (lf 94569274638376)) (node (lf 121506840682651) (lf 6510223437) (lf 208915598770268) (lf 13422362691)) (node (lf 99517413499013) (lf 68725987057741) (lf 3244331) (lf 99517413499013))) (node (node (lf 7379454313395251101828) (lf 846777897163456660) (lf 6913040425) (lf 13422362631)) (node (lf 12147990677) (lf 127008023060679) (lf 1007667) (lf 12215222316)) (node (lf 2214830105) (lf 14698569875) (lf 141304224751841) (lf 117661166649416)) (node (lf 8486285992611741450374) (lf 16980353229) (lf 3522881) (lf 8486285992611741450374)))) (node (node (node (lf 1597587) (lf 129205167022243) (lf 12986944728738332016672) (lf 3539307)) (node (lf 2214731785) (lf 1116994424628641944) (lf 109412288176133265261609002) (lf 12215058456)) (node (lf 18143619751945) (lf 1794253) (lf 16712130743) (lf 123157382692916)) (node (lf 11476983971) (lf 1108007568553853078) (lf 3162383) (lf 136353804124246))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 15772459235) (lf 3416479)) (node (lf 3422740499) (lf 139100905906333) (lf 8389501005) (lf 12483526684)) (node (lf 102815008792731) (lf 15906480325) (lf 1007723) (lf 16912924796)) (node (lf 95119098552483) (lf 14832853203) (lf 3522841) (lf 95119098552483))) (node (node (lf 84122371432581) (lf 1482805) (lf 1892455) (lf 11275395112)) (node (lf 10268876947) (lf 125907840344261) (lf 909415) (lf 11274838056)) (node (lf 121508719730837) (lf 6510223377) (lf 141304224653533) (lf 14362894422)) (node (lf 6641602578041397330052) (lf 12839366271999406604316) (lf 3375413) (lf 6641602578041397330052))) (node (node (lf 9887797121270329483268) (lf 135252279746726) (lf 8121016393) (lf 14362001415)) (node (lf 47830433718291) (lf 1646665) (lf 13651140118577370775602) (lf 109962706092076)) (node (lf 6509830173) (lf 14765670596) (lf 3162371) (lf 136352864600136)) (node (lf 10920688686960707141640) (lf 9298167940976811278492) (lf 3244363) (lf 10920688686960707141640)))) (node (node (node (lf 2483101701) (lf 11068262641749675245580) (lf 141302345490641) (lf 3359091)) (node (lf 5436219409) (lf 137451571470490) (lf 16040943843) (lf 109961363914776)) (node (lf 10330573015638421454856) (lf 1794243) (lf 2039929) (lf 138550545711156)) (node (lf 1351717) (lf 53332287348761) (lf 3326223) (lf 136354475212896))) (node (node (lf 581639) (lf 1450033) (lf 15772442787) (lf 3539325)) (node (lf 14161240211) (lf 401441) (lf 139104127639781) (lf 10469629980)) (node (lf 120409073868947) (lf 647239) (lf 16980598971) (lf 1523791)) (node (lf 125905692565667) (lf 16846151899) (lf 3490077) (lf 125905692565667))) (node (node (lf 110511187370117) (lf 103916265447589) (lf 1108016365720846502) (lf 1490951)) (node (lf 86321931657349) (lf 125907571875973) (lf 131407076245678) (lf 13892911144)) (node (lf 8117414155484147122316) (lf 1728595) (lf 1153060609606910172) (lf 15302418532)) (node (lf 127004935774371) (lf 14832853149) (lf 3506485) (lf 127004935774371))) (node (node (lf 95118293082253) (lf 101717107974313) (lf 827465) (lf 15301640199)) (node (lf 100615582834835) (lf 936859236700815496) (lf 2056419) (lf 123156845821996)) (node (lf 10625756950164750401552) (lf 14765555860) (lf 3285391) (lf 15034081376)) (node (lf 792726454291169416) (lf 6510338135) (lf 3359063) (lf 792726454291169416))))))
set_option maxRecDepth 524288 in
private def p2449825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae020806a80db0104036435d868a0d72087c043021d04460218110821b010c08641ef808a07ba0f6c04503d907c602281f086930d2420342e785960b9a26ec34b09b9137e1a584de88830b4422044098692102217ac2cd05e90bc616682f085e70b341794169869205a23f8c0430fe116762ce808691cb095412981ab0af515e62bc800a91c710e40ce4643821209e227bc64309ed2386107829c91bf150414e42118422067246ec6410c45236e1fc838e91b31474085827891af1f4412e48d58086011413a48d3855623462a085c384260a721cbc0870b2e18bc2e14391872213f41cb48cf8a62152a2e2c6310b89233628c82ef072d186602481288b3b18642ce433186620d72465c1ad0e010ee61dc83bb053d23263a283ff0e85214613c8277020621422edc5310bb5231e23884890ee923160d881a70dc9230e461848f08ee1b9a461c6db08f21dd2439c43508b91f0e3e184eb10e522ee2ed825a8f8714843e188ba918314c428485858b0a152a439c25b09d2176e2ed88730a9522fe07a83f9072522f6107819c917721ac3e043fb86c20fec1c1407f80fe061c0b045fb872a0e5c1b58406862317ec18847dd84b61f7408d48b9851a14aa45bc2a504d922d60ed827c91670a0c13c48b1823e1f2c16048af824222b63ee825a91570fcc1bc482b87ba0f1231ac3e706fd16162c286348c5301a418145b5905616d22dbc4b30a9116ce31485b28b1b16342db45998b32021a454c7dd0241229e1488528914b03bc13445c9810608ca2c4c5890b91228e0c9827691430744136489f81ea09e244ec10904f517de2fb8310913709141604899820e09e244bc107112b0a1413c47c18f821482302c1dd04ed17e617084528aff1814188857f0bf1224e28088769123183c2da488f85be11423e5c7cb0b6522361568213046521fe21a887e8b1f06142c7488b886a146441048718a2621c23e0c7c104b5221e28282a306ce059c0a045ff82f6200c2a445a587ba221a2bbc6430bfd034600580d10aee18bc2d2488985c20dda443c36706f9220621a88308837106c41dc4890d7918de0e682e508a1106e31b886f0d8a220441d841b0d852216201836b071d106e28c82ef08fa1b1c1b287df05b60ddc20d82fc9077220435d8653074a1a3c23e848b0d8e1abc21a82db10760734228488386ce0dda440c4710d9121fe0dd844e90fb10dc226463788fa122c23884890d8e1abc36486bd086a18dc29085070a1a1b0c35a82ef03c6118a31bc4890d7a11c436483ab073a1a3c31b86c290f7039c1bd463786ca1aec32982ef0a3220fc0808879003610f423181df03261abc31b84850d8d21e602f82dd060521de16a837690eb041c177839490e718a431c423b8932137411d829c90e30bbc41f850308c505a60b483c1080d21be28485208c4f1c740d687a4831b058c0c645878b0e189c290486d89b215b2435c4ef0a95219e433808f10d304dc14f4867841a0a72432c2db08991cee09c873a8beb17d418845bf8a6215222c5c58b0b7d218e0e5826a90c315d42b1485f841e0a8242ec0e310b70fcc42cc36506f120d609b88348b0716b418885830bf5215e1578562892b078413a4225852214b2104c21f044a125410448558a060de23e9c0d904d117be16085ef0fa61482216c3590859214e1ce8520840b080c0c9820490a30784047484f8a2e14aa426c1bb040120de0238836909710d42264849856606f413645858b0a18942904847866e0cd42af484583c60802420c1c30566099a2ecc25d10821762413c82706060c1416b835c908714741c948418b0a179c160483f85de14641ca483d8a6212ec2a4483b85b618dc0dd801b1073035c1b4837a906f14ac211c5130a2a0bd20c6c423031920d613c883389f20a7a2e9c2250ba61522418c2db08a120be00d82cb059a0c0a416c1dd04e920ae307863c905306ec2284827868a0d1c18245c18b1a17022e9c63b0c3a174a31bc2db102a1142309c6370c2520960dc826690470f4c0a648158a0610e440a837a90430bbc23145b98c6216e22e8c6370ba1207e2638560903b1efc2f345cd8c62173240dc50308a120662b7852c902f0b6c226850306ed205606b801a8e770da406046658e76199400d48138a261492408c1690281203e28a8528901b021c18885990c6217d2405c32307ed20261f38378900f0fcc2b1480587ca0de2401c7cf05811836307860c90030a3c29547ff882618d431b86068ffb0d941ca47fb81ba09a23fcc1770825190632186408fef14fc28247f58c52189a3f9c43508bd1fc60b380bd02191fbe1ff84128fdb09043f5c16f05811fa61f985648fcf078c13b47e586ce14123f1c3a50edd1f8612d85e18b1a17823efc365071d1f762ec86370b611f6e25485488c3f035c1b483788b1f062c04744f78c3e13da02ac08700aa165c317858e8fb303bc13647d780fe08d22cfc0870b06167a3eac1a704b11f4e2c6862c8fa31f1431c47cf8bce1f3631b86348f9718a42f4457d8016021c2bc86310b3115ee005857d0af5185630e86148f9316342f747c787ca157a3e2c5870bb51f0e31a86370c491f0631287bf8c6e1762190c32100351ef61e583fb08251ee63dc87bb873a0e9c3b747b98f220e843b847b7873a0eac35147b585b60dda3d9c72d073a1cba3d8c47d08e21e8a3d7c47d0e61) (ReplayFast.packedGroup 6 0x2e408644e19302138429cc287091a1b52270c981130a1cf44c389810a4607cc23a84810e921d1c270853911ee17c229cc249130226243a285390c961f24160817b130514e64c4874513021d0c46486630e721cfc4a685370a721c84477899e89c3261c23a874909021d1c21a873d1302148c4c4874509a6138422e82ef0e8623244d284c710c9269637882450e42267e144869902f60e7c4cf48d991b217ea4d1c24b0581266629b8998934309241604981930214aa4cfc4171317262c308499d82fa0b024cdc36506ed266629c880c932f10ec282499587ba0de24c9c2dd10f523be1ab88ee915b22b408e4991903a096a4c7c53d07ba158a474c8e90de1263628b852493171f2416049898ade261e4c08524930b261436a498393061a624c2c2870e41260e14487209303145c390497f84be0a4a4b5c05312d525f62b7890292f705c408e4979851e14a24bbc3e50ade158a4bac517050609a42ad852892e715cc4094971886a118a4b7c53b0a0925b628a87de8b2f03342ec82c1003e165a4b5c5b30241259611c896492d3259c470865a92cf04e414f4965832e08624b1c1c3054a099a4b0c14d00ee164c2cc495f8f921faa45fc8910c1a047445f841292bb0f9c071837892b70ddc1bc895980660b9a064c465066a219a025c04b019204824abc51d020e1ff20cec2170339255607b857c92a70b6c22889518a060dea4a7c8030a9d253628883ff0ad9252e25981ad121f15243e88258847b14442bb86410706243c2b641ed847a07b24a4c1d50bf9251e28a852a91f7145c47d494582120db441f47eb84921faa4a1c2410bfd25062bf880c886317dc218857a927f194435c880c927b146c21e81e908bd15fe123817905810f5e2bf83d68df31be432c86f3101924ee3c0875d0cfe203249cc5090f8124de0bc8580926b10e416849338872114a498c78f0032004400b865a925f094c12a81ab0af924b6205851f0ae900ee01e803b023d24ae306841692530b3c1688504924f0cf41a08416924b14642f84923898e1592490c04f02f2048248fc40b0ae924761a183410ad9246e36f80110032005c300491989ae143c2b6491781ea047216bc2d7089924562888796922714ec25f85649223207412c48e78022239a465c1a7119523fe47f8394921f0ba4269845c921b069c2ec490b8db21602389c17b058103ae38980ea921302e4087490782f605bc36249058e56006400880170c5d240e28a85248b5f15dc2d74901832607ba47fc10b06920e3a47ec435089d23ee141852a91f313fc280846304e20e5247bc4350a560bbc445845d008a09c40f581e9107e13741b6832109320b7c22648f58506099a479c45d08c608f426e45f185de10d4445845d047a13740f684990326113a176c5810be20bb2332c0110cc922ce00888b291d7004447540eb8032005c008862081b303ac06c863091d31d0447448f1837a099a476c40b0ae523a647688e891df0d3c40648ed8ac6159c29d853d09960042475c017003217f2474c5630ace14ec29e84cb0ccb006400b866491cf006400b86169167006400b86308f97144c28a87948b2f1f2c090435580e60d542cb411182ce02f408848678a020de2092c1ff024a07f241bc4ab10191f5e15587d69057083c0db81dd033a13ec13b47e781ae03fc07e8127092a018c04744cd85ca00d426682348fc7083c46f80188ed7234400b476787720fc409c80170a820a7a3b1c36906ed1d7e39783ab0d2d1d6e00d83ab0ca51d5e3db8791074a1a923a9c54307891d4639383ad0d2d04fe2a1813f08060f12392c7250fc61a7a392c3a1075a1a8a386c70d0d4a0eb43b8470d87560e9c34f439187220e4c28c82f28deb10dc28246d984a609542bd46bb86720cdc1be413d8a861aec14f40fd86d203f409e80c088cb14041bd446188c213ec23246bb827e0c7a34ec2cb06f919f628d87e68ceb0aac4334669868e20da00dc67d0035196e346869c8ca7193c33446318d1218c2317c6610c5d188632e86208c3b19e430e461b8d0a186a30bc6530c2d183e340860e8c03195c30045fd8cb617f22fac6710be919b629e882a864b19d419245f38ce617ca2f1c0390bc50b3602382cc858719ac1614407868e101a17ac34705e90bc61a382f085e70d1c17942ed867e0b1417643258cda0c9200cc019064900460088324802f005c192401b8eb6006a34ec76b003519a634e801a8c631d9c00d462f8e4a006a310c70d003518763ab801a8c371d8c00d46178d76006a307c75f0035180636c801a8bfb1bd400d45f58ea2006a2f9c7530035178e334801a863f0c7c00d42cd859a006a161c2c300350b3e167801a862b0c5400d42cb8596006a168c2d10035002e2f1800a8b5b178c2d643458c420d122d4c6210b5117c631085f28bab18c42fa45798c6215e22c9c6310b25021e31780868b9717c42e545a38be217522cbc60f0b2d1686307860081431874050459b8c3a186a24bc617092d0d162fe83448143168405045978b460282043c597010d16062cd80868017160400547e784fe1f9a428c28510a108ee1a5823a902b0b4440a40558076015241bc2cd106d223628a839290570d9c4154363898622320c6c0ab031903e601e80f8868b0b1c1b142ed807e0bb207dc03d01f50cc61a283308847145c4594407859a108a037c04100dd)) (q (ReplayFast.packedGroup 6 0x441e1815e822f10d447e84510aa2131425f82df0a0a28341654115886a20c41248435022a0b0453685e709521efc4a783c7136904560cf8249022a030c08b81f710ca0b6c1bf85c709520f1c2a64115833e092412e85d70bba1f142bb85890c7207dc0248115023229bc181844d05d212a4532838694df123416d877094db1234432877094d7032c0b785d894d3255408e4a678ac20ce42b14a6589d21522405c7bf0f9a21ac12d43198632202a531c3dd07de2412530c0cf0db1217e155813b0a86217a52fc53f12261594262890494bb1b644de4a57842e295a52dc4bb0352174a11ac0810469296621b883094af15041504a5587e20f7c482420d841a08c2529c54302760a7a46fc49d11bd224e1d5886e8ebf1c842a08543120a14043af83c710ed1d7e390853f0e6e224c1ff875f02f614bc3ff4a51878e1ed2449c75f0e4214fc39b85410a862414205872d112615cc48188c10e69224e1e388928ebf044c39085410a86241427f840b0ebe0e7c1d487350e5a1c9c4e582d511260bbc19c873308d211343984a4f8b3a16ac07d4a4d8d4e1e043ae867f0f4e1b944c1854a949714741b287fd12da23fc02181690a861f941da82a3033628ba524c5e1136d291e1e7854e93631efc3e6825d04b226c45114a4583d209da521c0e1140d0e5e0d581a10af505fe1cb817e917b10f40db88bc948304ec0af475382761d4a017c2e3005d1f9e00987e690eb147443a413d802604f2402c3651009067621f819c93cf0d1c1a58460935f092c4d7440186c2100247bc51b11ed133649389e6805f00bc2664a3f8a3609da4d5c3431355255601e89548fcf0a143f34301839a0c02517c503145d25a61558968927f1afc49f48ff8a3a23fa415c285105523e628e88f891d71434429489d850e26ea16bc43505ad04fe1b6813e8e83147444e46fb8df623aa332c7410cc922ce3c588b281fb035c07e49f38a8227ca203c047080d0bd602382f485e7011c179474b89c21d2a51ec0e5039209aa51dc0a500dd28e627d8830946f084c1504a35815201aa4aec2db06f506360348131060a063409648ad8952153a19dc3d907c60062114c3a31159089e27e895c828311cc38740af88e61dca03ec3650f2d003603e800d006a009c114822704560a7c057833b029e050209ec015001a04f2180c2df0602282422a4a3383c6146c4b8487d81da18c2178c51d02cd080616d887c814f011c178406d814e01b410041e183c209da518c60d0e7d28be1bb8379006602e41684a2d90b225641bb4a2b89661cc425484b911fa071c3774a29887a077c22f4a2786a6105a512c2ab0272057a511c4ad13792886298856c943f0da41358a1d837207241674a1b8c6e0b9450d843707e20f7c008427b86f60de419a82e684a3010c022827a83fb07f40538250870f15242768386943718dc0768a198a060df250bc36901720df250ac0b904f10c0603082df0601284e0d1857a942312e42df4a0f869a01241804167817a059a506c36f002d282e25484e694130ccc1ae4a07854e09a2502c53f05520a7a501c3c70ac528061778302840b0de41bb80dd059507c610281f093ff091437749fd85521d2a4fac17b13e9059e0b3810e93f703340268120801f003c0f744018aee144420080f90715029e0fe80a7040127e629888e787a61ffa360c435039a06ec16684628a9b1efc3e6825909de1532251c6c111cd02fe289843508c623cc22e81e90a821264251850511fa113415180bf006a0b3a4adc36507ca256a4fbc78b097e131445949f580a60ea409049f38a7e150c49849f18382099a1e2c36f01760f124f7c017002203ca299c6ef034e1b4a256c533095a1522218c3cb07fa104a208c351082110be217843093db0f4c06583ab0f8526fe1e689be91db097412c80c7019e13bc129886b0af615241e683d511d927ae0d884bb138a0962422c285108927a60b989a293cf10644f2c09f0b01278e0b98580876705341d9813493c3078c28d828504ed261e275898693bf138423e874a93bb06940d986d90af2276e063825a93b306942bd409b85de255a04bc09b012e105a4ebc4d509cd27560d1857c93a714cc2588548906f092c25b883693a30bac1c449cf87ce1ed24e6c10d083a0de24e5c3650a2a25b43fe810d02d60de44e4c3b50691271e0778808938b13bc2a444e189c21c824e1c0e306fd270627e837a937f14d42a549bd8a96152419683c90bed26ee289852a9373091c4ce48a9819605bc454825c936f097412c89b1819a1b624c6c6d9018a096a270c4e11319149e28b82870a4d23b625685f68a7318e42df44e189c21cf429c884e89c3145c29588ed0e8a13843a689a50d320a1c14186d50e1626c431f87c90bc21fac35b83e709021d1c16d87b506fe140c0618451033e09724dac2db11020dfc0cf89b3818609724d8c5310a9616fc1e384a90966205c3a349ad895626b24d7c837101a26b629985489357135440647ff8ffe152a4d4c5e104b1239612d88e504b9269e1b287b4934b0a2442740b1816203e24cfc5a901f123b627088ec931305ec4d0498784b626160618378930718fc485c7c90bc215fc4c181ab034215f62be890b04b515f6062857c9307097412c80cd121526061e988ce91df146c0f4827c8e7f0d4420b44e189c21c822f8c0c306f504361ca838f02d6) (q (ReplayFast.packedGroup 6 0x127c021843d05a2004416c835905f9016e18d82ef11f2251402281e903d609c449488cd080a107c047805b060900b639787710f3626ec01688128df3252c19ec5110a1e142419e868d0f5a1e643d58737091a1de43a586f909021e9a37cc2ef017d0cf619e800b0a1e141c37c88f7127e1e7247bc8f71336002c2888507128123de00585110a0e23dc4a0c791127f15bc29249118a7e1d2a47bc00b11ee24442b788129223141c1b288590066006c21e85050a7e1d1247bc00b12fa21640fa80db0d891be619e800b03e6144428785090226095c283879f0f521e5c14c873500fa20141bb864300660a642b4ca450c610ff64028033128a0bbc16a8631110a22cc21e896e869f0b7c165433d867a0f940fa83e70d990cf600587a103ea0fcc36241f589d6032c4c887ea80170d3c00583a90816144428783fd078e07d42b4833d06ca1e641f986c28ad30c8c1ee8a7e867b2a3447b83f30f321eac37c877883eb05ec27580cb0ad22a3c12d81a70356177c3e288910b1618342f4814d082a0b042bf832b067a07d44b0803d023523de54686c90d861af437cc2ef11fd0ff628385090a1e1444205800b07520d3c248811307fa1be43ba87790e9614fc282843502310ff628385090a1e1444205800b07520d3c248817b06ca1e541248911035a0ff43c946f98a22143c28487b50e961be447b84810f2523de1778a4b13951be624087a289231ea43cb873500fa1ddc1778a2f0fbe23fc1a8c3bf0a090d3e00583a90a22142412b84e9069e1e243b2868700fa1ddc4c188cf078e0f3c1e487b50c4e1e944d884ad0bce25021a7c31b00160ea40bd840b0a22143c284811306a212441e383cf07920f4c1a787c50bd218e4160857f0e96090447b84ad0df224fc10789a90eaa19dc3bd89409353216406d80ed0c5e0b3452548f78e621e8c3c9877305de292a1a7c4eb04b2096c0d6834e892315140f984e909d6152c526863f035a26a21a8c00b0752144428783510f0a1d8434187950eea260c1b28a51119d0d462a2840b12e5002e0bd85110a1e13a42758a8f033e06b4005824911ee12442ff82c10952179c3df825b01860d3c47e835091ef2a3c0d6819f0a1e14243d487a511021ddc2b4898a8923002c54785110a1e095c24888bd0f2a0d943da87e5891a1dd2248ca8f035a102c288850f0a12141c1fe87310f4e1e4c1b2874b0a7e12342828a2f0ee50ff60d381ad033e10d447e8451066e0ff426384bf0df614f43f243fd891a23da1a8c8590f290d3e06188590f25002e1e3800b02f613ac0658a9080172a3c0d081ab035a09240bd83c7151614245498a830a22143c27582c104b617a42f680c3018a16cc3068a810076249c20c841300160d441a783fd11ee0c442488a7c952713a42b487fe95232a2c12d4a8f82f609244884a8d8e6e0fcc35a4a8b8bbe18342b48412922313ac48882c0929713a4275894a95131ea43cb877711161e92543c2db06fd23de3cc87ab0e6e1de447b87a6950b1e4c26386fc95071b2c1f987ac8653104c194841695031d5435c885b0ed129fe36683f107be24c253ec3f307ba0fbc2514a2f887a140c177883f0fbe23fc02183b5145d29ee2898a79852214aa4f3c56f0a51201e15688608f1706942be47878aea201a395c51d112d1b7e0be89a286371cac4f3878706361b7c238878b14ef145c4774a75879220da4f3c31b0dbe078c4f34a47896e291a539c4b707aa153a538c4b90a910bc613b82f104e90c6e18d848b0f152986530825c94df14fc2b2498b82f609244c5873e94db0f1c4674a69838207543c1c369059d0c6e23a8787063612043c14a65850209aa4cec28104d1248628e889890e7027c40647cf855209a21dbc581048626721a5c1d1116d08d60e28234868f0f4c460431d8486203218dc3470696144c439431384fe099a150c7cf0b7d08ee4908a6883fb0edc11d82a10a2e1cac150820f055e14fc419829d027606540cb8217042a0064533852303f90a86150831b063a0c4c48288ef850e14aa199c56f07da158a150c53f055e0ccc47782a086670abc29f83f50aca131419b833314ca14140cd829c94cb14ac143836505ea0bf40578a0d88d21cca3c7c4730ded02be05787a285430abc29f801902760a840cd87e4876f08ec3c787ab041e11a43d384390376113c228833709a206740ee8736847710f428981df13ce117c4dd82870e6e144c21e853f055e141411d85010aca0edc1fa801911df085c14e48bd8f4606b438d485f8a3607a4477812304ed1f8e28887148eff077c45e45f98a1217ba2e4c7a509661eb21e1c53f100d083e10782ab0b920f0a213c3e7084d06de10782ab036e1726280829c8b8f15cc2924589837e13242fc455184921b8a0edc11903b5153626084c90031112e36d84730dcd0f0e42f82ab036e045c3f14387870e120423a87a2870f1b9423486e682a70ddc0a9837a836f083c42f82ab0fc60fc41bb833705c217240db81190db6076e23f86e4823312042468772822f0b541f88376805b0a1c144811711f623dc0168790822f10d44188513086a117c08a85730932112c26284dd01160d74183802700d5045621a8864805b0a6414985170e2e1b8c12486a50efe076c02281e9022a1e8408b819f0e2e10d4352877f14d61b144328551098a131c25f85590aae14140eb8031005a) (ReplayFast.packedGroup 6 0x2a6a016c41f0dd2017c01687ad09d207d20fbc8b503ed13a620f86e900be00b43d6850f0f5213a4445402d904e1444287850708861234016405f883e1ba4407805f0f592a5e1e383d306f2038c365405f92961e9428887970a1e1ea400586ab0a0e017c445c48d0eed203e20f8a970dd2203c413c4810f49203e28887970a1e1ea400586ab0a0e017c28887970a1e1ea42838365101e1d2a02fc10705de222c2fd805f0112209a54bc41f0ae92a56157874a9117222c4a281e90c61107e20f8a950a0e22644dd8a98952b002c4dd8a96883f2a54005850705121a4454b85110d46107c5494a9f891a1a4254ec0e307e601fc16c4a95952a2a6e4dd89471533143c2888794952f143c35442e786ca0b9a54ac00b05121a4428886a30a1e1aa428386f91527123434f46438c8618c219dc3d9067521f606d887c8f171e2c12c4a91897e114a547c3df11652a2e1f78a4495131224540c47d0ee5058e53e8a7e814705740af81630146063a537c2af053d20865178820822f0d9408b433b87c60cec0088017059a1f7a528c8d906f52936170899a94970d942824a45802e004400c801a94370b2c2284a038022075a170c2e505c2280619289ef802e006416549cf802e0064008861a936310e428249a985c2132422a499185ba0b2a3b5c3f10ed5261e2b18a6707ba22ca4c2c3e5134d260e05c80f292df163407a811e92c30b741bf4959803217d2487c3f105c20df2275c2dd01da0dfa274c4e909d610d44408865033e12a448749418086011c1ca4917848a1c4a248c3e5092123e6165837691ef231446586ce86e3140c1b8845291b70bbc46d48ef835e2752173c2b707e61594019837709960b9a2a6c3e7134d0c6e18d854c86770c6c19d420f8636083a46cc31b13dd22ee18d8a1a90a30c6c46c40118636004200bc31b002d1d9e18d87668fcf0c6c3f340198636006233ac31b10a117ee18d85fa8b1f0c6c2c742d9863619d2047c31b011d018603082d9140121c60b483928ed703b4171837e87730c6c1dc801700220c9449445c9863623443b5801112510ff61f98a7d04261ac202dc02506fd002e284805b07fa144400584eb00fa21c412d85c90e9521c606180cb10121b2a2e4c5090f5a143c3d485070f8a18e446785bf078e0ddc45f85c88017142402d87350a1e1ea400586e903c621c4283827690e3142402d879f0e6a14443cb850f0f52141c45d805b0a120ff43d6817b15260f1c288807d130a21c245fc43505c214142a08543116522ee3cf83a90df21dda446c57514050ff6284805b0a2201f4283850f0a8a0ff43d4874b0a0e14fc282843508fe1e92438c50900b6002c374873502f6143c3d481e309d6141c12d85df04fa224448b43c3855e0f0a019c37700660de2407c53f0a0a10d421d84910fc30f741f788b289230ddc1bc884712b10dae21a86c10c6e01b2101c0a9015a080a02dc4e909d60dac1e3805b09220f941f38737111a1ad2248c05b0016143c28884910e66141c292836b078e0d9408984eb0e5e272c2b9817b05de15143938a8d0752032c438405b86d6143c288800b09220d94283805b05ee1f8437382f3050e25b440783b5083a23fa3f0c36b078e002c27484eb113a1f841f283e70dd61abc446c0cb11751f86283850f00161444248805b06d611fc3f04871917e177c12d47e186ca149453b85730dca154c3a9c4350a090dae28785110016124408984eb0a0e216406187e106d61ccc36985250ea615bc39b8a2b11191d4e287873306ca142428385730e9614fc282843508fe1cc21b5c50f0016141c3a988710a1e002c288849110b2030c1b584eb0a0e149453b856f0dd612cc446c25b0fa216fa1b5c8710a1e1444005849110b20d941bb8033018613ac28389470a4a29dc2b786e50dd60b8421a836b04b61f1431c85050b7e12a425c88fd0d9e06fc1668109111a100c48d85410da921c6287800b0a22124443886e7050e251a438c50f0a22002c24888590a0e044c3f0847f10e123361568a6e90e3143c288800b09220d94283852514ee15cc37284350fee1b523f0c36500b61ccc39382ef0219016e3a987e1128e149453b805b0db51f864a38a770df21b6a3a9c8ef0dcd12463708795113a1cb21fec7ad00fa1cd43cb87a90eee12441f283fd06ed176e2ed82588df328bc177836a8a7314ec29e88b286d71ff41388462867b011423141b786d61d4a016c7a50f2e1ea43bb8a8905de07a444289450c6227dc16f884a8017002c284802d0f3e0cf427484eb036e0f1c1f3854b0d9618fc06587e0836f1444284802d0f2e0d944c387c50c721444284802d0f2e0d9419e85450b7e14e44c281b68a730d9402987770f6a17220dbc4eb04b6177c4488509005a1cd408981f304ae0a6428381b7113e046a0dbc33d0a22142401687970e6a044c0f982570532143c3d4816f0d9606dc0fac94b0f4906de1b2850713360de417280db0ad100b6246833d00161444287802d0f2a1e743ba8365129607d43d189cf0d9100b619e800b0a221be401681b70ede1e4c21a81f50d860f9c4da8865093f1f142548538836f0c6c00586f9005a0cf40f985090226095c2758507093e107c0fa86bd07ce216406180db01da096c2fa87c50c7216fc3a584b9036e1bda24fc2931375107e481852b00b7251402d831b05de2214230887108c6)))) (q (q (ReplayFast.packedGroup 6 0x35c30c87890eca1a1c374838b0e39003e007861905f603f43d642c58972153a07ec53112421e5c1ff80fd03ef274436540fd8dd214c4490879707fe07dc0b6818701921c1456680fd0bc9032634482d911a6150c06488b283ef1ba409580f5058a07da17dc00f1242186437487cf05f51866007892113ca11e437086eb0caa1b5c36e861893cb003c490848b0dba1b5c32a8ad50dc21f9c357492f855e1e1a438c177124e1f9a2d0c2a904cd048e4fe8268801f003c3a5800f05021c7437486870eca1e2409180c301c6039c06b838b8d9618c40bb838b0f5a260431f87c90bc20b0412e825b048e24ba1c5c71d01862434382853f055a2382091c00f0dd2048c07a81070f2e21c41ff87ad0a622464162c3ff0c8a19243e685a1119e0f1c1bf82c508de1e92162c2db152e1ddc1af82eb0715048e00781230f2e21c416287ac8043008410442c587fe1ba416286450f9a233c1e3837f08de1e9416d87f890e3003c14086e905f72b543658177134217942f386410f7e1e5c1ff871d08f611bc3bb87a505b60dfc2d2837b13ee0dc40cf825909de2462091c4570245003e007819988f21b52091c51d0ffa0d94179839306f20dec1da82fb06920594094400f88ae11e436e86d70caa003c09180e301ce035c35786010fce1b8428e87fd05e6066413e846b032620c43724199833209f2007c4790caa1b5c36e8457001e1abc3f386e10a3a041c1b2887107261bac1fc853113a3260407e863290e314fc43847e782ee0ffc1ce88eb0bde188c31586410c1a105c19487bd0fcd21c628e88710ffa0d9402382f306f20e4c282837b05aa0b741da82d1087e246a007c4790caa1b5c36e8ad50dd6186400786e08c330ffc1ce88eb1182188c316862b079e0f2432087c90c1a288426c880d02fa0b042fdc09f082d003e22b800f06ca11ac4ae86e483ef0ffc16241818482069c56681f702da1862037c9f3053d003e083851d05e617ec0468089030204a413e800f00dd0c0616f807b060120d607188350e951fe623987768f8306bc2bd458395ca1c6a22cc5210c4618b431285770c821f243e681ef08b21a0c3c28ac30f55116629086230aee07bc315860d0c82160c1c2838909da11642b645838ef61e6433b876f118228841e783c909b220340be8a26824f148431180fd8c82246205bc1130b0628c41b080b70f562afc36440b7807a0a1424a811315ca03f429086230c4a18ac2bb86410f9a18340f78ae1016e16a409380c30f8213bc27a894d123a0e0c26c82eb137a1de2093c5210c561834142882d11aa1fe402e812702da249c20b89e50bdd160e4e887490e16148431186250aee19043e681ef0e9a16fc4678531144202dc19683c9123a13642c14a3181c620d639d828515be20b446a827515b609e40c08137106a13e409382a305560174190896490e7050438d436186c21dd436481770a4228c431543618a42188c31585770c8218340f78ae115ae0e141c484ed06c20cfc56c856d02ee13642f78417065221ca570c76f0d8605dc0ba8ae6919323244e8c7490a42188c2bb873d13a21d0a3f3c09f133221b440640fd8a42188c2bb81ef0c56183432080130fce03f40b6808f124e02441948ae715ae2b82573c329124e19dc36189990b3e10c42b684d906212b9623b870e95c702dc1c24ae1933224623fcc69d0c2e0f1c3fc469d859e1a7256fc063030e049a56ec1e1011d2b6e46a8495011d2a6e52186ae933b267415486d49133147444c499f8a7e2a6a163c99f0b010b16298891883df0b14163875507fe0e0a0acc18102b1065e0cb81ee95b31b2417586bc95af00f401f838895ab0fcc569c53f055e21821dbc86f0c5a1f2405b85a9076d2b4612182c08a1f01042874239898e24ca0cbc27d032e0a720f7c27d053a08e40f74acf8a620ffc473c17711cd2b3612082c091330a0444c417582ea289a565c0b70b3a16aa564c2470b012b1e1cb8a60818f095406387c092470ab44914ac3918216fc07ccac3144102de05880f9016e1f02176c33f05d92b1612285ee94c3298412c4ac387920f3c555c49315552b06290862d0b46178429f8241034e17bc12e816d01860a74103821f00e20fcc0b04a3f83c628fa55fc17713f12af638282ad0e9529764e98a5c9577069c12082c102fa160436c82590f8a18e45084ab9946217b239dc0ff0e752ade382890d8482243255acab310d2023a559c51b03d609f240fc575103d2ac613581c904f521c61b6810910e20302554c82504d22aa413349978a76265a426c43d10992abe06e80f112511f8e00587e2955b0fbc551c01100322a8a555c6df1019015e06f8057030e04a22e4c3250b91002e284800a90f70b9443d4aa9806218c2553c2e503a6114a552c4c9098222ca551c0170ca52a8600880170032183a54dc2ad0ac12a661f989c294f30e0403e8a9692970f8c45948b588a6132426088b307b2220a426c1e908c514460ee884c80f7073403d803680cb015c098402d80ca00b2287c065011d00b60c38130801700b439a800b0d2e141c53c86d30a1e144402f897d0e6e252c3988925104f1234393450f8a1e1cca288c6d30a22203e24087308a23017c28385250ae610d427084e98a7e292a02fc5110e5900b6005802d00be1aac2878511050a1ea43cb81e3020e09d220fc28503eb078c13a405f850e) (ReplayFast.packedGroup 6 0x186a2fdc3dd1515160e14787ce830f07040c344e38aee279222cc2e106f90ede46187a908f61dda17fc00f0e5d07b6231845d032607b2163c1d5003509ee263899e84e71ccc0fbc4730e4d027604e85fa83c304e44b38501018106760ea81c10c01061e0ea862e805b094c12a80d0801f003c01680df850a017406f812e80bb01a402e804101d209ac0dc81cb0f0609ea097c0e9025a09ac51e804303722874165837a81bf035407f812c816f0ab429f8a9c805b003c142884f001e2784016879d0f3e003c39582f508ee1dc4034834f08d21e6a016c02d001e0a1405b8a3f0f5a14c43d4872b05ea1e5c1ff81f7050a20d407f812f07361ddc034846901bd04be3d6883501ea038c1ff8531050a04bc27e8a97119e1ffc319816d0aee04c41c4806905d61dda097c0e30d120a14097813100c619d2097c83502061a241428186816f003c4f0802d001e0edc17a819d03c209cc1ff812f00d202dc07a8458825f09cc1ff82ff10de188c2bb862b0c1a18b42f08641050a04bc07a838509ea13b412d894d018604c40b685ef09c6105a097c285025a04bc07380d702da0b1a17fc6b3157e1c7a163c86f0c56183420988d504f220b41e384fd11f109ce3cc83470d8506761db82f5001e06740f0c39d0f721e54034834f08d61e4a0cec02d076e003c0f084fd01c60de41bd83c707be0b1c020805d00d209ec17082ff01ea03fc13988c9059606ec0ce42ff816e0ffc4608798858f13f4071837905ea0a14096813101ea05540a7883311920d3c3d841e1801e0a1446a8895020607840318adc83c3225408180e3050a04c40c3c18715b900b600789e1058e16ac16382ff005a14740f0839d07fe23ac311862b0aee190430681ef15ae11ac3c286c902ee105c19485ef013e03f44cc84d512990786163802d0a3a0782163c02d0a3a0bd400782c70f521e94239877706c301a41a742c785fe00b428e82f5001e0b1c03487e7069f0b6c18142c78a3a1ee42c1851d022621bc315860d069e1a0c3c287950eea1b241ff817506c2031c163434f8a3a21bc311857703de18ac306834f07fe2b5c43884770d790d3e28e84770edd0bfe01684fd01a5037e34487a5060614441a740d381c622aa016c00f050a034c06f802d076e235417f85ab88d21ea2236c705055a267c261898685ff0bd4034828508d61e5436485ab07fe0e740bb862b0c1a105c1a6860504f20bfc07f8990876f1cac007402d801e037c14288d501c600b433a40df801e0a14179861901be003c14280d305e6186423680e307e60edc1af837888db1c74235871a876f0edc3d4846d0eed0ede01081130f7221bc311857703c20ffc1c1833f15aa0eda0f0c46b0f29034e007828511aa034c0f0889705ea1fe43d287e78f461e0433f875d0d8e1f9c3c947f980d20a14288830305be173441741e1801e0a14179861901bf037c0f045838b061c7206fc28501be0c063fc87a881bf0ffc3dc80de83c31e5c3b784770f29037e44f836081a7003c14288d510ce034c3a381e10a7e0abc434808f01c600b2069c28500d2034c288882f1242037c17a830081a703fc069812c90cf219c3d287a308ee1dca433c57501c60fcc54c837910ce0d9c2af84bf05c10ede3a586630de20edc464478f8f1e1c0a049c531048220f425d85d30c7e1f24160809302fd228e28b828904a203a44ba826b06fe0de401a836911460b3a4a8c35f0705003e4d2800e927b29842c048518d9211cc35e4619820e21422e7c5e10f92186436145cd81fe09e2007c00f06331e7c07cc48b0dc5008607182b707e6219c430400f801e03e43d480210e960a04074826913fa09ac28d8a43054a09e413b80ff03d607a4318803506fe254423283190432221a064c5e70f9a0b12010c00f01f21ba434387650f121c7401086cb07161eb4064874a87172604104c63f02b31f242f0838a81931c740bb89a10bce1efc29f86870eca1e2417d80570e0a0ab4468807f8aea261a02bc5cf0f7e174412081a70faa160412980730411008638e874b01c61ea439d8ad50f5a015c3cb83ff00421c14071873b041e18c43b582ab01922344547807e804314c43d486870eca1e240ac801d0c62000c2f286410ada134c49e4003834e0904566817d0b321734001863f1421000e00185e10b46008412e4159834e14c455d85e70f7e1f3452e825880af038c39d851b020e015c38281590c7e29e446740578d12083c55982ab00ae18c207cc48b001e1b9c07c80e701ae217c30045ab91d61e520c0c4850f4503e624580f905022484370839d0502267437585210c4a1f3436a8981153503e624586550dae1b740c086e107fe23ac311862d0c4a19043e487cd0b561bac2df80f9119d16ae24586d103021b84475862b0c1a18b43e486230aee0e7436a83ff0caa1b740898ad50d5e05dc20b84130582027c1e3859d06f216ac1af8ae28303122c00786e7030214841d3809b0db50606245800f0dce18943e686d508b6060437549e595960e124edc24702fa17ba4e8c2a50e0d18663bd86770eaa0e2a22dc51b020e09f43fe836508b61fda2e5c2ad0a7e0a7a0c0c8cf078e21620acc5cb0f92060202bc08100ae023c09b8158801f003c3cf84790dc50e2e0cc82fb958e09544ed419993c62b2416040fd86521ef4406400f801e1d2c0cc800f801e030c07480e301ce)) (q (ReplayFast.packedGroup 6 0x2ec15144118daa0a9c357419d83960672206c8d50cea018c0c5813086df0aa44e840c182f21662051c1390146289406080830a020dbc3f343fd8c1a249a06cc70501b21b2a1fbc2a503a2099a01ec03d149d0fd6398860f0a2e28521f0c36d02120e4a06cc20f01b10f2e397839b89c214fc1548a0507360a7217fc3f505fd0e6e18280bb0a2e0a0c47a88d500620654494438b84fe09a21abc27f0f9e02ec55443458aea0cd62b1853f11d10cae13f8840836f0f840db431d95660862182c28304d10bfe262856485f714fc42b42df93a60c7203cc6d9068a13da027c53102f626dc12e85950b0203342bf8247009e17942f385eb0bfe19043e688cf137a0f3c4e9849300f215b420680a081f709240d587130bfe179c25587bf0f9a26f44c68396800f001c07d409786ae025c20c83c70ad6282c2b2429b8a7e0894107851711a629bc09d85c884df10dc227422587ea07c62658564831b146c0f187f2803f026400f857c82ab115422782df126904be28085430a821162056c2db015a220206ac2db04da02b6534837a813f039c40a408b887a0bea007c00f05fd008621b8a9080270d9c4ca400f8006003c010809f01d20a2c009808b14f60bd409784fd04d202b406a8378825f15cc45340d5844a01a40c681550261022e39a87b305161cdc396853107fe239c35a8a430e41004e14580e906ca0dec1bc808b066a09a40aa83f7076a004c02e409f8006027c11280210ae5027e010800f013e1cd43d980d4813f003c384800f0042000c1b286610e6e1cd40f883a70e4e04bc35a83d302ee260431f863d0f92178430682c1013e1cc441982db10f6035c40a80e108a1027e0bb87290e46197c101846b013e1ccc20a851911b504be1b2812e83e30d941a386b5025f038c41987ae81ab197c39187290e6e1cd43968531118214841e783c90c4618b431286410f921f344a68aab0b7d0176145805d025d004e00980d4815b09ac0e58ab081170a2c074805d026100860108003001e0a6a010c003001e00841488a7b0cd209cc14880690c520c1416a808a8043000c0078735015a008439688eb0e4218b415782ad0d6a1bbc0bb832a80430d9413783a70e4e264c39081f101ae18bc1c5873108d60084399438b81c20d7621c883086571f2444d426f90ba1ad40bb85ef0e420ab44ff40ad801e1cd413787b30e4202b429f87870d6909be007873506ca217435a80ad074e1c9c4c987210a7e07c406b862f053a085c5318860843b0b0412582038b3216044ee8a6083e30d941bd82db0f5d02b60bb87350e521c8c32f8521018e17bc316862b0e4217842e0860d0a7e10c444680878832133404f8a610b3a021c2de8591026a05240a580cf0656087403b408b86ba022c05681f1040507260e4826e81c3073407042fb83be118a06ac28b01aa0db4080812d00d20e42106c24d04190a6e384872105160aa441287cf147a035431741118372072431740e1837618ba064c6d903460962001c00f00061cba02bc51510b20dec16d82f312da0e540b589c8805b0ffc1cd8410804314641af4003801e1b4c02b8021001e000c01687370e121ad4074828f02ee0f4c3908269054a1bbc12080c9058100b60018021001e1c2407087208007015c00780030cbe1c8c394873707161ad2001c057001e00b439087370a62044437780030bce053e3e68a708223198407182ab041e061c1bc837b14aa1d9c10982cb053600a4088814f0251061e10782ab0a020d9c1b482cf053a1dac109801080071ca4391865f0dde000c55d402d81c6050c02b800f022621641e387210e6e2954298854b0a8218fc3e485e1005a0aac2e1402d8e521c8c32f86ef0a661f54001802d04b9015e00786d30042003c02b84e10e1203a42c140b7855a14fc1b3829d07fa084c2b284cb0945015e0c3800f0e5a0ffc39080b70d6a05dc4d085e70bd617b42cd860d00ad034e1bf80c30bb1015e12487bf02ee1c8429f87290e46197c17d858100ae0d5c3778415055a0f1c1e583d10aca17dc25489d6816f14fc33080d315320fcc05b82af06ce159452f88df105b0cdc26741878042061c28a80e9051e25e442c855b04d1061e0078709001e061c010435f887a1fda0c3c85d0d6a05dc28a83650e42061c39881ad08de1ccc12485d9018621644cb8a62830f14fc28a836510f6061c531885901ae26c431741878a7e1bd2010c00f00420d7c41687350e6e1cb438487b30a620ffc074852111ce189435a87cd0e420a9c13681870e6220f437781bd039e18bc1b4876706f1061e39082a704da061c1b48832905b0d7c010800f0e1203a4007872d07fe1cd43d988eb0c561834390853f055209b45028111105a05dc4468412905b14fc14e81950cc2151435a8a8d1532078401a869c86bf003c1af86d289c7122436d435f801e1cd4007802106ca1c2441a80e906f60b6c24787268043003c41680210da6044c39a865f0e52219c39687b313b60d7c1ff88eb09c6188a010c00f0da620b400787350cbe1c8c394872d0f6623ac31681590e421ad4157802115821bba433c7350cbe1c8c394873707161ad40718833106b1214398483386f20dec1e382db11820e9c393482d801e1b4c007873508f2123c3998727090a249439847f9832a18ba3f3c139146e005a070c0e1051e281a3dcc1c103aa18c230cc1c103aa) (q (ReplayFast.packedGroup 6 0x1ddc11380a701a628cc138c4730f51064e4cc856c81a7034c014c0650d56000c38e800b001e024c1f2861f005204a4318827105b61ed421c8a9901fa13f4280836713ee15942298193057109c603287a502971204374412981ce2582014c0650dd2000c38e800b0d56003c04983e500521d2c30f80cf0c6219a405385c3076d033e172814a8053024c00180650e3a1e9400586ab001e1d2c06785ab08b6029c28d83e50c3e1a242e1863101ce21541bf8463005207ac138858f0251033e1f2861f0d1211a43d481d90ad209dc07381eb06fe163c294409380ca1cd4067809301a60194355824786c20a143958a3f05e9034e03287a500ca1aac1428a3f0b55024e067800300ca1c743d6800b0d56003c20587890d0e1ba412386cb01c61d2c31a85fb05b60b743d286310126034a123c00300ca1ba406787ad0a621c7435587890d0e1d940a181590c7e16fc2a589bf09520cb41e382470f4a0b6c3da861f06fe140c27e85010e96039c22986310327064c0ca888704f9091e25688ed0f8a17a4406824702e5089e4ab8107083e0bca0a5c0e706fd033e14480650d56000c38e800b001e1cd406786cb044e038c20640cf80ca1ddc144874b0d561cd43958797050a28fc3d482eb00061c743d6800b001e1e243438765019e0f1c30f814b0186039c12e86310f8a20ac31c85908297103427e8378819f233c2ed86330c7e094c12a87c90bc2170412e8a61019e16ec2c089e30af20b042d38095080204d40a5428980ca0a243bb466986ca255c4cd851d052322fc1794035806a0b2a144c06503ef123437440d3841e1c12032c0d300ca0a241488a7b0cd229dc1b0873314ee07da144c0650006034c3d989a50da60a24005800f0fa215bc40987328fa30a24005800f104e1cdc3ea881709521ccc2df87d113691fe61f2856f0a4a13f43da47e78bc226ca3d9c0d308ea269436945cd8a0215042a1853385c20dda1fac54300310a261fa871b13760a2438443f588ea1b42032c00301a614cc03285cd0e62002c00785170522181420680e707e9173600180d30a66019453d84690e66034c53d800b001e0a4428b8605081a035c073861a80cb034c03289a50e61019600180d30f6614cc24086e70b9a144c32b800b001e0a2413c8277020603fc0f481eb0c02163c04780e700c91f5632f87230e5214c41e383e70a96082435a47b388ae0e1a299c9a50e11034e00180d2867b0ab434c40d381a61a4453b869681a71a5419e86ad0d2e1f5406983ef07ba2a8c25f843710ca2a4a069c7d5093e1a9423a86a901a605dc34786990a7e14ca069c249091a1a7c44082db033e034a299c2af12260bfc299449f8a2e24fa19ec1f30d2a0cf4149849f0a2e15142e3449f8f661f543f3848d0d3e205c24f89b48fcf11d435447d589021a9a3d9c5310d421a6c32683c707ce152c104868e867b213c34b40bf867a02fa321c2ab11a614ce5298aa28247036c07686528007000c09186ab05021cd2051c0a3051f0fc41ef84aa82470a0c14786968007000c39a8123000614cc07485cd10c61b4a2e6c7310da611a453d87328b6b1d4c39b4533800611d44dd87328a5300a409841238d2e000e00181230a52037c37445298a2e2004091c84f0d55000e00185290a661eb407481228a6714a44518257000614ca294c0030d560e6c356425181e20374329400388ea000c0ecc5170b69000e3ea854503e6076400185730a52190a0ecc7d503b2200407485cd04d5076612887d508ea07cc47d87a90f6603a413581d904ed1f5623a86ab13761aa22e6c5cd0f711ece074826b0b9a1062072c0e503aa09aa3d7c51b03c609f205ac0b500791e1e38e8ab70dd107d613f81f4865704e430d419b894a066c22042758a7e0aa414e8a0504fe09d41338269104a235401880bb064109d6195827f12ca09d23b3c1c3116d0d5e3a5835714091d4e3908a050a7e0aa42d087cf053a00c405d87f88e77257c31646f98022006449443ed8a7e0fb452982ff122622ca33ac419116d190e44c89148c770abc15686b0801b0c5c00646298a361be2217c51d149508e61d4898a81fb06fc11c4089924e03f2006c08900191036142840c86af0aa41ab40c78016031a164c2c9085d15a628d85688bff146c3a9429b8a3628ba03dc2af0535016602c807a844b0adc11242ed886a114201fc03f05d917ee06d873a89570aac25545d58a7e29ba2c4c4390b110f8628e83e08117144c04543b783e60eda2e4c3e50bf5170e28d884c83b70bdc0ed45bd89161a422dac51b0f51167612a825a8b2b14fc3e482c10492091436b86cf09ce0ab4099829e8ad7010c085808e82e705cc16044e78bc21704530825b028e008c36c418d8d52063435344d784a615aa215c4d70a62091450884b90c6618fc31d86410f92166c48c82c109ce0fe40b6834d0855164650887048183175406082c08b070a34384457d913a1dd22b5c6d90afa24dc4d143e98cfa1a5a17dc2fb07b61abc36788f7048a29aa1edc53f055a267c1f484c30ac60f6c48d4567898a1bea24ec017002225621f4c3e90996159a1ddc7210a7e281414e85630ac2299c1dd849d12090bee1f682fa8a671c7c47d873689c3150c4b344cd89021d72255c7e70a82005a251c5b50239116628e86050c8507660f581e90b1e076401381308833073c0de8630882b) (ReplayFast.packedGroup 6 0x1cfc30887c90bc21b7c10140538dc2014c36140b781ee0e8c08f8053016d01ee28b807b0511047e37186cf0ade0f6a029c053023d02de29f86b10d8a02dc2b78490823f22a40d6867f0eba1e040cc40f78dfa1e44156856f07ca0cd2026c04d0e621b4c2438726809b086c05781130a2e013436d870f0482232c1448a6b0d790136089821b0a2e02bc3f1811f07460a24148817b07fe10340fb88c506021b9436e86d70d5e032c53588a904ba090c02685df0bba22443068615023a0ca420b8431011203dc16482f9095e1122180c0531152121c3634291893e1e6c24386e2851314fc1f982af0baa159414e816711be259413e41f78da2121c38c411f8f26121c37040af87360aa436987270e5a0eec1d1856f079605ec1ff824915721c4a003c0af0e6a07dc24680af0f5a1ddc3c486870eca000c3a583010702147403e82910f3e05ec1d483f50e3a0e6436580070e0a083c20c887d121d001e1d4817b07fa047c31f85bf119e274c188832d079216b416f85971162001c22d411f82f61f242c687130242047c121828887fb013402885810b3e0c4431f85e107f327544db43118b7e233c1e4831087eb072c13f84df08b10c0624680af03ee029c5198300862312f4258831083ef02bc0fb877685230d941488029072f150437a429186ca266c148839686970d2c15280f101ba2344318858907ea23820f0c3e701de0a9c3ec8a530f72078450b89670a820b82150c27f05410e6628e89f907fa0fe407a83990f5e0bca26fc0f104d506ae0d58418894f121c37441ab841e0fc4041876b0355128e3fd8aa8891b02bc23fc7a508fe1dda20cc2ab11a6294c45941ab8c62036c5124119907a06c431f81190f92178416089b7126d03ee3df81aa81b31b2c06c88d30e09036638286cb01b203ea1f5c2a70fb103ee1558a53116622dc1f58083144a1062057c0af01f611ee53b873681f702bc37580af01f50e5e2e6857881f712343bc40af815e000c26f80fb0e960e5c225c5150b8d0e5e1cb80d30e5e029c393872d159e1ad445d84730e6610d404543fd8196128c4c040fb89be02bc001874b01f625cc369872708f61cca07dc0fb12e60b1e28b836512820bcc02b87fd12da23fc05c83b50a86266c019850508720b2a07dc9730896034c07d82c681a7034c2538770858f0b1c1fe84a781a60e7c3b743fd87fa129c2d3870e894f15f442843fd828615a2163c7710e2e0b1c069857d0ad108262a182e081f7112c005820907fa14c42d7817b01f60ffc206842b0e9e1dd4485864b1231013e40e804e81f7002c298876f0eaa19dc25380fb009d16be3b8847b0f39082600583fd028608242d78acf13021b842e7863e8b5f19ec3b886e300a606622d3c47b0e3515f614182a08ad3241c2b48acf13021b843b787150c7e014c4b784228ad31c5c371828308460fdc07a86ff0482241c16088b10bce014c3e6877113021af226fc0af09be169c3a584350c6e204c2898a77011615f4053408b8a26022c479862f0a8215a22d3c4df14ee09ca2bfc3650a2a25b44e6890289bf1d2c05780030226137c12b857f052626ec2944591895a1bba2bfc5170a5210d4409857d014e02fa2bec3650a0a15042e6841d067502fe21a8517017d15e61b288850dea2932294c5290fca1b9a294c47308ea1b6a26fc4df0a5215b653b87088ad30da4282452994ee0a344dd827289bf137c41386d28a4f1b4c23a873289bf23ec26f86d08a2315042a185cd07c603aa26fc48d0e1d0e5e2b98526858f1c5c3628283054e1f4c47a89f1058d06ae4db8397018a23920ccc16f019622a445781210356066215cc2b906f112ee0768160895b10043a544a7875205ec02985df0f8a22442f489f5023e15fc144c0c50079046641e82430c7e29242c040af82320a2439886e5050e28fc05742898512125623f872687fb14c448e877d0c9205ec1fe445b8bee203436c857b00a20314457428982320a22114c9550b021b64114442b87fe08e20ccc5b30db217a40cc4401830e100220fc0db01da006a206c03b0b5e2b5a200c20f06e10ede019820486e30f9c40482b986ee00cc06d82ca85430a9c452428988fe1b6c113c4690af908263aa8acf0eb103f625982a10fd5034e1d483a30f2102f625d894280530f644a540038052067c03286ab00061c74005800f0d1202f406983e50c3e04a431880fd0dd2027c3d282270e6903f638e8627034e0b6c07e870481a702f4014819f00ca1aac34480d30dd201a404f87a508d21ea44228734813f0b6c418809f12a5034e05e8029033e019435580030e3a002c00786890c4e069c10482db0e0a033c40a88b4817b019415c86e901a61aac001871d0016003c05e83e5076e1ddc39a82850c0a11cc0ec40bd8e960a24069800300ca1c743d685710052067c355800b001e1cd41428a3f0f5210ac382882b076e0f641f18aa511660dc421b8541042621ec25382a30c62137c05e8494876f033c30f86308413000c032871d0f5a002c355800f0f121a1c3b283c707ce233c10486ca8573019444540d380ca000c01487a50c4e1ba435584690f52278439a40938a7e248a014c0650e6a019435580030e3a002c007809307ca187c014828501a604a40348631044e14443d2422780ca1aac001871d0016003c1f2861f02520a1423485690f51034e01480650d56))))) (q (q (q (ReplayFast.packedGroup 6 0x149417a830303f628e20bac0730ae6000c089817504ae14b42928517052505d600380730ae603ec29685250a2e28e412f870881f7000c0ba81b714ee03ec39b41b782ea01cc2b9852d14ee160a0bac07300ff15cc409838680e7001c03987f900e615bc409807f14ee02fa03fc0730ade204c001807f0e960ab415782fb02a323dc1248a6b0d8e11a43644073836e01fc0058531000e054409f86330c82247431f85e10f9201cc53b80030cbe1c8c0ba86ef038e26a44188503086e1ed41ec890482a305440dbc47b00e505460398a77000601fc07dc0fb0e95047e298891d0f02014432240fb8e621ca432f8723027a046435a82ab0ddd01ce003807300fe095c07d86eb023e0f9c3da88170a0620c40a8822f057505461f387b509fa1a340a8411f800e095c15e811f08ea1eaa0a8c2db07ce18d43da85cd01da054406d8503054624a40ca883081f71d2c003807f000601cc16d813f0c7e002c29886330c82247407d86d70caa17042f087c902ea1b3c15586af02de032c160825d04b6092c12a84d70b02166401184e70b720eca0bac2570436091415e82c107ce24dc3da89b70a06067c41840fb8f92000c07d87eb0e9605d448580390cb2100432841758cd61ae420086f2827f16fc46784a9078e205a07dc257043628440d382bd0c7e1f9c31a407380fe01cc001874b01f61b7432a86d70dca04f435782ab02321b3a09ec5310b6e18fc2f087c902de087207dc4cd090219fc3c0890b0c7e16fc50884b70e0203dc15586c681ef26b43f589bf0bce03ec2fb407f800e01fc2b7881301ee1c6c3fc84690e3103de0cc807f80fe15b4003807f01a604f41f380f70f6a205c15d8503045e20c209ec6d1000e0af408f84750e35047e16d8881045e212a07bc51105b60f9c31a87b501da054406d85030c4220c40ca82a281a715b4050c71909021b4203fc00700fe0b6c050825f04ca270429540a19472254c130852a80ff1d2c153807f11f61ad203fc2a5000605bc03f836f0e0203f43678a770ddd01fe12282c10bce1f3403f828d14ee16d441e873080ff091416085e70f9a2844039c7a709021baa028c7cd0b6d013615382a50d61001e3a5804d00e6000c089800700a20284069873506ca14743fb853f053a129403f40d38a7e0d941f288050aca0ddc019833712b627dc201813f036e03ca050c74b009a0284003853f00a20d943bb87350bfe09c2050c04d00e61c740018007055e1b2c1568705016e1e92039c04d00e603dc02680730142000c02880070226034c3a583650a7e21843f083970a3a0a5c3fd87b904cd02860038051070201343448003022601cc03e83e5076e0ddc0508913011610e4170842f080619b43f8839081430134039800700a20e0403e83e506ee256c19b89110ac901ce0cc800680a31d2c026877700061e5c1d180070a8a14fc08f879f00a221841e387e11506000c0bd83ff082618442e087c911a20a7c382813302920b0406582410e3a03dc3744051809a047c3cf800302f624540ed87770f2e029c3c486870eca001c15482ad055e1c7438286cb01961cd43c38a330f520e8c1ff805105d6032c0bd813d04ba06bc0d1822880a305ec028824306a601cc0ba80a10c1504f61ff85d70bbe15dc320860d07060224276886c823f013400381db03ee0f940498705023e1c743cb87770f121a1c3b2800307da04f436541f7809a047c38e8003000e0abc36582ad0e0a1e5c3bb87890d0e1d9409ec0cb02de0e8c1228a6b0582165c0d185ed045201441aa411f809a001c29f81db0eee000c3cb83a305520f9404985650e0a27dc122813d0f7216841f5826d0d96030c0b782c1023e17a44b586e883b7013423f419985521d2a0b4c27f094503de07b84a2823f013407bc27f0e69034e02687a5094e1dda05fca0d0e61022e280853b0a7a14ca029c57712a10136003800302261d2c0268053011614544be836501a6272c17984350fed022e53b80a704e610d431b808a80a7000c003874b009a044c05f851500a6034c14989e713760bcc4e540d386ca145429f87f7086a0bcc16383e50af102fe00180070e9602fc36987270e5a034c215872e81a7000c003874b017e15bc4098526817f013405380bf0a5102be065890c809b01340578947050e125439840b7848a06c453540af809a02bc3b982270e4d02be02680af016e14fc2a2811301ee0abc4b3833300f6034c39887290e46197c396872f03fa05ec1ff862f0e7e007430887c90bc21b7c26b878a81ef013405780b702d203dc29f83e51032158c14382ad0e5a1ad437783a302de047a0b4c04d015e02dc2b780f782d2241c0698113023e03dc28b819881ef1cc439487230cbe1cb439783ff01ed066629f8287113a09e40b3829f055a1e3a08fc2450582165c2f485b3023d05a635a889d10a1047e0658a6b024204740d881a300a21d743c089550f2502de3848287147e21ca057c545051a0e6c2da404d8226013428a805303b61b6c3878773035a02dc1b289410a7e0fcc17382af057215944cd87f7087e20b2029c39b140a014c33087f10ade05a41b2839080a70e6c15483ba809b044c057804d00a61b6c38787730e4e06b403d80b78d7a092453540538fc614fc08981f700a60abc199807b0e5e1b4c215872c80a702dc1d4817b00a60ffc20682390dca1b7436b86af01ef) (ReplayFast.packedGroup 6 0x10e419c83b880d7017c035844a80eb05ec0fb406b800e009402f8a770006044c2bf806785de02fa02fc007004a019c28988130a5601d402f82db1102212c0fc85570d820da43da405f80be1cc402f800700ce144c03a800100d61cbc391865f0e52009445c87090e5a151400187210ebe01ec35a8a8d12ce07f4275862e80f70ffc1cf817b012e092c10180a10bbe1354306808880eb019c00380250a2622e402f80030e6e1cb4298807b0e5e01d40bd839f07fe0b6c44087ff01c20f1c3b1407b804a019c28980071172017c384852b102628ac2df863f0bc201ec39882db110226d40fd8421060d01ee01280670a2622e402f87090e46197c3948003027a1ad4391865f0e52198400181190b21019e003802500020bd403d806b00fe0b6c1a782fd00ce0cc4504881681430ffc10185d70bbe1904306894d0a6e022203dc00705ea017c00180a100f61cbc0bd87370e5a01d41cf83ff05b604fc17e863d069a24aa03ac72f0e6e198439687090e52197c391873102f60e7c1ff853102322b3c3ff87210dde01d435a407b80be01ea050c00705ea009403f82db069e0bf405084fd14721ed40fd84210a59028616d85250a5610840fd881b0f6901fe02f80be80f70094000828d0ff60444133405f94ee0092013c439155d009601380030226017c0508007004e000c089807f00be272c177851506ca2504012807b128e240c4d3805704c6155c06e815480f7000c03f8007004e017c08989cb05de0d94054405f804e001c03f805f0c5226ea02fc02706ca1454003807f004a000c089805f1206269c02b88fb07de0f741f985530dea236202fc025004e0d9428a80010e9614fc3fb819b0539009e001811300be01ec14989bb000e000c089807b0da60bd4013873108de1cca03dc02501aa1d2c29f800701a60004001811300f602bc372407b80be0354368807f0dc61b841ff8003073e05ec012800701a6115c36b86550dba1f8c00082f702261d2c29f807b053a1abc10380cb012e092c2c0803f0b2a180c30883fb07060ca420b808909da13c44d584e5092d025e065817b0e26179c2f485eb0bda1efc2d9859b0c1a080c04b812081ab001c06980250002000c089874b0a7e0354057c2db110202bc42540d58006001c03f805f004a034c089874b00f60354483824901f60e7c240875d0f021c6436380cb14d61fac2cb81a10bd216cc11d40fb8e2a1e4c36181ad0196176206ac5510e2e1b14535819f035a22043cd40d3804a145c000800302261d2c29f829f02ce065a054c07f004a000400380030ea60f2c390875f07760a74291819b0fed01fe0128001000e01ae1f289770a0214ec29e805b80660ddc16a8a00804b0094225806a804b001c0358003022601fc01283870a2a0d944a0881305de20fc02d857f0b8604244c8402586ca251c48182db134e1534149837b083a10841f08307004a03ca03fc00700d6000c089807f05de23ec2bf407f800e000403583870a2a0d944a089471206269c06a841d0676098c52c407389b20222035c0030226001c039807f004e101c2e3402785b60c0c17e80a900d6009c012895280ff01cc03f4075841e0f1c0c382b880e7000c02f8007022601cc14989bb05ea0e1c16d805b0a5901ce03986eb000e000c089805f0a2e000424087a705b6149402d80d305e901ce28b800700be0004039807505b6034e425800711020b6c00181130e96237c05785cd08ca150c1f183e711b102be46f829f053a059c0ca822b063901d6001805f0fc6034c03a86dd0caa1b5c372813d0d5e195c36b86550dba000c08c84ad0d9d01d600184cd0902047c33f8681121618fc2df8a11096e1c0407b84ad0d8d01ce003800302260bd41c382db0a4a016e18182fd015201ac210805a80bf001c00080030226017c0398513137601d4440843504c607b402380ac811b140c21e83b680eb000c089800100be203c36940738006044c003800105ea0e1c16d830305fa010405480d501e201aa02fc51711ea0a0c18289bb04ee24040468909084500060038003022601cc07d80010a2a017c53b88b9120615542ac855b102e21644cd836513960b74177874b055e03cc00a80bb0a0a110425282a280bf001c00080fb0006044c114805f00ea0286149894680eb03ec000851500e61d2c1b280070fee0a6c1c3405f815e240a000c0fb00e6001c17b8003014207cc0a8805f04521c240db872f02f61cb41cf83ff0e9610343988729055a0abc37786b50362032c4548a6b04ba02642ef80550b32162c306800100ea16e43de8135028d06de05781b682a329dc050c0fb000e000c08980a1015e1494296851712fe28e2057c5590ab6205a050c0fb014208a4384822f0da6000c3a5817b055a0abc37780af0d69028607d80030a2e089c11780a102a21b943a582ad055e1b3c05b86ae82a3000c0a8874b02f60ab415788f704720e7c1248a6b043a18ea0a8c0030e960ab4157815084731bf405786c28143089c050422f81f601cc00186e30f361c5c0d6855114d61d2c15786c48453066407d4227873603ea0fbc0cb07a62604405863f0bce17842e082c103ee080a10ec3ff121a2b3406185e50bce17b43df860d04b2104c27784f5078e215411e41f7812a208a0edc9810196235a0bac6b905561bca07dc073000e15cc07d890302ea06de40982db0a5a)) (q (ReplayFast.packedGroup 6 0x5a600186a50d361934350870d10de1a64315860d0c5a17042f0869f0a12147c0bb80c7068e17bc21886ad010e0f1c0cd869302d2090c49e419b8a7e201a0ccc51b1041063600183d907c62a8c0c6819788fa1a9a0c6c4570006110c244869f04021a5c24c818c82d31ab454f82f702d21a540d886a70d3214fc34b81970d5228cc2ff87af071a029a0cbc00108ee1aaa0b4c6ad153e067c0b485a10d3105a613f869682cf0f7455640018a3e00020afc17705810556154869882a32864229414b84fe218a028c0510c4902ce31287cd0c5a178435286a10d3619344f586930d3202cc277886b14460f4c36c868f003a083c05186528167193434d86250f9a188c31685e10d42096412d81b3034a14c451185490af61114059413f862e0c8c267413d8a7e158a09ac3e506ed028e06d80a2823f0eac1a3411983aa0704167411187561aa2087c74507561a6207ec8810382075416640d58eae1e5c06a86aa81f7045c1b28397134e0f7c04b40b3816613da014c029035e26da051c2ab014500de1ef8a40805f0aac0408037005e084c11840f7898209ba06cc1c711760b4450d40d5873e1e7a069c3f107be2912014c6d904b6031401440c983662762060c31b08a502fe1de8408817b09e43d78298816f1d2434282d90e0502be0e18312815303d43d7406784da019c1344097864a025a050c179049617ba04bc0170df101f64e982df018101ee1e0881080ef160449b8ad080eb0cbc03b406f82be020c037406b944a020c255405f841e186a027c1af04b900a6064857a800f11f4001c0010e6a00940008007009e00a4001870500d6017c1f78539103d01ae0008025157a000e0008007004a013c001805f07ba1f844fb8200800700040038025009e000c4d387e10aba0802001c00100d61c740018007004a013c014879f0f2e0e7c1ff874b055e1b2c065817b05b6091448b8a6b0bd217b40cf85b30c1a2204090841705ea283a035c0010006001c012804f00521e7c0bd806b02d21ba412082c10bda183402f83c707de1f8404485390f2e01f428e86f480bf00040038025009e00a4488886080530b6c1f280290f6a0d9c4fb844c809f000402786cb00be009456a874a80bf000402786cb0d12017c256870480bf0094003800100be15140278a830f4a1b2c03a871d00f6159425480030d12044c12281b108d21ea40ec874b10d2025c0b680a106d20d9c1b2810f08122ad41ad842681430d7c1b84097858217642f380c30f7e184c31a825905a613cc224407b952a009203ac001004a013c36587a5056a01d2027c0010f4a013c03d871d0e96009429f8001000615d405b846c81130e7c3f7407f8a3a1fda03dc00100d601d60b4814a80d70664012404f800e0004012805f07ca000c0a187a50226013c38e80b70e0a1d2c15688cd0986132c4598367002600cc07980bb053d013e000804f0f49017e1f2850110ee14e202bc53f05521592027c0250002000c02f89fd06ae1d2c38286e90a7e091425a81a90fd60a742f382070ba20882012c0010e6a01d4000800700ae0b6c3d68003004a1e7c0bd85310e9601ac36581ab0e0a013c374807b073e0ffc3ff83c70f6a025c1bf407b8f2e01f428e89a7022e0e5c547404f80021c74003805705b6000c012879f02f6013c486807d0be101ae3a5800100ea1c740018025000e015c16d87ad0f3e05ec1e981db01962604035819f101618fc3cb807d0bce17842e0851d134e1154418808902920e5c19c84ff08721c1409983b9045a0a8a027c00300021eb4012879f0e3a01ac005817b0f121a1c3b28acd034e013a03ac0030002001c3448057004e1ba43d680250f3e1d2c1a58705048201ec389405780021e9400080030eca1a1c3c487ad00ae1c7408c8705004a1e7c03a874b03561b2a02bc00100ae1cd2033c1c3052d015e00080570e0a1eb4001874b03560a9403386ca80af000400187ad004a1e7c29880bd00ad01ae1cf8ace804b0004012807f0e3900960038001004a00a416d806b01421c1437481c7116900a6281843700521ed2050c0010d1201ac38284ad0d961eb43c486870eca000c485863f0b7e233c19680f680d70004003802505b61e243438765000601ac31f87c90bc2242c37480890d960f9c31a87b5012f21f428188288113000c00087890d0e1d940b780cb0582097412188ee80ff1d2c00087ad004a001c344800300be078438286cb02de009c3748241058201ee2f387cd0972153c1e387b50a060da43dc883080d7000450887ac804f0b6c0e5845112a613ec27f8026804b000400187650d0e1e243d287ad004a1c7408c87050e9606ac00080030eca1a1c3c4813d0d950096000873500021e943a58001004a1c143d68003054a0364033c16901fa1ba202fc00700021d2c15288d10052017c47085010a860ddc16a88b280bf1a241db84fd0a020da45578674804b000439a80010f5a20f431f87c90a62000c3a5802500af1ba433e85aa804b090452d82c100e205b40b786cb01de0f9c15381608003001c0018113004a017c28a88b906ca29dc481800112fa272c1778067134e015c1f783dd07e6155c10088d880cf000c0038113004a017c53b800112fa019c4e5400180be0d94003806b05b60dec06189a7004a29dc28a88b900021cdc384813f0c7e178412e874b033e0e5c418845509fe) (q (ReplayFast.packedGroup 6 0x14bc3818749016e062405d40fb80da00b431287cd0e3618b42f0825b09de16dc3d180918a8a052a016c0010f5200b403682950e361aa4015879d001614843d888c7074a1e542a680fb0e9100b600087a90f6200043d4802d0121052e00087a9012301b438d802b0f3a1eac04886a88183032c223825c805b1d24015879d07ca00b4381809300f900b629f802d0c5a1f24354821b048a0b04399816f0d920abc2ea87e911be0a744b282f0805b01b438d80010f52002c29086a900021ea40ec87b0805700b401586c90182000a015c14b0f560fcc015414b80560f1c00183ab118100ae0158002805b00b4354402b80561ec2073c2b70fd103061d58180805700ac16d88c681770aac0a5402b86fe1d2401686a900561c0c036871b00021ea402fc3ab001605ec562402d881601b40d9871a805700ac05d806d00be03cc01681f70f5100b602f86c900da1c6c005802b017603cc07387ab07a6186c06186851016181c0ae87a3037e030421c85cd0f6a14143ba802d0f950576036871b088612cc2a7863f0bc2097445e81fa81cf086c1568169066900ae02f86c901ce00c401586a902ba1eac46683630996273c1b38032830301b40ed871a82bb01b438d89ed000502ee02f86c901ae1aa405d87ab023e000a05dc0bb0b95017e07680db00bd052e107815d044e0caa03cc00b00f1044606180e704ba20543e2844d0c7222b200fc25b04a60974005817b0242007c2f7406d8e6600043d4806d01ba0da403e814b12ba230a03ec001043a1ea2036c0010f521a1403e80f101d2186c088827f0372077403680270439044600087a900fa03c430d86e7039e060421c8831118503061b38373018101f600087a900fa1aa4140826b01be06aa03ec0010f5204443ce807d0f5620143ca83a5045218b43e481bd0d920ad4136838b035508a6000886f0f5106f60b78749055209b41c581bd0dce2b34381407d80021ea403e83ad074a1dd43ca836506f60b6c10e407d80021ea43c287610d0621bc31686250f921f343a482290d9223044df85bf065a01f438181bd116d08a600087a907d60a840d5c61903021b9a088c0010f52102c2848111001e1aa411487ab023e1b243a483eb05421b9c0e7840b014606ac381422984521b9c000848b0f5108a613f822901e2037430d81b90b421d22114c27f0f9e1d220e7c4850c321e8a0dec1cf037a186a113c08109750446284879d001e044210ec47d0f4508263a481fd022a140427f844d06721ed446341fd8a8615044e741fb8dce20ac39941698ade003a010c377126600841b3816883f30c6c49940c18a060da406082ce83ef1a14463848b0dce1ec40e3809e83c307640edc7850ec21a0c0e141d987560e941d6879d0f2a26143ba41c382de032c005886f127217bc31682530bc2163412e801f0241024600582570f0a1d8434180910d9205bc3a4873301f621bc46085ef0c4a0f541e687cd135d03ee08983a5075a1e543ba851d06ca269c16d839707c60f64528409187ce1ccc3a48091074a0eb42e687950eea147407d40918e920f9c0a1840b0f0a1d8443788c10c4a1f342df84a9065a02440cf8a11135a1c0c1eb88d3075e0b8422a409190de18b42f0874900161e143b08683136e09742c08937018602442f7812f048602da0dbc00b019605bc1018121013217ba064c5e1014203142c080c9136d06ce005800e818b03142ce41ad80162214007410186da04041ca413b827601ba0ccc00310de02f623880bd0d5105ce4d689bf14e620344d78172832f0b7416a89ee831b027c1b0863703760b320b4c4c502a902361f28847085a0d641bb899b01190596281843f00b5055619280190022005c16582cf06ed04562a0820881ab150428240bf841e1a4a05ec03f017a0f9434b8003017e1a7c08a848301161a9a05fc3e5017d02f601f86a10d3619343568531017a1a5406a83c707ce152c347863f02b2063434841158d3e1c9424183650bfe1a9a06ac00300a2000c05fc5bd0c9e02a40cb40bd80061a5c33e85bc8163146452540a9886a22043da863703761e0a046c42502ca02fa028c4890d3d00fe34b808d000605a435285090a3e00fc0f1819908c21a8c06a84d311d60ffc31185770c82253427680a9070900fe28d808d000605a428f8691007e03543ef836511fe0ed44d384850d4d00fe28d808d0006014434a816905ee1a9422b85090d421a6c326886f0c4618b42bb87c90bc2056434789b90b0200fc2d488e5018602c405e86a306ca23fc3ef885b076a1ab44da80b30d4d02f61ff8388811b000c02881690d4a142428f82e905de1a8c06a88eb07fe188c2bb838901ea1a5c28d80bc80a305a4001851f0c9e014406a851906ca0bbc41f87df02d60d241df83b5011a1412028c11500a20554356405182d2000c2848050822b05a40018509035a1ab4028c5310a4218943e680510a921a9c2548114835b1a94001886f0c56183434c81ad078e0fcc0b3868f087605dc20983ff0d46146427441ad8006147c43081a18a7e1a620b4c1690d2a068434f41ab800606a628481a78a42069631287cd14210686001848f07d21a420b4c0030e1a05a434781a1078e0fcc46086ac8343000c386886f0d3205a434786250f9a14240d080b30d4e284434980a3041e194c09182e506fd0686001851f0d3205a43478ad30d59) (ReplayFast.packedGroup 6 0x6c1d581430de605d4025c20f0146234c529804b012a0042069c01b075605ec00585210c561834493862d0b1a00ec31287cd0bde230453a85be81830304005800f003618b431287c90f9a260435c87cd0b7e006c34783ab11820f2435f87130ca220da060c01b0016003c29083ab0331025610780a30ed604ca048c2db0129006e000879f003603e2032c2c1119e05b41e38226809303240b4810c8037006c024851f00c901263cf801b0d4a0124005850b0a1a1c5c3c8872f020e07d2024c275003700043cf828d0092035c0e3811301ae1d1410782ab0146107c00d808105ca0244069837e8123084c2608232809300043cf84710e5e069c38b86c500021e7c06b877d0eb219ec07d874503d2044402481c5038e006c3cd810901221e42024c0fb034e1c5c005890700021e7c08980d701ea030402481ff047e093c12685ef0ad61d5a060c6c5034e1c5c0658273120e1f7408d84ef0b621efc3e685490952030411d879a834f1cbc06b827f12c61d1206bc0d70e2e00043cf872f091611c411786e281af06cc00186ff01ae03e4386875704e6069c25c847d050e1e6a0d3c36508fa1e6c16d837b018609740cf84710379035e13986ff013f002c0d3403985b601a404f83610376073401c814706ca035c1bd428784e6002c3e287bf0c7218942a784710a420f1c14342918082141207ec0fd01ba02b2080c1690201039614080e4851b11f43cd428988e208ea143c0210e19016e2e4805a850712fc100427d829609e605d850484e70004139831884ef0abc3f4427380021e843a282730f3e15d413b847d0f36122425f87710b92008213bc53f0abe172423e879b091208043b84275801e1a92139c4710f3d09c6142822c8207040c0474111817609f2015c02b022100860158020823300ac08c41978056065a01ac02b00690636015818c81b300ac06c40278056009a137c02b0df1099601582b8813f00ac04f426380560eda0c3c02b030d02b601580ac84c300ac50f425f80561a72124c02b155d09060158a1c847b00ac165420580560b420b1c02b063d051e015882e826b00ac167413380560c5208ec02b05b102560158814811f00ac047407d832a01f2044c0cb12f501fe01580750ca60c5418f832101520904007407580560c5418f8321022601d432d8001116604d403f4075800601d403fc04b10dd01d601580750c42044c16785f305960eb41d2875b040a0dec2fa89c7078e030c30b853102de152c31f87c90b1a17041608149029a025405a882f0092046a03ac07f00ea000a03fc00304ae044c11e875a80eb002c290804b805609240b1862b0c1a18b416782d1062a0c7c190804b00ea1a742e4817b01121874332807f0c5d01d601585c1062a0c7c19080c301de185c0b781490cca04cc502404b8056058c2e0858d0f920c542f985e3063e0c841e3869d018603bc30b816f05820474090866501ea0264502862f04ea166409986010b26051c566804b00e9092632d802b0492188431287cd0c5a1f242f985e3058623041e3869d01de05cc30b4249805618943e6862d0bc20b4416585bf095223041e3869d018609740cf845308fa183a120c40b0b9205520b1c621022604d42f985e30586070c0158545059e0c8430b8163057108f601582cb059e0dc4079837a826b00ac16582cf026a1d6a054c509000500860548020847723f4010403f807e0082058c0b1004103f607e802084731ebc0104231945200820fac1f5004108be33e8020845b28fc010422b94660082056c0ad004108a6176802083db07b4010409b81360082110cab3004108764cb802084131fcc01041fd8bfe00820fdc5c300410186030802083ef217c01041eb86d600820f4c77f0041079e43a802083c725c401041e18d8200820efc8f300410776425802083b7251401041d985ae00820e7c87f004106f64408020837320fc01041b783ce00820d5c1eb004106560ef8020830307a4010416985de00820aec4db0041052e21e802081f7078c01040c98a32008205dc51b004102de233802080fb1184010407b88be0082036c4630041011e22e8020808b115c3d8404388760082020c435004100e622b82f4805b115c179402b8cc20114021827d0cc2147433c85170d1200b446a851b0042141c01c827f005500e634483a50cba21bc3168047008219ac339803908ee19c41a780c90d0100b646a85170d12146c010864f050a00ae23c865680431d24001802b0f3a008424587b1118e1b9c2a6802d05ea0d82010c02100da01ec03e82bc80f7000c28f807d0e0602ec016802b0f3a008434287b1041202dc14e829f0c3e085403d858f0ae210a205dc0210f5600b4015879d0d0a0f1c1f181fd00060a7410384b9048a0b1431f85a30442067c3d8809f118d02de01680cf0c3e186a03ec00303ee00b2010c0030f6201f4015879d07ca00b430f87490a7e033c30d8439016e0b6c010819510ca156414e40b7918e000a046c0c713c61f04530407d80061d2429f80070f46231c015879d0f8e12fc1f2808d0f6a0d9c4e7402d8e9201f405b86c9005a1eac015879d07ca0abc29f82ff1226294c4e740b7805a1eac03680010f521aa438d81e100f9024600583a50a4218b42f0858d036d00b6036871b0d5200ac3ce802d0c5a18942f087cd01f6030c06586c907ce02443d185b713d6)))) (q (q (ReplayFast.packedGroup 6 0x80e001847103f90166076805883ff1b3c029c07704e101362358002804f1bb401386f704061c1c029869304121bc400183ad0d9e07fc43786250f9a18b43e486f30cb205cc0264209804e1bdc247800280a7080c38380270dee000c376828101d2248437e83a104d6014c380822111820f1c30f4203840614fc37842038dda080c104836909fa09fc120826b0c0a0922101c003004e1bdc23b8202844307044a4402780061bb410480270431087605d80d483ff09fc41281ff0715086623e87008413000c24586ce840702ec10183ef07ba087437d420384fa02ec1bc80330bfa087405c86f10442086420a416b87e609920a9c1690372054c3ef40d5808603520a9c16b02a507fe3fd80f10bf907ee25f856683eb0f7444141df8066260c1bc40b7814e02da0ecc47d0e3905060e6824702a20e04053814104550736000871d08fa1c620a8c72b0006001c3c98247014e11c4115410f821e097a03dc4dd00f5043e0e682e502a104260878109011d04d61b4813483af090c07e41c38296065404441238166187a05fc6990d1e02fc091407d808218dc03e81628367247c2b1409d87fe0272099c0dd01e204ca0d3c27b0126247c05940c18182023a0cdc48b0005022e05d808a83330d9c07c87b480b703241b2805a801f003c0e1408d801e023200fc00f003d064e007819282e7003c0b940b5801e02d20c7c00f126d062e00782028313003c16f4159801e05620c3c00f13c505fe007817e830b003c4064183801e0f5a0bac00f0b31045e00785f681fb003c2c040c7801e20da02ac00f00a902b611580fb0e82029a045c0fb041100c629e853b09fe0b84056803107de022a018c53b0a7a0b840188017003201fa018c53d0a761404018801107de0df2056c45301471314043c0170032004403f40618032280a012c3bd06a1003e0128509001e11f43c0400f801e1e3403083410686021c03b876d00820b6c22684a90a62288432286470f9a1fd42a38893078e0f4c35089c30d7d02161b28a2c80cb03f416d81bd015a0c0c17e81cb03aa03a451a4061861a0c2c18480850002021c03b87890eda122c23e86dd1276008402081bd10ca18dc06b80f9037601942f9849b06d207f4394405d8082219202dc169071d006e00d80ab022d0096012800f800611c400740538906000a007c00f010e1db2007c053001e1c42029c0a302ea1dec02d8003015a1e0402986a1002601741bd821d032d01761b4805d018d014e2848341067e0e94030886f0166188c029837880b705d43bd80030a120d0419f80f101ba03a403f86a102960e94030886f00b6188c029850482eb05a41b283950fbe05ac0c186a102ea03c406e804903f601d20bac01302ea0de20c1c0e910b2004c0bac1530165055e205818e82a7102c1a4401b8852006a08bc4250035043e0c5801a821b060c00d4109830a006a083c403003503e61ec801a81eb101400d40d787c6006a069c3e7003503060c4801a81670f9400d400f810e1db403b800f0f02010406080b2801f00043c4800f018f121436e40c1897e2192059c00f010e1db403b8257008202640de82db10ca01942d284c70a7a0d9c01881d704fa1ca204cc4c503b1019600c8017002217ca030c0650756161c304400f80c20004007878880c301dc043876d00021e241a0833f0016026443786230aee190448e87290a5e13b405d80fb07061dec0b4808903b622140fd80430be60184137409980ee021c3b680010f12026435083a50ef60f94064816906ca20143fe8033009202e40fd85f2813301dc04c80a381761ca204cc0870eda0f94094861f0be61ca4142860480b7140429d853d00b50226064816900d9021e00084890f1101e60e3823a80ef11c40014065875605ec493403f808e077c24c81dc807b083c0c38264801f003c00d803f075605ec00585210c561834493862d0b1a178431185770bde031403286b903de022406583810242026401e40658036002c01f83ab0a4218b4032817b0b1a00ec315860d124e003c03b851f03861adc02586b10c76066c4688a7c8097002c0bd83ab0a4218b43e4862b0c1a249c2c6803b009501de36687690385003e00d803f075605ec00585210c561834493862d0b1a00ec3e48065010e1da4007804b80f201da007c065010e002c007803f0036002c1d585210e9a1c1c155804a812b03b428089f307e20b8c1be4087803600fc02f83f30a3e021c15b8344810f147c56a86f080f3002c0bd83ab0bde090c290862b0c1a249c316858d0076178400f80cd07f100fe032800b001e147c35686990a7e00fc497868e807f002c007801b0d36193435080950a421a64315860d0c5a17042f087c90c46190403286ad007e147c0bb8431018e057c04383c707a2066c3498243101a16044cc84d9086629844a681af00f10256005800f00ca1ab400d87b70e1a02544d3828302cd0256051803e80cb002c00780c1012a00fc03280d3014711ac353406581ae1a4c0058521118218b431280b3078e1f243e686a70d3216fc155820f014612a4091825f025e01940e9811d047e1f5a06bc03f0d42193434d801b001611ac353824501a6148446085ef0c4a0f241e7817d0f9a274c40640d380361edc386836505b6269c08b815306f60f7c0ab81231546295c08740958036002c00783ab0a420304069873900be) (q (ReplayFast.packedGroup 6 0x1c9401681e101f2127454483650e4e14741cb873c805b044c3a881130e4a0d941bb81e1010a147401689b1022a1cf2016c1130e4a14740f08365075600cc13182650bea077c1f087fd020e00b424e821d0e7907861d581130e4a0d9454080d71111074e0e9825a817b1ed44d380bd0a060da4137861c83a7030c065810310b100fe0648169007d06c61d283ad0756044c3a3873d0e86066416d89a7078e02cc06980d70e9a0054008816f086e113425481b9048a253a0c6c48b08fa11c437281e90e8d062629083a508fa1e4a0bfc0010e3905ce0b9820c81df03bc00a412d849e09ca07fc18d01fe11f4372847100c903fe36986db0daa0aa4375817d0822120c37281890d2203a414080e502fe03fc09641898db6195436b83ad02de1424460886f0bde0f341ea86250f9a06220d3c36512b902f616d81990179063600086e882ff0674135414f878e0f4c1bf80e381c600520a5c13504c900be076802e8263070c008412b85b620e40c641118016214a084c22b01f6010405d81fd0c6e0782081c0d30029018e08481310256018c08140f18196005206ec1e503a6238a068c16f0029019e033829704da01d203dc57b01f900760bf802901f9005600086cb08e2000436580dd0d66005403d801d033e06c436381bd1075007600086cb034e1acc00086cb083618b42f086b702961b3429f825904aa094c12e80f100161ae43288041052202c409a86c3003a1b6406883a50221052e00086cb083618b42f0825909de053c312407b80f61b1c000847d0d9501ee06e86b300021b2c20d862d0bc2052c35b80f1002a18943e6804100f61b3412c825d09de21ac0618549078e04bc254850504de04d20a5c14b00021b2c20d86250f9a1adc2df86cd00f6069e23e86c68297067c254844704761b1a088c0a101f901ee00081a6802b0004365801509161aba00ac0010d9606540a58015083618943e686b703d2284436686b5022214fc05d8887042a085c03d40f181761ad206ec0dd04f61abc13f86b4804f009c0f4807481bb08b413d86ae80eb03a406e80f100ea094213dc00109161b2a116c22d0d6902f60df80bc84ef0374105427583b2051c00bca530023006400b801100ea194a139ca5300d5086e19b833906ed04fe10d813e804f1d9c01341f183e2009a137caa7004d01ae0358026807b00f401341a7834e009a073c0e7004d018610d806080f301e4013426d91e2009a0f4c1e9004d089e1138026827704ec013406980d2009a033c067004d00be0178026841b0834013424f851e009a057c0af004d036606c802681ef03dc013406f80de009a11ac235004d091e4668026844b0fdc0134213844a009a108c9a9004d083e107802684172284013400d801a009a102c589004d07e64b4802683b3234c01341d59092009a08ec11d004d074e105802683a3084c01341c5843613420e1c4c3004d06e626080268103020401341b7856e009a041c083004d06a626480268347131c01341a1855a009a0bec2a5004d05ce0e2802682cf074c01341478556009a09ec2b1004d01a621f8210807301a41d3872707561a5c0a386d3007204f20a3c47900d104f62358730820b05643164069873a1cb41b283a70e4e0eac34b80c90372040408289930c5e07ac034850f036e0222034c3ab0d2e0e7439683a70e4e01a4369816906060b6c41a4069819204040b48069038621e40a341278a12049a05fc0bf004d031e0ec8694817f034c01e40918a06264c04840bd83f2009a049c2b3004d02360e8802680af075444740518d32015c3568051017a000c28f891f07861a3c123853f027a158446f816680af000c05e886f0c4a1f3431687c90c46190429880510152193434d81ff0b0a16fc06383cf01520b040be840f030a124c51040518006014435680bd00ae009c29880a90b0a0f1c046868f0d3202fc1558643041e294c035876b0ca5023602886ad000602f443786250f9a18b43e4864d0d3605ca02bc00300a21ab405e81a880a3068405980070d4e015c34a8051011a009c0498698811b000c05e886f0c5a1784054864d0d362b1434c82770d1e02340c381a314c1015e059805100ae1a62028c0b3000e1a9c00184bf098a021c1028050814712fc05141e186ca0da409a80a703c20d72126c86f000502f605e8002848f000c0548143048e0cf401342478a4218b43e48245122e057c34742418166159211cc00110de1c72119c0ed01b6183a101caa1032e080a102c3670f6906fe0df802683d7052c10241c7838e009a0ecc0010e3a0eb438783a50e2a07644d381cc83b3000438e83a50e2a0d941d580f901ae03ac38587090a82076428e86f50e31076600081d8815b02b407d81ea807f010401f410d933e009a060c10d018104b60958a3b0259046628183690232113a110c8dd129908661d483a70d55082629f80310e8d080e06b837683ff14d41e485848173032405c4027804e1bba0fdc11904d9054e018829081730d940a940278006122c001821903fe1a4c378802700061bcc32c80b90a020d9c1b286fd074a003c358820303f609da101c00310de18943e6862d0bc2002c37986590e0e16fc05084a901fa11c44db819f047502e600186f1017211c410e41dd8a8212fc13b40b980061bc4367820309fe13e42a181150df611c407d823903ba114435d80b903c1) (ReplayFast.packedGroup 6 0x5201ec2b5002900ee0008066806f11e400140338bf2000a016c009015900a6142806280470e7404e4021837e037200fc04100ad00760648100802f0eb4016401182661aea007c04100ca02da006c091025500260a8822b0702029a002c00309160074089800f02de001400486d5003a00c43908471021100260188015055e077417f8016800b008400585210c5a17840068023000a003c0b78015057e05b4004801d0dd61d3400f80b511760042011c0cd009d007e0c880090ed21a2c010800b0a4218b42f080c5014201ea008c0d3025e002c290862d0b4604d412f87b502721de4151815b040e01c410f8223033e12a423b823a801b0014007816f002a034c0b68009003a00343a6820f028e02d4113812f03f1003e0048021003a002c562800d0dd60044004801d00160084562800d0ed21484316858d00761d34007801503f2047417280588023002c0108ac5003a071c00685210c5a163401d80050bc2028400484ff09f220c43bc89fb0ef21da407e86d903a6029c23b873701f6078a006c113006200ba002c02100161484316858d0bc21f240508009003a110c0bd89890076003400f8121000a1c8c36b8769041201542398108801b017c00480cb00190026010800b0012148431686250b1a1f34008817b042a00ec05089ad148e0612008c4890066008400585210c5a178406286250f9a002401b80cb019a0054050802300221cf45298a11028d008e337819100f5004601980090042007400585210c5a00dc24586db0c4a1f344d680230196030c01485e1022600f42a4854f09de060c12c8327033e0044144849908e2022c393403d802a12a425c810f00d61cf201bc00b0042148431287cd127213bc2a484a90c5a178412e819f0052007401b8855089d00de0108029003a00cc00585210c5a178439e85cd0c4a1f3449c84ef0a9212a4393825d033e19bc0048037007a10e41328042807b141403b80ba806f140c1b9845280670084014800b0a4218943e6801d0f6a2a1c28180c310ca24e425489c480530f1c06980f10f85008600e8113075a0eac1d2802d006e091401980290972122c01083c701a603444a74021934e1b8423880208067066405987b50a06028c4324029803a0eb401683a505b600f43cc401d88fa00cc02f80290eba19fc019800b007e0e041d28189158a028400e862c807f00cc3ae867f0052005401f87a71422035c31f8179003900fe3c9836501a61d1c10482af02d6159410d813f010a059401f404b8a3a042c07a8392806711f4019400d802a147c005817b0756224c2f7862d047e17842c6800d07e606dc06a891f11d100361d5817b0076005408987690e9a007c0a3820f03b2030c53f827500de04b404181370cb605840ab809501560294006829c806700a400a800b006605ec1d588930bde18943a3823f0f9a051c06a820f0f4e08cc0cd85bf025a1b9425482350c1d00ce014801501a6066c3728747028e083c119812d0c1e02041138173018100a6089847d0cfe1d74014800f075a0eac1d2802d0f2601dc05e8033077e016a014c02908fa1d7433f81430226095c007804b075a0e9401680b30e621e4c4cd885908e20b740ed80f2805311f43ae867f02de032c3d380890c7e16fc4e989bf119e0cb408b80290f8a17a41608243030902263e485e10582097406281af0111035e508824510050356089853f005d00ce01b825701aa0d9c07c83790066035c07983c508fa041c3c940d7831a099206ac037017b11f43c987310e8e0d9428e807701aa080a01fc793085e1cc201bc199006e02f406b8201002100de0d481b9002100be001847d000600dc1ee8051007e068c28f875d0cfe00bc1d5891f001e0cd431d8746805f000c01b83dd00a200fc0d1854501b206dc017874681b3068c33f875d07ba0d9c12b8015001e0e940ef8731150a041c421403f81ce091c06c8014806f000c01f8037002a014406cc9df0e72198c0d8800e807f068405f80110386090401f810c817f0fbc0f8403781ce084c098402f841e04ec06d80ed02c5003610780b5025a196c04a8081006e0744498800d005d02d607680db0cb5022650981d680f30a9c00a404b8096000a021c00f002900fe4968002801311f43ae8009075a0e94016875505b600f6238803e80130024002866708fa002c29080a10c5a1f242f0803d002a05bc06587eb158a09740da85c502e900f600585210c4a1f34508803d017e1ce201ec47d0eba044c08f80150916017c36b81c70e72083c0a380f70422036427080108047008c29a800b08fa010c04485210c4a1f342a484b90b0a0ec4254812700f1008e29a800b08fa010c044848b004600542c283c70a4218943e68549097200f436a40898916008c00a8215075a00b41d2847100820b6c41880d309d6266c0a581bb0dc1008e29a800b079a26fc0b780cb0b0a18fc1d683a50f9217842c685c1134227a412e8149029a02d401180550235010e10a8535075e002c24586e5151201140c78015079a161439883a501f61e4c04483650086080a10ac00b075607fa0c7c7470cfe14d418783af042a091425c85490c7e1f242f082c10052063a10aca8901a613ac0c6823300d6183a106c36701f20de20f4c4b911ae16fa0f2c439038220c200ec5e1003907861b3853d04f1045629885090442214a016c3ab0226))) (q (ReplayFast.packedGroup 6 0x1ac008401b84e20012004c003000a002c004827109161baa004c0050016000c00d8009000a003402e80a100c601c4245891a8037000c002800b0036002600480108037003c002804d0116053c0cf80af017a04d401580ac80171c8c00540058002001200cc05f00de025a009c367026a01cc0c080af00d20062002c00300a20014009401586ce0292009c013002a02ec01880410036017c03781e1012d006e00980310182017400386d1091e1c3a003c0310146001a009c003002a004c00d801781660174050809900de0552009c03d0026014c021401380a2005401f80850082016c037807907ba004c28480170062247c01981711589005e00b808d0085005e0018041016e016401880b700ba010405a801f005e005a00fc0b70062024c0628565047a0dd40ea401789121c3a009c7b700260d9402480be8027005c10c869e80171cdc00a800f0016004c00f819f0042030c0f44021833e14c401084b901ae09140f481450ba5008602080570206015427e83690112029c03d81ec8027000c009801f8006022c00dc4890e4d002e0018531002a003c005865f007209341a3858503fe18b41e383cf0f92015439681150dbe26aa00ac00f000a0142009c0b90079004624584e2801f00040098027001e004400a86eb09161eb200ac0bb04fe00b2007c011001e03a404d8281124229940538065026a011c003400f8006014400f80370302019402880110ae2000c05d8041002a01cc0108069023e137400c800f007603e4012804b0036023a00fc00300a2007c01bc1a5006d007e008801500a2000c00f873b006d007e05d8041008a09e4060824906d203fc055401180ba022c063801f011a04d4003801109360712022c0bb008a000c13f80370c4a01d43e686d514da0202022c02d008a03fc13340478176010403680470356128426e400783fa001a007c00f000d00260048006818f079400340c584ee001a060c109000d00360068006817f069c00340218042001a05ec167000d02e60e38006816f068c003408d811a001a05ac26f000d02be0df8006815b2574003402d805a001a00fc01f000d02ae0fd8006814b054c003405d80ba001a051c119000d00c6018800681430664003407d80fa001a04ec283000d026e07280068133026400340958476001a020c041000d02460e78006811706f40034089950e001a042c229000d020e2268006805700ac0034081825e001a03fc0cf000d01ee070800680f30b840034073840a001a038c1b9000d01be25f800680cf06ec00340658382001a031c1a9000d017e262800680b7113c003405988a6001a029c1cb000d013616d8006808b001c07f87fb0339009e009871f004e0504368848b02fd009e01380c7034a08e2013c17f0e16011424586d080271c240098051004e000c01ec48b0da5009e00380e90516218a009c73700061c240898013006e18b43e4802703e60a5c3f680ef007a1c8201bc00710de019400b4027800e14c431287cd0da6072c3ed823a8027001c089801303e60a5c11287208027044c39080270025005600a8036808b01640034037800e03bc10540138da200dc36a4007800e004a021c697007f0014384403d80f209a201dc50306ca02da01bc17d007500ce01e856280271cc403380130e32001402986a68027000c021803300261a9c074828b04c20de2009c037002600fc0b780d68087010c0268032808700fc353816f008602cc3d380d7006d010e01f804500861a9a022c0450dca013606f8730808b00fc0bb8037159a1cc42f487f500861a9c140892111d61e4a021c11f002500fe001803301de1cc41c580790e8d00de3a3806702fa02bc398403389161b9200ec4890ef2122c375847d0f4e0034244877909161bac23e87a708e21ab400281bd03961c7a009c05f00260072014c043007e158a011c1a100c5007654480028027013400e81cd000602cc00280510252048c03f8045004602cc00280510252048c03f8003008a11f424586e500260de41bf84fd032e08c40ae80290e61008e001847d000a01440fb8730803b013400e8051000a073200ec003009a147c03d853f00e605dc01b8023003a1c541ce83ff11d61c24316862b02821f2430686d108262b341e381a103650076001846b06ca264c05c805b003a03240f580248047000c011836500e201bc32f803280df0d9403740718e4601be23581e68067000c28f807302ee142401c8521006618b42f0824b0315008e001851f00e6008c39680230eaa19dc001815100de0414370402382ee000c2848381073a0ffc08880330c4618b431585770bc218340f78ad70046062a01bc0030a3e01ec039804d0e3200dc038879280e714fc021803f036501c600181110c5a1f24315860d0c46190439883ff073a1d7433f850902ee05640af83290dca008c0c9807304e100de0268719070201c401b86e502a21cc203dc9df0e8d01c605c8169019206b2037c46b090a23ac035c09b0dc1018e29f80bf021a263c0e18086809b017c001806b009a09fc031806e809b01ac038804d0e6101c611780070e6101be41287fb00ea072403f406b800611f4033c19b0dc9018e154847d0e8d017e001847d0f4d01660e3821101ee03ac2a1807702121c2202bc0e302060de202ac0e310b1013e071810306fd005609e801480870fcc00a403f855e) (q (ReplayFast.packedGroup 3 0x1e004800d0176001c0188018801b02ec00a4005800a0034009400b8012002c00b801d014e004400280b300fe048c020800f003e025404880350105003e0028323041a058c03e819500ce003a00fc05f00de021a005c03d0016002400e8031000a003448f801f00521c8200fc0a902ee1eec562401d801200c402080b08027002c004804d0116026404e81f500c1003e26e82370249002e0048041016e02d400580bb00260292005c721001202dc01881a10046247c12040098016000c004801d001e006c002801f0916284406b86550dae18fc00885e1009a022c027819f14c2061a00fc00f00360014245809f073a) (ReplayFast.packedGroup 0 0x1dc00080030016006c00380050021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449825 : (runProg 6 (evenMask 217) (s2449825,get4 s2449825 0) p2449825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h52 h56 h58 h63 h89 h106 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449825 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1020 u116 116),(R u63 Z2394 63),Z3722⟩,⟨Z290,Z1423,(R u56 (R u52 Z2660 52) 56),Z3928⟩,⟨Z523,(R Z1867 u116 116),(R u121 Z2940 121),Z4011⟩,⟨Z785,Z2170,Z3327,Z4120⟩⟩,⟨⟨(R u1 Z40 1),(R Z1098 u30 30),Z2475,Z3854⟩,⟨Z360,(R Z1498 u89 89),(R u101 Z2740 101),Z3949⟩,⟨(R Z572 u28 28),(R u101 Z1899 101),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R Z4034 u27 27) u29 29)⟩,⟨Z866,Z2231,Z3395,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1193 32),Z2537,Z3880⟩,⟨(R Z436 u89 89),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2786,Z3970⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1973 7) 37),(R u121 Z3149 121),(R Z4055 u29 29)⟩,⟨Z899,(R u101 Z2317 101),Z3458,Z899⟩⟩,⟨⟨Z183,Z1326,(R Z2643 u116 116),(R Z3906 u27 27)⟩,⟨Z478,(R u106 Z1755 106),(R u56 (R u52 Z2865 52) 56),Z3991⟩,⟨Z704,(R u57 Z2076 57),(R Z3206 u122 122),Z4093⟩,⟨Z948,Z2365,Z3570,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R (R Z1049 u5 5) u23 23) u29 29),(R Z2434 u127 127),Z3760⟩,⟨(R u71 Z320 71),Z1430,(R u56 (R u52 Z2664 52) 56),Z3934⟩,⟨Z535,(R u37 Z1873 37),(R u63 (R u57 Z3000 57) 63),(R Z4017 u27 27)⟩,⟨Z799,Z2195,Z3335,Z4126⟩⟩,⟨⟨(R u65 Z65 65),Z1107,(R Z2484 u108 108),Z3861⟩,⟨(R u71 Z367 71),Z1533,Z2753,Z3955⟩,⟨(R Z594 u108 108),(R u37 Z1907 37),(R (R Z3101 u108 108) u122 122),(R Z4039 u27 27)⟩,⟨Z877,Z2241,Z3425,Z4159⟩⟩,⟨⟨Z141,(R u56 (R u32 Z1200 32) 56),(R Z2566 u58 58),Z3885⟩,⟨Z451,(R u37 (R u1 Z1678 1) 37),Z2798,Z3975⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4060 u29 29)⟩,⟨Z904,Z2332,Z3512,Z904⟩⟩,⟨⟨Z187,(R (R Z1337 u89 89) u122 122),(R u56 (R u52 Z2648 52) 56),Z3912⟩,⟨(R u106 Z482 106),Z1765,(R u57 Z2919 57),Z3996⟩,⟨(R u71 Z746 71),(R u121 (R u106 Z2100 106) 121),(R u63 (R u31 Z3230 31) 63),Z4099⟩,⟨Z958,Z2369,Z3616,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1056,(R Z2456 u64 64),Z3764⟩,⟨Z334,Z1440,Z2700,Z3940⟩,⟨Z545,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3011 57) 63),Z4023⟩,⟨Z811,(R Z2218 u108 108),Z3372,Z4140⟩⟩,⟨⟨(R u65 Z69 65),Z1123,(R u57 Z2497 57),Z3868⟩,⟨(R u1 Z389 1),Z1543,Z2762,Z3961⟩,⟨(R Z598 u108 108),(R u101 Z1933 101),(R u63 (R u57 Z3106 57) 63),(R Z4044 u27 27)⟩,⟨Z882,(R u37 Z2278 37),Z3433,Z882⟩⟩,⟨⟨Z159,(R (R Z1232 u96 96) u120 120),(R (R Z2591 u116 116) u122 122),Z3897⟩,⟨(R Z462 u42 42),(R u101 (R u65 Z1704 65) 101),(R Z2803 u120 120),Z3981⟩,⟨Z684,(R u56 Z2028 56),Z3186,Z4080⟩,⟨Z908,Z2344,Z3528,Z908⟩⟩,⟨⟨Z247,Z1375,(R u56 (R u52 Z2652 52) 56),Z3916⟩,⟨(R u106 Z486 106),Z1813,(R u57 Z2926 57),(R Z4001 u29 29)⟩,⟨Z771,(R u106 Z2148 106),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4107⟩,⟨Z969,(R u106 Z2373 106),Z3620,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1072 u69 69),(R Z2461 u64 64),Z3823⟩,⟨(R u7 Z340 7),(R Z1446 u96 96),(R u101 Z2729 101),(R Z3944 u29 29)⟩,⟨Z564,(R u101 Z1892 101),(R u121 Z3039 121),Z4028⟩,⟨(R u65 Z853 65),Z2222,Z3384,Z4145⟩⟩,⟨⟨Z88,(R u71 Z1167 71),(R u121 Z2523 121),Z3876⟩,⟨(R u65 Z415 65),(R Z1547 u96 96),(R u56 Z2768 56),Z3966⟩,⟨Z631,(R u101 Z1939 101),(R u63 (R u57 Z3117 57) 63),(R Z4051 u29 29)⟩,⟨Z892,(R u101 Z2310 101),Z3443,Z892⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2600 52),Z3901⟩,⟨Z472,Z1751,(R u63 Z2817 63),Z3986⟩,⟨Z699,Z2048,Z3199,Z4089⟩,⟨Z913,(R u106 Z2356 106),Z3564,Z913⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1390 u89 89) u95 95),(R u52 Z2656 52),Z3924⟩,⟨(R (R Z514 u15 15) u27 27),Z1831,(R u121 Z2935 121),Z4006⟩,⟨(R u32 Z775 32),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3319,Z4112⟩,⟨Z998,Z2382,Z3666,Z998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1021 u116 116),Z2409,Z3724⟩,⟨Z293,Z1424,(R u52 Z2661 52),Z3929⟩,⟨Z525,(R (R Z1868 u108 108) u116 116),(R u121 Z2942 121),Z4012⟩,⟨Z788,Z2191,Z3328,Z4121⟩⟩,⟨⟨(R u1 Z41 1),(R Z1100 u30 30),Z2481,Z3858⟩,⟨(R u71 Z362 71),(R (R Z1499 u89 89) u95 95),(R u101 Z2742 101),Z3952⟩,⟨Z575,(R u101 Z1901 101),Z3085,(R Z4036 u27 27)⟩,⟨Z869,Z2232,Z3397,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1196 32),Z2541,Z3881⟩,⟨Z440,Z1659,Z2788,Z3972⟩,⟨Z652,(R u37 (R u7 Z1974 7) 37),(R u121 Z3150 121),(R Z4057 u29 29)⟩,⟨Z901,(R u101 Z2320 101),Z3469,Z901⟩⟩,⟨⟨Z184,Z1328,(R Z2644 u116 116),(R Z3907 u29 29)⟩,⟨(R u106 Z479 106),(R u106 Z1756 106),(R u56 Z2869 56),Z3992⟩,⟨(R u71 Z736 71),(R Z2086 u42 42),(R Z3207 u122 122),Z4094⟩,⟨Z952,(R u106 Z2366 106),Z3613,Z952⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1050,Z2435,Z3761⟩,⟨(R u71 Z321 71),Z1434,(R u56 (R u52 Z2665 52) 56),Z3935⟩,⟨Z538,(R u37 Z1879 37),(R u57 Z3001 57),(R Z4018 u29 29)⟩,⟨Z802,Z2196,Z3337,Z4127⟩⟩,⟨⟨(R u65 Z66 65),Z1109,(R Z2486 u108 108),Z3863⟩,⟨(R u71 Z369 71),Z1534,(R u56 Z2755 56),Z3957⟩,⟨(R Z595 u108 108),(R u37 Z1909 37),(R (R (R Z3102 u108 108) u116 116) u122 122),(R Z4040 u27 27)⟩,⟨Z878,Z2242,Z3427,Z4160⟩⟩,⟨⟨Z155,(R u56 (R u32 Z1202 32) 56),Z2586,Z3886⟩,⟨Z452,(R u101 (R u65 Z1692 65) 101),Z2799,Z3977⟩,⟨(R Z676 u30 30),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4062 u29 29)⟩,⟨Z905,Z2333,Z3515,Z905⟩⟩,⟨⟨Z188,(R (R Z1338 u89 89) u122 122),(R u52 Z2649 52),Z3913⟩,⟨Z483,Z1773,(R u57 Z2922 57),Z3997⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),(R u63 (R u31 Z3231 31) 63),Z4100⟩,⟨Z961,Z2370,Z3617,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,(R Z2458 u64 64),Z3776⟩,⟨(R u7 Z336 7),(R Z1441 u96 96),(R u37 Z2703 37),Z3941⟩,⟨Z546,(R u101 Z1889 101),(R u121 Z3027 121),Z4024⟩,⟨(R u65 Z840 65),(R Z2219 u108 108),Z3373,Z4141⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R u57 Z2499 57),Z3873⟩,⟨(R u1 Z396 1),Z1544,(R u56 Z2764 56),Z3962⟩,⟨Z599,(R u101 Z1934 101),(R u57 Z3110 57),(R Z4045 u27 27)⟩,⟨Z884,(R u37 Z2285 37),Z3434,Z884⟩⟩,⟨⟨Z161,(R u57 Z1244 57),(R Z2592 u122 122),Z3898⟩,⟨Z467,Z1712,Z2806,(R Z3982 u27 27)⟩,⟨Z685,Z2029,Z3187,Z4083⟩,⟨Z909,Z2345,Z3531,Z909⟩⟩,⟨⟨Z261,Z1387,(R u56 (R u52 Z2653 52) 56),Z3919⟩,⟨Z487,Z1814,(R u57 Z2927 57),Z4003⟩,⟨(R u32 Z772 32),(R u106 Z2152 106),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4108⟩,⟨Z970,(R u106 Z2374 106),Z3645,Z970⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,Z2463,Z3829⟩,⟨(R u7 Z341 7),(R (R Z1494 u89 89) u95 95),(R u101 Z2734 101),Z3946⟩,⟨(R Z567 u28 28),(R u101 Z1895 101),(R u121 Z3040 121),Z4029⟩,⟨(R u65 Z856 65),Z2228,Z3385,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1171 71),(R u121 Z2525 121),Z3877⟩,⟨(R u65 Z418 65),(R Z1548 u96 96),Z2771,Z3967⟩,⟨Z635,Z1957,(R u121 Z3136 121),(R Z4052 u29 29)⟩,⟨Z894,(R u101 Z2311 101),Z3445,Z894⟩⟩,⟨⟨Z180,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2636,Z3902⟩,⟨(R u106 Z473 106),(R u106 Z1752 106),Z2845,Z3987⟩,⟨Z700,Z2055,Z3200,Z4090⟩,⟨Z917,Z2358,Z3566,Z917⟩⟩,⟨⟨Z284,(R Z1391 u89 89),(R u52 Z2657 52),Z3925⟩,⟨(R (R Z519 u15 15) u27 27),Z1848,(R u121 Z2936 121),Z4007⟩,⟨(R u32 Z777 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3321,Z4116⟩,⟨Z1010,Z2383,Z3670,Z1010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1022 u116 116),Z2415,Z3746⟩,⟨(R u7 Z306 7),Z1428,(R u52 Z2662 52),Z3930⟩,⟨Z526,(R (R Z1869 u108 108) u116 116),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4014⟩,⟨Z791,Z2193,Z3331,Z4122⟩⟩,⟨⟨(R u65 Z63 65),(R Z1102 u30 30),(R Z2482 u108 108),Z3859⟩,⟨(R u71 Z365 71),Z1531,(R u101 Z2745 101),Z3953⟩,⟨Z586,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3099 u108 108) u116 116) u122 122),(R Z4037 u27 27)⟩,⟨Z873,Z2233,Z3412,Z4155⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 (R u32 Z1197 32) 56),Z2548,Z3882⟩,⟨Z443,(R u37 (R u1 Z1672 1) 37),Z2796,Z3973⟩,⟨Z663,(R u101 (R u71 Z1988 71) 101),Z3158,(R Z4058 u29 29)⟩,⟨Z902,Z2325,Z3489,Z902⟩⟩,⟨⟨Z185,Z1331,(R Z2645 u116 116),(R Z3908 u29 29)⟩,⟨Z480,(R u106 Z1758 106),(R u56 Z2875 56),Z3993⟩,⟨(R u71 Z740 71),(R u121 (R u106 Z2093 106) 121),(R Z3209 u122 122),Z4097⟩,⟨Z954,(R u106 Z2367 106),Z3614,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1051,Z2437,Z3762⟩,⟨(R u71 Z330 71),Z1435,(R u56 (R u52 Z2666 52) 56),Z3936⟩,⟨Z540,(R u37 Z1880 37),(R u57 Z3002 57),Z4021⟩,⟨(R Z808 u96 96),Z2211,Z3339,Z4128⟩⟩,⟨⟨(R u65 Z67 65),Z1111,(R Z2487 u108 108),Z3864⟩,⟨(R u71 Z370 71),Z1535,Z2758,Z3958⟩,⟨(R Z596 u108 108),(R u37 Z1913 37),(R (R (R Z3104 u108 108) u116 116) u122 122),(R Z4042 u27 27)⟩,⟨Z879,Z2243,Z3430,Z4165⟩⟩,⟨⟨Z156,Z1209,(R (R Z2588 u116 116) u122 122),Z3895⟩,⟨Z454,(R u101 (R u65 Z1698 65) 101),(R Z2800 u120 120),Z3978⟩,⟨(R Z678 u30 30),Z2011,(R (R Z3183 u30 30) u58 58),(R Z4063 u29 29)⟩,⟨Z906,Z2339,Z3519,Z906⟩⟩,⟨⟨Z189,(R (R Z1339 u89 89) u122 122),(R u52 Z2650 52),Z3914⟩,⟨(R u106 Z484 106),Z1788,(R u57 Z2924 57),Z3999⟩,⟨Z758,(R u121 Z2106 121),(R (R u63 Z3232 63) u64 64),Z4103⟩,⟨Z964,Z2371,Z3618,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1060,(R Z2459 u64 64),Z3780⟩,⟨(R u7 Z337 7),(R Z1443 u96 96),(R u37 Z2710 37),Z3942⟩,⟨Z551,(R u101 Z1890 101),(R u121 Z3028 121),Z4026⟩,⟨(R u65 Z843 65),(R Z2220 u108 108),Z3375,Z4142⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u121 Z2516 121),Z3874⟩,⟨(R u1 Z398 1),Z1545,(R u56 Z2766 56),(R Z3963 u27 27)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u101 Z1936 101),(R u57 Z3111 57),(R Z4047 u27 27)⟩,⟨Z887,(R u101 Z2304 101),Z3437,Z887⟩⟩,⟨⟨Z164,(R u57 Z1245 57),(R (R Z2593 u116 116) u122 122),Z3899⟩,⟨Z469,(R u106 Z1749 106),(R u63 (R u56 Z2808 56) 63),(R Z3983 u29 29)⟩,⟨Z694,(R u56 Z2030 56),Z3188,Z4087⟩,⟨Z910,Z2349,Z3534,Z910⟩⟩,⟨⟨Z264,(R (R Z1388 u89 89) u95 95),(R u56 (R u52 Z2654 52) 56),Z3920⟩,⟨Z493,Z1817,(R u57 Z2928 57),Z4004⟩,⟨Z773,(R u106 Z2161 106),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4109⟩,⟨Z982,Z2375,Z3663,Z982⟩⟩⟩,⟨⟨⟨Z35,Z1088,Z2464,Z3830⟩,⟨(R u7 Z342 7),(R (R Z1495 u89 89) u95 95),(R u101 Z2736 101),Z3947⟩,⟨(R Z569 u28 28),(R u101 Z1896 101),(R u121 Z3041 121),Z4031⟩,⟨(R Z859 u89 89),Z2229,Z3386,Z4148⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R u121 Z2529 121),Z3878⟩,⟨(R u65 Z424 65),(R Z1552 u96 96),Z2773,Z3968⟩,⟨Z637,(R u37 (R u7 Z1962 7) 37),(R u121 Z3137 121),(R Z4053 u29 29)⟩,⟨Z895,(R u101 Z2313 101),Z3446,Z895⟩⟩,⟨⟨Z181,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2641 u116 116),Z3904⟩,⟨(R u106 Z476 106),(R u106 Z1753 106),(R (R Z2856 u120 120) u127 127),Z3988⟩,⟨Z701,(R Z2061 u120 120),Z3204,Z4091⟩,⟨Z945,(R u106 Z2361 106),Z3568,Z945⟩⟩,⟨⟨Z285,(R (R Z1393 u89 89) u95 95),(R u56 (R u52 Z2658 52) 56),Z3926⟩,⟨Z520,(R (R Z1865 u108 108) u116 116),(R u121 Z2937 121),Z4009⟩,⟨(R u32 Z778 32),(R (R u106 Z2168 106) u122 122),Z3322,Z4118⟩,⟨(R Z1018 u116 116),(R u63 Z2385 63),Z3701,(R Z1018 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1023,(R Z2432 u127 127),Z3759⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z1429,(R u52 Z2663 52),Z3933⟩,⟨Z529,(R (R Z1870 u108 108) u116 116),Z2999,Z4015⟩,⟨Z795,Z2194,Z3333,Z4123⟩⟩,⟨⟨(R u65 Z64 65),Z1103,(R Z2483 u108 108),Z3860⟩,⟨(R u71 Z366 71),Z1532,Z2748,Z3954⟩,⟨Z593,Z1905,(R (R Z3100 u116 116) u122 122),(R Z4038 u27 27)⟩,⟨Z875,Z2240,Z3424,Z4156⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1199 32),(R u52 Z2554 52),Z3883⟩,⟨Z446,(R u37 (R u1 Z1677 1) 37),Z2797,Z3974⟩,⟨(R Z673 u30 30),(R u101 (R u71 Z1997 71) 101),(R (R Z3179 u58 58) u64 64),(R Z4059 u29 29)⟩,⟨Z903,Z2329,Z3509,Z903⟩⟩,⟨⟨Z186,(R (R Z1336 u89 89) u122 122),Z2646,Z3911⟩,⟨(R u106 Z481 106),Z1761,(R (R u56 Z2883 56) u64 64),Z3994⟩,⟨(R u71 Z742 71),(R u121 (R u106 Z2096 106) 121),(R Z3210 u122 122),Z4098⟩,⟨Z956,(R u106 Z2368 106),Z3615,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1054,Z2439,Z3763⟩,⟨(R u71 (R Z333 u69 69) 71),Z1436,(R u52 Z2667 52),Z3939⟩,⟨Z541,(R u37 Z1882 37),(R u63 (R u57 Z3010 57) 63),Z4022⟩,⟨(R Z809 u96 96),(R Z2217 u108 108),Z3351,Z4129⟩⟩,⟨⟨(R u65 Z68 65),Z1120,(R u57 Z2493 57),Z3866⟩,⟨Z386,Z1536,Z2760,Z3960⟩,⟨(R Z597 u108 108),(R u37 Z1914 37),Z3105,(R Z4043 u27 27)⟩,⟨Z881,Z2276,Z3432,Z881⟩⟩,⟨⟨Z158,Z1220,(R (R Z2589 u116 116) u122 122),Z3896⟩,⟨Z457,(R u101 (R u65 Z1703 65) 101),(R Z2802 u120 120),Z3980⟩,⟨Z682,(R u56 Z2025 56),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4079⟩,⟨Z907,Z2343,Z3521,Z907⟩⟩,⟨⟨Z190,(R Z1340 u122 122),(R u52 Z2651 52),Z3915⟩,⟨(R u106 Z485 106),Z1799,(R u57 Z2925 57),(R Z4000 u27 27)⟩,⟨(R u32 Z770 32),(R u121 Z2109 121),Z3302,Z4106⟩,⟨Z966,(R u106 Z2372 106),Z3619,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1067,(R Z2460 u64 64),Z3809⟩,⟨(R u7 Z339 7),(R Z1445 u96 96),Z2722,(R Z3943 u27 27)⟩,⟨Z557,(R u101 Z1891 101),(R u121 Z3029 121),Z4027⟩,⟨(R u65 Z849 65),(R Z2221 u108 108),Z3382,Z4144⟩⟩,⟨⟨Z87,(R u71 Z1165 71),(R u121 Z2519 121),Z3875⟩,⟨(R u1 Z401 1),Z1546,(R u56 Z2767 56),(R Z3964 u29 29)⟩,⟨Z628,(R u101 Z1937 101),(R u63 (R u57 Z3116 57) 63),(R Z4048 u27 27)⟩,⟨Z891,(R u101 Z2307 101),Z3439,Z891⟩⟩,⟨⟨Z178,Z1288,Z2594,Z3900⟩,⟨(R u106 Z470 106),Z1750,(R u63 (R u56 Z2811 56) 63),Z3985⟩,⟨Z697,(R u56 Z2031 56),Z3198,Z4088⟩,⟨Z911,(R Z2351 u42 42),Z3563,Z911⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1389 u89 89) u95 95),(R u52 Z2655 52),Z3923⟩,⟨Z497,Z1818,(R (R u57 Z2929 57) u58 58),Z4005⟩,⟨(R u32 Z774 32),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3317,Z4111⟩,⟨(R Z991 u28 28),Z2379,Z3665,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1097 u30 30),Z2469,Z3833⟩,⟨(R u7 Z344 7),(R (R Z1496 u89 89) u95 95),(R u101 Z2738 101),Z3948⟩,⟨(R Z571 u28 28),(R u101 Z1898 101),Z3052,Z4032⟩,⟨Z864,Z2230,Z3390,Z4150⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,(R u121 Z2532 121),Z3879⟩,⟨(R u65 Z431 65),(R u32 (R u31 Z1614 31) 32),Z2784,Z3969⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),(R u121 Z3138 121),(R Z4054 u29 29)⟩,⟨Z897,(R u101 Z2316 101),Z3456,Z897⟩⟩,⟨⟨Z182,Z1325,(R Z2642 u116 116),(R Z3905 u27 27)⟩,⟨Z477,Z1754,(R (R Z2857 u120 120) u127 127),Z3989⟩,⟨Z703,Z2064,(R Z3205 u122 122),Z4092⟩,⟨Z947,(R u106 Z2362 106),Z3569,Z947⟩⟩,⟨⟨Z287,Z1422,(R u56 (R u52 Z2659 52) 56),Z3927⟩,⟨Z522,(R Z1866 u108 108),(R u121 Z2939 121),Z4010⟩,⟨(R Z780 u15 15),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3324,Z4119⟩,⟨(R Z1019 u116 116),(R u63 Z2388 63),Z3716,(R Z1019 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449825 ok2449825)
