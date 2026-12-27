import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (lf 286739) (lf 9224227824150619963546) (lf 139104396091597) (lf 524295)) (node (lf 1543675923) (lf 1679555) (lf 2056419) (lf 1597492)) (node (lf 10625756950164884652048) (lf 794709) (lf 3195139) (lf 15436636262)) (node (lf 8707655931444491223180) (lf 13134568224772871192612) (lf 3244363) (lf 8707655931444491223180))) (node (node (lf 4630814725) (lf 35738356211743) (lf 69826572574767) (lf 15033491552)) (node (lf 14295474325) (lf 13758931085) (lf 8389615723) (lf 647222)) (node (lf 12013854883) (lf 16980386005) (lf 3293455) (lf 17046683720)) (node (lf 12819226791) (lf 9076843046387410583718) (lf 3457381) (lf 12819226791))) (node (node (lf 9731907717) (lf 175926222913568) (lf 62129856913457) (lf 10469531676)) (node (lf 102815008776339) (lf 132506252353681) (lf 2072701) (lf 116560715481146)) (node (lf 125905692565637) (lf 140202833862875) (lf 3227941) (lf 17047347326)) (node (lf 16174686353) (lf 1925227) (lf 3375481) (lf 16174686353))) (node (node (lf 1302673) (lf 117111747289221) (lf 9445818463007429755056) (lf 13087637548)) (node (lf 6375612447) (lf 1761367) (lf 140203773386943) (lf 15435874368)) (node (lf 10994736874783114616866) (lf 6913040483) (lf 3359031) (lf 138553498501216)) (node (lf 1396149973036711958) (lf 62129722662957) (lf 3539325) (lf 1396149973036711958)))) (node (node (node (lf 1335429) (lf 139100906021037) (lf 139104127590573) (lf 1105987)) (node (lf 7748434236364146507923) (lf 1925327) (lf 1859763) (lf 14362001460)) (node (lf 10805813393) (lf 1827035) (lf 3293443) (lf 16913031292)) (node (lf 3288719403) (lf 8707908163813707907236) (lf 3424597) (lf 3288719403))) (node (node (lf 13221601413) (lf 69823216705591) (lf 140203907735787) (lf 15436144742)) (node (lf 10256777031044682629126) (lf 663631) (lf 8523833435) (lf 15033172022)) (node (lf 55528894275619) (lf 16980385949) (lf 3211543) (lf 14362992726)) (node (lf 35737416622125) (lf 7047274597) (lf 3211631) (lf 35737416622125))) (node (node (lf 95117487743109) (lf 680003) (lf 13577312605488510795824) (lf 13892812828)) (node (lf 18143888236565) (lf 5839167571) (lf 25502392428) (lf 131953878499386)) (node (lf 10846928735012479320070) (lf 140202699612375) (lf 3309867) (lf 126458065109076)) (node (lf 3557187619) (lf 16846266603) (lf 3473785) (lf 3557187619))) (node (node (lf 927837191354318982) (lf 954875284410613892) (lf 811059) (lf 116559775957036)) (node (lf 12819112095) (lf 1108007568553951430) (lf 9445881521099197104318) (lf 589891)) (node (lf 129205167055019) (lf 15504023779) (lf 3522875) (lf 138553766936676)) (node (lf 11585104751532957909034) (lf 68726792429613) (lf 3441023) (lf 11585104751532957909034)))) (node (node (node (lf 1335443) (lf 138551150198940) (lf 9298240007368016167084) (lf 1695751)) (node (lf 29139004465157) (lf 1053962173398220994) (lf 16980549845) (lf 16107044916)) (node (lf 1008894837821505680) (lf 14967070875) (lf 3449251) (lf 1695816)) (node (lf 7449468971) (lf 1892455) (lf 3293535) (lf 7449468971))) (node (node (lf 1105927) (lf 140200551866543) (lf 140203907735727) (lf 16912539772)) (node (lf 1237129) (lf 1712335) (lf 16980599019) (lf 16912449590)) (node (lf 55528894275589) (lf 16980222109) (lf 3277083) (lf 15302516836)) (node (lf 62126769446929) (lf 7584161893) (lf 3408241) (lf 62126769446929))) (node (node (lf 112710479093893) (lf 1728707) (lf 132507192107217) (lf 125354795368476)) (node (lf 1279039888305586188) (lf 14698602707) (lf 2089087) (lf 1597504)) (node (lf 1035923583015338118) (lf 6510338129) (lf 3260721) (lf 123159664394326)) (node (lf 3691405331) (lf 9224444023324234498218) (lf 3195259) (lf 3691405331))) (node (node (lf 3288604689) (lf 98530627489893313900199942) (lf 2056437) (lf 126455380754476)) (node (lf 14966841503) (lf 1108007568553853078) (lf 141304359002337) (lf 14228676692)) (node (lf 26941055131685) (lf 15504007331) (lf 3408193) (lf 139653412798566)) (node (lf 103916399648939) (lf 139104396091627) (lf 11543085063) (lf 103916399648939)))) (node (node (node (lf 1089541) (lf 35738356244527) (lf 1957999) (lf 14228185172)) (node (lf 10182981046450943836164) (lf 1712333) (lf 16577781975) (lf 524342)) (node (lf 6644080675) (lf 16980336853) (lf 3162383) (lf 15301640264)) (node (lf 12819243183) (lf 13208337187768711561254) (lf 3514795) (lf 12819243183))) (node (node (lf 1122439) (lf 35738356162593) (lf 9372022478413690945710) (lf 10469408796)) (node (lf 10404369013426501148690) (lf 1712209) (lf 17114816731) (lf 13087752250)) (node (lf 125905692565667) (lf 1826911) (lf 3211553) (lf 16107823216)) (node (lf 16174686383) (lf 132506789404901) (lf 3359091) (lf 16174686383))) (node (node (lf 139271) (lf 55531042054213) (lf 9445818464107210014896) (lf 139648446742556)) (node (lf 1302559) (lf 5704818709) (lf 1720444884831944766) (lf 14227767360)) (node (lf 1908903) (lf 15101321425) (lf 3424565) (lf 139652339056726)) (node (lf 169328347856932) (lf 68726792478821) (lf 3416479) (lf 169328347856932))) (node (node (lf 11879587985) (lf 876611) (lf 2056439) (lf 442420)) (node (lf 53330676293663) (lf 6510272585) (lf 141304291885280) (lf 15033983072)) (node (lf 11068532859376786243596) (lf 59930430971941) (lf 3547567) (lf 11068532859376786243596)) (node (lf 102816351084699) (lf 139104127639725) (lf 442375) (lf 102816351084699))))) (node (node (node (node (lf 9518817198302440767492) (lf 9224218816401005428890) (lf 139104396091565) (lf 1105984)) (node (lf 1812111379) (lf 1794253) (lf 2056403) (lf 589876)) (node (lf 10805829789) (lf 696393) (lf 3227907) (lf 16107044931)) (node (lf 8707709976289488486540) (lf 130307497435301) (lf 3293515) (lf 8707709976289488486540))) (node (node (lf 9463472261) (lf 69823350956087) (lf 110620845065368920025317422) (lf 15301640199)) (node (lf 14295408773) (lf 1941709) (lf 8389615707) (lf 1695798)) (node (lf 8338730055520019054755) (lf 15101239453) (lf 3326223) (lf 14227767375)) (node (lf 16040583343) (lf 9076870068535266164902) (lf 3359079) (lf 16040583343))) (node (node (lf 1122437) (lf 1597507) (lf 62129722695729) (lf 13087506460)) (node (lf 120409073868947) (lf 1008921229322190992) (lf 208915598884972) (lf 123157785346106)) (node (lf 1368103) (lf 140202833862871) (lf 3227943) (lf 117661971955796)) (node (lf 1466419) (lf 7449960547) (lf 3408249) (lf 1466419))) (node (node (lf 1433745) (lf 125907840311429) (lf 1007715) (lf 11543314476)) (node (lf 6375596059) (lf 6376054807) (lf 9445881521099734106334) (lf 16107044928)) (node (lf 102816082665643) (lf 7181475939) (lf 3408183) (lf 139653010145376)) (node (lf 1396146124410372118) (lf 68727060930637) (lf 3359103) (lf 1396146124410372118)))) (node (node (node (lf 1597573) (lf 139100906021021) (lf 130307497500845) (lf 1597575)) (node (lf 1220629) (lf 1794243) (lf 1728691) (lf 15033172020)) (node (lf 15100813469) (lf 1794259) (lf 3318163) (lf 17046683715)) (node (lf 3288719399) (lf 9003056068993060733092) (lf 3490133) (lf 3288719399))) (node (node (lf 11074183301) (lf 69823216705583) (lf 132507192090799) (lf 16107044871)) (node (lf 10671546515) (lf 647239) (lf 8523833403) (lf 15301640246)) (node (lf 29140078338053) (lf 16980287693) (lf 3227927) (lf 15033172047)) (node (lf 62126769446959) (lf 57731273498697) (lf 3285391) (lf 62126769446959))) (node (node (lf 95118293082253) (lf 811075) (lf 13577312605488242360368) (lf 116558702215196)) (node (lf 18143888187405) (lf 14430150867) (lf 17249050875) (lf 138550948364346)) (node (lf 10847144907794593103878) (lf 8265145767599913156766) (lf 3391789) (lf 131955623329876)) (node (lf 3557187603) (lf 15906726059) (lf 3506553) (lf 3557187603))) (node (node (lf 1187857) (lf 1026932878448541828) (lf 679987) (lf 117659287601196)) (node (lf 12819095707) (lf 999917328870719638) (lf 9445881518900173848766) (lf 1597512)) (node (lf 837765199746654370) (lf 15772459235) (lf 3277119) (lf 139653278580836)) (node (lf 11585104751532957909018) (lf 68726792233005) (lf 3539327) (lf 11585104751532957909018)))) (node (node (node (lf 1597587) (lf 138551150084252) (lf 9298240007368015970476) (lf 1105999)) (node (lf 46731190509573) (lf 7315529805) (lf 16443547861) (lf 16912449588)) (node (lf 1335331) (lf 15101288661) (lf 3514795) (lf 14227767368)) (node (lf 4228243495) (lf 61029942616103) (lf 3318163) (lf 4228243495))) (node (node (lf 188423) (lf 140200551866527) (lf 140203773485287) (lf 17046683655)) (node (lf 1220745) (lf 1695943) (lf 16980599003) (lf 17046683702)) (node (lf 10773348923200854310916) (lf 1135030266031145164) (lf 3326235) (lf 15435874383)) (node (lf 11216124826914795126800) (lf 7047258185) (lf 3441009) (lf 11216124826914795126800))) (node (node (lf 112711552835717) (lf 1859779) (lf 132507057856721) (lf 126454307012636)) (node (lf 10805813403) (lf 14430134419) (lf 69827243663455) (lf 589888)) (node (lf 11879637157) (lf 6510338081) (lf 3326257) (lf 125358687682646)) (node (lf 12550824099) (lf 1941613) (lf 3219847) (lf 12550824099))) (node (node (lf 5436088337) (lf 963883583311200390) (lf 2007267) (lf 131952938975276)) (node (lf 8191210140627843104918) (lf 6510272597) (lf 141304358904033) (lf 14362001475)) (node (lf 59926672416811) (lf 15772442787) (lf 3440961) (lf 138554572243056)) (node (lf 138001394393259) (lf 132507057873069) (lf 11543830572) (lf 138001394393259)))) (node (node (node (lf 4630618117) (lf 35738356244511) (lf 69826572574827) (lf 14362001415)) (node (lf 10537312403) (lf 15906513101) (lf 3080296) (lf 548918)) (node (lf 2886000675) (lf 14698586269) (lf 3211535) (lf 15435874376)) (node (lf 11745452199) (lf 9076870068535266394310) (lf 3539297) (lf 11745452199))) (node (node (lf 1237127) (lf 175926223028272) (lf 1974385) (lf 10469425180)) (node (lf 102815008792731) (lf 62128917192777) (lf 17114816699) (lf 12482838586)) (node (lf 11611185285) (lf 69825498701855) (lf 3277089) (lf 16912449615)) (node (lf 11879686289) (lf 15638257893) (lf 3391859) (lf 11879686289))) (node (node (lf 385041) (lf 55530236715013) (lf 8892402629997261095088) (lf 11543167020)) (node (lf 2214846491) (lf 1531270608053633044) (lf 1720444884026638398) (lf 14362001472)) (node (lf 1908913) (lf 17248821471) (lf 3473717) (lf 125359358771296)) (node (lf 169328347856916) (lf 68726792478765) (lf 3441021) (lf 169328347856916))) (node (node (lf 14027202705) (lf 876635) (lf 2023651) (lf 12482723892)) (node (lf 35736342732817) (lf 794711) (lf 141304291786976) (lf 15301640259)) (node (lf 130303739076749) (lf 13134568226422340206660) (lf 3178821) (lf 130303739076749)) (node (lf 7010609527555859234970) (lf 139104396091621) (lf 1105974) (lf 7010609527555859234970))))) (node (node (node (node (lf 1106053) (lf 9224227823600260169882) (lf 132507057627309) (lf 548871)) (node (lf 5570207763) (lf 1925325) (lf 2056371) (lf 1695796)) (node (lf 123705863954589) (lf 794697) (lf 3252619) (lf 16107724912)) (node (lf 8707709974640019669132) (lf 9003074085041039229124) (lf 3342667) (lf 8707709974640019669132))) (node (node (lf 13221568645) (lf 69823350956079) (lf 110621361578709332567638062) (lf 15301927012)) (node (lf 1237015) (lf 1679501) (lf 8389615675) (lf 14227767350)) (node (lf 1351717) (lf 16980385997) (lf 3178773) (lf 14228774996)) (node (lf 8781505959783715651750) (lf 1908841) (lf 3228009) (lf 8781505959783715651750))) (node (node (lf 1155085) (lf 565315) (lf 13577312605488510992464) (lf 10469572636)) (node (lf 981871590655615122) (lf 1080978823360118928) (lf 208915598884972) (lf 125356808634426)) (node (lf 56628540137507) (lf 123710025162911) (lf 3309863) (lf 123159530176596)) (node (lf 3691421747) (lf 7449960491) (lf 3424633) (lf 3691421747))) (node (node (lf 1302663) (lf 125908377182341) (lf 1007699) (lf 11543371820)) (node (lf 4228112407) (lf 52232641372183) (lf 9445881521099734106302) (lf 16912449600)) (node (lf 102815948431523) (lf 6778806307) (lf 3522871) (lf 126459138850916)) (node (lf 1396149973036613654) (lf 68727060930605) (lf 3383707) (lf 1396149973036613654)))) (node (node (node (lf 1204359) (lf 139100905906333) (lf 139104127393965) (lf 589831)) (node (lf 29139004465171) (lf 1925315) (lf 9224480056518695862450) (lf 15301640244)) (node (lf 123705863938193) (lf 2056411) (lf 3350935) (lf 17047249022)) (node (lf 4228259887) (lf 9003074083391570215076) (lf 3211615) (lf 4228259887))) (node (node (lf 13221798021) (lf 69823216705567) (lf 140203907735783) (lf 16107233392)) (node (lf 14429642899) (lf 778319) (lf 114248139091603012690067514) (lf 15435874358)) (node (lf 55528894341157) (lf 14295867549) (lf 3277079) (lf 15034081376)) (node (lf 35737416605713) (lf 7584161895) (lf 3309935) (lf 35737416605713))) (node (node (lf 112711552868493) (lf 1614019) (lf 13577312604388730732592) (lf 117658213859356)) (node (lf 1279039888305635340) (lf 14698586323) (lf 17249050861) (lf 139650460008506)) (node (lf 15503515811) (lf 9371954918371161129118) (lf 3457325) (lf 138552693194836)) (node (lf 3959873587) (lf 16040943843) (lf 3539321) (lf 3959873587))) (node (node (lf 2214731789) (lf 1630279) (lf 1666398938913718322) (lf 123156845821996)) (node (lf 14966579355) (lf 1108007568553951382) (lf 9408965512754617893054) (lf 1695811)) (node (lf 1053937981860438178) (lf 15369789603) (lf 3350935) (lf 131956831289446)) (node (lf 105016045559987) (lf 110016382146554406048989228) (lf 10469212167) (lf 105016045559987)))) (node (node (node (lf 1597603) (lf 1564735) (lf 9298226494919463764140) (lf 1695879)) (node (lf 46732801187861) (lf 7315497029) (lf 17114783975) (lf 17046683700)) (node (lf 2617548835) (lf 16980386011) (lf 3547567) (lf 14362001480)) (node (lf 7449468967) (lf 13208364209916567371846) (lf 3342687) (lf 7449468967))) (node (node (lf 319495) (lf 105015844126878) (lf 140203773485231) (lf 17046757502)) (node (lf 87970997764232) (lf 1827023) (lf 16980598971) (lf 12482773050)) (node (lf 11611185315) (lf 1008926177527169180) (lf 3522845) (lf 15436734566)) (node (lf 11879702701) (lf 7584161865) (lf 3457393) (lf 11879702701))) (node (node (lf 112711552966797) (lf 1613893) (lf 141303419347121) (lf 131951865233436)) (node (lf 12684894365) (lf 14698569875) (lf 1720444884832075870) (lf 647232)) (node (lf 1450151) (lf 6510223393) (lf 3375413) (lf 131955757547606)) (node (lf 12550824083) (lf 62129722712165) (lf 3375485) (lf 12550824083))) (node (node (lf 5436219409) (lf 1035941177349128326) (lf 2007251) (lf 138550008840236)) (node (lf 1318945) (lf 5839167561) (lf 141304224686305) (lf 14362894422)) (node (lf 59926672416805) (lf 1876069) (lf 3506497) (lf 139654083887216)) (node (lf 105015911276699) (lf 139104127639781) (lf 425991) (lf 105015911276699)))) (node (node (node (lf 2483200005) (lf 69823350956091) (lf 69826572574823) (lf 14362402902)) (node (lf 14295408787) (lf 1679557) (lf 2056315) (lf 1597494)) (node (lf 11476967587) (lf 16980336797) (lf 3244303) (lf 16107044936)) (node (lf 12819226795) (lf 9076870068535266394278) (lf 3391845) (lf 12819226795))) (node (node (lf 1368199) (lf 175926223028256) (lf 62129856946281) (lf 102265050841116)) (node (lf 102814874558611) (lf 132506252353741) (lf 16846250171) (lf 12482895930)) (node (lf 15369347237) (lf 105784551419033653416149022) (lf 3326241) (lf 16913129596)) (node (lf 16174686381) (lf 16175145191) (lf 3424627) (lf 16174686381))) (node (node (lf 385055) (lf 97926090784102505085681668) (lf 9445818464107209818288) (lf 11543248940)) (node (lf 2214846487) (lf 14295916741) (lf 141304358985967) (lf 15033172032)) (node (lf 1044931881714614408) (lf 17248821457) (lf 3506485) (lf 126458870415456)) (node (lf 169328347742228) (lf 68727060930661) (lf 3473789) (lf 169328347742228))) (node (node (lf 7674638256168252833928) (lf 12175328519692063703106) (lf 2023635) (lf 524340)) (node (lf 53330676293661) (lf 712777) (lf 141304157569248) (lf 15302418532)) (node (lf 6936768500368374268044) (lf 13134568226422340206628) (lf 3227975) (lf 6936768500368374268044)) (node (lf 9224227824150620029098) (lf 132507057823949) (lf 12482723847) (lf 9224227824150620029098))))) (node (node (node (node (lf 1204357) (lf 103916399599773) (lf 139104127590605) (lf 1597447)) (node (lf 1812127763) (lf 1794255) (lf 1859795) (lf 14227767348)) (node (lf 15100813471) (lf 6376087579) (lf 3260675) (lf 16912449603)) (node (lf 8707709976289488437388) (lf 9003074085041039229092) (lf 3391829) (lf 8707709976289488437388))) (node (node (lf 11074117765) (lf 69823350956063) (lf 132507192090855) (lf 15435874311)) (node (lf 47832447049751) (lf 1695823) (lf 8523833451) (lf 14362001462)) (node (lf 29140078338083) (lf 15101173917) (lf 3227925) (lf 14362001487)) (node (lf 1450033) (lf 62129454243941) (lf 3309933) (lf 1450033))) (node (node (lf 86321394720901) (lf 581699) (lf 13577312605488510992432) (lf 10469629980)) (node (lf 1286173) (lf 1728595) (lf 25502392442) (lf 126456320278586)) (node (lf 56628540203047) (lf 140202833862815) (lf 3326247) (lf 125358553464916)) (node (lf 3959857203) (lf 16040960235) (lf 3449251) (lf 3959857203))) (node (node (lf 1433759) (lf 1026937276964839618) (lf 1007667) (lf 13892943916)) (node (lf 6375596055) (lf 122609976631495) (lf 9445881521099733975230) (lf 17046683712)) (node (lf 129205167038635) (lf 6913024035) (lf 3359035) (lf 131956697071716)) (node (lf 1531963) (lf 68726792429645) (lf 3408255) (lf 1531963)))) (node (node (node (lf 1335431) (lf 103916332482716) (lf 9298240007368016167116) (lf 1105992)) (node (lf 46732801122323) (lf 1925339) (lf 16980549861) (lf 15435874356)) (node (lf 15100813457) (lf 1794203) (lf 3416479) (lf 647240)) (node (lf 7449485359) (lf 9003074085041038983332) (lf 3277151) (lf 7449485359))) (node (node (lf 7231862348606289805445) (lf 96114251522628260181950494) (lf 132507192058031) (lf 16912449543)) (node (lf 14429708439) (lf 909391) (lf 17114833147) (lf 16107044918)) (node (lf 55528357404677) (lf 16980287645) (lf 3293463) (lf 15301640271)) (node (lf 62126769446957) (lf 7047274569) (lf 3342703) (lf 62126769446957))) (node (node (lf 95118293049477) (lf 1630403) (lf 141303419363565) (lf 123155772080156)) (node (lf 1279038238836817932) (lf 14295916691) (lf 9445872513900345131196) (lf 548928)) (node (lf 15503581351) (lf 1843297) (lf 3178801) (lf 139652204838996)) (node (lf 3691405347) (lf 16040943787) (lf 3187075) (lf 3691405347))) (node (node (lf 3288473613) (lf 56630687899719) (lf 2023669) (lf 125355869110316)) (node (lf 14966579351) (lf 1108003719927611542) (lf 141304359002353) (lf 14227767363)) (node (lf 1417261) (lf 15772475619) (lf 3375425) (lf 138553901154406)) (node (lf 105016045559979) (lf 132507057873125) (lf 10470088732) (lf 105016045559979)))) (node (node (node (lf 873787397950718084) (lf 35738356244535) (lf 9298240007367613317292) (lf 14227767303)) (node (lf 46732801122309) (lf 14027432133) (lf 17114783959) (lf 12482723894)) (node (lf 2885984291) (lf 15101288605) (lf 3383707) (lf 15033172040)) (node (lf 7449600047) (lf 13208364209916567371814) (lf 3490145) (lf 7449600047))) (node (node (lf 581639) (lf 139650795946142) (lf 140203773452463) (lf 94568469331996)) (node (lf 1269787) (lf 1958095) (lf 17114816747) (lf 12482797626)) (node (lf 15369281699) (lf 1135030266031079580) (lf 3178785) (lf 16107044943)) (node (lf 132503030849709) (lf 13282160193960349040712) (lf 3482023) (lf 132503030849709))) (node (node (lf 918820095555379332) (lf 55530505183301) (lf 9445818464107210014928) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 1744981) (lf 1720444884832075838) (lf 1695808)) (node (lf 1368201) (lf 1585320401457250336) (lf 3391797) (lf 138552827412566)) (node (lf 102266595197074) (lf 68727060930667) (lf 3391869) (lf 102266595197074))) (node (node (lf 11879456905) (lf 745539) (lf 2007219) (lf 139649520484396)) (node (lf 35736342749213) (lf 712789) (lf 141304291885296) (lf 15033172035)) (node (lf 11068532859376786292772) (lf 59930162520101) (lf 3522881) (lf 139654889193596)) (node (lf 105015911211163) (lf 130307900350637) (lf 1105972) (lf 105015911211163)))) (node (node (node (lf 4630683653) (lf 35738356211759) (lf 62129856897071) (lf 15033171975)) (node (lf 10537312389) (lf 15906480325) (lf 8523849851) (lf 589878)) (node (lf 11476983971) (lf 15101239501) (lf 3260687) (lf 16912449608)) (node (lf 16040452267) (lf 8781695141208057757862) (lf 3424613) (lf 16040452267))) (node (node (lf 1630343) (lf 1441187619047604256) (lf 62129856946225) (lf 10469507100)) (node (lf 120409073885339) (lf 132505178579089) (lf 16846119099) (lf 13893058618)) (node (lf 15369281669) (lf 105785658223678075989245982) (lf 3178789) (lf 17046683727)) (node (lf 132503030833297) (lf 16175145189) (lf 3252619) (lf 132503030833297))) (node (node (lf 9961593105864873607174) (lf 125908377247941) (lf 9445818464106941382832) (lf 11543273516)) (node (lf 4228128799) (lf 1098995421161226388) (lf 141304358887647) (lf 15301640256)) (node (lf 1400875) (lf 1153045214564843680) (lf 3522869) (lf 131956428636256)) (node (lf 1396149973036711974) (lf 62129722662989) (lf 3506557) (lf 1396149973036711974))) (node (node (lf 1204243) (lf 1695949) (lf 2023603) (lf 548916)) (node (lf 53330676293649) (lf 6510256201) (lf 3162371) (lf 15435874371)) (node (lf 8707709976289488486564) (lf 13134550210374361710628) (lf 3195211) (lf 8707709976289488486564)) (node (lf 9224227824150620029082) (lf 132507057823917) (lf 12483354682) (lf 9224227824150620029082))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217e052833905d921761e7816c90b7123c09f838690b304d40b2817c90af05940914855893e1362429c5cf09fe000a428c18b03bd213e2e285c70b65213624a842d0735212e24a8371091916162c2827c909307140f145618ac20df22eec1c503b1168613783988ac317742d0451b8a36017a28bc5610a2e15bc11e47a586c20e523cdc4af0e8212c4386879b0f4a1d3a423c0ad011121161dc83868b03160413e484386061c82420c3bb070d1e6e257870d0e8212c4180879b0ec520fe1b5879a907b08240b3818490570da41dd882a907706bc1f284a5042e131441cc7b9047520d6019803503c5201e26c8807098d16660e285989013133c14e88088f2306e42b5c79103b108be02f822f0a3e16ac2b545258006026427f85cf0a491ef632283b50ca906e632185ef09360e94412864f0c8a0ed41d983af0caa1944329836903720c0c17e864b0c9a124c24c83450f7a005c09b814d070e113c1ce47bd859602b41ad82ec868b124c09f8265071506e624d8645075e194c1d9865106d20ed432a88250c9e0e9432486430bde06e4160830305fa192c32682cb09321ef41ce814f068906e624d8645075e194c1da8655104a193c1d286490c8617bc18182fd0c9619341658499106a07040dc834580d20d1441bc0af05d920d622f87bd884e1ef2419c42907e2115a418c42706de0e6a417c223047520b63e08814905704dc1c345e38bc617942aa48298f5e1752413c1b900d1209618286449047028c16f4821890213923fec4af0ff9207e160835e903b0c0c322481b838e076240cc36106f9205e2e98500902b127c26247ab8b8e176a076c0ed06220d322c5c4ab03d116263d581d88a271d2c27a87448a23171c2c444658ab2157428885130bb6162c2324813845207822bfc57f04f920460e6821703d5203e118823300d120360b282028a1b14342c2480b836a01a2404c4b109660a42403c7d70ba920161b48384900710241c3480187f60e1a3ffc15f07a11ff621684e48ff70bdc34447f98f5a09023fbc49f07d213122a5c54b0b851fd62bb82408fe71294263446585b6119426347f188f207fa2cec1790b3a13122eec5b70bb914d63d5837e8a2b145429a459d8bba15362db854c8a5f17642ce450b8a1614ba3f2c493090e0db43f282de8f8b14442e2849a8aef15dc3e2849a8fdf0ec424d454b8bb2152a287c50f0b391fb63c785708fd70ea424d46f18de2005a3f4c3ad09351f9e1d2849a8fcb027400b46b9859e02222cfc5c70b3d17fe35c85ff002d1f8e1c984d68fb31f6438c47e181da03123efc05f04fa146c2e9857e8fbb1ec40f047b38f7209022ccc2230f6608ea2cbc5990b2d1f6e16582ee8fb30efc38e45658a2a1592022c045030d1f5e2f285e28fab171c2e247d386d20eec1ce47d185960bb23e7c5150abd1f3616582e88b7311b426385b90bca17523d0c2f70e29029e05384290f42125c38a87110dd61f3c3be47a18f421c7c0538431085a1b4c341869f038a183c38886eb04ea10a427382150f9a1f4428b856f0baa08f407a835f058201a42638233094a1aea3e8c7cd042a1c44375856103c2029417887150f9f0bdc3de87128f9b1c5c3be830105d20b2c38947cb8b7211b23e4c467098d148e02f850d0a45155e2ab850f8a1e170c24d47c7825a076208fc11f02a11f1628a85cc8f870ffc1c347c18f3a176a3dfc1c703b51ef6189831f05211eee11e87b98ae2175e2ec85d68f6f143c2eb84c685ab0b5424645a38bca168a3dac3010e2d1ece0ef87b18ade1ebe2f285608f5b17142e385728a0b000c02f85010ba6146a281c0030a0a140a3d0c0a708521e823d5c55b0b6e16823d0c7110dd61e6c3d287a10e2d1ea60e281da8f4f14542bb47a586320cac14847a3814a07823d0c3010e25161e2ec85868f370c541928290814f138c24b80a70ef91e5e030806304691e4e001827d0a0616fc2c040a789c6029c38f84970e2a0c8417b8712814f1b4c27180a70cc6125438d869f092e13a410a847b08de1e4c38c8797074a1e6c1e98459070e069c092823b0d061e7e2b981c503b21e7628885588f370e9438a82150c1e1c44375877d05ee1c4c3cc879b034e06e411d80690ae208cc28786bb0bae1e1a3cdc45907fa0fbc18982908f330b040e0845e8f2f138c2748215092a1c6c05386630f261c6424d85c30b8a143c28885d70ae608ec0d383bf08b21e561e984c88f270fa41d4878d89361e2e2e1810d8a1e175c26440a789d2138c08684030e3e0ffc38c843b0d3e125438d83a9092e1c5424d86d307a605bc10a80a68f0f129426240a78e1e18342e1850f0bae170428b8561098a119c3c380a703c11e0e262849b0bae17642e1410d89c61a7c0b784950e36125c38a84e9042a10ec387860d0f16043411886bb0da6073424d85c10f0e145c053856103c1043627184950e361e2c34f816f09d2085424b843b0c1e1c44086878300d203643c686d28f23170c3c7c5d90aad1e36387860d0f0e126a3c5c3a50f1306f422c47878b82171428b85110ac215cc0ef823b047a051c038878580be06cc28c85cf0a9d1e0e0df845d05821df2086c1c50d050416086810500d1047608e816d051b0a3400b4781828e107c1cb477d8efa1dfe17d83050e291df63a882fd0e2d1dee3bd8765075a1d9a3bdc3b107521db23bcc1af0475) (ReplayFast.packedGroup 6 0x20242408384827304e40a0828c87430da41d048dd814a0ce43404801877e200246dc697094a1ac2236c46d0bb5236611080f9047922360e9888c91af075405e81fe8d73025435c48278382209a35cc2230d7121e60e2822303c1182e2ab81da857f0a7430541cf839e074428041bf837e0afc43c48d5892e234e1a187cc91a311cc24382de919f1ecc26448cd898a1f040ec40db843608f406d81ea8b4f10a425b84e286cb16041b2850287db08a426b427d87da09f42d348cb8ece1d6c279876a919320d42fc48c785520abc22247ad8f5a08ea462c2d109190f7e1ef857e8ba31cf400a800b002617422f9c7250be5226e461889a881b100c20688c091870fec20388c18e7200540058013002d226e3b3873108020054005889a9163100c45848bf8ce60fec33748bd8caa0fec32848bb838e07aa45cc0fd047922de45a877509ea1d8a45ac4f109de1d7a459c2a9055e112a458c4090ecd22be12882530919229e25580e7114d22b606f80e109b1135615782ad09a922ae124824b0f9522a6255822b0842135a450c21d09b1106e10e88a087ab106c1ea8446914f08b426c48a58fda07622f9c00b0be5225e36b8896844f1efc10e822690bb002c42e42278fda08f2112c225044e142244cc6851131228e35180150016004c2e748a18956227e20e84d68bff002c2ff489d8cce19cc20085a58016169244dc0130b69226600a8013001616fa44bc0150026002c2e348958a6616522a4c48705d90586001854902c1169600980150b4921863eb84d68bff005400985fe90bb005400985b68be700542f9484787160e1c14f82688fe31254219839a8f57081c025817c816702cc0ae470d8eb604a4384c6f70e56187c282470583560f5c3ef4701858213cc23046fd82ae02d237cc5230b291bd6219836f07a1103e132802d081e061a378c16510c20052375c1d50f56004a34ec69d0e591b4638883050e591ae60e2860703b61e3c2b1469d85f61ca2340c2eb05da126413a466189260dac246464383aa074c1454635813a211a301c1c90396140a03ec4bf0c0607fa020c04100f918c623f87f08c5b124c1c6461983aa1ae2044c1d5059e02ac06080888c2b074c101460b88e2120c16f4607838a07821d1c1c503bd0e7e1cf847b0745180e061828a8be7004c2ec45ef8052015a29fc8530a0614fc2c083e70265005e31680168ba718842e945d18c6217422e7c5fb0b9d171e30185c68b7f17dc2df45d98c321bc22dec61d0b7916ee31485ba8b6f17bc2db45b58c4a16d22d5c6350b5516962f985a48b27183c2c942918c2a0a422b6c0310ad9093e01f824e84871824121411f807a047a139c2b304e509d6159827484e30aac12382708523182c1484015802a0a42005c00b0521004e0098290802f1c1400b45d38df2005a2e8c709002d173e34e80168b8f1b4400b45bf8d02005a2dec6f5002d16ee38080168b6f190c00b45b58dfa005a2d5c70d002d169633080168b271bac00b456d8c0e005a145c28b002d093e12780168487090c00b425184a2005a140c281002d0936126801684a7094c00b45538ada154a2a3c56d0a8d14ce2b6853284fb164c13e405f8b26017a001c593000516462c985908a0f16ac28345838b7e16922a1c5bf0a8515062df85408a5716fc29545278b7e149a2bec5bf0af912b62e984ac8aff174c2bf45018ba6140228cc5cf0a3111b62e3846c8a3b176428e45218b6e16d2256c5d1095911b62de846c8a3b16ec236427d8b0609f202fc52100bd146628c805e8a13147402f40038a12000a283c5070005202612688088fcb094c3f2483f84a620fa21bc495086d0e261dd8388907b0fe441e483389de20ca40cc3a91031204e0e68812829300d40a4414b806a052a212c2af0849108e1578422867f0ab419f433d855a0cf212ec24504b909c601b8270815300cc0544269849a09a2162c2b105890b0e15882c2823f066c08f4151807a05421a6c2b50699099e126826684d70934135434b856a0d2a139c24f04e510e615b843884eb093c13a4817833e2172076c2b501d917961d786ba8a3f147c02f45798006205c29441a5829e0692280c501000515a62bc85688acf17942b3480b8376202a449c48107392246234837c89ff000c09984ff0b9e14fa3e5c5e50f95223e0df81b700d122360b281fc90c312f40fe45518fae170229dc5510b5614ea2e2c5c5093e2182445c30d0612139a444c48709060f42443c2070f5712f40b381fc8ab31eac2ac4885893e1e0a441c3ff071d22061818662879712f41e383cb11021392090c1210919220623f81fc8a7b0c0c34f450d84fa143429e45378a6e017a43fc49709d91ed618187b48a6f14642e7853690fb0ffc09e838e90cf10cc2724821812a219a23ec41908950bc615a82b106bd0bae175847d05e1147e2d5851e840310b4410884c83f7080424281fa8f571eac3f9487b8096035a43cc40508b921de21483f308b91e8e10a87a290eb127c263455f893617342bc855f0f5121ce05682ec90e30f4c3c64389827a0da41c4486f853a0a8c1c44863893e218a275c3ad076a1c6a185c30b06120ba2274c45706b211e6275847909d121b618186d290d711bc2714869856e0ac422f438f871e11cc1c442bb8576113221bc14f086e0e72433c86303b521961b4884c90c71564430c7ab098d)) (q (ReplayFast.packedGroup 6 0x6c43768611054e105c2e085cd0b861ebc3e785d70bba1ea428c8711803a1bb430882a7047a181c1d1808101ba141608a8504882f055424d83b50e210bc6351856f0ae61ebc3ea8735082e0e8c0a1815509360e941d682f08e6b055424a82898fd21cd2143c155098210ec1438289056a09fc15b823b0482085410f8221082e11e424a849709fa1cd439483ad0936170c2eb873901f6217419187248e7305541eb86ed0c220a9c29188f511e61612392c2f70e491b461f284c482f725240ee415582f61b440aa82b18e4a0c0c3884155856e0ac40aa873908ae13cc3a086d708b6069c38882fd0e5205643518735105e0ebc2bb4417856a09fc15b891285e3105c39a417b8dae05ec39e86d10562055415b873909ea11740d383a5093617343d3824101ea0bc23d6c7ad09351cc610b88b882f70e9439c868502f6199c24d85cd0b861f3c2eb857b0e6105ee36b868502de0e940bd82b5056e126c2e085cd0b861ebc3e785d71296132426388750f92127425184a10e8207643518871042a254c2764871803a1bb430882a70746181c08a80810a7d05ee24d85cd0b861e9c2eb817b10ea1d020bdc1550e720ac415a82b709e6117423c81a702f5203607f85228e630efc39845fd82762502159c1cd1299056615982b50bf9055639c8159050e10342028155101920a64848580901b0ffc398880d0e6a0ea443841558e720554342873902b20a1c206840507a61a8c0a186d109e61b5c3a0895710522052434c08103c505661e9873912aa056436b868510d21cf40a186d109e61d0440a85d50f5e255c35148698e72056427a86d082b3255439c815582b205544344957838a088c0ef49558cce1ce44ab89550e79244e10a8217122613b24aac80d0e6a0f4c3c5895492af1ce44068735050e0a244ab889a90331f3c40d45898b120df2287c3a9025a143c40c495787a60ea424d85c30a5e2064096868492ab126c1d7871092a7125c34e491f905e1ee440a480d877a105a1d3c3ad0a1e0e9a0bdc2150475048e0bd820702ca048c09a82a3030918563f687a882f7081c0078009101a0594091801502f6185242fc86d0db1216623481de9017217c26c46f187ba2212091c00f00122034103805502461bc22b5c14d123d08de24d81c50ad505ee05d800f10162162091c165001e0024406820703a601540258015101e0dcc30a84bd01d608dc09181a302f60f424a8c1c5114a20ba4a7c2a3099d253611481de92971e3c2eb87c903b525260488602901b081c05f84bf0c8620324a3c45f053611624a2c12b0c0520b641681dc928710a423c4941809e061a30ac4bd0c2924fe1f78386927b058c0be493b87e2133a439c2d310e524e61f384c8926f0ff41f785d08a6f14dc080491f83a60dc409a885684d7247c1354935840e07fa499c43108b1101620283f30ba124ae0b383f3084e0f42207c49311a20e12130c261081d01f6006807c922712ec25b84b90bfd105e15982b7073d10462088285082d23be0d888ee881f00a42074257848a095a47fc48f12550976122825c8de3074c3784201892a080203ec4bf00f923e624b88f8908b0da44224801891e200231ac2d30c692276206889c91870fec47f440d87f2103245fc3f5118522c645888be8deb12dc37a47f186de1fc22d2c6670b4917fe35f85fe8113027404445ef897a244a150c2a10bdd09d601f827487571d0400583aa9263059c10145178a2e0e8a497c7c109910eae3a08015002616aa0b6c36107560df203ec0c303aa0044003828f00fa05b4101444980e601c4224492d88f611bc1c348e987a623a2495c265071a0dac18c832b00150e861dd83a092530fd4267492787ca1da2139c03f04e50e9e09683e1074d24961b8814d073916861d583610b41095e12b825b0f25248e02380d692430d141b5891f865a0c6c005426b85be0a74135491d824e140a48dc3e51029246636c81af0cd1245e37081af0ce106762a9858482db06740b643a786c20e9c1be491581fe08e40f4811703121412403c339100d2176324885c922712d425f85d0824706740d08122918b12e424b88c492230054009800b0522075c457436589420f64262436386c60d922b0c5610fed243e47a858090a71f240ec457b825a0fa40ec846709890976429857b04b917f624c87cc8aaf1aec1d985fd06060c1436086c30aae076424d85c30bae0c843e486ca921b150c2844909811a140a35ec18f03160e5a2fec6bb0766242436585fd0d7a242e2e6849a8d7b1f3c48581da8bfb04b409881290bfa1adc35e808d0936170c2eb84c907b223d429f4909860a2424361490b838a1a5a484c30306421b023fec4ef092a1ff2483c1290262180c280808d03b524160ec846906fd240e0948502920304b40d948ff877223f61b4848f070923ee213836f07392026247880890cb0ee443248f9868613cc2714705885a125427180f109c9146610f82210a31153e25083db0989146628c854f098e132425084a30e0a1f7c1f581b28e0b0f8c38248f7852e09a247ac4a3098d23ce1f184c88f6f127c3db856291e308ec12088d9043e03fc3ef48ed912207621ebc3d711d923be0d587050fbe23b625084c491d7205411187ba91d309541bd48e7913e118c1ca48e391c60e12472c36f0919238e016826891c303f41ab48df87c2111a404c3fb099e) (ReplayFast.packedGroup 6 0x127c3f188a58b8a126a3ffc5d510e91f8e11187af0fae1f8c4ab40ed807203b4345469d81ee241a265c41d0b461f5c47340ed80721aa436e81c50f6a1244111871701da1b0c4bf864f114a0e941d783b3076a1d743ad875f06d20d141fd88010246230c4158125041e097c2e985dd0d3a155418c85670026132c2c584270ffd25fe19787b481db00e438b86dd0d521ed42488621065e193c45283a5075e0ecc1da875d0eb61d7c1b483fb068a20ac2e980ed0ef922960e28223093608dc2e085cd0f5e1e9c3e7860712ae08ec11e81db010204540c580f700e2024438447b580721d163da87448f23216c134473d86d6229231ac0950a6d015e1fc820902ce20f40bf81bb00ad00e601c8353860a1b4a076c2cb03aa02b40768634807300e41a9899c8a530ea411b435384460c141a9871e8a2f0c1438f435386a621d201cc03905f30c1434140798d4e0be434f40398efa0444197899d04460b5c182879101fa22e428b8571006a1e3c2ee87a9022a023404883190dd2088c45c856f0f5e21e4052811105960b8403c8501007214a4340873d01511e460e285ed0c8206e43c885c10b9a1ebc3e7895710f21ea4040897e933b0c1434f49078a361424483817a86a717542f087d70f4e0d4c42a499b838a2082088c30112bd01e611180c701fa22e428b856f0ae215cc0a187af0f1e1f5443c85dd0f52126c0528081024a007408a808b074a02d4280815d0a5201e405480d902211e961d487a481db03b43404999824a1772156c2af055a136a4cbc13d125924f60da893c932b14ac054480b8f5e1f5c405860693271c1c24f88aa818b07f4062820293230dc40e9897691bb1ebc3eb81e111ba215228ec0fd0f7501ee03d845881d70c6440740c581d60312163c2c70a39263e05782ea85ab075416a494f929e133c18e898d87e217ca4c5c1d5017a24c40094615812a185411e4989835a08fa447c319111d261e04a87a8901b03e440647bb8f7621d24c2c033006a07924c1c0730a6d260620489148667013c06b802f061e0cca4bfc01d022a14924bec1c9039614924bdc2fb0db525e618086d892d7002c134458988ce118c2c4496986de25aa47fc5cd0f9e1efc47f881a852b02ec4b4425d852a09724bbc4b5092212320acc1590c950d4e1a9823c8fdb1fb40aa49758b5210924b9c115073125c60dd806892df08f411d8071035214da47fc01d038e087425585c10b9a159c3d381eb02aa23fc11d494182062502269c46309a60e5a4b6c3ff0c62061a48ac4b5122925ae0b383d092d3040c06b495d863a257243dc00d017a21ec034496787621a324b2c0810a49258e07b80fb0a1105ee0bd81d892c30a7447248938142224a472c8c307f609a401688448fdb1fb440d48938136027c2ec483784c600ba3e1c4b111c906861a1842d077a13cc3e188930f3211e424181a1106e01a24afc3050e2523fe04188fe92bb0cc4005495b8926099441148b1897222c2433c4b710cd256625c834909d9255625d88d686670a74199414184ca05043164789877a1e224a9c4b90692138a03dc07b0585200e247813d1005253630686e90e1e1c6448185089293087c0d5823a9283042403445b58016004c00a85b49257059c37a49218636203a48ac209099d244e05782349223000c2d6490988ae198603d84588a1b143408042ff8cc2203a179c90905e60bfc38a49098e860be438948ff81f2245247cc5d710e922c61a484e6912710b41de889311f122961fa838c911f0cac41f487f90e21d9c1d9871c90e30ed41d8871884ff0b5c0ac827e90c7203c1c5484b8016004c00a85bc907f004c00580150ba5209e126838a901f099412f82910026005412648098026005400585ba871f097c205838e8f8710b447c4741802a164a39ec0d906991cd621880688e5b1d14194864a8e530c742f94725827a19c2388c369027a0e2a375c42d07390b7624382dd0719048e09e83690f850116022812284d7011413546d7808a23fa35fc04512211a8e02289208d3b01144044685808a209a005c0450015004e02280128ccf01143754015808a0052324c045101d18c6022888e8bdf011441f4069808a01a2082c04502090bc625d81d310950ade205814104c60e3a15ac86303b10ac61b784bd12550a26458867507fe1dca143c8a5048109fe3a68657065a0c6c2e84159865e0c64195885c82ab087411e404585620a1c39e832102aa011434e872902b20a2205bc2170475011634281550dae17343d382870e7a0ad415b827f09221c4410a85ef0e6a1afc19783210c921cb407e8241034e06bc3338045099a11e41784045850e1cf410486d70e5a03f428a87cf02aa10ec15a82b7099e13ec27686a30c62177405b8125008a03322f7c2870e7a12bc25a8741043a1afa13fc6d7050e09fc39a86bf0bde1c943948711042a21c4178c2f10e8121c615a82b710fd1c4635181550dae17343d3823b035606c43e785c10f5e177438887a88e7303fc0d882408e6b1a8c36b85cd0f9e1efc40d81550f4e17043d78217047606c40d587108d3b0b8434e4287850e1b5a376c4430475184624d84178b860a9e2eb87f2850f1a141438741054e0bc611186a2854f1a1414386a30e82127c263849f02aa17542f087af0fae1e9c3e783a309ae20bc2ee87a9032a06c4388428782aa1a8c17882870356))) (q (q (ReplayFast.packedGroup 6 0x8ec11e80710fee06a42ea87af0fae26141568292803716b41d9851f069e08ec11e80fb01ee1c7c24f8875003617540c788608a3f15c42eb88750e3d006e43a82f70baa1ebc3eb8985055a215428f801b0b1e09dc19e45ad8936170c2eb887500bf1c1c2e087d7055a1ebc4c289ab0d25006e24f805b098e17142ea849b0752017c00d4561812a14ec0ed823b047a023c181813108ce03ec07b84d7031e253229dc09503b904060d9853b02011436181850c8a8f088c3528539844614f2298c2fd0e850e0623483808a3b19c4022898b0b75144604587a889a72644269450d8e26016c38e44d392ee12a60ea824e894f0fac1ed858487ab04b41ea41f7809607dc3d5443f87fa0e12210c4bf101d0a9e153857087bf088c28e43d587d215821e1c36b127d00b6016824c859315c42b185e7105e08f41d1807103160a4a159c3791029033e196831b1315024e1d783a90e3100de01b80350731017e0e687af0ace1f5c159858b09ae06541e284410846151c2d7401b893e269c1a7805b0f76131c07b80fb0baa17842ed87d70f4e145428884d709b220bc0c7851f00be146c2c785310b5a108c13d83c3067a0b242dc81d1039e02e404982db0036033a172c00b002a22ba12cc8d70b75016e21d86a100b609642b785730f5e159c3eb87d505ee126c3768303075a129c35d425980b60b944d3834f08761a8421e832904b10a4e265853684b3191c2f681b90c7a170425587d71369016e172843b087a269c02d85730faa038619481b880b7269c21d843d065210ec21e86a105ca1de431b805b075a0ec432982470ca1016e26989a7087610f435082e5037217043d787790c72255c3038637069e016c0d381b1035603843288325062a04f43f1885c81c306e42e1852f0b821f5c2f6864701c2039c26c84db08c610fc1bd82590c8903863eb829280b7134c4d3843b087a1a8417281b90b821ebc3bc86370b9214843eb85a30c82191c1a7823f0996038432982470ca20f5402d834f0372172429085c10b461f5c07086530f5e132c2f684b50a1a0aa41e9844b08320c9418a896910b90a4e02f85230a3e15142ca852d0526052c00082f70151016e02d84210202135c223853909520f7a286c49b0b8217243d785210996142e154844c89a7269c21d843d05ca2082265c0dd115a119c0f044a7839a12ac40988a90882229c2a2850b03d6021c0544441839a12ac4d882b285cb0b942b885730f1e1f5418186ed130e1a0a172c43b0d4226fc04a8779047608f407b82e50bd617a43e787d50f521bb2172c1ab036202544d3834f08761a8415682e50882136c26b84670952076c2aa82f70f5e0cf446486f885cb025421d86a1087a132c24d85cd0f9e1ea432d869b0bf21ab434e82470d550a4e3d7841d05ca227a123c3bb13810386156841d113e112c223824709b6129c254829300e6038428644cb88761a8424d85c10fae0ab42d1841d113e132c26d803509a526d645484d9130708f411d807113690aa6154898280af0a1402b436384960d8a43dc20710f5068624b81a0935b081c4d6494f865e253a472c48f11c91f8e10487e29317081c4c542dd88ea0b72091c3b902451c461dd87109303123c4c0488f8642223a39ec48f0e79256624b895892a7125c4a94867892a219a144c375051110162018404926f0fec49b49c186d2200a4dfc3030d051a8621e89a704461a84410c3290c75023e04781cb03b51a8611186790dda17342e187a70f9e161c4de809503b611ac11185f90d361a84112882105b526f60d889af81f60902410c17b135e076a21ec43d0ee61a4c410873b0e0e18bc35889bd135717042e687af0f4e1f3c43c823d0f5226ac2ee49bd893625161da871e8c6b0c0c38f44cb934e0d3c20e83ad093617042e687d70f4e1f3c26b84db047608f423380e1036206ac31a81da85cb136c265846709520784172833c9043088c358443d90ea10f434887030e6e18ac24f89a7069e17542f087d70f4e1f3c4de84d7047608f40c78071115a14dc2848785104225140bd49bd84461aba4d9c3030e3910f624f843d10ea088c2ed87d50ddb126c1da869e887b26cc4de84c5087a1bb24dec5d50bc21f5c3d384d7088208ea41cc1af1072246a4d9c49f093617043eb84d7093617343d389b30f0510f62b785730fae1f5426b843d093526ee20583f7113126e61c3884708160fdc00549b78806245234ec7a70f9e08ec11e81b103561a723a0c01300161d020fbc1f701ad26d60708536936710fc11d49b183d2046e08d814a935f008430149ad862e0c9c4c5c98b097a004a4d5c0dd01d9247e1f2891e91bf06bc46f49a9891e0efc1fd85ef0709262607d8988848f091c1258394934f134401c49a587fe11824d1c24b048a0e0437d49a1833e10e24cfc4bf017e190c0ff496183260e5a4a7c4b50416253a46ec96111851f8e1fc816702fd1ed61b583868ea3180c0ec46218f8e0fa449740ed803a181c04080ec8a6b14d42ee403980721d8c282c3050e4103b611d823d074601c40c58504807300e4076868a888723e42f340ed8f6a00e407687610dba1aa43f1875d0c4215542b785c10baa1774417849b102a0e94221837902ea1d7c3ad866d0926048a310c1c5044618843d787d70c0e215446e82e30ea1237616588dc8fc71f8c2e0897f8936239e1d787168fc7) (ReplayFast.packedGroup 6 0x194c0cf8671031e1ab44c2876f0d1e24c43ae831f062620240e286210eca124c188876d077e07041e1898b0ee10c464c2876f0e661bfc313871b133107062798429077e0fbc274418f8d1e24c43ae8629042a063c3b886490d5a071418f831310121a3c4c2876f12621d74310876506221db427981c108520efc1f7845886231de43dc87ba831f26143b78839031d067e0cf893312620c7c3ae419f8ca6067c28f87710622088c356451f92621d744c2876f0e661bfc31384f3134a1db2188c9850ede1dc427b843b031f147c4c2876f047a063c11d419f9266269c3b6881f033e0c44498875d130a1dbc314821501e218c43f3810f0626202443b8771127e201a3f3c9850ede18a432480690ee2068c2e287e708bd067e40f893312621d744d3876d130a1dbc31482c1033e126c18886490b8a1dc2188c9310eba0c4c404866702ce0c4240fc93312621d744d3876d130a1dbc40f819f0936170c2eb8313098e20244a1893e903f24c43ae881f130a1dbc31486490ee2171424d819f930a24c43ae86290b2a067c3b2481f821e207a4d3c9850ede194c39986ff0c4e2696275849b0e361ab24cfc5cd0b861f3c2978890930b24c43ae8321126726143a441b7836e24ca368c4a50da110e60d18438822f12ac08b48918f8e04b41f0889084b3081c022825893371eac2c045398136027c29c499989d6126a159c5c10566126a4c5c1250569240e3e789988a3b071431040558ce2081c314804f0096015428e8649133d1c6e2e185d70b9a1e9c48145af842a07822cac3b30e35108e24b84e484f70b243a4418f89a200e41a7823901ee03ec24f87330c4e21d42ea87d710aa135c0c785230b2a16bc211827b067a0bf438d498586061c6a4bbc7330c4e243208dc4a502361732486c4a5023615a62f084c68237085c0e687a70aca15a405b823d03be07a406d818b00e2243408d496f839a17042e687af0ace1e9c3e780db0bba03b40ed4725893a11c4240896f0d8e25a420f8977074a0efc3c1876d07a60f94392838c92ef11c4240897692df25bc12f84710902105c24d83a512ef0a8c1c2496f92ee1dc44b7876d09d622924bbc4b9096e20224b7c1c7077e11c4240896f070e04942ac81d892df0f24186880892d312fc25e8808821b043424d4501876a126c11b85cd024e04ac3d38501047609044a480df0a3525361f783fd001524fe3b88039093e0c843b74931860a1c6a493c22313551816047860490830da4420492189920fa426384a111ea0de40988129093614fc2e1808d1295162e2a785e7121d0f1616980ad05dd05860e3860a81cb078c0ef80e50151045e0c8801d0b1607ac26b83c5022e020c0b04903929223cc477822103e523be1eb88f511e61f7c47789ae91f31be40ec4311862207ea430c46903b50fb625583ec8f831ea42ee808b024a0f0c43044218f821f1a20fc4bd08410f3e25e848c856715542ea82b303b108b6184834c81c708b40f580e309b10846223844d083e0aa20f9c8f5047608f407b88ee833f04f40de83ff115a0efc4418459058224b41508181030e0f3c0cf821103e607bc2f7843891c70ec41ee878c91bf03f4120438187d21fdc2f085db0f9e167c1c081d884570bf436d4191845607a40c884d6917f0ef4375c4950dd522be1d885898b121e0a456c3bf1349201e160880706bd05ce252849b0f0617042e685670f4e07a406d823b031205cc3c2426f84de0ebc1cc410d8b860f9408648a787d2132244ec21f035208ea44dc3fd08c1103648a83190819215e245848710ad0986103804f005e09840b3817c90c3248416f47b587ee1ed2413c13d0d46094c413410582760412428c33f06ad20f610b87f30f7222e221fc80f087d20863f987c10f7d1ffe09685dc8fc3045427f416d825a05b23ddc3e509911ec60d788df124e111a3d6c23d0f62181a3d5c131120507de21483d0820b01a408281bb03ed1e46206889d07e219ca168c2d106920bb237cc1c5038e1a5a376c8bf11360fc43b340e981d208d235cc29d080e23f2350c13b1079191e36182170d510df6097837c85cb085c35842918522004c17246158cae0c9c3b0460591ea1e4a301c3e5119d17be27984e709ca0d1c39a431186221f822f3c3eb099106763c281b30c0a06722dcc4d5093e1cea2d6c4bd12611436471838685931434164801b134e0fec2f7832513520efc3c84539808a16ea164c6350a72269c1a783030592127c22184d485931a7c341849f13361ffc3d7898511f20b222a3c2f7055b0c0c38a42938526025c09581dc8527140c301812703b1006e00d85470e8e1bbc30b87230d0e038424d89ab0d4904061d881af0f5903861d987128037006c02fc3030e31006e02f801b0a7a151c4d3834f0526038402d85c10b9a1ebc3eb87a7130a0ab411d823d00e20404265846710a214da149c05f003614f42a389a7069e03842e087af0fae261415685c10b9a1ebc3eb87a7047a132c4b7405f8a7a151c181805f05251586096853a85271c3c3068683038a025430a86b90f5203dc2aa879d05ee1ebc2b981df0476062c4b1852b0a8602a4000814a80bf0ea424d85c10b9a1f5c3d387cf0ac21a0a00dc53d0a8e269c00d829300be126c2c7c3b30e3d0a4e1a782930a3f23e42b84293893e016c11d823d0526110c080c07109ae22b40c781008527)) (q (ReplayFast.packedGroup 6 0xb439586f70c3e08d43ad87c704331e742b985db04321b7211ac03d00ca183a10dc7af0ade19b401686dd038a158c3c781d90bae08ec0ba84c8843308ec11e889d00e2037429188f5094e13220d5c065091906661fd843282ef03cc271402d805a1a2a0afc1ab043e08fa07bc275045901ee1d98716807712c4069836f07a100b636e87450ec200b401d86e101ee10ec24880c700f6083c01c88b5095e24ec447407b911e00e4268807b0eb60ea407b866d025a0d8421d88b5096a12441f88429099e00fc0af81ef0d520f44444853508f60dcc12a877d078a208c2e9415f88461df203dc43b116e1d8c1fd83bf0656223c419842900f503de21d849101ee1034277803881ef06f421d8039116a12bc18c888f065621dc21482c300c6018407b834b046a11e207bc797084500ee3b0802d0e8a00ec21d888f096200e445a80d98622066201dc3f1111d00b63a287610dc200ec3af802d0d8603dc123866d01b2173407d40d9838e1e9c3e789bd0ef203640ec87bf043204ac09386f481ef071c3af861f0dee1cac3ad86b9076217340b087a70f9e1a740468091137a036428081d8805b00ec3af80f709f6223c266802d0a720eec3ad866d02be1ae40d783e1025a152c0bb402d81a60c4424883f504b2015421b839b10b60ee401682cf09a503de3af821b0dd619b436385cd0f4e03dc44746c78d721d6c1fa888e84371d7c24889150cda223c07b85730faa03ee347849a81ef1de410a84eb007100ee363875f0fd20eb407d803b0cd9036610d80f7047900ee3af85cd0f4e0cbc32789bd0f9e223c01d86c30d521ea44a48237003a023409280570fc61b5c0da81bb0e1a0364034403b8b9a1f3c0f3803b0f7d140610c870c81f71d7c3f485cd0f9e1e9c0d782410dc2187c37b872b01f61c5c28086a88deb02343844501835e1ea404685008d8f1b1c3af87e90b9a1e9c1d6861f0dee1cac197864f0d5202440468949046e1bac33681af024e090428189628dd70fe444746e1865e193a363c75f0fd217343e787a90d510666079827503311ae63f7875e833313942718459121203c4313819904691ab624789288aa315443f4468f876a1c5a01dc81b0b9a1e9c2e087af0c3e1bdc39586a90c8e00ea018c03101d903160088165008a0312208c16f08211a16165827b09191a060e981d5002d19c619583191181194e182871c800b00144a0402d800a00b2324c005104d068600281a08c8700143424631800a190a126c0050499094e0028252851700141454251800a0942140c005050118a600286808c4f00143244625800a18c221cc0050fc901a60028068823b001408e428d85fa1c72055c005051a134401c80ab069e223a1c8c391087118761c889a080ab210402a4613917e0152307c6eb00a9182635c805489a7134c02a45fb906201522fbc92500a9091e12380548bdf264402a45c791ba01522ddc8e500a916563e180548ad71f4c02a45399256015228fc78900a9048e091805489d7219c02a44e9900a01520d0c1a100a91266388805485e30bc402a42b18562015224ac56b00a90e861d080548403080402a443791fa015221ac8fb00a910ce4228054885f1ff402a442d91860152213c70500a90ef6432805487771bd402a43b98fe201520d2c1a500a90e7e21b805487130e2402a439d909a01521cdc82b00a9053e0a78054829b053402a4381885e01521b8c43300a90dbe213805486d30dc402a4311892a015213dc49900a909d61de805484b30eec02a411f8722047a0a8c39102a108b61cf8054831f0e7402a413987360152082c3910ef503ce216805481a70dbc02a406586d2015201fc39104e900f61dc8054807703b4303803181ba08f2007c0d303f500361d8844a800b019401f800f000a00ec00680f30062174c17d861d0fb60bac24b822c806303cc2fd803f0c12184c018800f000a00342fb85c7007a126c49385ab11aa187417e860e81e7003c002800d01e6176201ec03f007a183c1d783b305fa18a4312861d09320e82079c3030c1d02ae16485d880ab1b844c2876f00aa1b1c4bb86ac80ab24c43ae818f00aa1dc4191827a80cf04b41c04055827224c43ae818f021618a425d81050eca0efc02a816f06220964033806104660d1c05d85ef01e611fc49680ab040a04fc08e431192621d741f783fd062e202212cc4f30d0a1c0439a845880ab18a43388055040e14e409e829512d904164c2876f02721a3c25d818f0b2a126c2e685c30f9e175c2bd8671040e04140de82590f2a17f209cc9851262189c3b7818f018e1db409c8671122e13ac0cfc3e5093617342e487a70a421de41208447089a037c0cb82a8827324c43ae818f0c52081c29c8045135a16ec027829506460c5c1938749059225a4005877102ce04e41ad810503fa11fc27683c7086a25c40c14139831e24c43ae8207008a26b42dd804f064e1a3c191874905921dc435683170016059c31481050796061409281390ef608da082c18f12621d741038539008a26b42dd804f06461d241648771052a18a41188104831f26140c782130ca6067c35689330d1e26143b789310eba0c443b2813d077e0ffc392849311060b7449683870626122417f431189d2176c3ea831089d326143b7868f0e661bfc31381c10f1e170c188c5950935070649085dc833f269c3b6418f9266) (q (ReplayFast.packedGroup 6 0xdfe15085f2867b0e1414b8456863f129c2644307863e05da160c275095e10bc0bb8427063e138432182c084b70c5413e85f284530c14170412f825e096c1bf41eb839a12ac11481eb0a8a0c1c2c8833c8a7f189422e45398a0e1fba215c40113190b0615782c100d217cc21583f108b114de160800282e7073424d82170b9a1e9c05b823d00e205ca29ac49705c2139a270c32109c20dde321845e810b1eac1bb81cb0f9602140ed452d8aa2227a291c31504fa02aa28dc4930786218a1d5c2ab06260eaa0bbc31102ed146643584ce8a13140c1ce40b18162243a016c0b1005900c605880308a0f02c438d45018162243208dc0b1023513f6058860489f702c42c54173816205ca27cc0b111dd07ce05881f2894f02c425344f581621e4a0cec0b1033913ce058869c89e302c44c144eb8162241a26ac0b10f090d8e0588362899702c440644b3816223fa229c0b112c51106058853684af02c412b443f816223c2212c0b10a3108960588224884702c43ef43d5816215fa1ddc0b10b090ee6058851a873f02c42c0439d816214221afc0b10a7d08be058822e86bb0d7c1ae437386061d2a1aec35d096612c42f98013002a002c181859286bf09f41ae895f060209f2055c8970026005400580aa86bb055c25884b306b70cac3a0435985c20ba21a7c7c90b5d0d3617084e2845308a4220419189560642071c4ab01c50d2e06f84ca85070a0c21f4347877e21f21a1c1130e590d061a784f8866f0d3c19b4335869e0cd2199c34f09f50ca61a784fc85870d3c1614327869e0d32001c35f0005043e0878002820f041c0014317862e000a18ac31500050c4e1898002864b0d7400142c18582000a191c35900050c861a38002863f0d0400142e18686000a15ec35b00050abe15e800285570c7c00142a1864e000a13ec32500050986279800283c70c8c001410b8216000a0e0c329000506ee27a8002836b13c4001403989de13d401c40b181621c3a0bfc7c50b6502c636a817f076a0c1400180b10936172429088c711660f4c0d7866506061c8c0d0872f07ba0c8439d41a1892604f402a417f860a000c058873704ea05fc39f80f309e61e640d08273073a08b4240814f084e01a20bfc3030e46055c39d84430b71055e18281138642000a058c0b100060c1438740b181621cfc01f870f05fa1c9c24b88d306061c8a07dc7a903b2007409940b18162118c26a85e90faa03ea058c0fb0b82168c05883af0e1d03ee38783af093502c615582af072901ee48c874a80c70fe429c4041817e24d2016c99b04f900460dd81b500d1000e00186dc800f105c3f44003800600b4260834b000e1d1400880a1040e0b8409d8043009e098414a893d037601a2008c02d000e1d7c39586f70c3e193c07d871b0d51001e3458041000e1d14001849311ce048a003c07b000601041ff83bf027a220c01c81bd069602c400380110226047c0a8817f0302018c10382a082270ffc1df813d110606f4079812308b6124c47b40b18006010409e849b0b9a1f3c1df888307fe06f41a5872b0dee187c3548031043e08843d480b102ca174c13287448163000c0bf8181040e00a432782a10ba60234048806b02261c2203dc003008204f41df83ff125a00e40de834b046a057402180b1007e1df417783c510ae0942020c75b0d520104092807b046d01063ad86a90e561bdc30f8041042a01ec018c1c5093608dc30585c10b9a1ebc3d3803103c101063ad86a9038a00b401c8003037a0d2c39586f70c3e055c03d849b0c1617342e1808b0f9e175c0e0864f008a081c4aa85d30086013c2fe815d052a24f42298069000a01020abc75b0d5200b41a5803909a210ec37b861f0286055c1b9829d029e01ec0e2802d098200e4001872b0dee187c24d82370c1617042e685c3003a04a404587af0f9e175c0f181c10102193c2928207000a0b5c4aa83330ba50dce0e283a906c2126c11b860b0b82170c00e81290f5e168c2eb83a303c60e5c1b2821f01022444212434b805a1b0c252872b0dee187c1a5868b0d52191c4b7434b805a1b0c395861f09361aa4473890c85c3000c02280cf0ba506160b383f70309000e001868a853b0da40a6861284370ea41b083d48007000c354421987d204b41d48588833f065c21240038e8a000c0cf8219077e19b438b877d075e0b2c10d8493005a1cac37b861f093617342e187cf0bae17743e084c70a9e132409581270c9e128c1f5882884371c5c1d7855e8007067c10c83bf0006085401684c100ca086c3b180f3046a0c441cf85f70e8a124c1a285d3059e1df404e80ad12b20b7c37e829d000a0cda10dc00304461b7210cc66d0eb61474016419f805a19b43af83e5033e1d6c09688ae833f19b400186dd005a1d7c1f2821509821cac37b861f09fa00e40cf806504b213ac188888b099220fc2f0890310dd067e0d783ad0fd21c6c0cf40ed86da094a001c1c50cda1cac37b861f043607841d1800304321b74170823d01ba03b4473860a85c315cc3ea897e847f0f943c587e8843300b433681c50436078439586f70c3e08642ee4003805a08fc1f2834b0622000c02ec92f0bb9000e0a181c5025a04ac093875b0742000c347860a80071bdc30f80810a0e000c29685450296017404080a905c209ca1a5c02d07ca1d8c3478884847f050c3af8039038a) (ReplayFast.packedGroup 6 0x1a442e185d7059e11d424988a70d1911d634482f70d0d0b3e33e82f908ea11c423786050d1a124c16782e104c214d4271843105da169448946058b86175c45345f18d0e043424989668ba70aac44c45a791061282178c2cb09760bc434281d50b7d1696238846f09ce08c431381070a6d0f3648a84a0844b25242a4856e833708c40fe416b81fa233a097c81702d6066c0c740ff85fa0c0c18283610766126c2e085cd0b86168c3e7852f006e03fc3fa835f035e06b401f8215025e089435387ff0d11089624b82e10f9a0ba43a58483079904be2d2869b0d66089409786788b4b1ffc1118694825f04b43a840ff876604ba07cc0f901fe0ee20c9c19712c105260c9814882af055c36942c38cc20b0a2d0c3310e5215de25886ac8ac70b2c13d880a8943220425045498b461ebc3c08147043e2162250c4a10cd113ee3f785cd09d71f3c3d384f3137a252411084ea8943128433144f186e213b226cc36d03a61232253c0f309d9128625382fd0cd60c1408982ab062619d42d284a10cee22941d283b507660ebc339866f04f601941b784350a360fbc259c15308b1129e182811305560c4c33a85a5094219dc17e866b05960c1408982bd064a19d431480af114a0e941da83b30ce619bc32183ef08b60ebc1b744a1860619a417e866b060a196c32f85f105c2125c3e6803f094219cc1da865d0936141c0f186368943125c17082610b4e03cc15589530b49080613080f304ea11e410082e104e5117e25084a3073d0f3e0e8886883570d740d5439984ea117a1cac039129d06561ca8399032a052212ec1d9120a23b40e481cb003e09721e6c2610a6906ae24781aa81a7034c1e743c181a60f421afc57704790b4617e8682859f1a1c16486948323071c10e84ab0b8217342b387d70f4e12cc26c819109e103262e687cf0f4e17042b38155059e03243df426f84de16841b384fe859f12ac10e88ba85270bf4344428d8d220efc346428985fa212a114c2fd0b79005e4d9874b002e1dcc329811282e721fc24d40178ca608a438e89b30e960aac0f1831311821abc1b583c10caa26cc3a584930e0618ac00b81730d9212f414483a5075e0d143408685051a1d52144c1c5093608dc30585c30f1604ac093808d0bae0fac47a84f482e718ac0b983af0a01041e087810700d108a64d9874b0e0618ac3b3887f0afe126c2e185d7005a078c32a402d893617343e7802d10a5083e167825083f7175c14984fa819f05bc107406b835a06a41ce4017879a01ac0e280cf002e076a067c06b0bb9005e381862b002e1b2427085d303f619cc31581a10a020a2200bc125045219cc197877303f61c0c31580cf074a126c01885c5042a005c3ba40cf808a124c0678648845300740fd83750ce61c0c3158655011a13fc11481150eea129c4ab87b70ee508a609281fb0ce608a43b982890dae015c33842298c561c0c0fd837509fe0454092871d092619cc11484c90baa176c3d787d51092126c05283a5075e0bf43da831109321d54168880e84531c7433983d303420ebc01f849b0b82168c08c811504de1d5424b82290f9907ee0358673038a1c0c315876710fe126c2e185d709c21b242a487730b8a07640188775024a08541af874b002e1954016c02d0f19005e022820712aa005c027832d063623040b3817d03f602ec008435f838a0764098812906ca23d4047835e8a9318ac381887f09c21b2433985630a9219522b1c06b0c561c0c43f84e10d92158c339849b0b9a1e9c0e2898703b200c43a58125044622dc46f81a70fc619c22b1c6730ac619544c3874b092210322b1c6730a930114197801b0eea026c00b831d009e0cc435088c0813712ec103809b11ae189c1188233021221ea035c6530f1e170c24d828d0eaa15543eb87af0ce601ac111887912ae029443f839309ae136c24f83390ee60a242a4439382860e9420c839304f6158a2a4c3a50eaa04f4401892d0a910dce052884880d71e3c2e1849b0f3a176c339806b116e1dcc26483d310fe174c38e81a106e5174e1d7871c879b26cc3a5406b851a1d543ba82e1092e1e3c2e1849b0f3a176c2b985550f5e19cc31583cd0ee61fcc26386c9093a14d410a86270c0e0e8c11d823d00d6062c06e84d4879b1dd41d2879b04fa0c5427188c106e20f34401810488a7140c22945b9837216e42e286568b730bec17b83428b6701941c345af8ff206e22c8c039136d162e2538039130115fe1f4857e8b0b0abc134458187fe147a2bfc12d0b11158e032818e8aa30efc286454b80720cca12bc4c10eee1c2c319855104ae00b42a585458b9a170c3e7837b8bae214a016c3e707b20f741bc849b0b86175c47a802d0396023430542578eee18cc2a281290e420ecc24d87830b86119c23184a1094614bc305837b011a095a2a8c12d07d215121afc35f0991152e24d83b30e41151649781d9038a1aca253c9810666044a18fc8f5063d109e181874e80430f544ba401f8042007c0ee4293811e0a4a160c6c1094e0b0434384270e9615142e687a70476246435286170dde00c428083b10e9a091c3a345458e96126c215c3b50e250b064af82c10e9a185c28086a485830b043a7827d062a096c13a842b01a6006c247850c88bb190c22e44e1842e00c2253c6c1084e1a1c25383af0e25129e30b86ef00621a92213c2170d49))))) (q (q (q (ReplayFast.packedGroup 6 0x19440e864b04b20d142db8125032201540dc8655117a146c32b8213082e01f431e40198c7206441b181b90b9a1f3c40e864b0c8217b40ec81dd038607240e5825d0cae05642ca85250032083a12ec545037106460dc85c30bae17343e7881d0c96124424986570af61942031c6390372170c2eb85cd0f9e2074325819100c6124412e40638c7206e42e687cf0322206c31e881d0c960bac32b853f05ce0d0c0ac806306650bae31c81b90b9a1f3c0c8837b0b850976429865683232074325812505d6064432884930b721ef20c8c1910cb20bac12e81b90b86175c1d8865501b2132432b40d9895e03620c8c2eb04ba18fc31c81b90b86175c40e864b0c8217b40c8863d102a195c2c5853f0ca20ec432a425d874a049440e864b07a60de412e865085d72074325838f09220baa1c7c38f05d7195c175863a871f18ec31c863f103a19042f684e10c7a0e3c173854b06850b9e40e82e707990e3e2f6864109c218f4260881d0c96018c13f42eb8c7218fc0dc85cd0f9e1ea409285c30bae17043d786410bda0bac0188651043e04a420785430f56052c1e742eb87da06e42e185d7103a192c249806504b2068412385fd068a0e3c1e9865710ba083c44284c50f0e196424e863d06220baa2c5c81d0c96162c03181588b730bc421943ed8c7e18e41f686550b7218f432085ed0c8a0ed4270863a8b7318fc1f685b90cb20c4432a814d103a192c24a8619059617bc32286570c570ed408646198c7206e42e683110f9e18ec3ff865104e60e822dcc6550c7206e42e687a70c8217b40c8863d092a06bc417863a87db18ec14e865904ea06e42e087d7103a192c1b185c50b7217dc32b864d08320b2c1f685ef0c7914fe26082b104fd0abe157853e86c70c4413d86590b72193206cc0390806036208cc11906c613fa2d3c1250941039e073833e89970e040a7856a88730abc44d44218442087c0e284d5084210920c4c4190311103e263893908bd0bfe20f81d50c32030c17f402b85e2169c1c2840f005610e218fc4cb063d0e5e3ab849f0eb1067e1d4849b0b9a1e9c1b0823b06be1af403889008293067c0a483968c53191417e864c89430efc1e142e787f205620b7c2e7094104be0b7812e8c4b26ec25045818b02128229fc53f0941026e04d84a082830504250458b8b1612822c8c591094106160c284a080c7018c25040c5818a1282020c041094101ee0b7807a8023004425041a18342128224cc49909410e261c484a08c3f221c2504495892a12820dbc1b709410ac615884a08a3f147c2504615926a1282307c8ad0941181649e84a0881b103425045fd8f6a12821a3c347094116b62d684a08be317f425045c7930212822d2c9b90941091e12384a08afb1f8c250405780ae12821c7c38f0941048e09184a0808b011425042b7856e1282202c4050941156644684a080fb05bc03e44a38cce128220ac16f102d012e02584a080930124250416782ce1282209c16f08250fe61fc84a087ef0fdc250440b82de1052027c04f094105960b284a0841b0834250411d82de04720c0c1810941060e0c184a080a7014c250404d809a1282204c40b0941061e0c384a087e70fcc2504403880612821a6c4090941082610484a0827704ec2504135826a12820dec1bd0941081e10384a0842705bc1094271892e0d3212ec4930b65058e1628002828f1ebc42440b18d22005c371408582c61282010c3a90936170c2eb84c90752126c2e185d706020c1412e8365026204a40e285c10f5e20d42e687cf0b460bec1ee83e70dd2149445280b1079e15f4042814704e2128c01087a484bb07141d4849b0b821ebc41a85c30a5e17343e7825c8a5b0ea4285c545093505f60be84a0854f022c2af422d8ed20cbc3284189828608b206dc1cd042e1294153823d016e01c425381e901b6062426a44a78ace113e2ea87f2885b1fac2e1852f0b9a1f3c1d48305025a097219ec3fd067906fe0df84a082ef0984170817688030fc420080aa832303240c843ff844614b21a7c3d311090bc61ff84a085d718c424642e7877e265a08dc611075a046a0f2c31703c903ae216848f01d6171a168c3e511990b3e21a836f04f609cc11642bb802a002c009824e80bb0f9402e42018ab2206a09ec13d094107960f2827d0c2907962e881c110b907461f28446814b0b4434183050bea19f433f868303a20ebc308867b089e171434a84bb0d12125c01f85c30bae17043d782e10b4a1a4413082eb09ce02941a741d183ca074434641e58c0a113a0e8c67f0cfa113c2fa811b0cf6171434a86890d0617343d385c10f5e074410a82210402079434842018b9a1e9c44e85c90a420f940d783b50a0e090415d850a83cb019425d827b059e0ef4253820105ce0c04343895b05e1074603283750bea08ec11e81af051a1a44307814303ca077c06e81d1132a01aa227c689059e19f422783390d060c1417086950446110e2218854889f1a2424d861f0be2113c348461f84f60ebc341444f89360e9434488730d060c141d783b306061a3434382cb12b616fc1cd85f708a2113c1c08107000517c624d83b50d050b3e16789bf0be116960d783e50b9a170c2e487a70bae148444e823b0482153c47988f5042a088427684230893106422442cf859e126c2d28613937e1a1a2d2c49308eb1a341d98682859f) (ReplayFast.packedGroup 6 0x43206bc30105c2151a013c00f004601e4084810b000a027c23b8489004e035a085c6a506020bdc17086a681af1214244814901ae0c240fc810a8293121424481f10612042e4a6810b04c607dc4b5410b88ee12241c68385024a0e9411b4027804e00a41df838a8213008c07a800f00f20ce404f8477016602d4084801b027e010c02884a10612002a084c48b03c6267411184430c5e1c1c38f80310766256c3b440b5802e02d40f1899d044620e428b40b5835e10f406a891f0e99008e07a848508ee1224105831d0662002c01183f1065e133c27780b300360efc42d402381ea082c05880230166016c05981c1065e0ccc023c5a10035008e04f8005063a082c198800b090a122402e806309be02d401180d7099a07e41e8402384160014023802300d102d6105809f000a017418e83310016018c26f8485091205a426683d08047027c0778295004602d2081c6210e3103d61a981e310bd018e24284770796133a02ec62703da07d4491400f840e013c04f800501ae07e414a8011027605f2002c0050206052400780050216027c245847700c6017405880f502b60c04084415b80f204b40ad85290d61056e10c807881eb0e040ad405d80c6052403c80f50d321b9436f812d00b903d60a4807900c603d40e181af050e04b43018768821309ac3a340638292010c00781090216027c23b8489027e01440058175032202c42098055071a09941948063047e1d32031c43d0166189c03182f28323042c007809f008604fc028800b000a11fc26583bf007e1a8c18582f282eb027c021813f00a205d41df86a312f105d609f8413071a09944bc405180a220da0a4c00f12b901e633c80a50d25003e0028149001e01e40adc47f0912053c13a818e80f301e4007800502d21214244814907a211fc0a7856b032101e60028169090a12240a483d107ea003c084810b08fe053c0c7832f00f205d405940798c4e056c0d2400f800a05a408480790166189c00741918822040e103804f0276181203cc00502d21214244814907a20a3c0858079020625340bac01b12f1040e0818979087a006c3a6874b047e0fda081c3f507f20fc400d86df0cfa0e9c3714079851e040c08584d1064e00140b48485091205241e880f508fe00fc3e6832f07a60a3c03c83f3129a25ec0ba86790a1e1aaa0bac2fb11d61d5a03cc4d100f20bec36d839707fe1d520a4c00502d2068c00740d58d321a9402d86ae801f03540074133860e02ca08ec01b10d9030e021824e8143028400040c1929223cc27c822103e502ce09980c30322030409980b10292126c0ba876b077e124c08e8721013a028c1d785ab026e05341cd845501650476282813301621b9c06187770d66052424d81750ed60efc31984930e420ebc17e850100ca048c3ac86cd068a0b2c13d82df09960c4c1d582bd083e146c1f7836f07a221cc08e414982ea1dac05886950a0a1acc0e285cd0f9e076409281970002261c0a441978a0a078c060417581861ddc28281750e41064621d84f68267030c3bb81330162141439083030e9e1b9c35983b509361c2c31981598a0e0262099c7210d2a030c3bb85050d66071409985cd0f9e0764092817502b21daa0bac69504ae00040f1842682b30c0c0a4c74f092612841d541338a0a126c1d283b3075e0c0c17e876b0e9e1d64249827b075610d41f784a106de12ca061c50502260306421874e8133078c000407d83820002039c81b0f0e0de44524063892e22c200cc08b12950006000865100320d841d4863f0c8218e40dc85c10b9a170c2d187cf0bae018c039836500fa103c47a89390a860eec1ea85530b5221d43e484c903b20f74094819f0042052203ec1b90b86175c03184c90c72018c03e80010ca218fc0dc85c30bae0d942e085a3003219041ee83e70caa0eec43a84c70aa61964296849d033e098410a85350c5101f60dc85c30bae23d2031c657103a018a039c0010ca200641d4855f0c75000631c863b037217343e78511000218ea02bc739084500060dc85cd0f9e17043d7863900e604f431f881d0c96124c1ba80190c8217b4000865505e20efc1a3864502de17743d4838704ca0ebc00e848706da094c270807f0c7a13fc17f814506e5000631c81c50372170c2eb80730c7e0dd400c881d0c8217b41d684e10c7a015c104860b046e195c00e84c709920f8c22f85270a8204cc000809880af17b431f86390c8200641d684e10c7a06e42e185d700e6015c2e280310cb208543ca80730976156409e881d0c96124c02685b704ca0b7416f404d83aa07f40ff80850186030403484a3002201340c34057827a20743258657069a1b5c02b827e80e718e40398655103a192c03e815902ea064413f41758c7e06e42e185d70b9a1f3c3d385c10b46006432085ed0a9e23d426387c90992118c0ec83eb02ea0f5411d85af032603e20c8c1b90b9a1f3c40e864b0926128409285dd0c75056600c83af0c8901f640e80730caa0d0c32b81b90b86175c2e687cf0c96124c15583130f9221742d381d880e7207400c83ad021a195c031c8250685006631f881d0c9619042f68639037217342e487a70a420fb40318191003204940958127025a194402a825900ca0f4c1a286450b6e01fc281807d035e1de41da85af089a111c06f8073032e0e7203ec63900c60fb400c812d0ca2)) (q (ReplayFast.packedGroup 6 0x18c13081b50162001c3a64005805a026c02380b30e26001406c80b0800b0ed4352802d000a123c3a686870936038423b809b008e02cc377861709c208dc018855f0a0e1b0409282150116000402282070082185430f804d12aa17cc05d85d900a61024034805100ee061a070c02d000a123c3a6809b008e02cc38980d90c5602c206cc30501c100163898531008e02cc016825900ca257c35287130136038405883b50dde185c07a874d01b2126c308813d0a0e1b042d288470002001446240f5836a09f418a80f50be503861de817704e5026e0168047016611c41ae84b7097612e403185f309ba026c1948235007a0ff42d984e9052e054c22d409b8e26011c05984bb00c60984058835d0e9a1b041da8610805b1d1c01686170136051c216868681371a1c016809b0e8e1d34070857e8137026c058804701661a943a386ef0c2e10bc343821501c200c20a3c09b016200b43a3800f0e9a086434340dd85fa1c4a06cc10d0e99026e3a3802d0d0e02061d8899f09350136042819a805f07744be81d8805b1d1c377861701020ea41b0804d013602c40de86a50936170c297868709c21b040168045040e176444980430276013c2f888e9005d00b6377861709c21b0424d85c30bae011c0598001005a1d340188237001e13bc201859104120854092846f030e222c152833481371d1c04086a5009a0d841d486ef0c2e1fbc2e685c30a5e1a1c27084eb0d82000410380450bb2224c021813b009e0a5401788e9032d01361d4804d01621a9406e8686809b0ea43528687009a049411b404d808e02cc3778617093613842e186c10bae12ec04d8001005a1d3401884030412085402640818e8e1c4c1d986a50d0e020403f80dd01b202c2040c7470d0e011c05986a50e260ecc0ad80b1037a09d414e80d90bb2010c09d849b0abe05742e080810286051a0adc7470d0e1a9438983b30dde185c3f784e10b9a1b042758495000217644498207009e010c09d8295005e065c14f826681b3011c05986ef0c2e03643a6849b046e170c3d585d7081d03763f785cd008e02cc377861709c213ac0ad86c081ab0c5c00040478d0e011c37786170d4a02d624f856900e3088c3d387cf0aca20bc11e87a90bba181c1d180710102007406e818b022a1422023c6ef0c2e1d34023800f01621a1c3528223085600c2054c1df10b20df40e7404781aa1b04054874d041613442a580468153000400d80b511be15bc3eb80fd01521a1c3fa82fb06a21d0c35282230b320e4c26d40a98152006c05ac1a70e9a035436084b509a2123c05a807b001e0fec1df8039072a118422c8299066a0a3c1878169026e04fc20a8631040a0e442dd4169891e12d44008199091218741c88204816b13442e3813d0afa152c29140a9803605a43a680a907f610ac05840a98e9a123c0b486870152003c05883ad00aa04944a886a481531a1c3a680d50d8212d426886ef0c2e152c1e684cf0416000407e88df0ae215d417d878f0b2e0d5c35280b50676088c3d685dd0102024405481270af105a63a684d1038607443a3817f0a961d3424780d50d8212d4267820b02d21fd20bfc3d307f602c40bf844c83a30dd400d41c38e9a035436084b5001e02c4343849b0b9a170c2e487cf0a5e1484226844b07a6106420e81c30e8e2244071852283871d342478055024a08dc35240e382ce0f0206ac1e700c613443a6854b0e9a006c0f380630a26087406a85eb0bd21e9c3ea823b035e1fa412340d58036079c031800f0a26087425588a1083622a412381af01aa08ec0e6856f0f5e159c40980e305c607aa0e0c261016506ee25281c7115506e623684c4834b127c3e582b2833f0b840594197802217c20c8c3050e3105f6180800e82eb0b0c22b416981fa00020adc09b000105261f2882c82231bb449b8772821702544a54109862e0dfa082c31d0001005e00b80008207003c38f40ff8636000207ac4b706e209c206bc36712e502d634387a90d49029e17e8752813f1a0c07f868c804f09ec139400f801e02cc04f8113004e148a04fc00f0166044c08e801b0db101762da83b30e81009e1f8828506d60172007c27d004e044c18a825b002a002c00982f7001e125c2de405d891e1542013c4af0376017421483f1022611e428c84e308f60f440f78063004e0bd4053406385821b6202ec3f1085206ec190832308b9009e0dd84af04e20ab2011c78f03f5003e128824f05ee0d642de4005800a003c1a981e2802f031c0f2400f90be0016011800f000a027c242847f004e078c0318079062e0a840058017003602cc02e84f109ce13b4130841901ad005e01383170542002c007806300f211dc0118005013e121423f81c3018e02d4059805d09e2139c27682610832005c3f481af075a17042e685c90fea1ebc3d3852111921de40e8844b01be1ac411282a8816b02d409f84a081af041400b849b109e1ec2031c1c1004f009c1978027063a082c198800b00c602cc00d854b0aed018e0028027063a027c10583310016008c007848508fe017403184f109da13bc20c8653035e0eb424d85c90a42112c0d783550fe9009e06b81108047009c0f1802301af003c03c81c301ae0c14081871e81af122c4ad4027801e008c03c8109004e035c0e1874d0c421d1a013c00f004603d403c8109004e005c06b874d0856) (ReplayFast.packedGroup 6 0x5c60c8817080af05bc3b4843b00ad05c604c805f0e8d01261008049012e2082003c0310abe08dc110808d0122001a00ec7f50062157c00e823682df06440b786ab02e21a3404a800f0ece21c42af417189821b7c03e822d008d02fe0e980be82df044c3a341558ea605540bc416d820e14dc0344169842a05da0aac2ab039901ce0e080f901e60444158813302e216d40a38072817703e40a380ba810b03e40a880848177010405d81fe80e706fc034401b80e6006c36f849b022f0ecc369401b803600ec24d849f022e0ecc0aa871504f60b2c34f81c50446202c1594155822e126c17d83b3074a0dbc16781430d3e16640d38014822f00ec31181ea80e701cc2e2803a80e70dbc14286df00e61b9400783f1007209d40ba40738b86175c2e687cf00e615ec15886b481ef05a44c740f18382067c0f0816f04da10643d280f281a7067c0bb40c985ca1b2a052c0f302e1021e09c817904e5021604281fc807700ec31787070ed21a4c2c78086807700ec05281b70d05029600d8199016200ec23a801b014a03240c581128193126c2e687a701e219ec10e88b90225029624d85cd0f4e06bc4178678807702940c880a5003603240588117003600e4078849105ae0bec0aa80f706560c6405583050c1a1c5421682cb04f600ec0f880d2822f006c05280c90162045c096816d01fa1fb42ab416d8332006a0aac3190801045e01c840301ee000407e855702aa089c3f68305043a071c2b786e90c1a159c3eb811681ef1244267831909620cac05540c988761fbc040818b01e203240cc40f1892203c2064c0c90aad03c619583cd06320fe405540a9917208ec00781af01610296089801a810f1ac402ec2230061009e0f1871e802b004c22c832508b5004e00782a303ce004c2e883c70876021c3b4840501e20f4c0e88099001e1c7c1d987070c5e1b9424d85c10b9a170c3d787d70f4e14bc00a81430d62088c054823b047a26240d4834b07710056007871f0766126c2e1852f002a05b4349401584ea03dc013843480270a8c0f380f107a6127c26185db0faa126c2f0801300ba0fcc05286d30dd2183400a869e814b0ecc36f86230df61aac00ac0710149004e07883d30546079c24f84c30bc20fbc4a680150026225c451856d048601c444c41eb8df602d435541e7862603c40efc00510bd073e15d819f01f60ba2078c1cf054603c41f781e903be17cc15d81e683bf0a8c07883ef03d2077c0e0830d062605e429841df81e20fbc15180f3007e073c0ef81e98e260c4c3a041df87de0a8c0ef85f303cf078414441df862601da0e7c2d70606073a078c0f103be073e15181e70e26070417b871502f20f1c22881ce83cf0434084874083bf03c4181807683a3074438f4179833e03ec0bc40f186260a8c07883f30576002c00a80130e82078411440f1801e0a8c20583c7079207040ef871f01e200fc0f2c1e103c70bf43ab41e1833e03ec3e641df878e0f241e984c90bb61f540ef80930935077e0e080f083a30c0c3a641cf8246041c181800306121d02078c275022205e40b8832301e20dda0e1c1c1039204cc08881c2839b043408485b483930444240810d0212070e15d813882430da409040eb801e03ac1fd803d0c120dbc0ba41b7860a003a0bfc0f301ed059607d819f0fa102fe0208165016e02fc10140ef85de03bc0bf40bd817a16b2067c1dd03b2025c0e484f480e717342e187cf0bae01ca063c0c7019d06d6063833680030834000419b85420002025c04b0001013e027800083330cbc0004197865a000205fc0bf000102ee05d8000817b02f4000418b89a20cca0c0c4d1068105fe2688326816713b4059417989c602ca0bbc4e7016505c627280b282df11e40594169864202ca0adc3710165054611880b2828f08cc059413b869202ca091c4310165047e21480b281e703cc059411989de02ca088c3110165043625c80b2821312dc05940fb892e02ca07cc4bb016503d60e280fa81c7092c08c402b892600aa070c49f09ad0376248840c81b312fc16a40c5897a038a05bc1d30189026e0de860e810f0dd4088407b85e205ba01dc3f100750016164800480ef001436c406d8dca003c058406b838a049c3bc856f0ae21ebc3c7802303c225943d44049889e129410b81c50f5e159c02481e1010e2042031c5dd0f3a15cc4a485db0ab615340e281af0ef205e4143822100da0c7c2204049809220ec3f040618926048a02bc76710fe0432029c91b035e1eca028c1b501650136048808d09e900d62498285050500ce0198035109217e2024c21703bd00460308011009204ec0c3404786020012022c83503be062c07c402d894a085c0e684a7016e1fcc0f485e102e22062012c8f307ae23d446c80568013047c0c04007923a01aa002c95f0d4a01443a68687000e0014016804701661bbc30b804d027a002405883ad0fd2141c0188001042a081c02289550bb2013c0c28108801304f41df826105e206f41a381b7087209a4004802502a20572026c0050e260ebc029401d803a049c10f804c80a7011c05980510e9a185c34380050dde08fc0588261000e12ec01882150a6a03743a140518d0e011c0598007000a00b43778617036a003c2e380b10d4a01ec1d682250abe1fd411b801d024e0d0c026c08d08a501061038000800f001402380b30d82))) (q (q (ReplayFast.packedGroup 6 0xea42b9805f042a02a2010c031000e000c000800d80f200343588079001a04b42c78236801b14744ce40018006001c01080a5009602c42018119021a000402387eb01ba173400687a70e622672000c0b102321e6c0008491008d012e001899d014a000c0258021000e130417c87ef0b9a1e9c39880fd02be17043d781c5006626f446c84fb077209dc13c84ad115501360ea80bc80970084018c031008b066403b40318602000a010c0030a2e02940018007015e011c01083b307520e9405881bd0062011433c80fd016203cc0de85f5009a0f4c1ec83e708b60ae437480590bc2177c3d385150b2e22e446c804b0481016617d88f50f920eec1ea85330b1a01642cd88e1067e039c46c82210fb9016647a883d01fa1e9c28a88b911b20904212806f01a2033404180b8809b05ac26485e10bbe1e9c28a859711722364025c215031a135407e811100ea01bc47080d10672022c05982bf039101164ce80b1075203cc1d983a5038a012c1e983d907ce0de422d85dd057215542ae879d0f5e165c2b985db05f600cc46c88f50089012e41e855701f202c4079811102d613242ea85e10bbe1ba43d787a70b2e00cc45c8215084202cc03a80a680630ea405880310bea19e406d867b032e03fc158889880630ecc1d483a500960de44ce81bd01e6012c1e9845b05720f9c1ec81c50062177447a85550aba1e743d785970ae600cc46c82fb008b1ba41ea843f0b1a0114428404b933a06f4264803185ae17542f087af0f9e00cc3d485dd024a04c409480310dd21492018c11101e617dc03f83cf028605fc061815c8043011c05883050f1a0f9c1ec8021006219e407e890b0f4e090445c818d0a2a126c41e88d90b86172c2eb859711ea067403a806f06ae034406682fb010602e444a833e806303f448587a7048222e40c6849b0b86175c47a80310d360eec026855300b206ca018c90b0936170c2eb87c90aca20d4374804c80431e341e980690936170c2eb85cd0f9e06f43f987c903b204940108697008202dc0c381d5009500863c683d300d20b5c374849b0b86175c3e485c10f5e20d42e687cf03b204a4098894b081e14940188543079e087c010814a80d306f4308867b01f201040cb80ff1132047c0b380688097012c04240b780e601040c3804f0b9d011611c8044815f238c00340a786722382052c353000501a60c183d100961224042405f8222029202bc0fd0fe9000600084cf020a1e42013c15b0189004607d80d2801b155c33d40038006044c00686790d62000c00380990d3617e434f83b3009900360018007001a01e404087ff038a02c42aa87af0b46004401381650f4603c2008c51d000d00360018117000e003431787070d26004427d80b10382009c0f080a7007e03ca006c00702de045c00880070006003433f85f50a7202c406d867b0d0602bc01f81e10525003600180070022238c058800d03c2024c155803f00be0aea006c0b1037a09cc03480b702220434079827500ae0a6c09c81c908e6122400640b78752126c2e087af0066013417e86e880d31bcc30d871507660552008c09900050036099811101e609d42fd89470521000e08b8007001a1e6c028800f0162000c03480fb033e05dc10a81008007003400780b1022e001c03b80510f3601a407d819f02ee085403e80bb0fde01440cf879b02f203ec0bb81a3020e000c15c8419001e02c41d885c90a4211141e98051033e1e6c0bc80fb02ee068c083800304fa0c54439800f01d20b1410480b7002216fa05dc3b1012a126c2af85cd0bf21a6c2794069800e01dc006800f01621fec1d882f7093617343e786a7130e01f2006c00d00ee18d400380790606147434f405781e60e62006c007022e02ec0cf80fb00ee015c31787070d6201a40e080b10fde17340b486b10fde172429085cd0f9e1e9c1d887070c5e1a4c04785dd006225243d58215044203241ce80f9036202cc120841905520032034c19f021202c4053810f024603cc034803f01ed042635887070c5e067c07d83b10fde1734084816989d61a4a084c7070c5e1a4c00b8031021205a202bc0bb00ae05be0e0816e80af067c03b88e30162043c02b83030d3e183406d86ba821f043c29b40bb8a8e01da042c04101760214034416f91c602c20b1c1130dc903a600780510f3603ec0cf817902ee09f40d180e90f2e058a02bc19f01f603e40bc805702ed045e08b86e50226217a08bc0070c021b3c33e816f022e01320b7c09910bd0436079851e809b126c08685c30a8a175c094813111ea0d9427a804d0396182a0aac49b0abe043411b85c3011a175c3d588f506ca0e7a0a3c8f5009904361f3878c815f03e409982b10ba5029e049819f01f605e4241810d05da10140e780af055d024e084811f02f101ce07c80be80bf043409940578346051c03440078322001a00ec5730bb6237c45c81ad0849001e0d486ab0dbe05bc3b481710df6188c00388cb038205ca003c6fb0d1a188c0b88073000e1c640498056800f001c00e405780be1d1c039805701e60bf40aa405780ae1d9a039c62302de1da40db843b01b61b1407c871900e606fc07d80a6837f05dc0cf80a680e71bec311816f0ed210ec06d86c50d1a08540a88031075e01ca0dbc16f0ed205c437d86230ece05ce283817283531aac346816f0ed21bec31180b50dbd) (ReplayFast.packedGroup 6 0x1dfc0038015003e040c000818b01d20c640558123018e066200ac06504f60b2c05d80c50029007e0a18006800300e4000401580ca09ec269801e800f005401a802f00a600f405880070c5e1c1c35886e5128a006e27086ca800f005401a8053007a001c01780b10df201bc00d862b0d3d006e01781110bba006c092810702be053c080406f8f3a1e3c2ed85c30da2126c1da86ba8037019408180b9005e044402285dd03b60494045815f0036029c08085f704e6093405686fc805f09d40174053800e00540294035800e005401e806f0c5e1c1c35886e500a61b2c2708945006a1dca037c053006a02c4182899d0da620ec35d40358222011403280f304ea00d409c818f039209cc1658685024204bc0eb809d10e60b7c09d81170d7e01fc1e8405380e203e4088804500ca040c05c805302be056c052820f091a18c40ea80c30502104c037407181f20444079827500a7019409c8045017217dc029827280bf021405785d0800f00f403886b10e0e18bc0038773128a017c36584e10dc9017e00a805e80e301c404940bb808a0b3406c80ed018a0a2a049c065020604f405d4071802a017c0328103027a0374182899d0da61aec41e80fe80bf04440228065020602e409e8131092a037406c824c80ab06ec35b405389521a1200ac0150d361c1c24f824b0492011433f81c5132606e42aa83d30bba049402a403b80be02c2017c065006a03cc0e0802f0386024c139401b82060444032802f02be04e200ac03d00ca0054358862f0dca01741d28945016200d428b803b024a17742aa87af0626255c00d85d0807701140098108802b00f401d807101d603840928699093e0c4c04c801501620f9402981af0292032c2ce401580ca09d401a88a3059e0dbc0a9801481c303ac03880450d3e18ac07080b081d704f4038804502961a7c05883b5025a2212038c1c51316040c032804502120f4c44288150baa17843d7803300e21b4c18983b5022e02c205dc31301b900ee4ce803d038a03ac4c581c5093e019402280bb02c603fc061803b016204fc16883b502561b4c306822300d503ae09e80eb02c70f7c1a9415f820601940228055014e0f1c0408412827f22141f280b081bb011405380dd0185038600980e0825b0f4c09f40ed897e04b205dc045014e02ec1d2834e81d70114098810301ba03fc061400181d60002024c0ed0001000e0018048806b00d40004155894200020a5c5b9000100ae0158000827b04f40004143848e00020a0c389000101ee03d8000827f0684000413782820002099c5c7000104c624c8000825b1364000412983560002091c5770001047619e80008233160400041178a360002087c00309fd0436001828c821316cc0004105830a000207ac00301e9040e12c8000820315ac000405580aa0002032c065000103c621b800081df0e6c00040e98c120002073c3a10001038621980008137026c00040dd8bfa000206dc3470001034e286800081a30f0c00040cd8e7a0002062c95b0001030e4078000817b0adc00040bb8c5a000205cc345000102de00187d8815f0fdc00040a987ea0002053c38b0001029609b8000813f04fc000408588120002041c4070001020612f800080ff0e0c000407584ca0002037c385000101b61c3800080d3000c1db406786da0002030c2f10001017e1df800080b30fec000404b891e0002022c493000100f603c82f90002068418986248077000401e83c2805f00040888065007a00d407985fb0385006e0a182ce800f0184000400386ea00060038001133a00ba000c0010076000c1ef802e800f0d4c0174003805e0004003801b0492092c367803b0cfe000c0d2401b809601dc0cc8059000e011402c802f0036017c1a9802f000220542ea85e10f5e00cc038899c80bf0be4017401b80b2000400383d307ba02c402f88a500b2001c1ee80b107a60ecc1bc8059000200bc0c0801b0a3e1064369869f044617742f180e080bf0164000802f0302006c28f8475083219f433c849b044617043eb80e080b3000401d86e480970c04017c02f009601da02bc04f0b7d012e000802f023900c6081871c805f00bc000800707621bc4000803b02c500be058802f00620004003805f04e6012c13a805700b2088c0e282b30f5e1f5c4ab818901c1017e000849f000e012c02b8059044607142b182b280b30004003869f0766229202bc00108ea2292018c0070da60ecc018802e8097001c022c3a900632294000401f81de0ba200dc001003e006c21d887f000e0f84442402185fa1a9a00fc001007619f400380810037008400d8691001e01e200dc01f004200c40588001000e086c00d87f70bc21f3c1f4812d0b1215841d98077055607a2018c021005f000401d806c804300bc0258021005f0114018401f803e00bc025c4c100f100be00f8021800200ec33e401f8042001c000812d0fee17843e785dd0bf2001c1f4812d00021fdc2ed859f134617843e7806703ba007c16c802e808b000400387f7025a17843e785dd133900c6000803b06a50086058800100761b940be8044801b09bc0724003838a2672000c00306a600840008003000e012c018800c80970ec40d78056806302c408c879b0006001c010800101fa00c4025805f042a11d41af404b8006008400080fd013d00c64ce812d02321e6c2ee82370f3a)) (q (ReplayFast.packedGroup 6 0x17343e780070b86002400680250d6100260098008801b042c00640038006011a000c5490001009e0c98000804b261c006402384220002010c53b0019007e01b8000803b016c006401b8606003200cc2db0019005e1d680008017025400640098002003400283ad093617343e78007011e170c2eb85c10f5e00cc00486a70eae1bcc0e282370abe23cc47a83d7073e025c2958503022a0392004c00d0006003c023813d000a016c0cf80fb10e6005c039819b01aa0024020804f020a002a00bc001000e003c00283ad093617043d78033002e1c1c00d86b0802f000c000800d000e003c00283ad093617343e786f903b6025c47c805b01f6011c0cf85c10f5e00cc04785c30bae168c02a88f311ea0f5c08780e3073e012c08a852b04da039417488db058d002600f824f05d1001e0018001001a1a4c2fa800f000a0eb424d85c30bae17343d3805b008e01e433c8007027a046c33d804100e6005c082804d00ad001600280090161004e17b800c801305f400640058006002403c800f008e003400283030061001600680130162001418186e880270034181860c800b000c000800d007e00140e08023060615c43d0869f005a067c017802702a21aea007c00310bd002600180b100c200ec0de80db001e00242c2809b03be0702004c001027a010c014800902b9003e180800d80ee000e00e8001001e02840068003075a1fa42e685c30f4e175c00382a70d62000400680030fd2170c00780a10b9a1e9c2eb8019000f19fc2fa8693018219e2001c00f013a028c02280b100060004003803f001a004c317870700620ebc01586b08027000401d800f013a028c024808b008a004c1d7849b0c16173423387cf0f0607741e9812500d9004e01d80070162003c04e80a30092164c0528313022d000e03c810d0b7e0184001400f803a003c00986b10002001c34f803f075a126c2e185d710ea07840104013800200fc006800f075a126c2e087af000e004c01980250e0e1c7c015c05d03c90096000800d001e0eb424d85cd002617043d78033007e170c2eb87a7000e026443a80c103c21ba417e86f28027001c33f85f502b21a4a007c001000e02c40228313007600e40158125014a027c03c820f05be004c12680c3001e1a7c1d7850b0d61003e000803b000e02c401f800d038a17742aa878f0f5e170c01980250e0e00c41d782fd00ba078400740258002001c15a849b0402070408f85e508b20224321400d801a00760038112801b000436983af0cfa007400080250cfa1b9436986010d9e00f401c87e90b8217342e187af0b461f3c2eb83d711e623d41cf852b0a8205ec34c8001075e071401a855f01ea02440468145001900e6058803b007100f634c8001000e0494372803f0da6071415a803c8073001c022831302aa045c06188d0806b126c3c6855f0b9a170c1ed83eb0f9e175c0a381270bb900ae022802b027a055406140258132001e0008053000e0eb41a980fd006a0004003835300a603f41d682f90fea069c012813d007e0bec18286e90c1a1a7c38a801500ba03ec2be830b06b5001e02980b1000e009402c82f900720c641958045007605d41828741023e0344092899d04461e7c45c4007800e055c3724053833200960038516803b0a9c34c40078002001c1d683050da61fa4374860d0b821a7c2a485c30bae17343d38024800f001c18280a10146022c260805f0da601e4374860d133a00743ce87a8800f014c05884c1060a1b4c03c8001060a0bec2608045007600fc374860d0e2a267416580b505be03ec0038081061606d2029c0b100c2014c02fc001016200fc030804505f60c1405b87150056000c03d83c50499001e000803f008a03ec16580c5078a03fc16f8049000e0932029c07511a204da025c00111ea0e7c2a18541011e033c06b84fd01ea025c4308194807b07841154035835e1fd2017c19f01f60ba42418010801f1d5c0078754804f03dc0b64007814a045a001c067026a01b2000c0070006040c000827d0096019406980a900ee09f418183150e81000e0178003004e00040e84027804e000429e86a4804f009c4c38035130e1e742ed80950abe11942a788f50f76179c1818069048a160c1cf40358f3a176c04a8465099209541e98140804f000403b401f89060b4c05f8250802f03540cd8898800700040038103003e01dc01780170c6a000403b8027093a03e401a80b107ca21b43c183b5000500d6238806501e6070408e81c8804f000403b8111004e02c4436853d060606bc1f2860d0dd21e840118063033e15c42d8812b00d6227412082150442110422480b2804f044403280f30382021a00bc02f007a02c401a862f0e0e1ac4372894509c21b2c06a801700be009a01ac001007a02c40178077006a21b418180038d3e183435d86e9000500f607981c1023100d60008495027a01dc08183030082000403b811105ee1c540cf88730b26013c05e810501aa1d02017c0010c25007e00081de800f0c044af8001800e000408940158d061ba435d84e10d3d00060008007003e09cc088835d008a019408180b901ce04e40a6815b041e04a401780c301e2020c00a86be805f0c64003401f800e0194000811106320b2c062804506ba1a1400f801506561afc054815b07a2019408180ef025d00560e981d5060a164a000c0070226) (q (ReplayFast.packedGroup 3 0x1400e805106ba001c0d78017093617343d3823b042a004400986888013003c001807d0001001e000800f0006001400e805104fa005c24d85c30b0e17343e7807d02660c54003800b004205840ed81250bfe11ac06682550031001e0078005002e0004001801d00a204cc2fa801b002900060078005002e126c2e687cf0f4e17042d185c3003a001c00481af0ef21fd406f80010016003401289bd02c2076c317822f08d2009a000c007001e001400b849b0b9a1e9c0048779035e1fd42e485210b82000c00980df042a06bc3d7801d0066008c1f287570d6203240cf80fb000203e405982a908f9002600280170936) (ReplayFast.packedGroup 1 0x5002e003c00e849b0b8217342d187a70f9e001c0d78009137a08ec3fa80df0002002c012816103b611a400f8027045d0006000800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1497,Z2793,(R Z3909 u96 96)⟩,⟨(R u1 Z389 1),(R u101 Z1890 101),(R u121 Z2939 121),(R Z4021 u90 90)⟩,⟨(R Z780 u12 12),(R u60 (R u44 Z2235 44) 60),Z3319,Z4094⟩,⟨Z1125,(R Z2566 u58 58),Z3665,Z1125⟩⟩,⟨⟨(R u1 Z45 1),Z1559,Z2815,Z3926⟩,⟨(R u76 Z479 76),(R u101 Z1938 101),(R u57 Z3110 57),(R Z4039 u91 91)⟩,⟨(R u65 Z851 65),(R u110 Z2367 110),Z3388,(R Z4113 u100 100)⟩,⟨(R u71 Z1172 71),Z2644,Z3780,(R u71 Z1172 71)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2866,Z3966⟩,⟨Z637,Z2057,Z3158,Z4056⟩,⟨Z909,Z2411,Z3491,Z4131⟩,⟨(R u84 Z1227 84),Z2700,Z3858,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1756,Z2911,Z4004⟩,⟨(R u7 Z714 7),Z2170,Z3257,(R Z4074 u96 96)⟩,⟨(R Z1046 u5 5),(R u57 Z2490 57),Z3572,Z4151⟩,⟨(R (R Z1364 u28 28) u59 59),Z2766,Z3879,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1535,Z2797,Z3913⟩,⟨Z436,(R u101 Z1896 101),(R u121 Z2943 121),(R Z4026 u90 90)⟩,⟨(R u76 Z795 76),(R u110 (R u101 Z2304 101) 110),Z3325,Z4100⟩,⟨(R u7 Z1132 7),Z2590,Z3710,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z68 65),Z1566,Z2834,Z3930⟩,⟨(R Z515 u12 12),(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57),(R Z4043 u91 91)⟩,⟨Z873,(R u110 Z2371 110),Z3424,Z4117⟩,⟨Z1184,(R u60 Z2649 60),Z3820,Z1184⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1677 1) 37),(R Z2883 u64 64),Z3970⟩,⟨Z653,(R u57 Z2067 57),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z4061⟩,⟨(R Z938 u20 20),Z2420,Z3524,Z4135⟩,⟨(R u57 Z1244 57),(R u101 Z2734 101),Z3862,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1760 u100 100),(R u57 Z2927 57),Z4008⟩,⟨(R u71 Z739 71),(R Z2217 u108 108),Z3261,(R Z4079 u100 100)⟩,⟨Z1064,(R u121 Z2516 121),Z3596,Z4156⟩,⟨(R Z1469 u30 30),Z2771,Z3883,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1549 u90 90) u96 96),Z2801,Z3918⟩,⟨Z457,(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121),(R Z4030 u90 90)⟩,⟨(R Z808 u96 96),(R u101 Z2317 101),Z3333,(R Z4104 u100 100)⟩,⟨(R u7 Z1145 7),Z2594,Z3755,(R u7 Z1145 7)⟩⟩,⟨⟨Z88,Z1594,Z2841,Z3936⟩,⟨(R u92 (R u76 Z580 76) 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z3136 121),(R Z4048 u91 91)⟩,⟨Z884,(R u110 Z2375 110),Z3446,Z4121⟩,⟨Z1202,(R u60 Z2658 60),Z3827,Z1202⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1703 65) 101),Z2888,Z3974⟩,⟨(R (R Z678 u30 30) u46 46),(R u121 Z2102 121),Z3211,(R Z4066 u96 96)⟩,⟨(R Z969 u91 91),(R u44 Z2440 44),Z3548,Z4140⟩,⟨(R u57 Z1251 57),Z2748,Z3867,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z342 7),Z1787,(R u121 Z2931 121),Z4012⟩,⟨(R u71 Z751 71),(R Z2221 u108 108),Z3293,Z4086⟩,⟨Z1077,(R u121 Z2529 121),Z3615,Z4161⟩,⟨Z1478,Z2781,Z3901,Z1478⟩⟩⟩,⟨⟨⟨Z35,Z1555,Z2806,Z3922⟩,⟨(R Z462 u12 12),(R u110 (R u101 Z1933 101) 110),(R u121 Z3039 121),(R (R Z4035 u91 91) u96 96)⟩,⟨(R u1 Z821 1),(R u110 Z2361 110),Z3382,(R Z4108 u100 100)⟩,⟨(R u71 Z1163 71),(R Z2618 u59 59),Z3763,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1614,Z2858,(R Z3962 u90 90)⟩,⟨(R Z625 u5 5),Z2011,(R u121 Z3143 121),Z4052⟩,⟨Z897,Z2382,Z3470,Z4125⟩,⟨(R u84 Z1215 84),Z2674,Z3833,(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z303 7),Z1726,Z2907,Z3979⟩,⟨Z705,(R u44 Z2132 44),(R (R Z3234 u59 59) u64 64),(R Z4070 u96 96)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u110 Z2463 110),Z3566,Z4146⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2758,Z3875,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1883 37),(R u121 Z2935 121),(R (R Z4017 u90 90) u91 91)⟩,⟨Z768,(R u44 Z2228 44),(R (R Z3313 u96 96) u124 124),Z4090⟩,⟨(R Z1102 u30 30),Z2554,Z3620,(R Z1102 u30 30)⟩,⟨Z1490,Z2788,(R Z3905 u91 91),Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1498,Z2794,(R Z3910 u96 96)⟩,⟨(R u1 Z392 1),(R u101 Z1891 101),(R u121 Z2940 121),(R (R Z4022 u90 90) u100 100)⟩,⟨(R u76 Z785 76),(R u60 (R u44 Z2237 44) 60),Z3321,Z4095⟩,⟨Z1126,Z2586,Z3668,Z1126⟩⟩,⟨⟨(R u65 Z62 65),Z1560,Z2829,Z3927⟩,⟨(R u76 Z481 76),(R u110 (R u101 Z1939 101) 110),(R u57 Z3111 57),(R Z4040 u91 91)⟩,⟨Z859,(R u110 Z2368 110),Z3390,Z4114⟩,⟨(R u71 Z1175 71),Z2645,Z3784,(R u71 Z1175 71)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1659,Z2872,Z3967⟩,⟨Z644,(R Z2059 u100 100),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4058⟩,⟨Z917,Z2414,Z3501,Z4132⟩,⟨Z1235,(R u37 Z2712 37),Z3859,Z1235⟩⟩,⟨⟨(R u71 Z321 71),Z1757,(R u57 Z2923 57),(R Z4005 u100 100)⟩,⟨(R u7 Z720 7),(R u44 Z2177 44),Z3258,(R Z4075 u96 96)⟩,⟨Z1051,(R u57 Z2493 57),Z3574,Z4152⟩,⟨(R (R Z1365 u28 28) u59 59),Z2767,Z3880,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1536,Z2798,Z3914⟩,⟨Z440,(R u101 Z1898 101),(R u121 Z2944 121),(R Z4027 u90 90)⟩,⟨(R u76 Z797 76),(R u110 (R u101 Z2307 101) 110),Z3326,Z4101⟩,⟨(R u7 Z1135 7),Z2591,Z3713,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z69 65),Z1568,Z2836,Z3931⟩,⟨(R u76 Z520 76),(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),(R Z4044 u91 91)⟩,⟨Z881,(R u110 Z2372 110),Z3425,Z4118⟩,⟨Z1191,Z2650,Z3823,Z1191⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1678 1) 37),(R Z2884 u64 64),Z3971⟩,⟨Z663,(R u121 Z2093 121),(R u110 Z3187 110),Z4063⟩,⟨(R Z940 u20 20),Z2430,Z3528,Z4136⟩,⟨(R u57 Z1245 57),(R u101 Z2736 101),Z3863,(R u57 Z1245 57)⟩⟩,⟨⟨Z334,(R Z1761 u100 100),(R u57 Z2928 57),Z4009⟩,⟨(R u71 Z745 71),(R Z2218 u108 108),Z3262,(R Z4080 u100 100)⟩,⟨(R Z1070 u69 69),(R u121 Z2519 121),Z3610,Z4157⟩,⟨(R Z1470 u30 30),Z2773,Z3886,(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1552 u90 90) u96 96),Z2803,Z3919⟩,⟨Z458,(R u37 Z1908 37),(R u121 Z2980 121),(R Z4032 u90 90)⟩,⟨Z811,(R u110 Z2356 110),Z3337,(R Z4105 u100 100)⟩,⟨(R u7 Z1146 7),Z2601,Z3756,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1595,Z2843,Z3937⟩,⟨(R u92 (R u76 Z586 76) 92),(R u101 (R u71 Z1997 71) 101),(R u121 Z3137 121),(R Z4049 u91 91)⟩,⟨(R Z887 u20 20),(R u110 Z2376 110),Z3449,Z4122⟩,⟨(R Z1205 u20 20),(R u60 Z2661 60),Z3828,(R Z1205 u20 20)⟩⟩,⟨⟨Z292,(R u101 (R u65 Z1704 65) 101),Z2897,Z3975⟩,⟨(R u110 Z682 110),(R u121 Z2106 121),Z3225,(R (R Z4067 u96 96) u100 100)⟩,⟨(R u84 Z997 84),(R u44 Z2442 44),Z3551,Z4141⟩,⟨(R u121 Z1279 121),Z2753,Z3868,(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1813 u100 100),(R u121 Z2932 121),Z4013⟩,⟨Z754,(R u44 Z2224 44),Z3298,Z4087⟩,⟨Z1080,(R u121 Z2532 121),Z3616,Z4163⟩,⟨Z1482,Z2783,Z3902,Z1482⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1556,Z2808,Z3923⟩,⟨(R u76 Z467 76),(R u101 Z1934 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R Z4036 u91 91)⟩,⟨(R u1 Z823 1),(R u110 Z2362 110),Z3384,(R Z4109 u100 100)⟩,⟨(R u71 Z1167 71),Z2641,Z3764,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2859,(R Z3963 u91 91)⟩,⟨Z628,Z2028,(R u121 Z3144 121),(R Z4053 u100 100)⟩,⟨(R u84 Z902 84),Z2392,Z3472,Z4128⟩,⟨(R u84 Z1220 84),(R u84 Z2677 84),Z3835,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z305 7),Z1728,Z2908,(R Z4000 u91 91)⟩,⟨(R u7 Z707 7),(R (R Z2142 u46 46) u58 58),(R (R Z3236 u59 59) u64 64),(R Z4071 u96 96)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u110 Z2464 110),Z3568,Z4147⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2762,Z3876,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1885 37),(R u121 Z2936 121),(R Z4018 u90 90)⟩,⟨Z772,(R u60 (R u44 Z2229 44) 60),(R (R Z3315 u96 96) u124 124),Z4091⟩,⟨Z1121,(R Z2562 u58 58),Z3632,Z1121⟩,⟨Z1494,Z2790,(R Z3906 u91 91),Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1499,Z2795,Z3911⟩,⟨(R u1 Z396 1),(R u101 Z1892 101),(R u121 Z2941 121),(R Z4024 u90 90)⟩,⟨Z788,(R u60 (R u44 Z2240 44) 60),Z3322,Z4096⟩,⟨Z1127,Z2588,Z3670,Z1127⟩⟩,⟨⟨(R u65 Z65 65),Z1562,Z2830,Z3928⟩,⟨Z493,(R u110 (R u101 Z1940 101) 110),(R u57 Z3112 57),(R Z4041 u91 91)⟩,⟨Z864,(R u110 Z2369 110),Z3412,Z4115⟩,⟨Z1177,Z2647,Z3795,Z1177⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1666 1) 37),(R Z2880 u64 64),(R Z3968 u100 100)⟩,⟨(R Z647 u69 69),(R Z2060 u100 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4059⟩,⟨Z932,Z2415,Z3505,Z4133⟩,⟨(R u57 Z1239 57),(R u37 Z2716 37),Z3860,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1758,(R u57 Z2924 57),Z4006⟩,⟨(R u7 Z722 7),Z2188,Z3259,(R Z4077 u96 96)⟩,⟨Z1054,(R u57 Z2497 57),Z3579,Z4153⟩,⟨(R (R Z1366 u28 28) u59 59),Z2768,Z3881,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1546,Z2799,(R Z3915 u100 100)⟩,⟨Z446,(R u101 Z1899 101),(R u121 Z2945 121),(R Z4028 u90 90)⟩,⟨Z799,(R u110 (R u101 Z2310 101) 110),Z3328,Z4102⟩,⟨(R u7 Z1137 7),Z2592,Z3752,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z71 65),Z1569,Z2837,Z3932⟩,⟨(R u76 Z523 76),(R u37 (R u7 Z1973 7) 37),Z3129,(R Z4045 u91 91)⟩,⟨Z882,(R u110 Z2373 110),Z3427,Z4119⟩,⟨Z1196,(R u60 Z2652 60),Z3824,Z1196⟩⟩,⟨⟨Z289,(R u101 (R u65 Z1692 65) 101),(R Z2885 u64 64),Z3972⟩,⟨(R (R Z676 u30 30) u46 46),(R u121 Z2096 121),(R u110 Z3198 110),Z4064⟩,⟨(R u84 Z947 84),Z2432,Z3531,Z4138⟩,⟨(R u57 Z1248 57),(R u101 Z2738 101),Z3864,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z336 7),Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4010⟩,⟨(R u71 Z746 71),(R Z2219 u108 108),Z3263,Z4082⟩,⟨(R Z1072 u69 69),(R u121 Z2523 121),Z3613,Z4158⟩,⟨Z1474,Z2776,Z3897,Z1474⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1553,Z2804,Z3920⟩,⟨Z459,(R u37 Z1911 37),(R u121 Z3036 121),(R Z4033 u90 90)⟩,⟨(R u1 Z814 1),(R u110 Z2358 110),Z3339,(R Z4106 u100 100)⟩,⟨(R u7 Z1148 7),(R Z2615 u59 59),Z3757,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1600 u91 91) u96 96),Z2847,Z3938⟩,⟨(R (R u76 Z594 76) u108 108),(R u101 (R u71 Z1999 71) 101),(R u121 Z3138 121),(R Z4050 u96 96)⟩,⟨(R u84 Z891 84),(R u110 Z2377 110),Z3458,Z4123⟩,⟨(R u84 Z1209 84),(R u60 Z2664 60),Z3829,(R u84 Z1209 84)⟩⟩,⟨⟨Z293,Z1712,Z2900,Z3976⟩,⟨(R u110 Z694 110),(R u121 Z2109 121),(R (R Z3232 u59 59) u64 64),(R Z4068 u96 96)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u44 Z2453 44),Z3563,Z4143⟩,⟨(R u121 Z1280 121),Z2754,Z3873,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1814 u100 100),(R u121 Z2933 121),Z4015⟩,⟨Z758,(R u44 Z2225 44),Z3304,Z4088⟩,⟨Z1089,Z2541,Z3618,Z4164⟩,⟨Z1485,Z2784,(R Z3903 u90 90),Z1485⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1557,Z2811,Z3924⟩,⟨(R u76 Z470 76),(R u110 (R u101 Z1936 101) 110),Z3105,(R Z4037 u91 91)⟩,⟨(R u65 Z843 65),(R u110 Z2365 110),Z3385,(R Z4110 u100 100)⟩,⟨(R u71 Z1169 71),Z2642,Z3776,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2860,Z3964⟩,⟨Z631,Z2051,(R u121 Z3149 121),Z4054⟩,⟨(R u84 Z903 84),Z2404,Z3475,Z4129⟩,⟨(R u84 Z1221 84),(R u84 Z2680 84),Z3837,(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1734,Z2909,(R Z4002 u96 96)⟩,⟨(R u7 Z710 7),(R u110 Z2148 110),Z3239,(R Z4072 u96 96)⟩,⟨(R u84 Z1019 84),(R u110 Z2475 110),Z3569,Z4148⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2764,Z3877,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z386,(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),(R (R Z4019 u90 90) u96 96)⟩,⟨Z774,(R u60 (R u44 Z2231 44) 60),(R (R Z3316 u96 96) u124 124),Z4092⟩,⟨Z1123,(R Z2563 u58 58),Z3645,Z1123⟩,⟨Z1495,Z2791,Z3907,Z1495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1534,Z2796,Z3912⟩,⟨(R u1 Z398 1),(R u101 Z1895 101),(R u121 Z2942 121),(R Z4025 u90 90)⟩,⟨(R u76 Z791 76),(R u37 Z2291 37),Z3323,Z4099⟩,⟨Z1128,Z2589,Z3708,Z1128⟩⟩,⟨⟨(R u65 Z67 65),Z1563,Z2833,Z3929⟩,⟨Z512,Z1958,(R u57 Z3116 57),(R Z4042 u91 91)⟩,⟨Z869,(R u110 Z2370 110),Z3415,Z4116⟩,⟨Z1182,Z2648,Z3816,Z1182⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1672 1) 37),(R Z2881 u64 64),Z3969⟩,⟨Z652,Z2064,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z4060⟩,⟨Z935,Z2418,Z3506,Z4134⟩,⟨(R u57 Z1242 57),(R u101 Z2729 101),Z3861,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1759 u100 100),(R u57 Z2925 57),Z4007⟩,⟨(R u7 Z723 7),Z2207,Z3260,(R Z4078 u96 96)⟩,⟨Z1058,(R u57 Z2503 57),Z3589,Z4154⟩,⟨Z1447,Z2770,Z3882,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1547 u90 90) u96 96),Z2800,(R Z3916 u100 100)⟩,⟨Z450,(R u101 Z1901 101),(R u121 Z2977 121),(R Z4029 u90 90)⟩,⟨(R u76 Z802 76),(R u110 (R u101 Z2311 101) 110),Z3331,(R Z4103 u100 100)⟩,⟨(R u7 Z1139 7),Z2593,Z3754,(R u7 Z1139 7)⟩⟩,⟨⟨Z87,Z1579,Z2839,Z3935⟩,⟨(R u76 Z526 76),(R u37 (R u7 Z1974 7) 37),(R u121 Z3132 121),(R Z4046 u91 91)⟩,⟨Z883,(R u110 Z2374 110),Z3428,Z4120⟩,⟨Z1197,(R u60 Z2655 60),Z3825,Z1197⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1698 65) 101),Z2887,Z3973⟩,⟨(R (R Z677 u30 30) u46 46),(R u121 Z2100 121),Z3206,(R Z4065 u96 96)⟩,⟨(R u84 Z950 84),Z2435,Z3545,Z4139⟩,⟨(R u57 Z1250 57),(R u101 Z2742 101),Z3866,(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z337 7),Z1773,(R u121 Z2930 121),Z4011⟩,⟨(R u71 Z749 71),(R Z2220 u108 108),Z3292,Z4085⟩,⟨Z1076,(R u121 Z2525 121),Z3614,Z4160⟩,⟨Z1475,Z2780,Z3898,Z1475⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1554,Z2805,Z3921⟩,⟨Z460,(R u101 Z1932 101),(R u121 Z3037 121),(R Z4034 u91 91)⟩,⟨(R u1 Z817 1),(R u110 Z2359 110),Z3341,(R Z4107 u100 100)⟩,⟨(R u7 Z1149 7),(R Z2616 u59 59),Z3762,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1604 u91 91) u96 96),Z2850,Z3961⟩,⟨Z599,(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121),Z4051⟩,⟨(R u84 Z894 84),(R u110 Z2379 110),Z3469,Z4124⟩,⟨Z1212,(R Z2670 u20 20),Z3830,Z1212⟩⟩,⟨⟨(R Z295 u69 69),Z1724,Z2906,Z3978⟩,⟨Z699,Z2117,(R (R Z3233 u59 59) u64 64),(R Z4069 u96 96)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z2459 u46 46) u64 64),Z3564,Z4145⟩,⟨(R (R Z1282 u90 90) u91 91),Z2755,Z3874,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1882 37),(R u121 Z2934 121),Z4016⟩,⟨Z761,(R u60 (R u44 Z2226 44) 60),(R (R Z3312 u96 96) u124 124),Z4089⟩,⟨(R Z1098 u30 30),Z2548,Z3619,Z4167⟩,⟨Z1487,Z2786,(R Z3904 u90 90),Z1487⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1558,Z2813,Z3925⟩,⟨(R u76 Z477 76),(R u101 Z1937 101),(R u57 Z3106 57),(R (R Z4038 u91 91) u100 100)⟩,⟨(R u65 Z849 65),(R u110 Z2366 110),Z3386,(R Z4112 u100 100)⟩,⟨(R u71 Z1171 71),Z2643,Z3778,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1631 u28 28) u64 64),Z2863,(R Z3965 u96 96)⟩,⟨Z635,Z2053,(R u121 Z3150 121),Z4055⟩,⟨(R u84 Z906 84),Z2408,Z3488,Z4130⟩,⟨Z1224,(R u84 Z2686 84),Z3854,Z1224⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1755,Z2910,Z4003⟩,⟨(R u7 Z713 7),(R Z2167 u108 108),Z3245,(R Z4073 u96 96)⟩,⟨Z1023,(R Z2486 u108 108),Z3570,Z4149⟩,⟨(R (R Z1363 u28 28) u59 59),Z2765,Z3878,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z387,(R u101 Z1889 101),(R u121 Z2938 121),(R Z4020 u90 90)⟩,⟨Z778,(R u44 Z2234 44),Z3317,Z4093⟩,⟨Z1124,(R Z2565 u58 58),Z3663,Z1124⟩,⟨Z1496,Z2792,Z3908,Z1496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
