import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15034081376) (lf 57349) (lf 57349)) (lf 837765199746654370) (lf 6376054867) (lf 3514795)) (node (lf 1543675923) (lf 3691405347) (lf 69825364451415) (lf 3195211)) (node (lf 981871590655615122) (lf 69823216705567) (lf 15503769766) (lf 3539327)) (node (lf 15100813457) (lf 13960265924) (lf 1007667) (lf 12080242740))) (node (node (node (lf 2483200005) (lf 138552827412566) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488486564) (lf 1794139) (lf 3244315)) (node (lf 10537312403) (lf 105015642742935) (lf 9371950412022486253726) (lf 3318163)) (node (lf 103914386137229) (lf 140200551833775) (lf 68726792478765) (lf 14228185172)) (node (lf 29140078338053) (lf 1925315) (lf 8523833435) (lf 117659958689846))) (node (node (lf 86321394720901) (lf 12819243183) (lf 68725987057693) (lf 3309867)) (node (lf 10256777031044682629126) (lf 106115557187757) (lf 1153045214564941984) (lf 3244399)) (node (lf 6375596055) (lf 141300197630113) (lf 139104127393965) (lf 102265050841116)) (node (lf 8412526040113556504708) (lf 647239) (lf 1720444884831944766) (lf 138550948364346))) (node (node (lf 1433745) (lf 1450159) (lf 139103322218701) (lf 3506487)) (node (lf 1310868) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3539321)) (node (lf 35736342732817) (lf 11953940565910645915652) (lf 17248936173) (lf 11543273516)) (node (lf 11812520100) (lf 5704933395) (lf 17249050849) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 16913129596) (lf 1204357) (lf 1204357)) (lf 26941055131685) (lf 12617996332616565440534) (lf 3211535)) (node (lf 10134659219) (lf 169328347856932) (lf 123710025195735) (lf 3342667)) (node (lf 51129505521691) (lf 106115691405471) (lf 1925227) (lf 11543830572)) (node (lf 1335331) (lf 647245) (lf 2072805) (lf 123157382692916))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 6376087579) (lf 3490077)) (node (lf 117108525670547) (lf 12282282134) (lf 6510338081) (lf 3514795)) (node (lf 8117414157133615939732) (lf 9371810785588751548574) (lf 68726792233005) (lf 15033491552)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 1711436586065690716) (lf 138550679928886))) (node (node (lf 95118293049477) (lf 16040452267) (lf 68725718491165) (lf 3309873)) (node (lf 12282224791) (lf 103916399665309) (lf 6913040483) (lf 3342703)) (node (lf 12819112095) (lf 9445602264933595480224) (lf 13503516619794991923246) (lf 13892812828)) (node (lf 10847144907794593103878) (lf 1695943) (lf 140203773386943) (lf 12885549120))) (node (node (lf 927837191354318982) (lf 1450157) (lf 121510330736797) (lf 3440955)) (node (lf 10404368998033204142098) (lf 1564735) (lf 1892455) (lf 3391869)) (node (lf 10805829789) (lf 15369674949) (lf 17248936113) (lf 116559775957036)) (node (lf 1441956) (lf 6241820755) (lf 1157564759124213952) (lf 15301640259)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 59926672416805) (lf 14899929238) (lf 3326223)) (node (lf 1220629) (lf 169328347742228) (lf 123710025162911) (lf 3490135)) (node (lf 10478164980977407000588) (lf 140200686117047) (lf 8255299691) (lf 12214919222)) (node (lf 11208532131) (lf 876635) (lf 1876149) (lf 139650057355316))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 14967070875) (lf 3293473)) (node (lf 12147925125) (lf 11585104751532957909018) (lf 123710025212113) (lf 3424613)) (node (lf 1302559) (lf 1581121) (lf 15906726061) (lf 15436144742)) (node (lf 99517413499043) (lf 14832771277) (lf 208915598770268) (lf 13087752250))) (node (node (lf 918828891648401540) (lf 8781505959783715651750) (lf 139103322218715) (lf 3424565)) (node (lf 118209782145171) (lf 106115557138605) (lf 59930162520133) (lf 3424627)) (node (lf 14966579355) (lf 581699) (lf 16040943791) (lf 125354795368476)) (node (lf 12282355879) (lf 1712333) (lf 1153061708313116862) (lf 123158187999296))) (node (node (lf 5436219409) (lf 1581233) (lf 8265136760400524181660) (lf 3408193)) (node (lf 102814874558611) (lf 69823350956091) (lf 61029808365607) (lf 3506557)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 140753462198480) (lf 126455380754476)) (node (lf 96218878664867) (lf 6241820693) (lf 3252619) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125901) (lf 712789) (lf 3211543)) (node (lf 46731190509573) (lf 1396149973036711974) (lf 140202699612319) (lf 3244381)) (node (lf 103914386186381) (lf 105015911309471) (lf 16040943787) (lf 12886007872)) (node (lf 1351717) (lf 1794253) (lf 8389615723) (lf 13087719478))) (node (node (lf 581639) (lf 4228243495) (lf 68725718605909) (lf 3309863)) (node (lf 117108525670533) (lf 855787295844155546) (lf 141302345474257) (lf 3457383)) (node (lf 6375612447) (lf 1441187619047604256) (lf 15906676909) (lf 17046757502)) (node (lf 12148056197) (lf 13758931085) (lf 1153060608667254972) (lf 117660227125306))) (node (node (lf 647199) (lf 1369121227842879504) (lf 139103053766813) (lf 3359031)) (node (lf 10738647188) (lf 139101174472877) (lf 57731139018789) (lf 3408249)) (node (lf 8191210140627843104918) (lf 1630403) (lf 140203773485287) (lf 98967589650476)) (node (lf 127005875364007) (lf 15101206673) (lf 141304359002305) (lf 139650862661696))) (node (node (lf 14027071633) (lf 3959857203) (lf 9298167940976408625308) (lf 3178821)) (node (lf 120407194820755) (lf 69823350956079) (lf 13208364209366475784230) (lf 3408255)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 140753461969072) (lf 102266661453876)) (node (lf 129205167038635) (lf 121510330671253) (lf 3326211) (lf 14227767375))))) (node (node (node (node (node (lf 286739) (lf 15301640271) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 6376054807) (lf 3547567)) (node (lf 1812111379) (lf 3691405331) (lf 69825364418591) (lf 3244363)) (node (lf 981886983952621714) (lf 69823216672815) (lf 130857387475110) (lf 10469212167)) (node (lf 15101075617) (lf 1622212) (lf 811059) (lf 13893009460))) (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 8707655931444491223180) (lf 6376104027) (lf 3277083)) (node (lf 12147925139) (lf 104465886920854) (lf 1843297) (lf 3342687)) (node (lf 121508719730837) (lf 140200551833759) (lf 68726792429645) (lf 14362001415)) (node (lf 55528894341157) (lf 1925339) (lf 8523833403) (lf 123157516910646))) (node (node (lf 95117487743109) (lf 16040468655) (lf 68725718556749) (lf 3178801)) (node (lf 10671546515) (lf 106115557187741) (lf 9445746397716005126304) (lf 3260783)) (node (lf 6375858207) (lf 869299194305052832) (lf 9298226494919463764140) (lf 105563585773596)) (node (lf 1368103) (lf 778319) (lf 1720444884026638398) (lf 139650460008506))) (node (node (lf 1302663) (lf 12953460911) (lf 123709890863261) (lf 3522871)) (node (lf 1269787) (lf 9298023808194401697948) (lf 15906676933) (lf 3187075)) (node (lf 53330676293661) (lf 14295867589) (lf 16040960209) (lf 13087637548)) (node (lf 11812520100) (lf 6107619411) (lf 17249050817) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 17046683727) (lf 1335429) (lf 1335429)) (lf 59926672416811) (lf 122609976533143) (lf 3244303)) (node (lf 10403094675) (lf 169328347856916) (lf 140202833862875) (lf 3457357)) (node (lf 51129505521685) (lf 140200686117051) (lf 7449976939) (lf 12080021511)) (node (lf 2617548835) (lf 745551) (lf 2072789) (lf 125356405981236))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 6107586587) (lf 3522845)) (node (lf 10537312389) (lf 104465886920854) (lf 6510321697) (lf 3539297)) (node (lf 8117414157133615939724) (lf 9371810785588751483038) (lf 13429720636300764741676) (lf 15301640199)) (node (lf 11611185315) (lf 7315628109) (lf 208915598884972) (lf 139650191573046))) (node (node (lf 112711552835717) (lf 12819226791) (lf 105180088500219139439820828) (lf 3326257)) (node (lf 14429708439) (lf 103916399599773) (lf 1876069) (lf 3482023)) (node (lf 14966595743) (lf 1153027620231053472) (lf 13503584176538449985582) (lf 116558702215196)) (node (lf 11745419427) (lf 1827023) (lf 140754603065566) (lf 13893107776))) (node (node (lf 1187857) (lf 12953460909) (lf 139103053717661) (lf 3522875)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 61029942616163) (lf 3416479)) (node (lf 106113677910173) (lf 14295801989) (lf 16040730801) (lf 117659287601196)) (node (lf 1400875) (lf 5704933445) (lf 3162371) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 97318390292621) (lf 14430027926) (lf 3178773)) (node (lf 29139004465171) (lf 12685058213) (lf 140202833862815) (lf 3211609)) (node (lf 10478164982626875768844) (lf 140200686117039) (lf 7449960491) (lf 12482723847)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 1745077) (lf 102266795671606))) (node (node (node (lf 882795696851353733) (lf 138553901154406) (lf 882795696851353733) (lf 882795696851353733)) (lf 7449485359) (lf 122060556427418) (lf 3178789)) (node (lf 14295408773) (lf 105015911211163) (lf 141302345490653) (lf 3457381)) (node (lf 2214846491) (lf 35738356162593) (lf 139104127639725) (lf 16912449543)) (node (lf 12148121765) (lf 15906513101) (lf 16980484317) (lf 12482895930))) (node (node (lf 918828892453707908) (lf 1450033) (lf 123709890977949) (lf 3473717)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 59930162520101) (lf 3539315)) (node (lf 12819095703) (lf 680003) (lf 17114718439) (lf 126454307012636)) (node (lf 15503581351) (lf 15101206733) (lf 140203706269886) (lf 125357211287616))) (node (node (lf 10805715085) (lf 1450129) (lf 9298167940976811344028) (lf 3440961)) (node (lf 120407060603027) (lf 35738356211759) (lf 13208364209916567371846) (lf 3539325)) (node (lf 10805813393) (lf 1630279) (lf 140753462198448) (lf 138550008840236)) (node (lf 102816082665643) (lf 5704818709) (lf 3260675) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 130304812884133) (lf 794711) (lf 3227927)) (node (lf 46732801187861) (lf 1396149973036711958) (lf 140202699579551) (lf 3277149)) (node (lf 121506572230797) (lf 140200551866551) (lf 130857723322538) (lf 548871)) (node (lf 29140078338083) (lf 1925325) (lf 8389615707) (lf 12214460470))) (node (node (lf 1237127) (lf 7449468967) (lf 68725718605853) (lf 3326247)) (node (lf 7822230220957683957892) (lf 103366643761306) (lf 141302345474209) (lf 3228009)) (node (lf 2080595991) (lf 175926222913568) (lf 16980484301) (lf 94568469331996)) (node (lf 15369412773) (lf 15906611405) (lf 2089087) (lf 123157785346106))) (node (node (lf 647215) (lf 11879702701) (lf 123709890928845) (lf 3408183)) (node (lf 10738647188) (lf 139101174472861) (lf 13134568226422340206660) (lf 3424633)) (node (lf 1318945) (lf 1613893) (lf 131407411994799) (lf 100067101294636)) (node (lf 8486322024707295297670) (lf 1712273) (lf 17249067233) (lf 1597519))) (node (node (lf 14027202705) (lf 3557187619) (lf 1826911) (lf 3227973)) (node (lf 120409073901723) (lf 69823350956063) (lf 131407143297191) (lf 3441023)) (node (lf 123705863938193) (lf 14027382981) (lf 140753327751344) (lf 105565196386356)) (node (lf 102816082649251) (lf 14832803989) (lf 3350935) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 52232641470487) (lf 3383707)) (node (lf 5570207763) (lf 1482805) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 1286173) (lf 106115691405495) (lf 7047274597) (lf 10470088732)) (node (lf 123708011454609) (lf 1704134) (lf 679987) (lf 116560312827956))) (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 6241869907) (lf 3326235)) (node (lf 14295408787) (lf 12752183462) (lf 6510338141) (lf 3408225)) (node (lf 121508719730829) (lf 7084410014100092207262) (lf 68726792429613) (lf 14362402902)) (node (lf 55528357404677) (lf 1053962173398220994) (lf 2072701) (lf 125356540198966))) (node (node (lf 95118293082253) (lf 11745452199) (lf 51132995575837) (lf 3244337)) (node (lf 12282159251) (lf 139101174472891) (lf 1153045214564843680) (lf 3285391)) (node (lf 10805829787) (lf 1153027620231151792) (lf 1957999) (lf 10469531676)) (node (lf 56628540203047) (lf 909391) (lf 141304358887615) (lf 12885450816))) (node (node (lf 1433759) (lf 12953460909) (lf 139103322218653) (lf 3359035)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 130307497435301) (lf 3219847)) (node (lf 53330676293649) (lf 15369609413) (lf 16040960177) (lf 11543371820)) (node (lf 1360036) (lf 5839151123) (lf 141304224555201) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 17047347326) (lf 1597573) (lf 1597573)) (lf 59926403964965) (lf 14899929286) (lf 3260687)) (node (lf 10403111059) (lf 1387137825643986964) (lf 123710025195679) (lf 3424597)) (node (lf 10478164982626875818004) (lf 106115691372719) (lf 7315742763) (lf 12080701492)) (node (lf 2885984291) (lf 876623) (lf 2072757) (lf 126455917625396))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 3288719403) (lf 14967087323) (lf 3178785)) (node (lf 12147990677) (lf 1531963) (lf 6510223393) (lf 3375461)) (node (lf 8117414155484147122316) (lf 9371810785588483047582) (lf 15906726117) (lf 15301927012)) (node (lf 12148056227) (lf 100344827939109294114897932) (lf 208915598884956) (lf 105565599039546))) (node (node (lf 112711552966797) (lf 16040452263) (lf 105181121517887267174711324) (lf 3375413)) (node (lf 14429905047) (lf 139100906021037) (lf 59930430972003) (lf 3359091)) (node (lf 10671579287) (lf 1153027620096835744) (lf 16040943847) (lf 117658213859356)) (node (lf 12282290339) (lf 1958095) (lf 140754603065534) (lf 116561118134336))) (node (node (lf 3288473613) (lf 11879686289) (lf 139103053652125) (lf 3350935)) (node (lf 87421711769747) (lf 35738356244527) (lf 57731273482279) (lf 3441021)) (node (lf 12953329823) (lf 15369543813) (lf 17248919729) (lf 123156845821996)) (node (lf 58827831877675) (lf 5704933397) (lf 3195139) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 95119232770189) (lf 122060220711062) (lf 3227925)) (node (lf 46732801122323) (lf 103366241058964) (lf 140202699612375) (lf 3227993)) (node (lf 88521223397517) (lf 140200686117023) (lf 16040960235) (lf 12483354682)) (node (lf 11476983971) (lf 1695949) (lf 3080296) (lf 105565330604086))) (node (node (node (lf 188423) (lf 139653412798566) (lf 188423) (lf 188423)) (lf 3154468903) (lf 1810525) (lf 3211559)) (node (lf 14295670933) (lf 104466222637226) (lf 123710025212065) (lf 3539301)) (node (lf 2214846487) (lf 175926223028272) (lf 16980484325) (lf 16912539772)) (node (lf 11611185285) (lf 14832738501) (lf 16980484285) (lf 13893058618))) (node (node (lf 647185) (lf 35737416622125) (lf 139103053766869) (lf 3506485)) (node (lf 10805764245) (lf 139101174472885) (lf 59930430971973) (lf 3252619)) (node (lf 14966579351) (lf 811075) (lf 16040911023) (lf 138548935098396)) (node (lf 15503646887) (lf 123709085556881) (lf 17249067261) (lf 126456722931776))) (node (node (lf 14026940557) (lf 12953460881) (lf 9298167940976811278492) (lf 3522881)) (node (lf 120409073885339) (lf 35738356211743) (lf 13208364209916567371814) (lf 3359103)) (node (lf 12953329821) (lf 12027664488512300269574) (lf 130857723101360) (lf 139649520484396)) (node (lf 129204361732267) (lf 12544200348022960848916) (lf 3285391) (lf 17046683715)))) (node (node (node (node (lf 2483134469) (lf 125358687682646) (lf 2483134469) (lf 2483134469)) (lf 130303739076749) (lf 794709) (lf 3277079)) (node (lf 46732801122309) (lf 1396146124410372118) (lf 8265145767599913156766) (lf 3211615)) (node (lf 121508719730843) (lf 140200551866543) (lf 1941613) (lf 1105999)) (node (lf 55528357404707) (lf 1794255) (lf 8389615675) (lf 13893025846))) (node (node (lf 1368199) (lf 7449600047) (lf 68725987057749) (lf 3195179)) (node (lf 1237015) (lf 104466155389082) (lf 1153045214564942032) (lf 3309933)) (node (lf 6375596059) (lf 106115691421873) (lf 16980484269) (lf 98966515908636)) (node (lf 15369281669) (lf 14832738445) (lf 1720444884832075870) (lf 125356808634426))) (node (node (lf 9961593105864873607174) (lf 11879702701) (lf 139103322218709) (lf 3424567)) (node (lf 1228948) (lf 103915996946589) (lf 13134568226422340206628) (lf 3449251)) (node (lf 35736342749213) (lf 55531042086981) (lf 140203773452463) (lf 102266124582956)) (node (lf 11879637157) (lf 15101206673) (lf 17249067201) (lf 14227767363))) (node (node (lf 936845490254913676) (lf 3557187603) (lf 69825498701911) (lf 3342661)) (node (lf 120409073868947) (lf 69823216705591) (lf 15973802182) (lf 3473791)) (node (lf 123708011454621) (lf 13960265924) (lf 1007715) (lf 12080144436)) (node (lf 129205167055019) (lf 120960574849172) (lf 3416479) (lf 14362001487))))) (node (node (node (node (node (lf 1106053) (lf 16912449615) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 47834326425623) (lf 3162383)) (node (lf 1812127763) (lf 29140480991253) (lf 105785658223678075989245982) (lf 3293515)) (node (lf 18143888236565) (lf 106115691405487) (lf 197919140266084) (lf 11543085063)) (node (lf 8265006124671624773776) (lf 1704132) (lf 1666398938913718322) (lf 117659824472116))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 8707709974640019669132) (lf 6241869851) (lf 3391773)) (node (lf 99516339626131) (lf 12752183446) (lf 53332690051105) (lf 3490145)) (node (lf 6936696433977169445004) (lf 9371810785588751548590) (lf 59930162339885) (lf 15033171975)) (node (lf 55528894275589) (lf 6241755205) (lf 68727732019293) (lf 126456051843126))) (node (node (lf 112711552868493) (lf 12819226795) (lf 68725718556701) (lf 3260721)) (node (lf 14429642899) (lf 103916399665325) (lf 1153045214430625952) (lf 3309935)) (node (lf 10805829783) (lf 1153027620231151776) (lf 69826438291503) (lf 13087506460)) (node (lf 10846928735012479320070) (lf 1712335) (lf 141304358756543) (lf 13087801408))) (node (node (lf 1695903) (lf 11879686289) (lf 139103053717709) (lf 3391803)) (node (lf 50031738724379) (lf 9298023808193998979228) (lf 129757741613220) (lf 3375485)) (node (lf 10625756950164884652048) (lf 13758931077) (lf 17248936145) (lf 13892943916)) (node (lf 1441958) (lf 1744981) (lf 17248821441) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 26941055082509) (lf 122060220711062) (lf 3293455)) (node (lf 84672462880915) (lf 1387137825643986964) (lf 140202833862871) (lf 3490133)) (node (lf 10478164982626875817996) (lf 106115691372703) (lf 7449960547) (lf 12214255623)) (node (lf 2886000675) (lf 745539) (lf 1876181) (lf 138550545711156))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 14832853147) (lf 3277089)) (node (lf 14295474325) (lf 11585104751532957909034) (lf 12986944728738600452128) (lf 3391845)) (node (lf 8117414157133615890572) (lf 9371806279240076607646) (lf 16980484331) (lf 15435874311)) (node (lf 15369281699) (lf 14027432133) (lf 1711436586065690716) (lf 12482797626))) (node (node (lf 918820095555379332) (lf 16040583343) (lf 123709890978005) (lf 3391797)) (node (lf 100615985488019) (lf 139100906021021) (lf 57731139264549) (lf 3391859)) (node (lf 12819095707) (lf 565315) (lf 17114718443) (lf 123155772080156)) (node (lf 15503515811) (lf 1712209) (lf 140754602934462) (lf 117660629778496))) (node (node (lf 3288604689) (lf 12953460881) (lf 9298167940976811344076) (lf 3375425)) (node (lf 102815008792731) (lf 35738356244511) (lf 61029942616103) (lf 3473789)) (node (lf 15100813471) (lf 117111747289221) (lf 15906513073) (lf 125355869110316)) (node (lf 10994736874783114616866) (lf 6241820741) (lf 3227907) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 103915460059277) (lf 122060220711062) (lf 3162391)) (node (lf 29139004465157) (lf 1499191) (lf 122610245099679) (lf 3342681)) (node (lf 121506840682651) (lf 105015911309487) (lf 15906726059) (lf 12885426183)) (node (lf 93469629776035) (lf 1679555) (lf 8523849851) (lf 12214362166))) (node (node (node (lf 319495) (lf 139654889193596) (lf 319495) (lf 319495)) (lf 7449468971) (lf 68725987057755) (lf 3227943)) (node (lf 99516339626117) (lf 104466222637210) (lf 141302345490593) (lf 3359079)) (node (lf 4228128799) (lf 175926223028256) (lf 15906676941) (lf 17046683655)) (node (lf 15369347237) (lf 15906480325) (lf 139104127525053) (lf 116560715481146))) (node (node (lf 385055) (lf 35737416605713) (lf 121510733455517) (lf 3522869)) (node (lf 10738647188) (lf 106115557073053) (lf 59930430971941) (lf 3375481)) (node (lf 14966841503) (lf 1614019) (lf 17114718383) (lf 139648446742556)) (node (lf 127005875298467) (lf 1843409) (lf 141304359002337) (lf 138551351017536))) (node (node (lf 11879587985) (lf 3691421747) (lf 9298154428528259072156) (lf 3547567)) (node (lf 102815008776339) (lf 69823350956087) (lf 13208337187768711561254) (lf 3383707)) (node (lf 15100813469) (lf 15503909063) (lf 1153052362329948336) (lf 100067638165556)) (node (lf 102815948431523) (lf 14832804037) (lf 3293443) (lf 17047249022)))) (node (node (node (node (lf 4630618117) (lf 126458199326806) (lf 4630618117) (lf 4630618117)) (lf 6936768500368374268044) (lf 189122443133012) (lf 3195163)) (node (lf 10182981046450943836164) (lf 1396149973036613654) (lf 9371954918371161129118) (lf 3277151)) (node (lf 121508719763613) (lf 140200551866527) (lf 68726792478821) (lf 14227767303)) (node (lf 55528894275619) (lf 1794243) (lf 8523833451) (lf 116560447045686))) (node (node (lf 1630343) (lf 11879702695) (lf 68725987057741) (lf 3244331)) (node (lf 47832447049751) (lf 106115557187765) (lf 1013431976714698912) (lf 3211631)) (node (lf 4228112407) (lf 141300197744817) (lf 15906480301) (lf 100066027552796)) (node (lf 99517413499013) (lf 15906480269) (lf 1720444884832075838) (lf 126456320278586))) (node (node (lf 1302673) (lf 12953460911) (lf 123709890928797) (lf 3473719)) (node (lf 1310870) (lf 139100905906333) (lf 13134550210374361710628) (lf 3506553)) (node (lf 53330676293663) (lf 11953868503918561476612) (lf 9372022478413690945710) (lf 105564659515436)) (node (lf 11812520100) (lf 5839167571) (lf 141304358772929) (lf 14228676692))) (node (node (lf 1204243) (lf 3959873587) (lf 69825498701855) (lf 3227975)) (node (lf 837756402579759250) (lf 69823216705583) (lf 15973802150) (lf 3506559)) (node (lf 12953329809) (lf 13960265924) (lf 1007699) (lf 13087703092)) (node (lf 129205167022243) (lf 1761367) (lf 3449251) (lf 15033172047))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2420c874b0e9e0f5c1c3836306d60e144df83a5114a26743ab887b0e7e13fc0f382a90aaa09cc0648068933b154c2ed848b0b9521ee3a783d70e9210643a58747070a0e1c1b589bf10f6272c3a188a513920bdc4ce86f71389272e2f38183098d27262cb895e933b1934337899d098e271e0ad8336938b1bd42df89c38a8a13fa4cec59309fe1cf42b4827703c623560cc8288914b1d243a38705038607540e781d309f61cfc00c80a51386162c2bc85750eaa176c2f3899d0a3a1d5c3a182f711aa22944cd49bf8e921c142a689bf014a13fc0e181d503a61cfc4e185790bb6179c4ce87570e860bdc46a85750bc2181428e87550dce16aa46ac6590dea235414f49c384e601a40b780e093830bdc19a49bf8a9a1d1c38280191267073c27f44e3914a199225bc74f0e921d1c38287530a0a1d441eb84b70e9a0de420c837d06d21d2a25bc5050ea21d3c1eb8387070a1d2438285890b22138c3aa873d1266124420584b6937b1bd437b864c92670f5c3828411017a0334065873f04ee24cc26284bf0bb6179c4ce84350eae1d0c17b85ad053626ee43686e6896f037c25b81810af626e613080689267060449949b58b2a107420d874b0e9a26d43a98505136f163c3a849b58e8e1c141bb88bf018e26cc00c81cf0a0126ce1b583829363154c0ea84fe921709d448549af87b601a24d6c3dd098926ae24789a9819a10424d3c3770819269606688be934709e414449a1899213724cfc6e50bd926762f085db0eaa165c3ab499b8b2e16aa4ccc6dd0dd9265e0a88431093d26562d182ae932716042e0486990d20a224c8c55704c215e2497c17502ee1f42347c24d0486079a300c6dd0d1917fe32886550bfe1804376868f125d263e17e829a925b060c496498d8b0216b24c5c97d00d203bc18c82b692fb07cc4be497583e625d24c4c24b03cd261e1bb8416930b072c0cb498381e2023a4c0c681072525fe13f82eb056125f618b82b48c531804314497b863a0c7c0344979883a1f424bbc48f0b9d25d6077806892e707dc15d497182ee036248ec307123925be23e85c092db05144a7c2b7057605244a7496b84b601a24b4c31b054d259e0e883170545259605780d692c711944b0c17711c1257e2c5875492bb22ec373495b86260c54034495983ce06440f44957860a0a9a4aac26912a706dc0f4495182ee037a4a7c24700d125360d781e48c4f1bac313494b8a3a15d24a4c2690a7a15ea4a3c1b3128b09a40f4494386460a9a4a0c1d503c924fe2ab8068927b154c2e645fd852217f4327493387ae0e141e4806904c2079c0f4824d126524ee20c8786917f0ddc20945fd8bfa22fa49cc597126f14942d548fb91f6248a49ac675067524ce1eb857509ca0e1a498c59d0b5924be1fa857f0b591bbe36586ee925b17941a6492b8356096c494c1cb03c5249e20c87ce924b073415449238992141426f4921920a006248fc86909bd0efe10f8221077e013a48ec30900d1244e0e889129237006448cc1cd0545245e1208915829201a2489c30d0545244612f81d103cd18ae1e383c90709180e301862a9097074c03446af90961aba487c41d121b163c3b4490b84be01a2484c6eb0d5d241e0f481e703220702482c35706b20e0a481c41d102524061c28383075e0dc247fc53904d623f61eb85e70af523ee35785fd0db2239247cc3770709221e2ff86db0b2919d633a88870b2923de30c86e50c3d23d613481e291e709a4138875e912f225c35748f1836e078a477c8470ce123b605280dc91d71b9431e48e9891a10ca473c58d105d239628285948fbf1f7c00c48e387ae0e12470c3d7098d237e1b483828d631b7435847b18f621c5400c48dd8b161e1246dc7d30306209246cc18301bd235e138857291ab100c2e048d389de16fa468c58d0b26205a467c0b501b92336138857889e313c42df46178dc6185a465c1510201232617e85c0918f01741c986090dca1a02462c86f0535230e43b833a8d4f1aa435348c18dd21bac35248bf8ce20cea456c8ad0de922f606282a68cc7180c33148bb8dee1bd245cc6dd0db522de35b86d6916b11ec2de48b38df622c636e865c915f053c21948ad8dee19ba455c46308a60e92454c6030cad229e2c385ad0d9a229637b86e69147111c2d648a1833207a244fc18100d121661888858913b1b342c3489b84e205b41a54611808a08a22fdc05d0bf6184244cc64f112f17f436c8594912b011403e489383460a22448c19503b5223e0e181e2911b05c40c28068911709c40f048898dae1652443c6030dc1221615785ab04160cd242cc27110b1220e13981e69103215c376487f8c021a3a43ec2790515064e11482250326081243dc44f08b60e9243cc33710ef19c443ac6eb0dd121ce27a86ad0d6f1bdc35b4871853221be337886d8dee1962435c00500ba17b437286088be300142f7c5f10bdd21a632988678d961aca432c2770515218e301867490c302f414d485f800a0e4c2f786d50d0521762a1885b874611da42cc1e703d206440ed48578bfe194242ac59d0b55214e1ee82730af117e600285fb0bf121462d5884f8b2a2136374884b8dd61b62424c6d9108f1bac327484584d215ca421c05d04b2181c371864290830b2c1598224907f155c2e6483d83aa079a1d0c3a1003120ee407841b102120e63d0841b0f45) (q (ReplayFast.packedGroup 6 0x165c3d6893104f21b9c37484190dee1bac3e786cd0dea1b642078595135229c2455c1f9056907d65378a770f961f1c4558397086a14c40fa82cb024a1eb413c89310de619dc32b82890332088c28c83d70ae907d63e587c7115614c421a8a4103ea1eb44ccc9990ca112ce2a785cc83eb1f2c3e388ab0a621c6452087ad04f20a240cc8229044205dc022811b03ea146403480c902b212cc258857694df29dc537839694f3165c2ca884d0b5129be17487cb0f8e22ac38c84350a6229bc3ec8a790b2e0b2c09285ad0f5a1b9c37982790dee19dc3328657055e0a240f58199044529e63e587c7086a29043d682790b3a24c437386f30dee19dc3328657055e0a240f58199044129be2ed8a6f064529de1cb841d08f2033449780de94eb0ec41dd857693170b2c4c54a7383ee0062538c3770fa929ae29c84e694a70b0c5358a5294df0f7436d49dd93ba0362536c5bd0907120c24088c6948322ac0fc822505962902535c30b0586242c07782b694d3070c0f34a678bba154c2b94a6394c60172532c09101b1140e2a2850294c7181c371862c94c314e425a432f80c2017c1974a5f8ab21732510c09b1441297649886e90de61bac33b86d90cae12dc04d887c94b706d40f44a59801e00ec00380bb01b10e762cb85ac872b0e541ce8476949f02f406d468d94760f6403e804500862364070808901750e5e1f683970d191836362860c948b07cc15c48ff8332078a1cbc3e711fe0e5a23cc41d08f126664cc8930948725d4112489587b622521cbc5a5072e11cc1388a429467011409348ff91fe2962515c59704ee288247fc5e707ae09ac527857911fe28cc003800d036a29140f1842d049a28aa519c3d70af60eec1f38a3286e30d5c1b84a3394660dc41c34a5987ae179c1f385a50ec61c243b384190ed628ec262842d0922242c5224a5788321daa52ac2c114a70c2c1a44a518aa615e2527c26b078d1b6e2a785310aed1a363ca8415086a165436d86dd0dda24c43d686d70dee19641f6875f12f2293404d874308c61a32526c5950dc219dc32b88649483046c15d468d84ee1f2c3e3809101361d0c22982cb12e20e9405e81f905360ba415a465d818e1042276c5950db61b7437685b0896b06dc273441587da1d7c38c87cb0f8e107420c87d10f9e10543ea850511e6254c3e943ed886a197452087c70f961c643ec85970b5a1b9c37486f30dee1bac33b86590d9a1b6432b84b50f2a09dc2ca828b083a106404883ed01361f443e785870e8625c420a80bd0faa13b414e44b58cba290421a87d90b2e16b437686dd0d1a10d420e84190fa21f3c1eb80cd070e037425a835b01220fd225ac7cb07be1f3c0668411096a037a4d4c5c10b7e11ec275858707be26a43e74a4b91aa07a2524c1d1054928762cb8a1c948b15e42bd83bb0a2a0e92520c5a507ce28ec20e8a411489291e18282e4948b11cc1cb872904e227da521c1e7007a27da520c5e707ae131451fc3cb085a09c451ec5790af60eec28a8905074928ee0ba818308e5289617485450b7d156e216840c882b0ddc4ce8a39070a27cc1d284b107b2156c512841494730ed41d8837c916b151445a4a3781220382186c30f061a01a251ac2c30e7d28ce1ab835906f90c8e190832300d128c620c89ab0f9d28be20c87cf145b033406f4a2981b202441454a25819601a232ec65d040e169414285db145209c40c1834b069a0c2c51282e4945722342624a298cba0f5c38c87cb0bb610643e7848f1322227c262485b8736216a513c3d7091e131232ec41d0cb928962ee8271069a048c07043c7879a0f1c2bc4397872e0e7c237480183a6157427f465d8fa216941f3847302ea17744008729086a28943d18277144e0ba41858313062a1eec034859d04de0d3409180d7017a0a6c32e86590dba1bdc33486ed0c9a0abc2d7820d13e1289e2d283e708e605d44008729138a0d2c1a3825f024601a406d80cb08f3106440d447388f20e642394a2586222714511c2a503a201a406482a6944328741454a1f8e2a01a250ec651133216b250dc0bd143311ec2084a17835607dc10f4a158356073c0fb81969427074c2aa84fe94230a840f34a0f84f20a3a506c5970b81282e0228173025d282637185eb000919ee36a867a940f08bc14c4a0584ca0d12501c3bd009d28062ce89ff888216b2344c689072527f628a857893f709dc14e491585520a9c1258914896b052c21684b5093d27e6169829493ef05d4070895913eb02ac05080188d671acc26e49f386ee13f24f8c27705111bbe26d86b38dde1aca4f7c60900b9181632c86050cde0cda4f6c4c909e527ae174834a93d3031c04740d181a20aa2341c6830725279e066841293bb02344ee49e5883a20aa4f1c91f1345278606682a68d3709c42bd4685839a0a922fac69b072617d434249df906a02f445f4205848a065410249dd829a040a113c2cd03f2089a44fc16f113d276e06682a893b30ddc28049d7806a00dc14e49d58832207a4e9c5c112ba16b24e8c4dd139f15f42d549cd896e21264248288939310bc08049c582fe09bc1a549bf829601dc0344613800a027c2f586e30c2526d62c7874a896f16544da84b6914b153c43dc52f0ae112de3a784b710f622943a6499d89121032452c3770e921c1428081d3070a0f640348491081921ee25b87050e8e) (ReplayFast.packedGroup 6 0x1c9436646c38e621b2a35dc7050d891a8639686c28cdb1ce435d455f8e121a821e4c71d0cd90d6601f8358874b00f42af437987920de21bac3c106a20dd200bc0170749003600683a4802b00541d240198fce006236ac7f300311b4e3cc80188da31f1c00c46cf8efe0062366c7e300311b2e3f780188d8b1d1c00c46c38fd6006235dc7f700311a863b180188cdb1f6c00c439f873e00621acc35900310d5e1ab80188c9719b4325463b8cda18ea312c66d0c490e4e350839280bb1a8402e40058d420012318c6a10c6117ce36285f28d731b1436146a98daa1aea34ac6d50d2918de36a86368c371b5430d46158daa185233fc6d50cfd1a4637289808bdb1b942f646078dc6181a307c6dd0c1d182e375860a8ccf1bac333468b8d521a421d6c6cb07591a1e36586b88b0f1b4c2c3460f8da2161a305c6cf0b0d0eb634583ac87271a1c1c9405d8c1e0172303c60700b917de305805c800b17dc00245f38be600121e3c3c714790d061e2834080cf019c4b64677920a2402113c533044d19662ea88a48ca314144d0464f84fe263a0e3c037038d072601b81c88a970f142a54549878a1522243c3c3090d12161e1848486bf0d3c1af4361869e0d821bac03906e9030601a80c087970f2c4df40d38076034a2afc2451121076e01e81da88f311e441d449f8796127a250c3cb094112761e5849c86f30d641bc43cd879a157a310c3cb132d048e09180030c42193c3284657862217741a54651883a1064328844714ba1eec3dc86570f86165c3358277145a1e4a32bc5df091e1302328c4b70e821b8452e867707e2195c43e464f82460b0432786210246000c328841d0cb219943d1468d86ee0e0a32cc597058209dc33584b70dae1bdc32c827706860ba453482988c1b183402e4681818200144cf86188cd7111c51046518246000c328841d105619962f388e08ca3177452a464f860a0d0a323c1d304a117b62f680048c7f07cc15a41eb83d6147411046218c42048a31ec93101c61bcc158862f8cee19aa310c2d7069a10742f387e713ed187e37b86648c1301dc48b45ef8b0613722f5c005035217ac3718632824717bc09187190f96107420c87d10f9e060406689148bdf28bc091c79502461d0c04d82770516194436e86ed0c9e1bac36c84470b6217fc2ca851d09aa0d6c25a87d2872b0f5c25e421381e20ada091c7950246084c1ca443d8ad6174210cc6f71139084e3e587190432084c21e807702d225aa109c2cb04260ad221ec7190f8e0b2c001843d025d12ee136896a843308641cac7ad083a24bc20e87d1000610643e781f508f6123c3ec82fd141a1c0437a86770dee195c373887d07e224c210cc219083a24ba10cc2cb0e321f2c3e38003072a10f4505812f043a086221ec2cb014202ac00c83ed83ee0ad21cac2cb072a0fb421e8215056910f61658a4302550fb616580451416089405080ab14e50866165839507da086415a43ed859604ac4ba821e872b0b2c1148045059608a4110804903e607dc034801901de0284194c0c3011d048e091824100060ca4192814902a6037a194c2410e321f2c194826700d10ca61658149029e04ac10982ba864f03a400285ef0c41048e001812306520c9c2e3841d0fa224bc0fa432982461c643e585a5065205dc0b9897b0bd10ca61ca812312f2176c17480030fb2165c1eb81f508f6055c2e0832d0dea093c37b86e7129616a2193c32900ca0c9a1cac43d125e1f4438c87cb0f8e000c20c83950f9d0e5e1ec84be872b0f5c0fa8895070a055c205806912e224ac4fa43418726152434086e50d7d07d61eb84be8247000c4b089788037191c362862e80070fb41cb801b0ebe000c091875f0ece1c241378a2282471d9c384826f0619000e00185a507ce11cc3b38709024612e425d8027061a288a013c07d01c20ef401380528247000c1f385a5050a28ec1a58a470699000e1ca8123068210d408280030ece1c243b1826f04be07d403480a10156032448d441588f61032091c435020a000c1f385a514760d0c09180db019a295a1cac435020a000c1f385a514760d2c1a381230e121d9c2d283e7147607d6137825f00d2032406b40038ece1c243b2870705d20c44182830d0eea1d74035859704f224c437386f70cca1bd44ca82b10b7e28342898237027a10a402e86090dca187c31e80e9000607ba00dc39703ea006c1328394881f10b42e743bf87760ef411243958b4a0f9c2398a3b072a0d2c25c828507ce236407080c5070e00bc05d4395850a0f9c2d28a3b14b20e5418685a507ce1a34239401b872e07d400d87190b4a0f9c1ca8473077e060451143bf945e0e5a00dc40f00350b8e0ea82a8803710543d6859d04f216940fa828505c60ba43a1809b0e321f1438b83e7072a0e5c1f684350d9a0c8c3ec89310dce1bcc37b86770cca1bd432b82af056216fc50781eb031a144c11b80e5033207bc1df863f003617c2366c3970b4a0f9c0fa8473082a018402f8a31065510561cb831b0fb210d42cb85ad0dd21bac36c84150b2907d61cb8a7703ea09943664a3780d2287e01d803d054526a63da8a1e8d9b0b5c0be834302fa10d436689310de619dc32b8a3710f91b3618287b50e2a0c341f385a50d1b0a1434641f583ea0fb4479440f8482099c17487190f960e5c21a832300d21f6418c815702a6))) (q (ReplayFast.packedGroup 6 0x66426887130f5e1ecc28287b10f76165436b86e110da218c45487db14cb1654370886315760cd23edc7b50e2a0ba4536879314ca077c12d87db113e2b4a532c7b50e2a07440e6889f14ca0382536c7b50e2a1c4c3d787b304ee0bd417b82f305161f0c04880930be217dc0b0833b04a60f5c2ed81e31322227c3f747b189be069c0cf81990e261ebc0b188e50dae1b84436886311520cdc19d82e904a6106c3dc87b10f2609dc122828b012617cc30e80c1111e0a723d8c0cd01ba23b448c80b30f61137e26f889909be134408285050f7e194c433864d11761ed438a87130f5e1ecc5688ad5137226a43dd83d7148e0e141ad837709c21ee428e857b0aea17842ed85450aaa1f043e180690b2e148c28f85bf05f201ac53649a988361ee4560837707b626a40e9850095ab193445d886d15a61e4c13b8acd15aa1eec20d87b9019622fa56ac3d7148e0fe40fa84c708f6124c2f087c30f820bdc5064ad38192037a568c5050f7e2b3c28287bf0f6a1c544dc8ad107ae291c44f835b0aaa252c2704ad186621eec0c383db15812b3e0b7814b0f76106c4d387b8959b1c543da8ac70f2603643f780bd05360bdc3e18acb8aa613fa564c0e1028e0372563c1d503ce038406e81471371137e26887b50e2a1c4c3d78289052209dc13d827d012e1e4c504867909be14143df81d50552079c06489b889bf0f9c2ca86d91212137c26e83a906bd2b1631b85f69577165436b86e10d6e218c454833702ba058456185f70be21c1455d4ac3846608bc27a4aab8dc2165249ec1d50549134626487bf09a21eec20e841b0f6e1ee41bb8501082626cc0e780c70f6123e62ea893c89a30f5c26487bf09a21f0447c87b908322aaa560c41b11f21ee255fc09b155513462be8ac10b5613342688abe9583160c37986ed115222e414484cf0b292afe2c185950dc21b64454890910ea0a242698a88929317844a44abd833e069c38285ed1577024c1454ab985122ade2c184de956b067c2f84ab383460962554c17915512ac62a689f2955f153427f4aad93b21ee2555c58b0f6d2aa60b58068954f179c1eb8578935f294455089ae954b05d41a64a89951216aa551c48f0bb6172a550c5530b96055c2e64a9d8f6a116c227883a8c87070c0f2460785e60bd42fd86070c862a7421b843f0d12096454fc5990a4216aa54ec6070c8616b42d885990b36231c2948258953729a414e4a998eba14943de4a978b7e22cc14f4a959212136a480c50109fa070c2a289010dd12a4e05783fc952310dc547c59b0b592a362d685ab075610dc3414a8b866a0cec12282f302ca231a53dc90914f52a262be84da8bdf17bc1444a878a3e1a0a542c07906fd2a0e17c82fb118d2a0601681e494ff21d42d84a7d93360bdc43c4a7b86b6136a53bc3b506e116862cf85a094e702f406f45a18b42231a121c57b0ae2090c1e64a7182c612ba537c1a30521299605980a50f61297635b84f694b31e4c2ce87a894ab183c376424585ea057c19b4203848a080a146c1a70519294e04d8a528407065410149b984e626e2529c2f70e8d293e13b82f70535291e1eb83869487226414543e58b0216fa1f1c3e307ca217a520c1ff032d28f614082830bd9230e46185b094770b4c3a0447d88fa16f251bc26b05a20d32074c2af0562143407486250d1128c62878218945f0ddc40d413385de04cc19b48eb91d61afc2a446b9890a152435c869e94431674451413382660ac235ec233068117d62a785ca83af075c27f452b85fa16fa1c9c52b07261af2225c8250bb620c205bc5f50895029e3a780a7016e0062507c27f0535202602480328ff7202400b800d002a1b4a371c7fb0dc5282e29a876e93ef1c1434149f584f20ac24f4c163066d26fe4cb827f0f2d26862ea85e1105504de09b81390b81267e1e283c30b79265e1a98355043125e62d1847f12f1263e0df829493030bc42e048ad915a0cda4bcc3010b8125d6071847b0865241647782888dc7003437147cb8f9624124b6c87d05e225b24b8c8ef06691fde00687f692db23bc19b491785f20bec2fb47838f06245a4b5c79d002e003400a86d092c3168c4b7483b801a20ea495c2d90a7a16e248dc7670a762276006889c922f005c00a800d0d99241600b8015001a1b3a480c8b30b7d23de31286a291d31b1c2a448a58a261906002864103dd227600a80170abd224607488f70181216645d85be9077005c00a87b08fef005c00a86ba8dc7005c37147f38596011410f47ef8386293c14e4611859618423f5c5970dae1b8436c88bb10c621d45068337066a16b409c8423090a01bc2fd86a28ab3156428d47e784ee1b5c370886d11521bac14587e3817a29923efc4c70b8e12fa3edc26704b628da3e3c1f7035607340cb4799814a031406b477f84ca0d0a3b1c8ab0029022e04582b68e8f09dc375828b108e196a390c82b0836208a38ec31b05791c661ed807c8e1302944f4470584f609f42f846f781f6113c47440c3818603dc04746f58b6216ac21d84490b321a0a375c27705351ba613b82988dcb03f41cf46e3802a1b2a319c02b009d06a650485f10c661a0c29181a88dbb1f2c0fc800d0f9607dc0fc80150d9d1b56189885880cf1774529406380c6019a00cc72900311b4e39a86d48da31c4436946cf8e321b42366c70d0d9d1b2e39087de8d8b) (q (ReplayFast.packedGroup 6 0x4b258ec4490b610ece1d9829096370124055812e93f302b44fc4b19818a0aa258bc465059e16e258ac2eb13d12c4e0cf885e961f06d45874b1183660a523cec27f0f392c36040829c9617095c46348978a0a225a584c27705ee0a6213ac2750ca521a643484dc94b3141452c4b038b760cb252cc1a3112f225c3284a1782a62b6403449dd866a21dc49c498b91de2192420c0030f99085616581f7042a210407782ba92e7160c14c496f9436170210ac2cb042a0fb2424c59504ee21222aec55d0b29210600884bb142d08762cb896e842b07dc0088215059601340228017123a25ec15d814f13160cb40cb824f043a146a3cec2fd05310fee4238875131a0a2a1d9c0970e09085616580f512e505ae18582b481e70c1c15c405182ea0142033c579076615ca028c05104d60d0c033805104d60fec388879d123a0114095884101ea14fc298896a80cf0fec581812901c601443c987670f5203cc3bb827914b209ac388879d02d60d341a187ab0bce0ba43d182b10c3e199c37386f900ce12942e040f387f6014413587110f3a05ac1a1832f015a1c443ce812f025227e40268049029e08540d8821d00d21b4412780f30a3625aa13ac8670ca10146070805104ea27724ffc85713fd01460288b0384e227761a685e713b92b3613c8acc93bb1e8c20e80af0f3d01461fd87110f3a04a4028839913ba2474077890b068501461fd812f00a22c041fd812f0056179c3d1841d07fa1e7a567c52f0b710fee388879d07f62c0c3bb8b0d0bce118c0be8acf121609ac13a8b09068d2b3e586817d0bce0d320b5c5dd159e2c2c0b5890a961f01241144b0d8f462bec58185930eed2c2e1a6834704ea256a584c14f052a049c0148050960709c45818aa480cf1c443ce8931073a019c3c94b0396060cc4001879f15fa17743d585970bce10d42d686ed1172165441c8ab10f4e1414583c58f0f492c160fe82b896071ea423287a308d62bee20e879e87f702b43bb83fb0f3e2bec3d48465083a1e8a580c2710699019e03387aa95ff2ac43d34afd88d2115c4b54afb8662000a57cc1f3043d2bde07a82b695eb20c417b87a495e7148c21f85b095e3165c3ed899b0b5a148c21b88c695df14dc29687fa94c7298c0b34aed8aae15ca575c53f0a621fea574c0f50259282e0fc85310a9a146a4e9c0f50865120e1e184828cf30d3c33c43e386a60f8a48ac03d122924ae2ee89d2923714f448d406380be018a44ec53d14151d9e2f1892a8c671d9c44e40c3814a030a1dcc3b90c650de601f837895c30b2c0978129009203c4336480d901a00345704ae783f20aea572c0bd1535181630286e895c722042d840d380be034c06f4ae1901a005c00a866c95bf09bc0f44add860a0a9256dc1b503bd2b660e883170549281616c8a04927f24fc37c4ad78fb62a320a9c2a902a60a9256ac51d0ae52b462cb85bc959f0d341a2831315512b360d1828e958301040934abf8b9a172c0ab849c807b00ec01e82a88643074419082a49577066c2f848b586ee27cc45a840c8a8f0be42a385be954f06f40f44a9d876e15ea547c1ad037219b24b0c2fd12c10e061c08a87876e0dc2536c64b0d11299637c88750b5128262fd851f0a461a224ffc6ed1271274e189883e938f0b7414a49a98a2a0f3249fc875127124b60b28333055e0634116886a911b11ec4e9484d8b2e27fa3fbc1bd035e0d6428047498e921fda0cbc2470496065a3edc5990a3e16aa268c7db09a21eda3edc7db083a1eea268c4d10b161f0241dc35b07f90aae06482aa8f6b031447646d584e220f2268c4d10f5a09c426887ad0fb61eec42686d48e2b067c0d3809303511b5641d8441109e1ed438a85b10b5a14742cb87c30bba1b542b989c5113624fa41dc441109e20ea426c7db0f76110426887ad0a0a1efc138883b0de622a413881e9107a06644f88792907716c42d6851d0b2e299c3e146b38d6624e23edc4d10f5a1f6c42685e50f6a1c5441d8594909b1f6c26887ad09961ed438a87c10b2a14143df83d70bce09c447e8aa7109a15342aa8543111a0eec263484d8f5a1ed438a85050f7e0f5c2f388fd154e14c42aa888d02461edc54e84c68fb71c4c3d787b30dc21b6445488750fb61f04429819f034e213414580930be21bd4291851f0d0610ee21d8a8e909b16044c687051099214e14882890126025c2c0827b131a17c4426c5ab08761124543484b8346149414485810b5520ee28287bf07ae09c455388fd0a9a155429d883b111a114426347db89a21eb437088a90fb61d740d18abf05211f6e16c8265125919e6504867906bd1576426899a89bf157418985cc89a3137c3db87db0f7e141404d84d10e261ebc3d985950dc222a4148828b033e069c13b8a650f260ba420c87e793c21ee23edc4df0f6e10743dd84190f721ec61bb88e289bf1ed438a84df0332068c3ae87b10f7e1f6c3dd841b15821ee41ed837704d2103420981e302aa212a3edc4df033e069c38987af03321ec43df89410f2609dc0d1875d10a60a2c04985f1012226a42ca86d70dc221b443187db138e1f9a4d4c1990f6a1c543d787b309ae09a41eb81e31292074c3e0889f0dea26ec566485392821e4c3da87150c9a21b413481e30386074c37482f70f86154c53689a900d21eec2ed885294db2b3c56a47b189be068c3ae81a7033e) (ReplayFast.packedGroup 6 0x2c7e10a86cb16d606d40248033044e0d9c37180f508b22c7a4f6c7850f9a22fc40a88ff11ca2c9a4bcc1af0d95224628289ec8853168c13b82f710da187c45d8a4f056225e42e0808708522242146c09d05192f660dd81bd035e1de45d986cc97af0f141e185c291ff0bdc36b86e110da218c4548b09066a27c40e1825311fd2f4e0de8bd295f7007457d4bd58b1a1dda57cc25b15f12f4e0d786d08c37186c0604bd18afa16fa5e7c2f70cde22ec506847b0a0528ae3eb80af145611043a14a2b812228aa5d6c0a5175925be43688bb12de1baa5e6c7f10b2e265a5e1c2b517860aea5e5c5890edd286e43688bb0536286c5064bc982c6110443c4bc786da139a5e2c27710da086458481c50b412f0e0a78100931f02c44c74bc18b461e7445985c0977f14bc3714ba7859e02840788213057607e40f98ba7024e04a4026845900292ef6297891a977703c4573801487cb08bc11983e50531262e04d898b066d2ee60b2833984ae0ce25dbc0310705140e45d886d06ee261c05e8502976b08ec14c4503853e0a6c0e185810a0616fa58fc0ab163d2ece0508982975f026c432487990f20e725d5c035006e0a7a0dfc1bf0d95260e0638982974f052419645fd85ee0bc43c9401d803a17f43908b99819a279c5ca892517652e5e010818b0c2522de13d827d0c2517f600e8819003a279223fc0bd08fd007600e8593003a034423c80cd172a279c4928b9881a3028c06280dc803b007439480d103aa0aa4064889481a300743c487d10e4e1f943ff882701a220a42cb85fd116e1d3c5cb837911be2094282859510a21b8436c8525115221d43b68853174309a44504b97819a2e544928b6d814a02cc00c48b78e522e840578379173e2b245d345fd88f217f45d0874e81a300743c487d101a21d3c2c585fd8e52204423c809b019a037c0ad89e105d2182419b8671108e228414840d19742162c23c401d803a2ec40668baf1755007600e803d01a217f423c80af176a032420d8787168e250407080690332056c56c8b6d0f71007645b801d06f22edc23c841b103e2e5c46f86ed103a22e44724bb7916e00741bc8479015e2e7c06e8ac900762e9a5dac0af01b62d8448a401d819a2e544f38ba1007a249404880df02b62ecc5b3841d0f0a1c7c3ee87f90e96205c220896d0f6e00744f04bb391da02cc1ac4bb188361f3a5d7c92501ba23b45d6c0b30d9d2eae20e87cc916f22dc2c58baa8fef07543fb89408bfb106c0ea874d0f0e058c4a081e70332094c5b685fd0f720244315807701c12eae01e847901a3075406689e701a20a8c4928b4306b122de2c4858b120611e406689e705520dcc0e188b697432e540508ba0974f26e44d98ba6975326e40f34ba792b2248245bcb67099214142ca88b709ed2e9620d8786974725341c2838306da248406280df00f224525d0c0cd172a279c49280ab06b12e7e06280a101b921a62c0857d10d1264e19b866f0ce222ec423899305112e761ed83849737028c5ccc0b106b124b637088a910fa24b44d14b7d81de2df25cbc821109a1d325cac0cd01b90ea61d486788c4f145c59c447f82b6036200ec16305d20c6418b833700d219bc338806b1176189c423811305160a4400e858113261c142a3847f0bed2e4e36b86e11176218c2e08b9189520cda5b6cb6d16492e3e35f854a971b06ac25d81de971707440ef4b89835a06e400c4b87866e0cd4037825514c52e1605580a100312e0e0d681b90d952e060d681b90d8924b6010827905e2168c36b86e10c3e218c1588b25125a0cd25a7c169169d2dfe2d1898094bb070c52e4b7d82d2049a5bdc41d101d2de612b833a9467003c0788a3300d12dde29d878296eb05842fd4b7382ba05842fb43b38a72209204fc3b305110006000809e96e301243654b6f815e2daa5b6c8ef13452dae05080ab0d952da6062898296cf107440a4b65819a23b406e80b3124a1b0a5b1c9c5169124b6041892c96c305cc06c4b5f87b629425aec0c91285040e022810296b72d5c1a585cf0936242a5acc4950ba50a8e0ea82a296af05fc0b6806896ab032c0344b53892a172a5a8c0c701b92ca61bb89d9117e0e0c0e780c716512d3e0b98068969b003400a80170d4115660fc85589697032c1924895937220f2136c26d02e6225203dc57100f615ca5a4c03d0646253a4a6c1cd129924b60af892c968f05cc0704b45893a174a5a1c0df01ba182401681de8d7b142c35e4b4190ea0e7259fc4950b9d2cf612981e093a712544e94b3b859e0ada59cc00d002a005c3624b37802a003400b8018966b005400b83569667005400b800d0d852cbe2348b2e9663154c2b84ac786d60ff250bc55700d110561bb84148c5718ac50b42158c5608524d7c62b135d2aa63158ac6944718ac55449b98c5626e2006c62b0019005631580148ec718ac3b140178c56005a186c62b061918263158608864718ac191497b8c5625ea4adc62b12b5253e3158a22897718ac25d49158c562452485c62b1215227e315889e923b18ac4a7442f8c562472034c62b00d1040e093812f085e040a597c0b906df0dbc1fe432b94260caa596c07b03cd287650e82889657114c4e94b2986da0d5a44ec89d0a721dca482c90506752c9e2c48812964b0bc419b4b2385d60cd23bfc1750efd2c86132812290d7062c4354b1f8092)))) (q (q (ReplayFast.packedGroup 6 0x121257ec6910c6a072209cc13914c52b8e1578a97831e072253ac34f06aa136a529c0250e09077609a820e81db07440ee85790af614bc1e640cf819e03b40474a2f937207a2515c177015a038250dc1e503d208fc4dc889f13ff032c06f49f781be074444f49ed93be27524f2c51d0ca1277e0668b9513ce24945cd433982c20ce24e6c37911c5271e2c887510ede01de0d98076938710e42d6499393c2259620c882092970a9c06686850d89065645e8a1f052a02b405882a7054a0adc15a80c9032a0e7c08048798b2e199c43a8995041616aa435c5bb066200721dfc22f04662a5a1dec5390af509262a2894a83270efc1de8a750492064a39cc1531372077a390c3770f411c561aa834f09c21fa233eca9f161508ae43a8a9f04551886223887887c30f8410c422b908e0fec145843913ed01de05689c6803b01dc435801d0b261e4200ec86b00ee1f6400e87ab105608ac41b880b0fea1cdc13b86210cfa110421f84370eae1c84255858f10621ce417982eb0f860b2c3ba889310ae19cc37688d28cfb188413b880b0fea1cdc390858f106224044c987750cfa0bac3e182cb0eae1c544728835142a1a3445f80c706d619b238ac27712021b8436c88a910ea0fec4f885b10fb610ec38a46219056163c4188621086a11043ab80af0e4212ac1fe836306d61ce417482eb0f860adc15a8bb301ea19b40ff880c8e730cdc337867310da22e437588e513bd18862c7883104ee240439087751326188433ec6eb0cfa02f433988bf1172239441a46218e720ba417587c3056e0ad41f6862103e61974208866d019602cc0da836b00d2010c019467d8cfa0cdc37589650ead264e32d886d108e21d436b89f10b62135c2ca407f80fe19b2480c8930a4a2b8a469c245153e2c2c545420f80421bac040820e90d701dc415881b883a2062394c0a3016219b233ec82b13d219bc339872110da22e437580bd117e163c41a88e5106108ae03b822b09e3162c40c422b80ee2792107c335066e1ba4037822f10d501de03b822b041e164c3c4420f845601dc10788290fa200743d1867d0c9a1b5c37389f10b2a266c26b84f08cfb09dc17b886d11761bac5068a1b0806206a278c58f104910162cb82f710da22ec41c84f10dd628342a38595080a1faa115c077041e1f4400e822b0f45140e17b886d11762c242df81c3138513c613b82f710da22ec10c84f1161108ae414881105ee106423c85030f1208ac3a7844710f20e740ad86f301c2218c05180b11382006412989588457165c17b87290e4e1ffc056867d01c20374115815b017a1fac19b85950cde2f3c43688bb104e234c14f45038832165c17b87270ffe22cc43688bb161228342df823b08f6140c3f5882710721652459c64d0dce21941f8839c90730bdc43688bb11a62c22256c2f7066e2e1c09a81371166293a1d6c33700de08cc09b8a62841f162c10742278356073c0f1420f80ee083c2c68788841f01dc40887d1003a1e8c10787bb11fe10642ca85a305ee16244128505104e28bc480420f80ee00743d1827710221f442c48825041e1d3c04d8a53051602f423c88470db2165428288bf104d083e03b87d1003a1e8c17b87270ffe0414107876d034627c4326885710da19cc3758337026a2e1a107c2cf174e08545c28019036a0124113803306ce2cdc07a8459025901de1078593003a01dc3ca820f0ef62c7c20d8a2b0fae165c13b87cf10720bf43d6858f0fa6264c2568743109a1b9c37688bb1172165428283ac93271f5c3af898393fe224a256c4ad115b06d4404c36b101120e63e787d70b2e163c4b787d30dae165428287d506ee240203bc20f0b2601da214c1b90da501de58f820f003a01dc5d2883905ee106c41084290b1e207220ac41b104101de00e8b1f00ee1e3c4f6877680ef083c00e8b1f082a0bdc1ff88ad17921fc43998076915b0bdc4c185971159260e1f389cd13061cd42c7882f11ca20cc1bb88bf14262e745aa498385ee1b5c370886d10c6293c19b8965817a056c4b244158f52260c39f844102c621345e486f30dda1bc417d82f910c622a445c86a706762c1c0b1879b0f2e1c3c55e88e500e21e9c20a84ae9307165c057858f0f4a2bf4549836b085217f44c186d1042a1d6c49c81a30a4a1b9c44b88bb116a1e9a214c597172610a42ca899b073a135c25584a513252bf63d2843515fa0e7437688b915ff239457f4b1f8b16083a57dc14b093d273613b87030e8a12dc4e686d70dc221b44548b09149e21940408b96957b27bc2fb8abd013d083e00e820f083a1e7c3e6881713db165c17b88ad885216b425284ab115a283233ec0ad168e2b2403444ad9766085436744298dce1bcc45d8863172228321d6c8b50fa90d8613b866a84232ecc10a86cc841f169420e88d1083a106c3e68afb05ee1f7438f878500ee1d2c10782cf042101de17b810502c627a4302866f0ce2070c4368847149e27c443280bd01020664010818b012203642f681e30c3201dc0608131030d083e20e878508361f3457d82f70e96083c108c7b70852193433789a3164a2c8c0cc84a904a6223c5e0420f883a1e1423c87cd15f60bdc3fc87dd0e3e2ecc4f680bd0dd6196c32f886d1162211c33786fb163e1da45dc89f1048a0cdc19a81a10346084410784a9095612b412a85c10bf6168433e83610759) (q (ReplayFast.packedGroup 6 0xa7a00dc06f0b7e04dc119801a88530cd419b806f12720954373886d11762eac5eb8bba8673165c36b86e110da22ec4318bab17ae28342df85fd066903b619c85050852128c19a833702c205741c785970a1e03b4373823310b110a633888750a1e0e3e41984190f622082076c50f08321b9c43688bb17562f5c506860d01da1a7c1c784848673165436b86e110da22ec431833906bb2f5c5d58335066e05840ae83e510850ce62ca86d910ea143c3f886d711762f5c4368bab12121b84431833903ba0cd419b878f04aa0574214857d0b420d7429384da885322ec2e0847b04a61cd44b28a1b0cba256421441bf832a010443581bf0e7e1c844b187a90e1e1e6c3f541bf837e188c3d441bf837e2ff43bb462395fe2f52287c597114503b62cb88a30fd61b9c2ca85050132007a020c04110d616ec07643df81360a421d6c8e107ae0cae22883c681db178401e83d712822f7c0768ba8808321ac19580410ea205dc20c8a2d10390106195819510d6128c02083df0a1e1b5c37088bb10c62f5c19a870d0e661f042d183ad0b7d17f611981388a1f12dc01e83d712822f7c1c28a47173e2f84018835887bf21ac28783df0dae22ec5eb878f0e161faa287c595096e141420c803d0c46261c3c388e308162542020c32b032a21ac251850f0bfa1b5c37088bb10c61c343aa833504a605dc39a828513260c5c18c806907ba01f40228041120d1c362cb88bd0c7716fc19a8337046601bc09b801b84b2006c0b345fd8b2a141420c803d0bf9143e0ca886b0a1e1e3c3c0870b0fd61c342ca8505083217f65088b0a8a1f0cac1efc3df0c750cae0ca886b065620bc2cb88a308321b9c40e88bb019a28642e0432b8bfa0cac268809b037e25b40ad8419179e037a195c32b0f1e1de42cb896b14410cae2dd833107be143c41982e3127a032419545fd8bfa06fc39a8a11156d17f62fe878f0b2e228c4b5c4190dce1bb445d88b90b82165423d8505130d17f61ef850f0e6a20cc508893c832b065417482f70f3e2adc4354195832a0bdc174886b0b7627b457a85fd0bc216343bb8aff0e7e11941678b17159e14ec57b896a95ff026c57f86e10e431c842ca4aff87ae22a414881a312921d6a4b1c5e112c5065617b8aff0f3e205c409886b032a10d41748bff0b2a2d0436c4aff90d6065421a82f70b7627b457a87a90b2e2c6c3bb81bf0b5a1cfc376841908a6118c45c87a115fe25aa58dc2f717f927b626c886a8c7718ec4f6419585ee0ba40ca8ab70f4906560ca82f705d22c6c55b879e96370bdc17484d90eee17f43d48bfb0eb606fc39f8177163513661748ab6837f165c4518447013613620cac1bf0b2e0bdc17882e917f21edc3cf8bff10a214940ca4bff8a0a24f440a4bf985ee2fe45fecbfb128e1d6a5fdc5970a4a2144390c5050f4e106439088e289b319ac37986ed0b0a22a430088b905220fd426c8594917b149449c81a30de61bb445486b111260a442c183f309c106fe17b82e90f520f7c5fd41958ed20b1c45e8195036206fa5fcc3df08322fe25fdc93d10652fe61748b0a821b038c0864bf78b0613825c9c771042a2e4c3614bf58eb608545c986d097e702444324bf197e21cf4165875897e30b24163873a97df14dc27346bd93360e741d584230d792fb64cd839d153e0eac05b4beb8a5214843444be983461aca5f3c0b9025d2f960cf81a70346211c43a828b13361f6c21d827d03512f8e05480b900312f2617b8bc88d6714943594be1937225625efc16f15a52b1e0598ac697bb1b9c37988bb10c622a42a38337013e2dca508c319062e26e444f8a1101bd2f6e018835695c719c432d86f913820cdc374806f045e2eea4a0c8e31282286c1bc4ab793c224f44e64a3d86da291a4f3c9f113bf135c4cd48ef91de27c24a5c0b301c1229e144835b156d1b1e2348457172518ee31d803d155118ee05680a301621aec0ea81ad03c9188e25b8419015a05dc06d8b95018a03245c08a2e8a1f165c45186e7083222ec01e89ed1552028c058894b05d216fc2a281d706b2279c36243df89d221ac088c9df139900e601c803709ed026613f886d0c3e22ec3ce89950b7e08ec2898ae30a9218ec364401f8b2e21ac2518621088e228c0ae81610dce1bcc37688bb10c6180c30085bf0b822704119860d00ba27bc34f86230d8e15241c8850f090a0f7c4538283147a03ac04c83f5003e04425e7c0cd104126fe3d785a3137d2f0607886c2955b2ab43df4bbb974e298a514c6eb017a09dc5144bb98b1a1cf25d3c135026e160414d4ae384fe168c571879c974b038c0874b9d859e0b3439d49878f0e1e340668986973716343ac4139866e0cd403781388cfb095433e4b1b85962c6a529c34f14a503b60ea80ec8e7300f439c4b9785fa2f02519c2cb14652d0e0038b428c5700f43154ae1842a2b825c6c011171926b60c089ac96d302a45b44b9385962eea5c8c17f01ad2276265889c96d70b445884aeb8a7a2baa577c53515dd2c6e10983ed16361b425a3c9e1168d2d562c48750812b025413e828a968f10643914b27818a037a529c09f14a60a2a0eec6d70dc221b443188a9149e0cdc43281dd13e1287e4c987a88fd7165c36b88bb0b7e1b84431886b0946106419a82330fd5253e50f894e963f16443bb4b0b93c20a940ea881e910f221c37d4b078842) (ReplayFast.packedGroup 6 0x4643e085a30e6a1ccc403803d10d6128c0cb88e30f5210644108377106604c447f8595107219343378baf0959046608e8735007a21ac20c8821023204c60b3878e8233047443588e3037e1ea420c882106ee20cc523835b0e661fc4403804111fe165408c809b175e262c326865502c2057441c887f0afa15fc1fa84451789046643588e3023a06fc3d4841910420ddc01e8a3d0e6a1ccc403804109461d540bb8bb3124206bc08c866f0ce221b44238a28823316ec1988335170e094c09881e303960e941968069057a0ad408c8718823b21ac02081bf09460a0420c811d007a238c01f813707be0a7c39181670e150a7e43584a3008206fc140811d026e0f7c01e8a4706ca238c20c829f020a143c310815d0dce1bcc0ad81611176218c202429f89460d7425b859514561de414f827f071e1c0437c886310f20cd21c7c597141a16fc2a384ef10e204e209bc86b094606fc471803f0502106401e870f0f2e1e4c3d081370eee059e0dd8a1a826f165c0b382790ce21be43358337026e2e1a0dfc03d10d6065e51e88e317be253401f89b91242079c06289f6823b21ac01e8041037e128c140811d0832291c1b2838f032e0414214419790d6128c01e81bf05020e3c1ef82ad11c6007c51e85bb06620d7425b817714562ecc5ec870b0d9a065c196813109222e1c0fa8671086a2d021c7c86b007a06fc471803f071e0a062cb899f0f361be437d88bb10ea22e4459850f0f0228ac25b411d90d6128c020803d037e10641568597148e238c1b28373007e0eb400f837707be047414084298a1e18840ae86e70de6056c0b0886d1176218c5d58405941a0cd423d825503ea17ec23b86a3160d0a061ae84b6823b291c1b28a3d07ae0ab40bb8a2b17662f643c686cd023a07d424484910502005c4dc87010dfa14b452085750cc61a1c0e1854512e613e21efc59706c209dc459899710da2eac5718167908e059a00fc4190b2e21ac1bc87230fc213a43f5801f096e28ac3c3850311650eb6471803f071f10643d083770f4e286c3cb870f0b2e06640dd8bd30eee2ecc39f8bdd0a1d06fe55b8a11022300fc4714041807a0bc417b8111008206fc4aa875c837f21ac17b811100820ba401e85bb09b21c443ad810184d214e41eb857511c623c412684fb113e076c1e68379074a004c10a83a310b60af40fa8491020104461748a1e80830bdc174803d10d606fc0208b1f05d2278449e841902221e1a0dfc79b13c210643fe40418b2e0bdc1c782f9037e111c287809b0cd61bcc376858510c622a430083f514a6010448b438f85d22d1c38741bf85ee0bc4174803d10d610641c781bf0e7e27843a6438f8fce1e4a0dfc1770b2e0f5c51e8a4711c60d9401f8ab70f2e1e845d986d1023a12fc1408701037e1be208ec453002e07fc15a811d05790a0623d8489092216f400b89b90a8a14b42ba42498b1200f2115c5970de61c044cd82490b7d07760ca809d813a068414841bf9152059a0cac5f10e0a066c144416790ea266c1ce852907e20a440d0822a80af0d945f7404196e62de201ec01b00821d2c01e896310d500f600d88170b2e01043a588130e3e1fe40ca886b0946015c3b480770f0a03b42ca803d0f3e2b8c423887513cd03b636b86e11176218c31d403d8b2a141401e881480af006c40b804110261c7c3fc819510d6128c49c86e70de622ec4318a0d0272015c5c3404180360654435804101da1da41eb894881db204c02087dd0e3e1fe407687850346059c37085950a0a205401e81dd11de1e7a01ec03d17be22520b3c86311520cd419b809f04aa2dca076c58d0083041440987dd0e3e1fe440b859700821da413480ed0f0a06fc2ca8505102a20f43cf816713e2135c4cd85030dcd06fe37086d910c622a443a833710a60e740858be481db251c3b44041902e165c409820712721b9c37988bb10c628342df847b0a8a277419b83d704a6056c523857503ea0edc42e401b90d6010400d87a501da1d440df8963105d06fe3a888030e56128c20c881d11c60ddc4168a2b0f16101445940ed803601043d2819510d603b441781bf0f162ebc42b867303b906fe00d886b032a01043d288e701db1cb42cb862106c2056c20c878b103a286c06f81b9035a031c350401b850203b40df819510d6128c1d6838f0dae1b8443688bb10c62eac5eb8335066e01bc00d8ba70b02281c53143ad850203b40df819510d6128c1ae838f92c612da1aec6d710da22ec5d58bd70dae1b8443688bb10c60cdc5d38b86850303b40df819510d60a041ae85950a0a10641eb8949070a1dc41bb876a86bb1b5c370833990da22ec431835c850303b40ca886b05020f5c1c2858d03ba19c44238419053e0cae0d183de853f1e341bb878683bb0f5c2f081dc8503178428285950dc2218c19a833704a6056c1d641dd866a0cdc129815b065623820b3c64d10ae21b445d867306b903b60df819510d603b4251816705021b8443181dc85031654282838e83bb0cdc3aa87330fe2201c36b81dd10da22ec3c78ba7170e01dc3b9416789460ce425b817702ce19bc33888bb10ea28341ce847b086a07d20b3c339083216542828597066a0cdc037842900361c0437c866310ea0e744cd83e9099a182c1408283053e015c1df81670182185c316429f80de096432286490c6e18c40e48167026a))) (q (q (ReplayFast.packedGroup 6 0x25da24ec28501ce1f5435187a70f7e228c26c44858b3610dc2d4443d8b4623220a8c1510939039e4c982bf0f7e0b5441986a30f4e09fc168877105a61d4c14287310a92209c0c18485103e10f441a82fd01ce1b9c49c84cc81cf167430f88bb132a04f411b82b1141a16fc0f680e70d7110f624785e7098a0f744ad843d069526762ce82fd01321b9c49c49938b2620544cf8993030626741a649ab8b3a165c3df830b1069267e2a485e7104d097e12f8344933b1cc4485841913fe207a4c9c41d104d25ce1a68347061e242a351c6a312e5121620c848492270314051891316ae035a351c6a30e62262e4f0830d02fe28b2351c549104e1a8c4d58972930f149454449738b26275440a46c98b2600f235ec0ed10291a8e41a87d50b26205400dc591003515862dd801c8a931074242c593102910860e681de872303145b08b4880832ecc020436985d212545ac85cf0ace17544198b6705d22d642ab8421040e20143f687310e5e13e406680cb0f4e01a417a82f300d609b41c3875306d211040b1882d1086282446142338a6214fc599849516b215842e741f58b760cc400e84a3066605740b0815b0b2e209c40287310e5e1af437388bb141a16fc23d82330bf61a8c36485490a120e4424283ff06f20f5c0fa837d089e223235ec15d0b2e20143f6872f087616b42d583ab0cfa1af4380858f115220b43ed8771100a1fb43978393013e251c3c646bd8b2e283435e85be9293163c41648a3900a1fb4397859d12ca254420e86f3104e228c4a4875292d716744a886e092cb1674175827f12a21bcc2d685ab075608d432d886d0cce19bc15882af066e109c28684ab021202da11ac59d12a21bcc2d585ad07560bac13f829912c619bc30f82b1055e109c11a818f0a1a2bf24b1c2eb04fe0a6414d859d0b5616b41d58b23066e08bc03781350956210c531843b0cf92546175827f10c6198c3178b23066e0a641578133045e01bc5628a96929305dc475c3e701da20d420c83df103d138e15884e30b5507be47581ee928301245f3493f8a5a14dc006491f906a00742cb845d1065245e212860a91ff163c40a48ef88d20d8c54948e78196036219cc0950671059e54f824b02ce1a0a470c40d133a125400e48cb818e104a452c34d068a05fc217464182fe0d3209fc93f0439040607a810081830a7414c813f0181063611b8021132a0ac42df8513031a020c320464f846e008417e864f0f3a26542df80810316229245ec48f0bb6173a459c90b13d522762228288911b0dac1b18b3485030a0415c488583861ba2357c5950d5e136a295c5a30a5521fe066896890f3167410c48778332068c438c8f303d121be4bd84990b9e054415b486985fa1d1a147c91f051d217610388f3161d216e164874290b32204449483f94aa16ba3f5c5990a3e16a23f3c3db0af11ec61788734813f135c28f8523013e1a0a39ac5970dae1b8436c88bb10c621d450685bf0d7a0cd231fc64d0dce277c1444301860e18fa09ec301056204f42e0472d84f2224a079c2cb144607cc079472182c60cea388c52512721bcc37688a90d622fdc144463184f2167420e89a310fa28042d581a7033e184c269863085ff07fc15a423785fe0abc11b85be8e1b21a4428470587320e8c2a14217857a085c15b46fd839a2e32368c3dd098e131421a888c8d3f14944e846878b5a16c42ce8a988caf167436b86e10db2187c4318875055e04cc19a86570b55197e2ce859510a21b5c370861f10c60abc09983350caf08b410588428c9302d4070429f84e2195c0c2829e8c8b0504375463b83022d5c00e4631810a0862316c2f304aa0cd2311c45715d118862a786e28c2f121c257460d85d6280443b89e88c0324c4440887c8bfb06bc0f045a18d06166c5464527834627c228cc59d0cb621b433388750cde2212287c33710de1baa281c1a7156904b60968073025113e624a841089b320cc2c6878c899b20b42c8878c895b08bc19a449980d225ec41f447787b615ea14fc323053d111613b82790f2510a62978b36880b052419243f58932173a1efc5db144d0eb618d82a4871f1eec17587a286bb0544218849c8673059c42f42598ffa096214fc5db0b9e17342498a16850310c446542598fc21c8c463424b888606fa108c519040506fe29485b0832f164441241678b36270a09bc84304b21c6c5364131933e165c403411d847616fa08cc0fb0e9104060968129008a2472076c249003d010610a86c2803f00f443580410232007c44e877304d20f5c0cb894711e215d447187a90f1e070c2a284fb06e62c24419865f11621a1c37d8bd109f1007e08c8041007a21ac25183d7032e238c01f84190502007c0768101023a251c0dd8a1b0ed504763ac8779036e09a413f81e30456070c3318298820310642cb88ff116616544368839161202640e18aac81db165c38787930eb609a44a3822b0eee218c3178279066a0cdc09989950cd601bc1168a62803f21ac01e819700820a0420c8a4706ca238c51e8597023216ec19882ad0202007c1bb811d01da143c37383390de503b601e84cb10d6128c4e380ed096e08443ac411d8b2e23fc1b088b30b2a12dc45d8839141a2e4c23d8b2a8203238c01f8a4706ca065c51e875b0f4214e40db826902020ddc0f1824b074a076c1968223042a017c0274119823a) (ReplayFast.packedGroup 6 0x27c3ea80990bca060c3c687310832207c06f80bd019622cc3a34281813e1f54020882703060382137c58b01330104413809f0faa060c2f3828113960f741378815003e1e34419873104e20d2c17489ab061a10bc4ad87a70f7e111441a8099022a2522140c09f0faa010441385e704de205400f878d1066060c21a844f053e09c4140834b01b61e9c17489ab017a16b44dd86ea853f0244020882704de20542278435013e1f542f3801f0f1a20cc0c18271069626ac2d686f311520a0443287a68503027c3ea8041104e060c2f3827106961cc414f830f16ca0c3425089ac84df20cc04f801f0f1a000c02088270faa060c33241f5813e1f5439884191316207a07dc2c5114a0d1c137842e81e7025424e409f8082209c14085491066027c3df88a30f4e2e644e6409f803e1e342a488330082209c04f817701f620d435e845f015e0ff4079835b0ee207d441682e783461c420fac0fb106a163c35e40fb8082209c04f81770082209c47183df06f1027e00f854910660cc402088270e621d4c04f82e703ea0ba407d87a706360c5c18c8835113e01a42cb86290da103ee04f81f50662152400f82e70ea618a407d85fc83eb1d4c0fa87a701f60a0640a80ed0ac103ee1f38949003e1e3402088270fda1cbc07d86f3115221944f880970126067c47185f906f21a5c1ff841e81f715244198041104e20143f6843b0fb6238c1bc83ff083e1a4c34a86910a461bd204fc041104e027c40a80ed106a176c2fe409f8ea6027c3b880fb003e1e342a488330082209c14087a704ee163c4168983106a238c2ed897706f10a063a9809f0ee203ec0fac041156e209a07dc01f0f1a0104413873105d203ec41a831b12f61e9c13b81f5086a116c2278b33003e1e342a488330082209c480882d0bb609cc2a7852d0ae507d6020882703020f643ef40fb8a9220cc0fa867110ea24e44a4409f8ea601044138731013e0e6c07d828108b618a41b783cd0a7e21121b7c97b03020f543ef40fb81f60a0634085fc81f70104413873108b60fb407d86c3014a0ad415b81f3011a227c06b40fb81660dba04fc2070ea601044138731072a0a0431486810d4620d404f82f70f4e25f445582b7113e2ccc07d844f072e01a2351c0410bb6209a340c6290082209c40a80ed106a106445e881e8c5301044138629102a03b42ed88348c530ba41038041104e176c04fc5491066007c3c688050fda1cbc41a85970e6a16540fa866f0ce222ec42388750b7e10ec1ce899b0a16112404f839283eb152441987ed0e6a07d42ca4281872a152441987530fda11ec14082e90b8e20d435e8735141a1654380886303eb0cdc0fa833485030a0421882b6872b010441385fd072a1a0435182810c52113c0c084c68d47010441383310a9220cc39882e902ae12ec3518181098e113c59986db106a247c36846a38e6201a412785788d0301041eb88268c530104413873105021bdc2188a4500d10a06599876303f20a021cac5fd0082209c398839507ae131425e889f02de113c0f9876313920ae21cac041104e1cc41eb8395098a113c30483c68bfb01044138731102a03b441a8419103e123c4bb89ad12f515862b088348a93152441a858b0ac2205212ec25d15d9158602088270e6223ac20c889f103e155c55145498b161af21e6c24f079913660488746831b168c0c644cd82ea0382079c2cb01e512760ca816682a3140c34140f3842a04a44a08bc080830104419841d0b162052073c2db15490106266875301ce1e9c00f878d01e609dc02087d504e205440ba8aa5093a0d2c16b89ab126e1dc2266c0e70f4e007c3c680f304ee01043ea827102a21cc422089010ee2127450087bf0582229224ec01f0f1a1bcc4548a4a81e7007c3c680e70f4e09dc0a880410faa178c2ee8833106a165c20e8983102a1dc408a84750f7e127416080f30ea5127607387a7003e1e3402087d50bba20d42f1883304ee05442208877143911d617e8098822b1b5c31f859481e71f54138873108ea0454079853f0a6203d45994475842a11d436180f101521b1c094447590ba250429f853108ae2cca1b4c3db00c215e44d48476850b17745b14233839a17f208aca2301e607cc08a822482a320b420e88fe821b0c6c2ea82cf1676173c57b89e102a1010602087a701cf107420d881516ca207a020c01f0f1a1fb4397827701ce0104337867110da211c43289f1083a106c0108199102a163c4168527033e1dc413481e303860a6414e82f501021a02073c33109461582020c835083a20542c5841d102a007c3c6824504ee20cc02087530e4211044f480e712022522073c72f100a007c3c6883311461d4c0b1841b103e0bcc17484410f7e09dc14b877104660da408680e70332210c14481b5035601b432a86c30c522e94384410d803e1e3404880b3014a0a2c361865503ee18a408682bc81cf1dc412984a3100a1cbc421806b03c60e9411183b9070e0ff41e884748083228c3df841d102a007c3c688050fda1cbc020858f105a149c440862d04ee14944808485087e234a020c771050a039c20d81b50082207a142c77105961cc40248045009a2e4c4bd8af681cf0b2c05787310c462df425d82290a7e14c4599401f803e0a1426c401f8b26152441385a501ce1f5440a801f106a176c24e8731083223ac40f818112f6)) (q (ReplayFast.packedGroup 6 0x1c32092c72f1049047611e854a81e7047407982e9052e039c0bc881108f204942378387081e0c241d8874f07de2ebc42b86ed073a20ac5ac84950ace173a207c38707a22cdc29684e7081e06bc0de8019018e197457d80de88df0a5c073835b06da0d941d88b370a5a103c415801d05fa165c13887bb06c225643a78bb30031103e174854f0ba6173428d849b0bba1c243e88575071e0f6c0fe806887630a5c07383090e9e2ebc04d84470bfd0c261848271099a25645c243098fa200744e9838e824b204417480e70b4a000c2398331071e0074184846f16b2103c27c85570ad2032c03487a70e32049457b4309876a0ec41c341798b1e04763b680f3104a039c1748525034609dc449867710ae1bb4339865310ce1ffc3f28727153e16ac4c189010afa166c41584e10a820e9c1f785dd0d1202dc3e882f505e619f45ba833a81e7039c3b683090dd2070c08e8677104a05e40cc81a10df61f440798b3d066903ce07387ff0fca1c9c338884710ea03ca37dc6e90386222a0bcc0e70eda09dc184829b0dd2070c3ff87e50e4e27c442b86730dda05e42d987d08cef149401d45b384e2079a08ec1c304ee039c3f286bd1056047442b82890332222c00e411d8b2e1bb437d811d0683165c50685bf153e0e744cd842307560d02184c65b108e21d43b682771126209414481a10611150604f85cc8613039c3ff87e50e4e03ce07982b38b1e2042033c0670a8505e619a83370c5a2a7c03781350bf62e1c21d868917d62c72053c74f085e05e418483070586085402280a7024e28cc1598019036a1fca053c74f042a039c21781790662029c5f187890246204229ac593102111b60b686c688b30c5c4654429813e172a073c0e70f12163441440e79052162c07343f58db60fd403443678502146a192c5e304e214bc140857285df141444c8a6e83ff13242ca86d70dc21adc43188a902022af41768ac306690406177815d066d039e414880101ce1f4408081ff08f21474435882b021a0a2c32988670a7a1db429a853b085220945a981a30ca2027a0ffc58908f21f44435882b07aa20942648505021a0a2c32686b700f615142a784f306e6238433b838306ce2cda086c27704f21e8c43f87ba8203204407387d110d620ac41488010122026c3a78101021a0b7c2dc845908da2cdc2a785f503fe173428d81570206091c192410d9022026c3a787d110d620ac3b68589104a068c1ea810d0ca6219c1f98922821b068c4d185270f7604343d143d5813e01ea080c81101361d3c04880e70fa221ac41588291002162441283d50f7604043b685410a3a068c1db88970bfa11e22a0c5b3059e15041d184288a832cdc07a812d0fa9040641482cf0a66150459b85b302010f561ea853d0ed90f5628e886b1056068c396865310ce194429d809f0a5e2cdc5a9847883ff1f542a781730b9a2afc28d8bb3056607fc560801880f717342e5857300f6055c37a824106460c921b4c50507a9039e40080e710510a1639280de81cf0a1407387a306d2271444d891100d10da6138830d06d201023a3c2c50ee11c463f6847881cf09c4073874f050a20ac4088baf0c9a21b438882c50f7629a43ce471184e20d341a289890e490a16408827101ce1d3c04d82850f4611e449587250e220ba45398746850b0c441424801905220042f187d0867f0cfc15586c6902b09dc2ca86e111522352402c1d503c92006414886b0baa20aa107c0c900d1040e1c8832116921e9c02f8102801f003c10742a5944a0a920fdc1fb13091fde00981f7042a2f0a031c42f00d2018c1a14007800e25ca07dc00701f51fb6003898a8fbf001c489463b800e18ea3eac00710dd040600381008f7f001c44647a7800e2d3a3c6c00717b51dc600388a48ea7001c5904499800e1262398c007145d1cbe0038ba28d27001c3494725800e2d5a332c0070cc91c460038b5a8a93001c2a444ff800e13fa384c00713711b9600386e486af001c1ab439f800e0e7a37bc00712410e8600383a08247001c091430d800e0c32304c0070c110c8e00383228deb001c4bd46db800e256a25dc00709750f2e00383ca8dab001c44f46d1800e2472217c007085d01a600380688d8f001c48546c3888e16c2028c79500a21cfa274c58b04910da62748368803f26c400f46bd9596007a35cc9a7003d1a8e499801e844f089c00f46978fee007a349cb29003d1a3649e801e8ab3156400f468196be007a332c895003d0a8e151801e8c8f297c00f46299662007a2fec68d003d0b8e171801e8bf3269400f45619416007a2aaca15003d154e45a801e89bf137c00f454d8daa007a121c4e9048515264d7801e8a0327cc00f44ff9552007a27ecab1003d13ee557801e893b23e400f43dd9542007a1eaca67003d075e0eb801e879b284c00f43a58c8e007a1cbc801003d0e56528801e86f3276400f4377917e007a0ecc1d9003d074e0e9801e86df13ec00f41cf839e007a18bc377003d0a7e2aa801e8503153400f41d583aa007a13ac4e90749076e27481da84df13fc00f41f58a02007a088c4fd003d027e2a9801e813313a41bc4041907a007a01fc52d0a3500ee13b8893034609d2008c52d0ae1003e09a8336800f00fc00880070076003c08880190836104c392401f803e1e9c13781f51029007e1408091003e09bc40a8041104e) (ReplayFast.packedGroup 6 0x114c00c445188a20062227c44f0031060e0c1801888c312e400c43d987b200621ebc3d70031117e258801888bb124400c445b89260062207c48d00310fd6245801887e3123c00c43d387a600621f7c45b00310f7e2318018878b118400c43b38bb600621aec45f003105de0bb801882f705ec00c430d88ca0062180c5e700310b2622e80188567178400c42a98bae0062151c5df003105f60be801884bb0a0443d401d8baa178400e42058bca107400c41598b1205620fbc017002a00341e4415982b2006420e81f683d70b142f1835c82b3056407981eb0a9a17940c1879b11b2038407d80bd012221a43d941f78b161fe20f5c7c902b205ae2c5803c82b3162c3fc84190ffa202c079848f0d71049e085828a81e703cc00c815901cf039c264858f100503ce07384c9024e200a073c0f31006141407386b71111056620e87f882a303bc24d80cb02b103ce0938019083a03ca093c58f07ae291c1c28099024e202c0a887c904e223f427281e882a303b43fc412787ae176c4c886d507bd03ce2c787f881cf0f041e284f2814f14cc2ac407582a20e4a031cb8b0e49006605380630f7603cc00c87d100ea2094154819903661e244d188470db20b242ca40e388ee27943404075814e00643e885dd00c603cc13281b70a7229ac1de825d0ae60ebc2a78b3707ea01d4111820503c5029e053874f01ce018c3dd859d03d61e240718279104a19ac15940e383d61e2441580a70e9e039c03187bb0ffe1f94393816b0f4609fc2ce812701c604520f5c94701e505ae00c87d10e22164c3c480630f76029c3a780190fa2039c3ff87e50e4e049c282854c824f09e42ce885114861654291851f012e024c37086d9115221d44d1843b1625018e07980190fa2099416080630aaa06ac0fb816b044220ac073851d01e6157428283b280c700643e880f305820994093878903660c04031805f0e61049e09380190fa21c9407980190fa2053e1608300824f039c00c87d101e60b04132812310220d0c00c87d105d20c2c182842f10561e8c5b6827701ce00643e880f31722255405e8825053621b408a40e38a0a11d2053c0f300321f4416b810504ca039c49780770efe1e2417480a70f76167413c80e301222e1443e81ab0c9a215c30f86ed055e07ac42a40e384f2039c2ce82e901e60b5c10387e50e4e049c02286db061a20ac3d182a3086a04a4071814f09c60ac4034851d0cd2091c42b82210332268a151c2790b3a24c43008a1d0dce21b430f88bb0c9d049e13c859d025e049c21a863c825b04b43688128803303cc00c89470f110a7616586110dea084a00cc0f312aa0064412400f84ee16544248a430dae1b844368863001e0a6a00cc0f304d207a4198801d054603cc0cc81ab036a00641f587a304ee27c4424864d0a0a21b40f381c3053a02f422c846e87d703144b443a38b3a254411a89650de6196c2d6884707e221f2151c2a30553251407942a381ce1eec07987ff0fca1c9c0cc81ab036606d40db80190f1220944d1864d10ae211c43686730dda1b642ca89630a0a1e8c0ea8b18832f22a44d1410d835a073c44540f381e61e2408681968407073c0f2410d81ce1db429280f30f12043405a8811015a1d3c22380b1014600645c482a90dda079445c88e5039d04363b680e704062094292810c840703cc2c88788821b03cc3c480e704060cc408682a901c224bc1d1410d81e61e241518203059204343d186ed0d621b9c07380e115921c9436381d30992194426d8199052a164c15f88110f760fac13f887883a7074c0f343b182fe0382164c5050bba09c40f3868103a61b6c15ec89b00d1080e16480f30f120a8c08687a301ce1ffc3f287270fa20ec437986ed10c622e42ca8505046a1eec06e80e11592056c384833703d2079c1748b8908b2023410182bc8763039c2d5858101ba2b2405e870915350e8e3a784470a690e3e15f877086bb09c43b842c98cb621d4079878901ce164c40882c9033216c432d88751212039c2d583ef0afa1382164c65b10ea03cc3c4810d0f46039c3b682950552111c3a789f905921f443dd838f04fe1462154c5b101cd0a8e3b680e701e61e2400e882b0b2e164c2c888250a4a24e437386ed11761ac423c85530ca208460cc827103d10436086801d01e61e2410882a30551084610880f30f12039c3b681c303aa2d242c888250a4a16ac37386ed0d6e1ac428284c909ee136c1b9835b0b260dfc23c80791459035e3d380d684230434079878901ce167400e87bb063625a41d689e1018a0324101871d06ba173c2e98569171207a2101c20304220e8c5a2410d81e61e2408682a3819a164c23c410d821a2e4418682a6821b03cc3c480b50e2103ce3b680e701e61e8c086882b003a103c1d888251272049437982a31152255c18687bb1722024456643b181e61e8c086801d076205b456943b181e604343d1801d07621db4079810d0f4620ac00e840f0fda11be4768478881f039c06280c90a9a049441283b18d8e08cc5538018824b14142648be8821b03cc3d1810d024a0c260648664824b043407982e30f45043607987a301ce1db409280cd021a209429281a30a0a132426e86b512d222a439687ba821b0334073858f021a24944b480dd10221eec5c2859d0cd61d3a092c0f30f461db40738099024a05e629281a30a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x94c16f833705da159c2c48817126210ec224858485bf056c0b183d7097a0064232842d0a6d07fe09f8785020209e438f87dd134621f4010809305be27a419a833702b601bc08381ff1032168c15886670df2151c2998abb0acd07fe3ee871f027e1e140ff881304a60f5c25e801907ea14da0ffc50503fd0b7e09f878510fa024c4d1802102020bc417582ed10321e7c16f806b16910b7e0cc871f0fba0e342f6819b128a1da2081c2df0e9602443db871f0fba184c04081030f3e0bac375438f82ee038209fc591027e251c468838f0f9a00f440c809f0b4a0f542fd81d90bfa13f41db85428bf70f5c2bc83870e122a1c0588ac8871f234409f8813128e1da41388041071e1e7c3db899d10320e5c2a4456f893a10a41ee83f50d061c2437f455188a20f14371417182e2117400c438183321cc209fc38107b604fc2fd8b49103104fe1c088130bf6206409f85510ade15ac03d455183d225640f3819903b6225c2ab8ad4827f17ec40c83810aa2204c4a3876904e216cc46889590b4a076c2ab813e8bf7204c28284c9128e1da401e87cd04e223440f481990d650e061c08819007a1f3413885b303d225642bc8b830d1e1f7c0ed43818bf60194409850509921c440f281c316ba076c2ca800b0dae1adc27a84f70a8a0dcc1c085708e232e0c348c0a3159117ee409850509921c244c8857903ce07a403485450386066443980e28aa30f5c2a887cd007a20642fd816f0302264403445fb87ae204c28289470ed2119421a85fb0a4a13b22fdc5510f9a00f440c83d7003211942168817078a1964371455187ae060c2328a3f0031143613883c689570c54363439385d609fc2ce866f0ce219cc30f887511720abc21d85ad0b2a14341d585050725042613f859d05d608d42fd865b10da1bcc333866f0b5a0abc15883370756109c28684ab021202da26fc09f10890e96114822100e60d260a48690858700f43e642bd862e156a124c171030a01a20fec249102d051629d8bbe827f0f6c1e882070996205c0f485730332150c28b8145027e132428286b30e2220620ecc41b101d04fe27e83a509be203c174813f1031051628e8069028a1edc2ce85ab0dce1bb445d86b10ca213f41ee854d101e20644b0879e828b145c034842f03b20ae40a2834883b310bc15f82c105860af43c287690e96098c2a881fd088209442b9851d0a5a16c440986f30dda068c45486b113e219440ec47198a4a225a15ec42f05791c4636d85cc8dff0f4c1ec80690dc6154429785728df70f6400c46d587b215da2f4c27f0b2a0bac370886316460cdc03785e88d6b0fc400c4691848e01a22b1c5630b951a261f885ce8b8b15ec2e285748d07116c2e486818e1215e229bc52d0a6e1b8a33ec9f10ca6215c43386ed139e1382335c4411439197e28184d304fa0864042828a8caf2dbc10a8129025e03c45b8464f819601a231fc3ab0a160e4a31ec5910f0904b607a812c8c7711441e281ac83b307643cf44c3819a060c06f44a3860206140b884a2881b0c5c261840c80230a040084611887e181e1af867b071516862f8838880ab01542d0407580aa01d21d1c0550745003e02a800e8c0301544b141ff80aa07fa2fdc05512a108d602a82348bef01544b5433980aa0ce20b3c05502cd17a602a865e8bcf015432b45e580aa2faa2f0c05510bd04de02a81368bbf01545f645db80aa2a0a09cc0550271175e02a8abc8b0b015433e456780aa210a2acc05511a5155602a8b868a6b0154496453380aa2dca28cc05515e1139e02a8ad689c7015442944dd80aa2a32263c0551515131602a860687c701541f140e980aa03a21e5c055118d0e4e02a8392816f015405b43c980aa1a421e1c0550d110f0602a85fa871b01544f7405d80aa01721c5c0550d050e2602a85f6835301540d4425987a611920fbc1d504dd06b627487ca81e70fc420640e78db60c4c1888adf110606b40ed405581e6015202dc591007901661ec81850031015607387f9071a0e2c1c4805b00b2015420c841d04b20c5c0acc3d7070904c61e5846e81cf039c098838d07160e2402d805900aa106c12c836b01e60de422c81cf0791039e098838d07160e2402d805900aa106c12c80e70bf904c60fb81310766202a098c4c502b204c437f868b0df221d438088a91176201c1e183c10b261e04079899b073a10d42c78803127218fc26b87650b0a09dc13c829104d21e6c3d9809103aa15542b083fd15b60f243df837901fa1ff404780bd081113160ac8887026107de0ac88070b1e200c0fb80f307ae13141ca857b101614742cb81310df221d42d544c584d21d940ac88070e12116c405893912ba04c2261c3d708c60c5c27e87bf06f907de0738159100e13041eb846f003210d422781f7078e0a0430485710ba21474405859714ca04c2260c3d307de11ba03cc47300f211ba25fc3f10be912f61eb857a8973073c1bc44b1870a0e0c1d7800c82b305642c68780894701a4363849f853e15e2249c18308c912462ce84e2846f168c11b413d8b4604f2247c3310ea51236030863a803b178c00e448b894617a20c3c4a3030d11c625184708913128c24f4019898a006223cc4bf003111d6261801888e7130400c446f897a0062232c4c7003106060c08018830b061400c416f82de00620b8c1710031118e244801888a7) (q (ReplayFast.packedGroup 6 0x83e00387cf10460dfc12a8091041e1ee413c896d1486056c28282ef95a6199212ac0070f9e13fc2828254841f0cf40648091016a083c3c387c70ed61994177894d10390cf64b4896701ba083c48c8319067e01a212ac8230b2a041c3dc86e110c60dfc2a680c904aa083c070848d15b201a212ac595020e1ee437088a910c61b5c45d87e10e461f1c3b5833d126a0cdc129825704aa0bec2eb823310390cf60c4815b01c2024414582910b0209f40d085470e51041e37088a910c61b5c30f8b25067a041c43e454d8a9a2464174833702b6037a2a6c20f01b90dfe076880e867f123406f433d8b460bc44fa42ab8b221b2212dc25b17150a1644c8892800f001c15586c703cd001e00382850a9a033404c81cd018a1e341c1430f964e1b2a155c30f05550a8620d876a80c7009c232400780c6001c06f420f814a02cc3624007800e074410782a0800f083c031800703be1b1c19e82aa8543032415089c500d1018e2368062841f0cfc0e887bb019201a410780c50f6607342a6837f01661f221bfc3ff01320d5c1bf47c9867e074410787bb019201a4062854d0f660ffc04c81cd08321b2c017837f86fe106c1ec47bb867e0a160e882848f670cfc0e8820f0e4a07342a680df15a60314066806901321b14059802f101e0dfc1d8c41d07b1083e39283b1041e036a19fc33f03bd1e8e40b80b30da51e76165812c8f3706040b780688f1302bc07047719732237c04c80d689c7165437088a909c6069c0cf877083bb1b8436c88a902cf21d40ee8166880b1a242e5824f0d120fc43c4878108e61bd420243238b96173c19186f5049e10123c4c3f10f020c8c344478183021bea3bfc6f50d110e2612b825507111dc603a84d484270b2c05082130dea0c7418f817314651db611785668ecb02f44fd47538fde078a3a7c8570ce6193443686eb0dd202fc19a8337045e01bc2b347298be214ca37fc3d9085d0d0e1eb8464831b063439e859308321d2a132c5910ea106363818745083612dc3948755031a1bfc3a1418d830612dc36b861f11761b8445486d910ea063413b828b073a266c04883ab0e9e1cec13282c106860ec4217474f896e1b84454827705160a2401086d910ea1c0c3a2852703362a7c3a883391369063613b87030e8a1d0417e89a310fa21544ca820d03191ca620c858b0e951c9e17b87348caf085432b42bf8e4e0afc42d472794761eb238ec3010e23060c1a546ff8dae22ec436859705ee2c242df873509de003a33cc5250cf11a5e18088d68d23075456e408d811a0a9a347c46908ae203233cc1a30e1911ae00e867908d6206c18646798b16206420e84e187ae05dc23244a98b4a12a226ac59510a21b642c0857d121221d452184db0b621b0c04983a70cf112a641b87f50e6e1a5c3ba84e100ea135440c86f90b2a1414254868f0d2219b237cc6e10db222a443a84e280eb148c28f84d70b2a1b6443a843b00ea09f40498a4289c320dc5d084e08d2f068c29284e08d2309a4113468f86d615bc1c1841b062e208a26ac09b088e0fec14886d90bfe13542ca44a989c214943ba851d0d1e215c42386ed0db2165428282690fea1cdc02087ab09521f0c50083a3097a0c043ec44a9814a030c1e684a88d1f1fd439b89a30512138c3e182770dda1eac45c85950186141433244e1912e1384144829104ee024427f87aa89c3194c42b88670dda16ac2d8857d08821384333c3d706b60e1a2fdc5250b6113ee228880c847f08fc0ed43bf860228da1c7c38f0b1a20da1c7c591106213ec2c98819083a0e3c3ab84470b620efc427438f815a0e3a2b7c3d7070d14de51680cd091a245227dc525128e1dd21dfc591106214141e683bf039e1ca456484a981c2123403443bf83ca079c54786910e110e460ea84fa86f30f245c742e38b1e206216fc41d0305033e06280a116c2033c0344023804a008c14841dd812a0772105c0ab014219b20ffc419103105161c283af070501ee3db808500f5035e17180c50d2d01ee06b807b1032106c407803d02070de422c85fd039e0db4365407b83fe027c06b813f0f0a0cc438f87dd0746205c03d814516a6076206bc13f0f0a1c7c3ee80d7102e040c40c83a303ff007c3cf410381ae205c2ce813f0f0a1c7c3ee82f107461e7c08185bf0a8a07da081c2f10b3a09e438086f910c618bc43a8335164a2654099885500de08b4105856681af16942b781fd103102160ff813f0f0a1edc13c80d710261414264859514861b5c37086d910da22a44d1872d0042067c3b4874b027e1e143db82790e3e1f7401e861310320214305859d0206205a06bc74b05be04fc3c2871f0fba0e4440c82f10b46035c3cf800f1072193433789a310fa0cd419b81990122056c0f180d9038602f45cb83bf095204e206bc94d154e079c3658b6f03a2031406b43918e9614dc175879f03d225340de86cb16de0e4229bc74b027e1e1445089a30c9a215c4368673066e056c0708b6f035e10840f188850f3d0bb6175800e85bf1c241308253027e1e143d38ad30f3e0bac591866f0ce221b442386eb0fc621f20ffc13f0f0a1edc0ff8671108e268c43e8199012207a4564870883ff1edc0ff8857108e1bb436c85950a0a204c16f825305da095c4a9876885bf1c8419a833b07ae0bc40ad82df0032206422d870885db1edc080871f0fba) (ReplayFast.packedGroup 6 0x1cec198810b02c62f243ba83990b2a018c49a86d905ea0bcc43a856709c601ac3ac8649119e051c0c343998a0a0c5c22c809f13661a8c2af410b846e01d40eb875b05421dbc06687730e760f5c20685050b2a1b8436c886310ea0e643ba82f702160e721ccc3b307e20ab4260848108dd08de03a80e90eba1da420e80ed0eea08ae1d9821d87e208da03ac76b043a1dac150876f019a1dcc03a866f0ce219cc43188bb10ea22e42ca841b0a0a0f5c2b78399045610d4227839d0b621efc3ba851d0a9e0ecc2b8422b819a1dcc1eb84050eea2834115847b04c21e6c23c440587ae0ecc4c8879b06850e660eb875b05d20bdc1b8877480eb1cec38381d70eb60a843b780cd0ee61d8403a844102160ba417b87750766150428285950db221d4271837e8217075c3ad80cd0ee611041eb8435066e056c085834308f20ecc23d8775141a1c0445488650c921d6203ac76b019a1dcc38381d70eb60a843b7876108360e6419a833702b601bc0ae8567045e19243ac874f0dd227c432d807514fd0e660eb875b05d20bdc3ba839387661504167c09902b10a8648782a107ae0b3c3198365070d0b3e2c7876908321dac48782ad01da1dd2156c3b3097d0a86487890d01d21d741f380ed08321dd43b583b307ea08de34482358f021bd20f7c5111461063e1798bb483030bd414d40cd83ae1d6c5cd839907ce162401e87750baa1dbc074875d019a2e7420e809b07ae293428284190cb2027c314876b16a6246a066cb9b07320f9c2c4803d0eea17543b780e90eba075c3ad818107ae063c06684510e762ef404d86290a0a29320c0c41d0731033606681810fa9063e16784a081d303a4383876103ae1d6c15680870ee60bac13f866f10da0a6445d861f0662063c3ba85d5013e10a411a8bbd07ea2d4c150418f84fe14ac11b89950a26063c0f742358baa0f5209dc609003103a60eb875b055a1c1c3b080870ee619cc45c85950a0a2f2a043c2eb04fe19bc436829b0ce221d430f859d046a0ac42d585ad0276021c1c98427075603a2156c2ad0eb2164c0eb875b05d60cdc0ad8404855b075c3ad82eb055a1dcc19b815b0ec21c1c1d182ed0a0a1dbc2c784058ed203b420e84190eea0ecc1eb86b50ed50ab62c582ad083a1da2156c48d04a60ab422883c5059218cc3b480ed0eea0aa45de854f07ae15da170c86101bd0ab615684e90ee90ab615482ad177a0fd41cc8331080a295a156c2a9055a0cc42dc858d09c20b82250c30d02ee03362dc8bbd07ea158c066448d83ae2c8c3ad41a9812606a2240c44f0c6511d62cc859b07150a0e1418b0c88570f5c00c43e185060f821f5c30109790e662c5876883af001c0eb439587660e5218dc58b0ee5079627984f70476071a0ebc1d706361dbc0f281cd07321dd41f58b490abe09cc553439986361dbc3af8771070303b43b441e586361dbc58c81e5129a06f42af431b83ae0c6c0ea88830c550c6e265805f07fe1d7c1cc850501320c6c3ba803d0b2a1b8436c88a912120e0421543a985122ae42f7827b04fa008c1d4442b83ca0e0c0cc88a687031ed402f83ff013207344d9855e8637017c1ff809903ae0fac18d8b490d0a157c06a821d88321da20ebc1d703a21da20ebc58b0ee6075c3b8876e83af1d742ce875f00be0ffc1cc827907021ed43ba82f1022a22ec10e85bf02b215bc2a2809906d6075c2af43818eba0e6413c842b0b2a290c370809111522b241c089a28857141400f43b78b1e1dba1d7c481016d0eb61eb846e873307443b4837f8b261d621b8c3b30a810cfe19f82b1084e10ac41f433f8cd2187c30786e7084a16ba155c30104920d2a0a6c14d0865083e20d825481ab0dac542894a819b0fd4228847481930ff41ad88fa80c719d419b405388321e12013c02703a21e12013c14900be0ffc10780b3014a02bc36682ab0192035437e80cd0d0a0f64139807d004e018c02984790732171c250430986120aaa066c2ab01920332155c1490555083e0a48ac901c20604066c0cd00d1074620c805e8293106c02f40cd83a21c240f340858f0a03b43c8405f80be0334208820f00be276c0ea8b99067a0524066853712d2171c20e8084867b017c06682ab84aa245406f42558302037a107c9e100bd0526003805f019a249412a86cf145a2e5400380b30f9a03344f08b4302920744107806884ab017c5ca8007019a02943e68a2d122a083e20e818080bf083c12a881d05560d6c02f8013039a0eb43dc833d0992141439c81991702278c3c3433d80be07340a9866481a30f6403e405f841e2d2402f82ab01a21e3439840d1841e03144a180d10e610a9e052808e81a3095400482a7040e03440e042a785560954107876b067a03145a482a704ce0cfc1db83af0b890cfe00487b506e10cf6155878d128a1daa155c20f16920aac0ea8b2d070d0aae04c838284ab035c04c872e841f001c3e78823041e20742c7837e841f083c3a680070f9e208c265803d015e095428284fe84ab083c3a680070f9e208c265803d04aa1e1c3f087230b2a04e43dc82ab0ed619e42c58820827309e417885a30dae1b8430f88bb10c614d42e0823702710aae057833d16d20b2c10a80c90d8a12ec0248b2f036a2c3c10f86230c4d095600387cf0556208a107c0070f9e208c10782ab0f0d083e00387cf10460dfc10787711039))) (q (ReplayFast.packedGroup 6 0x19a288cae100cd0fb61f6806689ab2814033448f8dba019a242c76300cd110e3b3806688731f1c03341238246019a1fdc94700cd0de6478806686eb081c4834045808a019a021c04300cd07c60f8806683f307e403342e5840e150a024c04900cd080610382008447088c0334225844a019a026c04d00cd012e0258066808f011c03341c1840e0702110c22100cd08a6114806685bb081c17242d78a62019a168c53f00cd0b3629e80668437086c03342cb859a019a163c2c700cd06d60da8066835706ac03341b18362019a133c26700cd09a61348066836706cc03342b185ae019a150c2cb00cd08f616e8066841b0b440334205816203820f6c20500e906862478066832b0a240cd81a10516167415782b103da083404185af0c26065421c8443071508ee06380da83e707cc033407580ea1d1a0e2c5d9038d050e11d823d0dd1037e0a1864480ab107415081a70a0a165436c8875121213243ed80550b62136c2428a750c21015628285950db221d420e82a10fb6069c0cf81990cee019c13b86d710da275c37088a90d6e106c29180df0c2603a402a82830cfe197c0e283750b360de444840df81be070c47a42a184ee14142ca86d710da275c0d4c6d912121b8445483a8816710743cf870f0f2e144415080b30b1e162c3d287a902f2019c0d481b510121cfa150c5110f2e1c3c20e879f05421ea42c787a50a0a05e42ca80670dae1b8436c88a910ea13540d4873f015e23bc31887930f3a2fd20d4c5050b2a1b6443a81790882144c3f583fb0b6210ec0cf81a7035113562c787a50a0a165436c88750f5205e43cb870f086a14ac3f58931033e069c3c985350e7e13541fd843b035114d6477845717e914ae2c787a50a0a165437088a90f5205e43cb870f0a261cfc477845717ea2272289c5050df21652150c41d0541144620e879f083613fc3d0421f843e019a27fc459062e12e44d986f686a3017c3ca40df86a20d5427b408981be022407044f383060efe1df80668983000c2708742827f04fc3c244bf87de1fea255c52f0a9e146c2fa85cd048e116c03487090da9129e1f8813b0d11021e13f82eb0b3a021c19b8b2300de128c1578133045b08b42b344a38cd2187c45886e70c01128647286d912121b84454850503460ea2249c52f0a7606b2246c43f066a0cec0b284a70bb6142c56842f98dae22ec2cb854705f21cd209cc27307b215d2083c1070271120629c8066887b106c3a6408587ae0212213c0270eed10361eb84a3080a10b400c440587ae124a1f1c5970a4a16ba1eac2770cd50f0600b800d002a0d621ccc999134506de0db8066854b25640ed41f783ee0754152439383060a8c1a54381866a095c54f8555078210ec2f28b1d07850dfe19b833b05ea161211ac3d7076611ba0a3c61b071102163cd801880a71dec1bf80530b2a051c3c38235010a0fc41d985cb08221e042ab864e846b163c1cc414786fe10643c283d70b1e1e2c28283cd0f3615bc1fb840508f21e4423d82f71272257450640538ef60dfc37086d910c621d411a80530b1e1e2c292893910aa16c43c88779086a0ecc0a383930b9d051e17486f5066e0f640ad814680a7014c3c342358ef60dfc14b83810f16163c04283f107661a242e58557082208d45a543818db221d41bf82070a4a0e0449c88550b621e443bc8435076601e43bf437f8efa1c2c20d8787083a1e142c7878b0a4a0f5437086d910c621d4316848506fe16c21eac58f073216521c0c5a50dc21b64431887507010ede31681bf8ab210fc0df439387e20e4a1ccc5930f16141425c85fd08b20dac36643818efa1c2c3c780671272149431685b10f2216ac1f8859b06ff10fc2ac43698dea174a135c26b00cd0c6e2978b7685830b0403342d9888229c2156c44102c6230a11ac2350b9d097e12085cc838f071c392831304bd0a862c5879e84730b6403342378b261cf20ebc5930e95071e1a384ab0699057e0af81650719054611c81c682170f7404f83d50d8e15ca07dc3d70a1901d623680fa80cf01d43af80670ed210740c184190ed60c041eb84650032118c28640e384fe0bf42d182b112ea10f2033c06706fd0336479857280cf0c6c06687750b1e019c03a887080cf1dbc2d281d70eb609dc03a875f03320a244798653108e177443386d901c6165436d850506d2191c04f8066819b0c6c1db859703ae1d6c13b87610e0e045445d80cd0ed603a4282855281d304542cb85950aba1b8436c851f0a4622a443a8289073a197c2698917071503362cb85a503ae1d6c13b8707083603342ca855d0dc21b6428f852311520a240d3819f09a60f8c30540cd899601d43af8505060209c41eb84bd09461c14286834280eb075c3ad80cd0ee60a843b780750eea0bdc2cb80e906fe09dc08a886d117625bc3758a0d08061daa074c07507021dd203ac0e90eba01d411b841d0ed20dfc20d876b02160414150876f03ae1d6c3b087070732165452688490dae00840cc819f10da184c14181c303c6098438487a702a108de03a82370ed20d741d984e0846f042c20c876b07661a22085c07501d21d7417486f5021605ec1ec814706ba114c1ef87690c661064156876a828f11942e3847882170a843b781d70eb61d84383841d08361da43b5837f0732003a03ac23700ea1c1c0eb875b05421dbc06687730ec2) (q (ReplayFast.packedGroup 6 0x4f4002874b0e061d1425b86e111521b6443a80a70ea203243ab823701d309e44d1885509ae03a2085c65f03010326064843d00aa1774002874b021604742598b3f0219047625b86d710da0154174830b06221d04507873e821702f420880550bba02f408584b3000a1d2c24a810d8e921efc1e883868217015413885dd0db610442e487e6819312dc36b886d00aa032439f810b05d20c2c1898741049209fc170410b87260152064c05501920c4419082aa819309c402a4075896e1b5c45d805505d20c2c506875680ab032402a80a70ea201d408540fd874e0d7c303867b0d322a7c226407594b201d439e40c980aa029c3a880050e9614944af405580ea029c3a8810b099214143a187450e7a12dc36b86e10db21adc4548875021a04f407e87db019206045488af30c6e0f0c1e4864b0d7e05141ce898d0512067c2b18055023905163818745096e1b64053875110ea060448486e111521b5c0858505000a10d40a285a702e3197c1d44145814e1d4425b86d91212042c2648505000a1d2c41d84da8193029c3a8873d096e1b6443a813d0fb60434484810b0992141400287450192051426d85b1074e02da0a2c73d021a04f406480a70ea212dc36c88750fb600143a2851d0a4602dc1ce8757076606c2064c0fd096e1b6443a80a70ea2042c26480050e96166c2d68435084a182c14380c8827b00144af874a821b00143a5809112be03f625b86d910ea1b8445486d70d6e029c3a8810b099214143a28703149a290c14887db0b0209ec13e81a70a0617b426e863503ca0dcc0ac40f79336165c2df8a0d084618fa023c2b5056e07cc07e80f700d2121425d80470451042e03a873d021612dc36c88750dc222a4002874b0b16163c3aa884b0ea1042e03a873d096e1b6443a86e111521b5c45d80050e961d1408580a70ea2162c3aa87db051227c42c0898d0e7e16ac1d5801f03aa17e43ab826f0e9a15142de847d075d042e002874b136e05c43ab810d028a01d439e84b70db221d437088a90dae21b43a2870304d2042c3aa85ab0b020a2c09e873f072e1af42a481c307660a0c281818082e304340a284b70db221d4002874b1336257a0a2c0050e96135c4db410d800a1d2c2c58755021a04f439f410d80ea1cf43a184b70dc222a443286d910ea1b5c43687450e061c9c053800f0eae1d4417482f3033e0dc40868180827b07540cc826903c1043631b850303920a0a053c005136901d600281d680cf09ac033401b8972116437b4005800a1d5403a83e70e8a1c0c053874300361cf425b80ed083a1b640ee8757076621d4134837109be027c2bc851d07b2215437a87408037029c3a18075000a1d54381801b0eae007c20e873f076612dc2fb874108520f742a0849907b21a0a00dc3e70035029e03a8271014e1d5c04f85dd0af215041d886da814f00143aa80750e8a1c0c003873f031a1d3420e8183014e1cf425b81dd0341029e08682050d76028c11d40958b2e151414f85bf05d20aaa002c075000a025439f80a7027a0012053c6910e8502565aa8095000a163439e8331096e1b84454807507ce132c293803d0eae029c20c81450e99042e00e82cd0215051618b88e1028a1d2204ac00503da1d0a002c74100ea0f9c3a287030b1a162439e875104f205c43a1803d0eae12dc36b86e110da218c454872d051a268c04a8199033e001431c819d0e7e0bac14c84ad039106760ea8b4904ce077a0b8c589065d04f62748757083a1064154821d0e9901d620e813d0eaa2ee409e875500ea1d0c1f380ed0eae0aa40b884b70dc222a413b819d0ea2224c16681b184d212f20cec13d0b121d520b8c1d10e7d04f603a87430e8a1c0c20c813d0e82017c39f82eb04fe12dc2f386e1010e095c4318b22827b01d43a184190e9a0f9c0768757083a08aa073c301080901d616f873d04ca01d43aa80e70b2e06c4282841d099207c416f873d06621d1438184190e9a130c39f8171057e266c35982fd04fe1b9c0d2819d067e124430f88bb07c204f4193417183060c041eb834d02e21b1a0f8c2df0e7a107427941b185be1cf403a87550362083429282648363147403a875505be1cf42c887510a4a154c13583a501461aec0d8822103e21c9420e83be874b0b7c295873c81cf1d5c20e82df0e7a039c1c9c27107250b7e03a87550e8a1c0c25b81dd00ea1d5416f81a080eb16242f18075065f1d4413887410bc6001c2c6873d096e1b84454872d059a110c11c84d5038a0d341978349074a08940da8a0282830504243444585ea0bcc13b856710b21312028c33104ee111451a80508303139c5798474817f02fc0c045af80d2116c04243858f020e141f88098854b0a940f345858e1e001c38b45638a0a1654370886309920cd40318ac300de2aca08ec11d02a3054427a43f987f200bc53b406792a6019a2b0ca5b00cd096e12d80668abf251403341938326019a2acc65700cd084e10980668aab22b403344df89be019a1d2c3a500cd029e05380668aa7263c033454d8fee019a25dc4bb00cd0a7614e8066896b12d40334227844e019a2a1c56100cd14fe4228066829f053c0334207840e1a1a10bc21700cd0ef61de80668a7b2c44033453995f2019a29bca6100cd14d6573806680ef01dc0334531961e019a136c26d00cd085610a80668a572dac033451395d6) (ReplayFast.packedGroup 6 0x21d436b88bb0fba1c7c0a88a9101ae278416741518b2e16b424685de824f07f42ca86e110c60cd417887b7126a056c2cb86d910ea16b421a822903fa16543708863066a24d42cb86d910ea16b445486d70d6e1f7417c8851052e132c38f843b024e14cc31f858304f618dc0a880d6845300141508558843f07e428d405b8f0a04fc1d9805b002108761d98010841b165c10c811484170fc40084205800a05d43c441d784e2075a0ffc1ff000a001c3d2878b038e09dc13881e9033219ac0ebc30103ad07fe0ba8271154a256418080e1083a2dba0e3c0110bba071a0dcc0070f4a09c42d981e912b2070c0cc81b90f160dd44f8802d0c9a03744368764837306e435080a316a1000e4098003105e07ee20e80788007204c01e81c50006107407341ed8832204a097c12f0009079e22b800483bf1c240f141ad8b2e260413c88bb022903ce14f857281bf103c4574079856603cc22884050b16162403c80110b1a071401e877b0f9a037c166858d0b12162c0fd413187ae05642bc836f03cd03ce03c801101e6124c2c58079002203cc15981df035a0f4c2bd8079002203cc0ef81ad0c760acc13083d3026209620efc079002203cc159858903da0b0c140858d03be14fa0f6c5890b1a07b20f8c4bd04c21c2422e808483db01e400880f30b1607b40f8852f056606c20fdc2b3036201e40f6801083e30f5c03c801101e60acc0d6853b048507b616181df8022071401e80df0ef5071601e87d281e70714159852f01e5075e0c1834c838b0acc13884bd0a76079203cc2b300f210140eb85b7038a01e20ebc2b300f203ce13884bc80f30acc0ef8079078a0f4c12c879b0aae097c2bb407983ae01e42c580f30dc501e615983f508a211cc03c832283cb005c006801506b205620efc53b03ae077c2c5823508a21544079c017001a005407941df87e20fd459c84190b161b8a0ebc2b30955075603d87cc83930ecc1eb81450af20e142ab85ae82cf211c0b341a58f9e10643e640f386b2106407986c4833b1dec42087d6832b12ec0da821e831b1ddc029878e82fb06d429c417790ea10ec54f89090a4a17ec34f85ab089206942be860709b505be0b083ca829f176c294855c828b0f5c1ca41438cb621b443a866f0c5a0cdc0ae83808233103428640df8346132c00883e7007a037c04d841d08320f5c3e78351027a09dc1c3850509920d6c14740df8022037c08c8005083a0c34270413d89fa0c5c00d88e10961046626583e7007a1f5c49c86f311520cac20e84c081bf132c00883e7007a007408c800501be1f5c096c59706c207443ca411d800e1ea208cc01d099600441f3803d01be122c3eb8177024a24e437988a90a4e0bbc3ca40df883a0c02069c177000902be04480d2814f09ac11c834c813b10d422083fd00ff02bc002405585620012008c0df10620e3c3c880a7106e01fc02a82770fea1cdc08e881908320464411800502b20f5c2b7817706ca0db400880d90196102c063870908f219b40868453031206bc034880d03c609b428487ef0cb6211c43a809d04960ce2008c38f0f22029c41b807f00220c043ec805501be20c408e88190ade0d941ad8119000a05dc1eb841910460a5c3fa87370122082c43281af0c9a215c2ff886d0ce61bb421a860108f21f0c22e846303f61c24034832d101a01f409082fe823b037c2c78830823301fc0538837071e1e4402a809b175e111c33385fe81bf01fc02a838f0f22029c41b8011095200140bb87f50e6e0c040ac856f0fb20d6c06f85950a0a0e8c18b87c31046106440c80af06ba14440d185250cf9037e13b86d70dc221b4454828910ca224c0cc809104d21d4a008c38f0f22029c41b807f002205dc0b7879b000a1c2425480df106104360d7892881bf0f5c2b784bd0af2139412681e2802301fc0ac83d70ade006423283b5085a0f1c406870908ba055404c80d900220fe2064c8750329029e03f89a10b1220c405388470db2165428283d70ade0974064846f08ca052c3cd8709093d03261da84fa814f11ac0028055071e1e445d784f0811b0854002407f903601fc2c5883680ff0e3c3c8808d0952001420e8819015e01fc26687d880ff029c02a838f0f22023425480050fea1cdc1f380af0aaa23bc03f8505010e1f0c15085430d1e04b4406407f80aa0e3c3c884a9000a09dc3fa87371092290c2f481a7033e1f0c309821500fd029e046838f0f22106c20e8179104613fc40c408d90621074171405580aa05243d5405580aa1eac19e858b03fd01d656c804a80ab0e3c3c888370f560cf402a8831095200140bb80e1015e07fa02ac7ab00aa0cf202cc35d000901563b881fe80971e6c070404382fa001625b86d910ea03243ab811d027a165c2d5851d021a1d040a280050e96164c39e8059056a07e41f682b700aa053c13580750452011c35d8043009604640344075821a1d040a2811d000a1d2c2c9873d00b20fb415b84b70dc222a402a8199036a0a2435d808d00a1016609e810d0e820154217807508f6029c1808058814f04343a08055085e01ac25b86d710da0c1439f80c90eae04f403a80df0e06165c45d82e90b7e050c05387510db221d43a28518828b04f40538751096e1b6443a86e1115200143a5884b046d0476086874101921d5c0538751096e1b6443a8055058a0b0449c8754821b)))) (q (q (ReplayFast.packedGroup 6 0x73c00a80f90866055404741cf80f20a0407983d10b16073c20e86e2839f0e7c0e781f48383005407c832882f702ec00981c103d103ce08885b50bc61a6a076c1110bc616dc076826301e503b603c822f08aa05ec233811104720b14123820101da08ca123c22f08aa119c1928016845f04441098079048e0c5c2ad8a39045d000e001878a8223044418b858b048f01e4121c41b16f50446088829f0e4a178c580417b86ee05ec35c423388362ce20fbc175069905f603f805907f905ee0aa81f681eb03c429a40df81560382002c0f701ea0adc15d824701be123c02682290466001206fc2150866037c581807a81eb03dc07780f101ea12ec2a686cf009205f4034817b01a108f605580a10d9d08ae056822b0a7908de0b681c8846b05b4034414b87ae0d0c237814b00f61c244fe87be846705ec3684187843a027c2b840e98dc21b64454887501d104160828186845f0414238412b820a0b7205dc1050175013e082804e81ff041407f400582560012094c129000908ae11e800482f705ec002422987be001210ac453000905a60b48004808b0114002411f823e0012024c049000902ae0558004817302e40024121824200120b9c173000905d60ba800484270b6c002420f85a60012050c0a1000902a60548004815b02b4002404d809a0012104c469000903d607a8004822f045c002411b82360012077c0ef000903c6078800483fb16ec24541f78b761222008c5d3002107562e58010839b173c00841c98b9a00420dec5d1002106ee22d801083670a8c00841ab863a00420cbc31f0021064e18a8010831f0c4c008418b892a00420bcc30b002105de188801082df171c008416d8aae00420afc54f0021027e04f801082a71774008415186060f920a7c39b0325011e13f8046828b0d3c30341438b2e16fa09fc1bb03d104d613883ea81fb09a41de40ed8a5e0d9a06bc0ed0039032600e87cc818b01e43eb407b87ea0042039c0970126178202dc3d31539015e0d189f111020f8a01bc6c702da27fa01ac035006e27ec387404785d60a62012c41d0039007e4eb8299045e057a00ec3310e3e1f7407e801f0f3e00943db81d504fe0bac06b8785003a205c3068087020600fc33786710c3e211c064403f8b3a0bac13f84a31646180415786f30412065a012c0d700e6009402d8011018a00fc2408269042a0a8414e85310d9500fe01287850b12031400f879f102e03f4023805b00221f7438f81d9020600fc02b8024807f01ec3cf803f04ea078201fc88f007d040e32d886d10ea19bc54883b6807f1ba44fd82e9017a00fc27c8620818b03f40ec8073004a2ecc0de897880e7007c3cf878504ee016c00880fd004a1f7438f800502c6040c379841b101e01cc03d81e9033206f40d789f1120a1b2c42b82570cba19cc24a849b13d2131440b8aef0baa11dc24c403f96b200fc371407b84c21c24139831f093603142b485ce80e703f400f879f008e040c38f87dd0f0a00140b186f3004a06dc240826906f2015c5e381c304ea181411082230596013c40b806b00e6131403d833a82071c7c3ee804701fa007c3cf8785000a009443188a90e4227a4122886513e2094c1798093012e06640818567090214dc03583b906f2049e13a822282072aec1c440fd80b6004402383b302b20f5c0e484a7013103de150800481af16440124047804a040c02d801103b2011a03dc2770cde19c4436884717e61fba023c3b306e20f5c3418428804b204c023805b00221f7438f807b0a0a035c47284a10db204fc01285d5102d01ee02d8011013e01ec09f83b30a02076203dc01f0f3e011c03d8813102e149419881a30cfa0d6c09e81d90add01ee02d8011013e175424e807b07ba1bd438487e6804b21d44848525130e27442fd8a9102ee009407e40d7808e204c02d801100f20ecc40b8179027d007e02d801100be007c1ff80d681470a4445b8288808f204c07b8047014606ac2af40c580d2126c1b440a38d9606d42af4077839a10840a984ba808f141402d8011008e1e7c02f80c5041e2d22023c05b002216543708863008e1e1409f81b300ee028c1d98005052a2c540934047902a016c00887dd0e3e165417686d90f6e21d4109800509c6205c00782cd05960ba40234127858e1eda07bc05b00220cc41348145027a0762067c0bd09b100ce0da803280b700f402d863d099607f43ee871f01021e7c02f83ff019e0ba434680d78132106c0ac40cf83fa165c38f87dd099618f4040879f019e218c4a68335066e094c0ad8aa7061d033e02f83ff0e02106c16781f68103165c17b80210de61c044cd85ad0b7e28341d580f70a16108c04084a5028602da040c59705ee16fc13b86e9031e13bc1a0402185ee218c454866313820cdc43289f10dd61ba40378081004204d4117818b0b41016e0fe85a50b761f7438f8331019e1e7c17b800f027e122c02d40cf899607f42cb87dd0e3e165436b86d905f222ec43a85ad01ae033c07b82e905f6159c035894e819f094c0fe859710a2165436c88750b5a0eac36b88bb0fba0be438f852104ae017c2418233154e2dfc50686cb0f6e053c062843b12ce033c00240d78c7a07f42ca86e110c60cd417d89350b2e214436c88750b5a0eac3ee82f90e3e049c29080d7087605ba06bc1fd0b2e214409385950dc2218c19a82e90db2) (q (ReplayFast.packedGroup 6 0x1a84077811b032902ae0b9816900d203dc05f408b8fa601540e7882f01ca07fa00ec01d009301fc0b5401d80921ef4055816500390126069804900b2022a024c0ab01a20122054c129015202e4350408b80fe022a055c0ab10261f4c021814780fe0382055c7d300860682045c08d0251012606980f707da022c02481288117022c05586a0825303dc094812f01e2051a024c0f7042a08a45a6848503f21a8415c804901de0652068c01d01a21ef40b2c16503a21e920b2c1cf02ca20ba068c331038a034c0cb81ab00d2011413380d08343073c41780e503421e2a0e9c1490f49073e2c5890300f106e6363864081cb039440e859303d9039607287d3039e06e427941cf87f603943e981c9883606e440e404d84120134097414780921a82080c09f0af20f6406a40e58b26007420c872b07f607242c9801d0b1a20bc0e787bd088e081c373886d0c3e1bcc431811d0b3a0bac13f841912fe2c8c080829b01ca051a0e7c5930662071400e841d08322074105844b02f6073412781970f361bec03441c98b260074056841d02d7034c07041658fd21cac0434151832e054205fc1ab017d054607b80ef056d04e6038816508f60b64257841b01ee10d404e881d07da0d8c563818b090a1bda099c04500d1013e09986e102720104027872b0fd20e4401087a4826704cc09cc7d3050213f43e7841b00f204e43eb4133808204cc2d2828102a20e440fe80b304ee260c16b853e82a30a0409cc3d70ade0d6c17382d704d215d2099c0410b2a00f41f3872b0fd202041c887a4823b017c3d2404f8db221d44cd851d0dc20a0449c821f009e1c6c3d88712809f04cc3d7802107221e4a014c225044200a4027410786961b1c0dd81cc81ab053406a40fb889e12fa06ac09f02a6072205fc1f30569002e0058a81047e2a9a03bc82f00ee20842c78419102d01de349882e80df107440b406383a61c9202ec82f0b2a1b8445480410fae01741448277023901763eb81a300af09ac4504041807a1b240b587330fe220bc3c781070f8201042ca81bd0f52017c1ff805700ba026439983e7035206640d187b504b610e43d186d31592035403440578f1e1ccc3f88041037a1ea41f3859500c6056c3cc81a901c206640d180770f4501063c787330662141409e882100ba015c38088631152198c19b833504a601bc02087a904ee02fc37485270ed9017617482f70d1a1ea202bc78f0a0a0cc409e8821020e1f04399841b07ae05641b98139066e0cd40ad825300de01043d480570b7e17042a280fb0ae9015e13b857f0b3e017432d8661108e1a2c432809100ae036423c80bd08f6102202ec0bf05360544201805d11d2170a09cc66f0ce221b442381390b02224c1448269033201040f188850f5104e62df85c10a8a100c07d8575149e04e438487a90632253a083c78f0fe21ccc19882f10b4609e408385950a0a04f4410841b07ae04cc3808b7f0b7e100407d85450b0e15d4267825312e20a22099c2790b460bc443188a90c5e2c9419a813311262654037822c81f7006423d840308de11e42b6815b0082143c3d4407581661dda02bc2c907de113c3fd878f00ea141414080fb04d2015a03ac7f10e66165408387c1037a01d43d441bd85ee003a0c7c0190269055e00c8157043a0f5c03c84191042082c042816d0aee09040de415787ce132c03c8019031d03ee03c84cb003203ec0ab809f031f00f409a87d682af01e407d84cb0032055c01e818e81f701e41f7844f0ff60a040ab807907de113c3fd8281003203ec0c7c6970fad03ee03c83ef089e1fec14083910f520bdc02b8253066a19c4423852702aa1e3a02bc0190ae611842ba4019802a01e428e813b0032144c577882f01f61f5c01e83d707761fec1c3835b07f2015c28284c90d5d015e03c815507221e3c3d482f70a4e193442b886d0ce6293c23f833680a7164c3c74015802a016409d851d086a165c2d486ed1172165437388bb00320eec2c780fb00a614143e985470b1e1cac1f3815901320ffc5cc841f0f4a1a542998a7c80a7163c28e85970b521bb445c85950dce21b40c787cb0fa60b5c1c8879500ae0554029418f8b1e0f9c03c81e505ae0e440aa856f031a0d6c01a82e70fd202043d241558c920f343cd40fb87ae0064180850c802b04ec28e84350b2e16a437688b90b2a00641dd8015060203ea00ac0c908320f5c00a803d038a1f2c3e7850509f900562968014803304ec28e843500f2113c06b8019060215b406487d7033a165c2d484190dda1f3c45c82bd0b2a141409f81c4803310b41eb801903060214032844f027601e406b819d02aa1a0209dc21d027605b40c7842d0109063e09d856507ae08741e3413b87ae087400bc57907ae087434081bb027606f200ac93f0782005c00a835706f905ee10581d482af087407941558776145403c83fb0b220b920a6c193031e01a2088c3d70602233207cc0e107f215ba079c1d50392117c0ab868081db164c064408f8bc6003404f81c903261b1c0c787e700d100362f18111001a16d446b400d80f2003418b858b04850036079829f07b601a41e8828100f2023c006858b01da125c12140ed81da0a7c07983db00d20f44140808f001a03e42c58079082e090a07cc1550299023e07680f3053e0f6c034856b07a20a042c4811105aa084c11c858b02f6) (ReplayFast.packedGroup 6 0x1bc403e886d10c61a9c01a89e905d21114008c01100e20182023c5050456013438584270efa021c02387790412079c2a18782809b141402c84d7015609a404f80590a3a15d41e785230a3e0f9c14b8277011627c4548864d0caa215c43686a70ce600d4122841b00fa0424026801f8792131c34e801f0c2d016602c80ab8836017c059405984d2022c42a85b1009b10d420d8059009a1ee2045c29707ce1b9c379886d115200d443289f1083606640d3819f0066184c03ec4ff0fc100ce44782828003009401985230a3e000403e808b012f164c213408b82c62aac431833b13d208c430184410b2a183412286d90dbe21d43538a91026e01c403684af0226043c20d808301d623dc243407d955622a422085950db221d404b4001806614741f382690456022c2ca86d70dc21b64454890910ea02ac2d380af000201f43cb40018d6e21b40c0861500020664269865f006a00e4402400185120ea4148827d000102be436827713e2275c4cb810a815700cc28e822b0116165436c88750dc222a404bc98d051206642af403387ce025c019844109d9025e386859509da21440d386d9087e10dc2be8599028a2a52045c70b084e17a43bc80470412079c045878280ff11042d8404780fe011c3bc408d813a0d6c33e408b82be087a023c0f7008d007e199801e810b10740764033845601fc38584270bd21de402c8bf1011a08240f3878307ee03d429a83a1023600ca030c47b05b1016e0018015083a03242c987d70ef6016c3e2871700ca141404f85011761016e3bd841d0192018402d407d83d21ed404e807b92b21e3202dc05b0b2a106c282806b827a1f3a030c0590412079c3e5848f05ae057c28d405b8db221d437088a90dae1f5c3e287170c621eb202cc0f700fe011a026c09f0a01011e0558046802f01f40344015802a06cc026801500b200540d9814d002e082c3c04017802e0532025c04b019e095202cc1b30e221b1c0dd81b30399005e0c280ae802b01ec2c5807b0006018400a842700b2087400b821d03461c6402d40618b2601ea00ac015052e01ec1f38059031a0874030801780d6005a030c2970006149c326886d006a215c37686730ca6219c0d185250c5a1f6c2d885ab0e2a19f42cd83a7016e0dfc1e4816101150166030821d00b201ee0648003012e082c03d821d02ae0eb203dc0970416087403d8261010902f610e805a812f087404b401787ae005a04bc3d7003a05643408099013d018610e8060811705741c6407b87ae022c25e406184d20f5c03084bc80e7164c3bd405b87ae027c00b4015843a031400a85a507ae00742b786810e12016c0af82e5097901262c580c8802b031410e83d70362005416b82d100921f2a032c59500ca1b6437c8875033e069c21d87db0bc201cc13e8a4280d7087403c815f02da1e6c07d834280cb112429184ec80c304ec289804980f611ba00ec0650039011e0a880bf026604ba001c0030092072403540038092000c02381d2800701840e7882f01ca000c0ff806b0256054c0bc89c5113602e4034406b81ca073c417878b000601240ff844104d60b043de88a107310186024814901ca1e2c3e980490e561fa40e7882f00061e94030841b020602f442b886513e2024c04b806a817b19cc376872113d2095c262406b84ee06640cd85ed0c32190c06040618f4a03943c5806b10ca01844f8406b8092073c3e9882f08362074001860d0f7a1cac3f480250caa215c35386730dda27a439084c505d201ac09c84110022032c11a406181ca1e2c0018097012602443e98049004a1cac3f481cf105e1e9420d881d09fe09a430687bd0bd602f40c4806100ca06ac0b681050022036c20580c713661a8205ec1990bd6078c0c481da817306ac11b40a982a61f9c06a40498152001c0548049038a2e640ac8099061102a602487a5008e0cc446d808181f2039a026c04d02ee292412440498896073c4178049102605641eb856f0102026410581f101170054237408187ae027c0c380f3029501660d88015029615ba024c419103a082c0bd816d010900760dd8084800700740a48002803b012400e404d82ee041a00ec81303a2000e00187a5003a08140234003803a0394001404781ca1e2c0e7882f0fd21cac3e981c507ce020201fc2710366040200ec0e50f161e9413b81cf105e00743f4872b009a01fc10287d300b2040c20d881d011605a43848ae5003a08143e987e9039e20bc395841b103a03943c5807f011605a40b9806902da1c240ad81030822104c23d818b015205bc0238435023e045c01f851d0aea0f3c25782b70d4a21d4103404780fe0ff4563837b0f7e15d428b82510386072c02386a10f7a03c4153403f81ca1e2c0e7882f003a1fa439584350412047c08b85b107821bcc431803f160a1ef2054c7090ae61a0428e83cf06f602742d888c1095d022e08182770fde036405e80cb0dd61c2417981e3033227c442b86730dda2a440df4059809a034c02c844b06850136409890301a6106440e820b043a10aa00ec0e50f16022c00e81cf105e1fa4395804d083a074c040c081037901360e7882f009a1ef4045801d0fd21cac20d80870239013607b804d02e605a405f8068809b03dc045801d004a023405481e700fe01345a681f904d202e416b8197035604cc11240b9969a07e407b84850572))) (q (q (ReplayFast.packedGroup 6 0x1b9c379886d006a00840554029802a009c000800d0052006e2ca86d70dc21b6443688a9121221d401a801b073900a6001851d09ae009c000800503fa002429f8545083601ac014813d0f4100a617b89f1137a050a006c015000a003c06480090456106c0064027800201043eb4023800a106c007807d0fb9006e002843f086e00042cb800f0006147c0b8838a802b0814008c0110009003e20e8005800a003c00d80270191003e000800f0046001401e80150ef6006c00488f301a6048a013c0430012015413583010699008e00d801f801208aa00dc0150002001401e80c900361dec09680c4803700241fd40178b161f5a002c00f001200040018269002a006c1eb81590ade0dcc1ad836306d6001400f822706ae0294011804f0782113c1e681c10f362c0c0348479002e011423d8431035a085c26840238ade0dac00482690006003c000801502b20dcc1ad801b000a0fec00f822706ae0d8c1eb84270efa1c2c04387790a86030c3c186e5079a1e6c5818217002d007e264850511f616540cc86d714ba078a002c56f06d60d8c1eb800907f6000413480030f2a1dec13b8005022a089c027861f11762eb41ab87cb089e0f340e080e30f362c0c00b87ad0dca085a00dc00904d2157c3da807b0add00163e280030a0a000426485950dae1adc01c800900ca03a400287ac802b060c040400f801e0002008c009083a03240088053002a0fec3c24015819200241358001007a000c2b0887712b21b2c1ea817501110046004841d102e03241358239059a110c2f181eb029e016c26a80a702fe0d24014400d89fe1e1a004c00300220004004800d04e224e437388bb0e3a0ba40a18545022100260048015000200340aa8159019200f418b8926802b000c28284c900060044292800d000215bc49c835b0ddd0046000800d001f0104062818f01cd0036004800d083a003c07680030002213437686b10a4a09c400181e908360664328801a801f018c004400d8012003420e8593041e02b414a8b8302ea106c11d880e801b1074076800980120034001800100f21e3c49c86ed117201442ca400d801a000c0048001001e169409289390dce22ec008830103ae09c409580950e3a1bfc2bc40118002000c092804f12721bcc45481a305ce0cac148835b019202441fe83ef089e0792007c00900020104062800d000e075c13880790f5204ac38e82e9085e0c1c025400980220024001800112721bb435880270a4a000c13881e906ea106c0cc80310f0e19442fe400980220004020877b0f1e003420d878704e2001c0f5808f0bc616cc0f4800f06ea0a94126889b068a002401680310ae603fc06e8383063616dc20584328023003400880030346000400a884c8023007c00181a30046165437088a9112609dc2ca86e111520a44048841b01662e5439180108047000c2828271009a0dd401681e8803f0004020800303461c5c00880030a0a007a006c0490046003400185250b4a00042ae8051800614141eb8309031a0c0408c80e680930034011802702ea0162013c5a502920632011c00d0f1e009c03c400d801a01240018001034624e437988a913e201441988585000614940d1800112721bb435887150de622a4173829100460fcc05140518006000449c86f31152068c173829106b60fcc0be80c88093003400080031272068c00ac6f3115227c4055400d8002010400a800d00f21f5c023c30104e204c2006c0150002007c0ba800d083a051c40b401f8002010400f4015802a001c02880030a0a0a1200ac00100821f5c0fd80488003000400a800704d60cc40a980470b6607a403082a5049a086c06640638b1a164c0374061813e09ac054405b80aa09ac0fb401b809a02d4058801b101d016620e81470f0900560008015013e09c40544053800e1e7a026c0e115921b1c0314047808e0d142368346808f064c0dc814c80771b3406388ec804f107446e40158006000400384c904e2054c2d981e9001e0a940e18199068a05b42b9851d0a0a194435686b709ee0dcc1498bb706e900462ca841d0351003e4c482a48003003c00180150002009c042802507ce004401d8733094204f420a403b815614940d18277011a2402013c015010a00543eb800300021dec013803388360d42013c5250076007e20d806a8023009c0c640018002003e024841d0029000602d801500060004008801f04d200cc023805311ca1b5c35b886d0a0a13243f8873304ee2124526800f0332069c0cf809305e617c42f986c10c3a078c0e189fb018213dc27a840703de152a019c26907ce1fc4399822b0f1e011c47285050dae2124526886d0332069c0cf80330c25011e27f8414803f05243d44011802a009402d400180b600540018025000214141348047003e025c0b1809f04d2013402c851d0a3e148c2ba83cf083601f403086f30de2218c35389e9048a004419d40618882106c548898d07860f24312869d00c21aac16c84870282091417a88c480c32a4430681630882218c30189e9048a0cec262806d0226043c04180ea80b30ab403f86f30de2218c35389e9048a004617482310022159a026c5930e15007e05584410a0a027c14b8277009a147428f852309ae15d44f883cf0c9a195442b886d0d4e19cc376841b006a0914548807d003d013614b809f055a01fc20d86e70de6) (ReplayFast.packedGroup 5 0x4400cc025000a035c00bc21d003a00843848019097900460028001002206340ce87d7000e000420e8011002a1b3c00b801f0043000c10e83d702b211bc1058098803f001400080070f2a09dc38b87c5025a06940b380d311ce196c3f781de802b00542b74011802209a400d80270ac20d5a008c00703f6000c0008005001e09a400d800b00220d5c1eb801f043a056401980990f36036420580d7033a11e2008c003006200ac09381e280171074003c00501920006004800d000a001c0018021030600440708001001500860028243004200140374021800a008401b80228043004401680210006001c0e3827102a604ac05c82a4804310743c2805304220f52008c011008604d41eb830100321192008c41d02ea0014138802112b21b2c05080e080070c2400480028017022405d4003801a00f401d80390006002c00880050069004601f8baf00522ebc42b86ed088e026c52685ff153e10ec1258011069e1aa41c5402990ae1bb4223809b0bfe1b0c1ad851d005100fe002803f019100f600180050076035c01c8597007a03241b08794806b1e7c20c80350f4100f600580468077001401d87848073002c01c80bc807700d449d4039800a00e406b8035034900e600580430112037c37b80170405002e20e8005006a0762000c00b000100d634980008007000c03b4033821a0002018c1b7000100b60338000805312d40004027929a0002011c13f000100865538000803f03f4000401b8a6e000200bc1af000100561b680008023000c283400f89020002006c591000100262c48000800b163c00040038996000600280090f8a001c007800500121f743e2800100061e5c2c9877d04ee003428285950dae26fc0f58bcc801b00140118008800b006c02f800d000a01d43648000801b0004020800d17920012004c011000a002414b8033000e002600280150012106c00b87cf0e2e003400180650a0a04f2004c0150b16001405980050002000c00680090a0a165436c8875109a0172004c001000a106c006800909fe208402b83d4802b01cc002841b0b261e1c00485b30abe06440da803a801b00140008003002a00341a983550f8a010400f877d041a09dc055400d801a0084006800f002a032414b809680430a5c05580048037106c002400d801e0054064858b0036000c00685050992005401380050002003c064859514f2027453d86d8803700540138003001a1414000801b0002005401380030a3a003400281fd00120084115826911ca1ddc36b82f71176050c2a285728043005400780730191003600a8027000a003c0648029001a008420d84ff0f9d008600280011336)) (q (ReplayFast.packedGroup 2 0x1400c800703a20014000800700061dec3ca827700161f5c0ce80110122003c43280150c9a215c05d88bb0dda034c1eb801708f2165c00e839d08f60fa42de84eb0431003e0018005001e00c4134801b03c200bc13a80bb044204841114011801200440e88006803b000400387170f8a07742ca4011800a) (ReplayFast.packedGroup 1 0x1a0024002801900021f5c0058003002e001400380010ef6004c09681a501a608f411d40038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u116 := (R u120 (R u100 (R u84 Z2692 84) 100) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4119,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1070 u69 69),(R u44 Z2171 44),Z3337⟩,⟨(R u1 Z389 1),(R u57 Z1250 57),Z2394,Z3663⟩,⟨(R Z647 u69 69),Z1569,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3886⟩,⟨(R u76 Z802 76),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u57 Z2925 57),Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4145,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1124,Z2276,Z3445⟩,⟨(R u76 Z467 76),Z1384,Z2434,Z3756⟩,⟨Z695,Z1597,Z2762,Z3922⟩,⟨Z881,(R u101 Z1899 101),(R u57 Z3117 57),Z4042⟩⟩,⟨⟨Z284,(R u71 Z1163 71),Z2345,Z3524⟩,⟨(R Z515 u12 12),Z1528,(R Z2484 u108 108),Z3821⟩,⟨(R u7 Z723 7),Z1652,Z2799,Z3964⟩,⟨Z915,(R u37 (R u7 Z1971 7) 37),(R (R Z3234 u59 59) u64 64),Z4063⟩⟩,⟨⟨(R u71 Z321 71),(R u120 (R u84 Z1215 84) 120),Z2369,Z3578⟩,⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z1547,(R Z2566 u58 58),Z3864⟩,⟨Z772,(R Z1736 u36 36),(R u120 Z2887 120),Z4003⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u57 Z2074 57),(R u120 Z3304 120),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4129,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1077,(R Z2196 u59 59),Z3384⟩,⟨(R u65 Z415 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2409,Z3670⟩,⟨Z656,Z1582,Z2700,Z3902⟩,⟨Z811,(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122),Z4027⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u37 Z2291 37),Z3456⟩,⟨Z473,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u44 Z2442 44),Z3763⟩,⟨Z701,Z1602,Z2773,Z3926⟩,⟨(R Z887 u20 20),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z4048⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2349,Z3550⟩,⟨(R u76 Z525 76),Z1532,(R u57 Z2490 57),Z3825⟩,⟨(R u71 Z739 71),Z1656,(R Z2829 u56 56),Z3970⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1997 71) 101),Z3257,Z4068⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 (R u84 Z1221 84) 120),Z2373,Z3593⟩,⟨(R Z621 u5 5),Z1553,Z2594,Z3874⟩,⟨(R u76 Z785 76),(R u100 Z1752 100),(R u120 Z2894 120),Z4008⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R u44 Z2118 44),(R Z3313 u124 124),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1089,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3390⟩,⟨Z440,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2415,Z3722⟩,⟨(R Z677 u30 30),Z1586,(R u37 Z2714 37),Z3906⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u122 (R u121 Z2981 121) 122),Z4033⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4157,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1137 7),(R u101 Z2317 101),Z3473⟩,⟨(R u76 Z480 76),(R Z1470 u30 30),Z2463,Z3778⟩,⟨Z705,Z1606,(R u120 Z2783 120),Z3930⟩,⟨Z895,(R u101 Z1933 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4052⟩⟩,⟨⟨(R Z296 u69 69),Z1177,Z2358,Z3566⟩,⟨Z535,Z1537,Z2547,Z3837⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2836 120),Z3974⟩,⟨(R u84 Z948 84),(R u120 (R u100 Z2049 100) 120),(R Z3262 u123 123),Z4072⟩⟩,⟨⟨(R u7 Z344 7),(R u120 (R u84 Z1226 84) 120),Z2377,Z3615⟩,⟨Z631,Z1557,Z2607,Z3878⟩,⟨Z794,Z1763,(R u120 (R Z2906 u116 116) 120),Z4012⟩,⟨Z1050,(R u44 Z2130 44),Z3322,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1112,(R u60 (R u44 Z2226 44) 60),Z3424⟩,⟨Z458,(R (R Z1363 u28 28) u59 59),Z2424,Z3745⟩,⟨Z686,Z1591,(R u101 Z2742 101),Z3910⟩,⟨Z864,(R u101 Z1891 101),(R u57 Z3110 57),Z4037⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1146 7),Z2335,Z3505⟩,⟨Z484,(R Z1497 u125 125),Z2475,Z3789⟩,⟨(R u7 Z714 7),(R (R Z1631 u28 28) u64 64),(R u120 Z2792 120),Z3938⟩,⟨(R u84 Z904 84),(R u101 Z1938 101),(R Z3208 u125 125),Z4057⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1205 u20 20) u56 56),Z2365,Z3572⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z1541,Z2557,Z3859⟩,⟨Z754,(R u101 (R u65 Z1698 65) 101),Z2843,Z3999⟩,⟨Z961,(R u100 Z2055 100),Z3294,Z4078⟩⟩,⟨⟨(R u71 Z369 71),(R u57 Z1242 57),Z2381,Z3632⟩,⟨Z638,Z1562,(R Z2620 u59 59),Z3882⟩,⟨Z798,Z1817,(R u120 (R Z2910 u116 116) 120),Z4018⟩,⟨Z1058,Z2161,Z3327,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4120,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),(R u44 Z2177 44),Z3339⟩,⟨(R u1 Z392 1),(R u57 Z1251 57),Z2401,Z3665⟩,⟨(R Z651 u69 69),Z1571,(R (R Z2646 u113 113) u123 123),Z3897⟩,⟨(R u76 Z803 76),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R u57 Z2927 57),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1125,(R u37 Z2278 37),Z3446⟩,⟨(R u76 Z469 76),(R (R Z1388 u89 89) u92 92),Z2435,Z3757⟩,⟨Z697,Z1598,Z2770,Z3923⟩,⟨Z882,(R u101 Z1901 101),(R u57 Z3118 57),Z4043⟩⟩,⟨⟨Z285,(R u71 Z1165 71),Z2346,Z3545⟩,⟨(R u76 Z520 76),Z1529,Z2485,Z3822⟩,⟨(R u7 Z725 7),(R Z1653 u92 92),Z2804,Z3965⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R (R Z3236 u59 59) u64 64),Z4064⟩⟩,⟨⟨(R u71 Z327 71),(R u120 Z1217 120),Z2370,Z3579⟩,⟨Z599,Z1549,(R u122 Z2584 122),Z3866⟩,⟨Z774,(R u100 Z1749 100),(R u120 Z2888 120),Z4004⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R u57 Z2076 57),(R u120 Z3305 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1080,Z2214,Z3385⟩,⟨(R u65 Z418 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3675⟩,⟨Z665,Z1583,(R u37 Z2703 37),Z3903⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),(R u122 (R u121 Z2978 121) 122),Z4028⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u37 Z2294 37),Z3458⟩,⟨(R u76 Z477 76),(R (R Z1392 u92 92) u123 123),(R u44 Z2448 44),Z3764⟩,⟨Z702,Z1603,(R Z2776 u56 56),Z3927⟩,⟨(R u84 Z891 84),(R u37 Z1913 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4049⟩⟩,⟨⟨Z292,(R u71 Z1172 71),Z2351,Z3551⟩,⟨(R u76 Z526 76),Z1534,Z2541,Z3830⟩,⟨(R u71 Z740 71),(R Z1657 u92 92),(R Z2830 u56 56),Z3971⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1999 71) 101),(R (R Z3258 u123 123) u125 125),Z4069⟩⟩,⟨⟨Z334,(R u120 Z1223 120),Z2374,Z3596⟩,⟨(R Z625 u5 5),Z1554,Z2595,Z3875⟩,⟨Z787,(R u100 Z1753 100),(R u120 Z2895 120),Z4009⟩,⟨Z1023,(R u44 Z2119 44),Z3317,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3412⟩,⟨Z446,(R u122 Z1332 122),Z2418,Z3726⟩,⟨(R Z678 u30 30),Z1588,(R u37 Z2716 37),Z3907⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2982 121) 122),Z4034⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4160,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u7 Z1139 7),(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨(R u76 Z481 76),Z1487,Z2464,Z3780⟩,⟨(R u7 Z707 7),Z1614,Z2788,Z3935⟩,⟨(R u84 Z901 84),(R u101 Z1934 101),(R u122 Z3201 122),Z4054⟩⟩,⟨⟨(R Z298 u69 69),Z1182,Z2359,Z3568⟩,⟨Z545,Z1538,Z2548,Z3841⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u120 Z2837 120),Z3975⟩,⟨(R u84 Z950 84),(R u120 Z2051 120),(R (R Z3263 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R u71 Z362 71),(R u120 (R u84 Z1227 84) 120),Z2378,Z3616⟩,⟨Z632,Z1558,(R Z2615 u59 59),Z3879⟩,⟨(R u76 Z795 76),Z1765,(R u120 (R Z2907 u116 116) 120),Z4015⟩,⟨Z1051,(R u44 Z2132 44),Z3323,Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,Z1120,(R u60 (R u44 Z2229 44) 60),Z3425⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),Z2427,Z3746⟩,⟨Z687,Z1592,(R (R Z2748 u113 113) u125 125),Z3911⟩,⟨Z869,(R u101 Z1892 101),(R u57 Z3111 57),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),Z2339,Z3506⟩,⟨Z491,(R (R Z1498 u89 89) u125 125),Z2477,Z3795⟩,⟨(R u7 Z716 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2793 120),Z3961⟩,⟨(R u84 Z905 84),(R u101 Z1939 101),Z3211,Z4058⟩⟩,⟨⟨(R u7 Z316 7),(R u84 Z1209 84),Z2366,Z3574⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1542,(R Z2562 u58 58),Z3860⟩,⟨Z758,Z1712,Z2845,Z4000⟩,⟨Z969,(R u120 (R u100 Z2056 100) 120),(R u120 Z3298 120),Z4083⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z1244 57),Z2382,Z3635⟩,⟨Z641,Z1563,Z2639,Z3883⟩,⟨Z799,(R u100 Z1845 100),(R u120 (R Z2911 u116 116) 120),Z4019⟩,⟨Z1060,(R u122 Z2162 122),Z3328,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4122,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2183,Z3341⟩,⟨(R u1 Z396 1),Z1288,Z2404,Z3666⟩,⟨Z652,Z1580,(R u60 Z2649 60),Z3898⟩,⟨Z804,(R (R (R u100 (R Z1869 u68 68) 100) u108 108) u116 116),(R u57 Z2928 57),Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,(R u37 Z2281 37),Z3449⟩,⟨(R u76 Z470 76),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u44 Z2436 44),Z3759⟩,⟨Z698,Z1600,Z2771,Z3924⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z3158,Z4044⟩⟩,⟨⟨Z287,(R u71 Z1167 71),Z2347,Z3547⟩,⟨(R u76 Z522 76),Z1530,(R Z2486 u108 108),Z3823⟩,⟨(R u71 Z733 71),(R Z1654 u92 92),Z2806,Z3966⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z3246,Z4065⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1219 84),Z2371,Z3589⟩,⟨Z605,Z1551,Z2586,Z3868⟩,⟨Z778,(R u100 Z1750 100),(R u120 Z2889 120),Z4006⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R u57 Z2080 57),Z3306,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1083,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3386⟩,⟨(R u65 Z424 65),(R (R Z1312 u28 28) u58 58),Z2412,Z3710⟩,⟨(R Z675 u30 30),Z1584,(R u37 Z2710 37),Z3904⟩,⟨(R u1 Z817 1),(R u37 Z1880 37),(R u122 (R u121 Z2979 121) 122),Z4029⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4153,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1132 7),(R u101 Z2304 101),Z3469⟩,⟨(R u76 Z478 76),Z1447,(R u44 Z2453 44),Z3775⟩,⟨Z703,Z1604,(R u120 Z2780 120),Z3928⟩,⟨(R u84 Z892 84),Z1931,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4050⟩⟩,⟨⟨Z293,(R u71 Z1174 71),Z2354,Z3563⟩,⟨(R u76 Z529 76),Z1535,Z2542,Z3833⟩,⟨(R u71 Z742 71),(R Z1658 u92 92),(R u120 Z2833 120),Z3972⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z2000 71) 101),(R (R Z3259 u123 123) u125 125),Z4070⟩⟩,⟨⟨(R u7 Z337 7),(R u120 Z1224 120),Z2375,Z3613⟩,⟨Z626,Z1555,Z2598,Z3876⟩,⟨(R u76 Z790 76),(R u100 Z1754 100),(R u120 Z2900 120),Z4010⟩,⟨Z1032,(R u44 Z2121 44),Z3319,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1108,(R (R Z2221 u108 108) u123 123),Z3415⟩,⟨Z450,(R (R Z1335 u89 89) u92 92),Z2420,Z3727⟩,⟨Z680,Z1589,(R u101 Z2729 101),Z3908⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1141 7),Z2329,Z3500⟩,⟨(R u76 Z482 76),(R (R Z1495 u89 89) u125 125),Z2465,Z3783⟩,⟨(R u7 Z710 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2790 120),Z3936⟩,⟨(R u84 Z902 84),(R u101 Z1936 101),(R u122 Z3202 122),Z4055⟩⟩,⟨⟨(R u7 Z306 7),Z1184,Z2361,Z3569⟩,⟨(R u76 Z573 76),Z1539,Z2553,Z3854⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),Z3978⟩,⟨(R u84 Z952 84),Z2052,(R u120 Z3292 120),Z4074⟩⟩,⟨⟨(R u71 Z364 71),(R u120 Z1228 120),Z2379,Z3619⟩,⟨Z635,Z1559,(R Z2616 u59 59),Z3880⟩,⟨(R u76 Z796 76),(R Z1787 u36 36),(R u120 (R Z2908 u116 116) 120),Z4016⟩,⟨Z1053,(R Z2142 u58 58),Z3324,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4141,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1121,(R u60 (R u44 Z2235 44) 60),Z3427⟩,⟨Z460,(R (R Z1365 u28 28) u59 59),Z2430,Z3752⟩,⟨Z688,Z1594,Z2753,Z3919⟩,⟨Z871,(R u101 Z1895 101),(R u57 Z3112 57),Z4040⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1149 7),Z2341,Z3519⟩,⟨Z493,(R (R Z1499 u89 89) u125 125),(R Z2482 u108 108),Z3816⟩,⟨(R u7 Z720 7),Z1634,(R u120 Z2794 120),Z3962⟩,⟨(R u84 Z906 84),(R u101 Z1940 101),(R (R Z3232 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1212 120),Z2367,Z3575⟩,⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z1543,(R Z2563 u58 58),Z3861⟩,⟨Z761,Z1729,Z2850,Z4001⟩,⟨(R u84 Z997 84),(R u120 Z2057 120),(R u120 Z3299 120),Z4085⟩⟩,⟨⟨(R Z386 u68 68),(R u57 Z1245 57),Z2388,Z3641⟩,⟨Z644,Z1566,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3884⟩,⟨Z800,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z2923 57),Z4020⟩,⟨Z1064,(R (R Z2165 u105 105) u108 108),Z3331,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2185,Z3382⟩,⟨(R u1 Z398 1),Z1296,Z2408,Z3668⟩,⟨Z653,Z1581,(R (R (R Z2670 u20 20) u36 36) u56 56),Z3901⟩,⟨Z808,(R (R (R u100 (R Z1870 u68 68) 100) u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4026⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1127,(R u37 Z2285 37),Z3452⟩,⟨Z472,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2439,Z3762⟩,⟨Z699,Z1601,Z2772,Z3925⟩,⟨Z884,(R u37 Z1910 37),Z3166,Z4045⟩⟩,⟨⟨Z289,(R u71 Z1169 71),Z2348,Z3548⟩,⟨(R u76 Z523 76),Z1531,(R Z2487 u108 108),Z3824⟩,⟨(R u71 Z736 71),(R Z1655 u92 92),Z2824,Z3967⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1988 71) 101),Z3247,Z4066⟩⟩,⟨⟨(R u71 Z331 71),(R u84 Z1220 84),Z2372,Z3591⟩,⟨Z609,Z1552,(R (R Z2590 u113 113) u116 116),Z3873⟩,⟨(R Z780 u12 12),(R u100 Z1751 100),(R u120 Z2893 120),Z4007⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z2117,(R u120 Z3310 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1088,(R (R Z2218 u105 105) u108 108),Z3388⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1313 u30 30) u58 58),Z2414,Z3713⟩,⟨(R Z676 u30 30),Z1585,(R u37 Z2712 37),Z3905⟩,⟨(R u1 Z823 1),(R u37 Z1882 37),(R u122 (R u121 Z2980 121) 122),Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1135 7),(R u101 Z2311 101),Z3472⟩,⟨(R u76 Z479 76),(R Z1469 u30 30),(R Z2459 u64 64),Z3776⟩,⟨Z704,Z1605,(R u120 Z2781 120),Z3929⟩,⟨(R u84 Z894 84),(R u101 Z1932 101),(R (R Z3183 u30 30) u58 58),Z4051⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1175 71),Z2356,Z3564⟩,⟨Z531,Z1536,Z2545,Z3835⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),Z3973⟩,⟨(R u84 Z947 84),Z2011,(R (R Z3260 u123 123) u125 125),Z4071⟩⟩,⟨⟨(R u7 Z342 7),(R u84 Z1225 84),Z2376,Z3614⟩,⟨Z628,Z1556,Z2601,Z3877⟩,⟨(R u76 Z791 76),Z1756,(R u120 Z2901 120),Z4011⟩,⟨(R Z1046 u5 5),(R u44 Z2128 44),Z3321,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4138,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R (R Z2222 u105 105) u123 123),Z3422⟩,⟨Z457,Z1341,Z2421,Z3732⟩,⟨Z682,Z1590,(R u101 Z2736 101),Z3909⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1890 101),(R u57 Z3106 57),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4167,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),Z2332,Z3501⟩,⟨Z483,(R (R Z1496 u89 89) u125 125),Z2471,Z3784⟩,⟨(R u7 Z713 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2791 120),Z3937⟩,⟨(R u84 Z903 84),(R u101 Z1937 101),Z3204,Z4056⟩⟩,⟨⟨(R u7 Z314 7),Z1196,Z2362,Z3570⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1540,Z2554,Z3858⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z3979⟩,⟨Z958,(R u120 (R u100 Z2054 100) 120),Z3293,Z4077⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z1239 57),Z2380,Z3620⟩,⟨Z637,Z1560,(R Z2618 u59 59),Z3881⟩,⟨(R u76 Z797 76),(R u100 Z1799 100),(R u120 Z2909 120),Z4017⟩,⟨Z1054,(R u122 Z2160 122),Z3325,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1123,(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3443⟩,⟨(R Z462 u12 12),(R (R Z1366 u28 28) u59 59),Z2432,Z3754⟩,⟨Z694,Z1595,Z2758,Z3921⟩,⟨Z873,(R u101 Z1898 101),(R u57 Z3116 57),Z4041⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1161 71),Z2343,Z3521⟩,⟨Z512,Z1527,(R Z2483 u108 108),Z3820⟩,⟨(R u7 Z722 7),Z1641,(R u120 Z2795 120),Z3963⟩,⟨Z907,(R u101 Z1941 101),(R (R Z3233 u59 59) u64 64),Z4060⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1213 84),Z2368,Z3577⟩,⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z1546,(R Z2565 u58 58),Z3863⟩,⟨Z768,(R Z1734 u36 36),Z2858,Z4002⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u57 Z2067 57),Z3300,Z4086⟩⟩,⟨⟨Z387,(R u57 Z1248 57),Z2392,Z3645⟩,⟨(R Z646 u69 69),Z1568,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3885⟩,⟨(R u76 Z801 76),(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u57 Z2924 57),Z4021⟩,⟨Z1067,Z2170,Z3333,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
