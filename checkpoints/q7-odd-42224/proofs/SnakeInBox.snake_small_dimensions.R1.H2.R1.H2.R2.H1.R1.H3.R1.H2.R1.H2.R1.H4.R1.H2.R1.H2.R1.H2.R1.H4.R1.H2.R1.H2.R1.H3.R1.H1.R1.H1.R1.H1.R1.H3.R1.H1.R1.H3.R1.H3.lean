import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 57349) (lf 15503794375) (lf 2072701) (lf 14227767363)) (node (lf 153933305774088) (lf 51132995624981) (lf 3227943) (lf 153933305774088)) (node (lf 15503581351) (lf 17114587355) (lf 3359083) (lf 15503581351)) (node (lf 12416491669) (lf 7584194605) (lf 10469629980) (lf 12416491669))) (node (node (lf 7231862348606289805445) (lf 876623) (lf 141304358887615) (lf 131954818023496)) (node (lf 88521223348365) (lf 1777863) (lf 3408193) (lf 88521223348365)) (node (lf 102816082665643) (lf 811043) (lf 3219847) (lf 102816082665643)) (node (lf 12752216218) (lf 69826572574827) (lf 13892911144) (lf 12752216218))) (node (node (lf 95118293082253) (lf 15906480325) (lf 141303956250849) (lf 123159530176596)) (node (lf 53330676293657) (lf 6376104027) (lf 3244363) (lf 53330676293657)) (node (lf 1062944631225090188) (lf 131407277777123) (lf 11274616839) (lf 1062944631225090188)) (node (lf 69823350956079) (lf 1657386792662171728) (lf 126455380754476) (lf 69823350956079))) (node (node (lf 10805715081) (lf 53331750395921) (lf 3178765) (lf 138554572243056)) (node (lf 95119098552483) (lf 121510733455517) (lf 3440993) (lf 95119098552483)) (node (lf 62125695672361) (lf 7449976939) (lf 647192) (lf 62125695672361)) (node (lf 1614019) (lf 1007699) (lf 138550948364346) (lf 1614019)))) (node (node (node (lf 1597573) (lf 1477224663142154308) (lf 17181941980) (lf 16107044931)) (node (lf 10404224882845128286226) (lf 1531274456545771540) (lf 3457321) (lf 10404224882845128286226)) (node (lf 26940786647049) (lf 53332689952801) (lf 3342703) (lf 26940786647049)) (node (lf 1343636) (lf 7315497005) (lf 126454307012636) (lf 1343636))) (node (node (lf 1122313) (lf 1794255) (lf 140754602934462) (lf 14227767375)) (node (lf 990879889489035404) (lf 122060287918278) (lf 3522881) (lf 990879889489035404)) (node (lf 102816082649251) (lf 15772442787) (lf 3473789) (lf 102816082649251)) (node (lf 8389140539) (lf 69826438324271) (lf 131952670539816) (lf 8389140539))) (node (node (lf 647215) (lf 663631) (lf 1157563659344281824) (lf 138552693194836)) (node (lf 15033704592) (lf 14967070875) (lf 3211601) (lf 15033704592)) (node (lf 7449468967) (lf 1071984270166769830) (lf 14227767303) (lf 7449468967)) (node (lf 11732696719070832476190) (lf 132507192107241) (lf 139649520484396) (lf 11732696719070832476190))) (node (node (lf 1220629) (lf 62128917192721) (lf 3244303) (lf 139654889193596)) (node (lf 11342749829) (lf 139103322218701) (lf 3539297) (lf 11342749829)) (node (lf 62126769446929) (lf 15906726115) (lf 15435874328) (lf 62126769446929)) (node (lf 1613893) (lf 1851602) (lf 647232) (lf 1613893)))) (node (node (node (lf 10000343173) (lf 8560262142083443769540) (lf 69827243532351) (lf 16912449603)) (node (lf 14631256219) (lf 121510330785941) (lf 3391789) (lf 14631256219)) (node (lf 1333091880732491784) (lf 1585320401323032608) (lf 3457393) (lf 1333091880732491784)) (node (lf 1564839) (lf 139104396091597) (lf 139648446742556) (lf 1564839))) (node (node (lf 40134926016521) (lf 1679437) (lf 141304359002353) (lf 16107044943)) (node (lf 35736342749209) (lf 15101272265) (lf 3227975) (lf 35736342749209)) (node (lf 3288703013) (lf 195720318304292) (lf 3383707) (lf 3288703013)) (node (lf 8389140525) (lf 140203907735787) (lf 102266124582956) (lf 8389140525))) (node (node (lf 1695919) (lf 1712335) (lf 3326211) (lf 16644833376)) (node (lf 15235063971) (lf 53332555817045) (lf 3473749) (lf 15235063971)) (node (lf 11745452199) (lf 136904835915977) (lf 10469212184) (lf 11745452199)) (node (lf 4362592305) (lf 8892402629997261095088) (lf 109963645616186) (lf 4362592305))) (node (node (lf 46730922074117) (lf 132505178546321) (lf 3408153) (lf 46730922074117)) (node (lf 56627600613411) (lf 139103053717661) (lf 3457381) (lf 56627600613411)) (node (lf 132503030849705) (lf 15772442795) (lf 17046683672) (lf 132503030849705)) (node (lf 5704884293) (lf 140754200363224) (lf 15435874368) (lf 5704884293)))) (node (node (node (lf 13221601413) (lf 647245) (lf 14093884496544902529086) (lf 13893173320)) (node (lf 85837127537679366701088780) (lf 990909030104334484) (lf 3326269) (lf 85837127537679366701088780)) (node (lf 1400875) (lf 9445746397716005126304) (lf 3473779) (lf 1400875)) (node (lf 16711622825) (lf 1080994218401956012) (lf 11274838056) (lf 16711622825))) (node (node (lf 110510650499205) (lf 5436448781) (lf 141304358904033) (lf 16912449615)) (node (lf 53328528777241) (lf 136904298930389) (lf 3457353) (lf 53328528777241)) (node (lf 130304007577765) (lf 1892455) (lf 3506559) (lf 130304007577765)) (node (lf 1564735) (lf 9372026984762365821102) (lf 109962706092076) (lf 1564735))) (node (node (lf 2214731785) (lf 1712209) (lf 3514795) (lf 16644882534)) (node (lf 1351717) (lf 53332555767837) (lf 3391835) (lf 1351717)) (node (lf 1450033) (lf 136904835670185) (lf 524312) (lf 1450033)) (node (lf 1597507) (lf 1007735) (lf 123157785346106) (lf 1597507))) (node (node (lf 14295408773) (lf 1745107) (lf 3522841) (lf 14295408773)) (node (lf 11342766243) (lf 69825498701915) (lf 3408231) (lf 11342766243)) (node (lf 132503030800529) (lf 8389501035) (lf 10469507100) (lf 132503030800529)) (node (lf 918844288368394372) (lf 8523849851) (lf 17046683712) (lf 918844288368394372))))) (node (node (node (node (lf 155655) (lf 1035941177416278210) (lf 1711436586065690716) (lf 14228676692)) (node (lf 153933775577096) (lf 46734814781461) (lf 3326247) (lf 153933775577096)) (node (lf 1035923583082487970) (lf 1144037465621479630) (lf 3211631) (lf 1035923583082487970)) (node (lf 1507492) (lf 68727060930637) (lf 13892812828) (lf 1507492))) (node (node (lf 73735) (lf 12175328519692063703106) (lf 141304358756543) (lf 16644636744)) (node (lf 121506572181645) (lf 1827027) (lf 3440961) (lf 121506572181645)) (node (lf 102815948431523) (lf 7181492323) (lf 3391869) (lf 102815948431523)) (node (lf 12550750362) (lf 69826572574823) (lf 116559507521576) (lf 12550750362))) (node (node (lf 95118293049477) (lf 13758931085) (lf 1157564759124410592) (lf 126458065109076)) (node (lf 53330676293649) (lf 104576584825608357357961242) (lf 3293515) (lf 53330676293649)) (node (lf 1062946280693858444) (lf 131407143526599) (lf 11543085063) (lf 1062946280693858444)) (node (lf 69823350956063) (lf 1657386792662171696) (lf 131952938975276) (lf 69823350956063))) (node (node (lf 11879587985) (lf 62128917192777) (lf 3326221) (lf 139654083887216)) (node (lf 11342749859) (lf 139103053766813) (lf 3473761) (lf 11342749859)) (node (lf 62126769446957) (lf 7449960547) (lf 1695768) (lf 62126769446957)) (node (lf 1630403) (lf 811091) (lf 139650460008506) (lf 1630403)))) (node (node (node (lf 1597603) (lf 1477220814650114056) (lf 16980476124) (lf 16107724912)) (node (lf 120409073885339) (lf 1531270608053633044) (lf 3506473) (lf 120409073885339)) (node (lf 10920688686960707141640) (lf 1585320401457348688) (lf 3375473) (lf 10920688686960707141640)) (node (lf 12349374612) (lf 139104396091627) (lf 131951865233436) (lf 12349374612))) (node (node (lf 22541666164741) (lf 1925327) (lf 1153061708313116862) (lf 14228774996)) (node (lf 4228128799) (lf 15101272277) (lf 3547567) (lf 4228128799)) (node (lf 129205167055019) (lf 1053968771877191842) (lf 3506557) (lf 129205167055019)) (node (lf 3959791645) (lf 69826438291503) (lf 16644374568) (lf 3959791645))) (node (node (lf 9961593105864873607174) (lf 647239) (lf 3195139) (lf 139652204838996)) (node (lf 3422871587) (lf 14698569883) (lf 3342673) (lf 3422871587)) (node (lf 7449600047) (lf 1071983720075411622) (lf 16107044871) (lf 7449600047)) (node (lf 12819325103) (lf 141303419363505) (lf 12482773050) (lf 12819325103))) (node (node (lf 46730922074131) (lf 101553310987325458780586000) (lf 3260687) (lf 46730922074131)) (node (lf 11611185285) (lf 139103322218653) (lf 3375461) (lf 11611185285)) (node (lf 91882494582086001678942224) (lf 15906726059) (lf 16107044888) (lf 91882494582086001678942224)) (node (lf 46734412161093) (lf 8523800679) (lf 1695808) (lf 46734412161093)))) (node (node (node (lf 11074084997) (lf 7969930299079227113608) (lf 69826975096895) (lf 16913031292)) (node (lf 1286173) (lf 990910679573217476) (lf 3440941) (lf 1286173)) (node (lf 6789194545579406164104) (lf 123709622460577) (lf 3482023) (lf 6789194545579406164104)) (node (lf 12752191654) (lf 139104396091565) (lf 94569274638376) (lf 12752191654))) (node (node (lf 40134926082057) (lf 5436448837) (lf 141304359002337) (lf 16107823216)) (node (lf 53330676293663) (lf 16711950553) (lf 3342663) (lf 53330676293663)) (node (lf 90673421184014633310388236) (lf 195719646969892) (lf 3408255) (lf 90673421184014633310388236)) (node (lf 8389140509) (lf 140203907735783) (lf 11543248940) (lf 8389140509))) (node (node (lf 13825851536) (lf 1695943) (lf 3350935) (lf 138553498501216)) (node (lf 11476983971) (lf 68725718605909) (lf 3490133) (lf 11476983971)) (node (lf 16040452267) (lf 136904835915945) (lf 11274616856) (lf 16040452267)) (node (lf 4362592289) (lf 9445818464107209818288) (lf 12482895930) (lf 4362592289))) (node (node (lf 10537312389) (lf 1728595) (lf 3424537) (lf 10537312389)) (node (lf 56628003282983) (lf 139103053652125) (lf 3506533) (lf 56628003282983)) (node (lf 97318390276241) (lf 1071986469458690218) (lf 92369446043676) (lf 97318390276241)) (node (lf 5704818693) (lf 140754200363192) (lf 16107044928) (lf 5704818693)))) (node (node (node (lf 11074183301) (lf 630851) (lf 14093884496544902398014) (lf 116561655005256)) (node (lf 88521223397525) (lf 1777875) (lf 3277119) (lf 88521223397525)) (node (lf 25841543503907) (lf 1859683) (lf 3252619) (lf 25841543503907)) (node (lf 16711622825) (lf 1135037413930401964) (lf 13087604776) (lf 16711622825))) (node (node (lf 92368641532036) (lf 7315497029) (lf 141304224751857) (lf 16913129596)) (node (lf 53330676293661) (lf 136903762026697) (lf 3490121) (lf 53330676293661)) (node (lf 130303739076749) (lf 13208400242012121219142) (lf 3539327) (lf 130303739076749)) (node (lf 35738356244527) (lf 9372026984762097385646) (lf 13892943916) (lf 35738356244527))) (node (node (lf 3288473609) (lf 53331750395977) (lf 3547567) (lf 138553901154406)) (node (lf 2751766563) (lf 68725718556749) (lf 3318163) (lf 2751766563)) (node (lf 35737416622121) (lf 1080992019110232232) (lf 548888) (lf 35737416622121)) (node (lf 565315) (lf 974947) (lf 126456320278586) (lf 565315))) (node (node (lf 116558702747780) (lf 14698586323) (lf 3195163) (lf 116558702747780)) (node (lf 11745435815) (lf 69825498701855) (lf 3424615) (lf 11745435815)) (node (lf 797232803100295312) (lf 7315742765) (lf 10469531676) (lf 797232803100295312)) (node (lf 1630279) (lf 8523833451) (lf 13423370312) (lf 1630279))))) (node (node (node (node (lf 286727) (lf 1646665) (lf 140754468831452) (lf 15033983072)) (node (lf 1261025489527668744) (lf 51132995510293) (lf 3408169) (lf 1261025489527668744)) (node (lf 1384489) (lf 1843297) (lf 3285391) (lf 1384489)) (node (lf 1507476) (lf 8389501005) (lf 116558702215196) (lf 1507476))) (node (node (lf 319495) (lf 1695949) (lf 140754603065566) (lf 138551887888456)) (node (lf 720662262378037388) (lf 1728711) (lf 3473729) (lf 720662262378037388)) (node (lf 129204227498147) (lf 15772475619) (lf 3416479) (lf 129204227498147)) (node (lf 4362559533) (lf 69826572574767) (lf 123156577386536) (lf 4362559533))) (node (node (lf 647185) (lf 15906611405) (lf 1157564759124345056) (lf 131955623329876)) (node (lf 123705863938193) (lf 14967087323) (lf 3342667) (lf 123705863938193)) (node (lf 7449485359) (lf 1071984270166999238) (lf 12482723847) (lf 7449485359)) (node (lf 69823216705583) (lf 1657386792661942320) (lf 16644407340) (lf 69823216705583))) (node (node (lf 14027071633) (lf 53331750363153) (lf 3162383) (lf 16913465468)) (node (lf 11611185315) (lf 139103322218709) (lf 3490145) (lf 11611185315)) (node (lf 35737416572945) (lf 109412288176133265261609002) (lf 14227767320) (lf 35737416572945)) (node (lf 1728707) (lf 13651140118577370775602) (lf 1597504) (lf 1728707)))) (node (node (node (lf 13020446852) (lf 1477224663142154248) (lf 140754468831452) (lf 2031683)) (node (lf 12483526811) (lf 1531274456545656852) (lf 3522857) (lf 12483526811)) (node (lf 1333091880732508196) (lf 1585320401457348640) (lf 3408241) (lf 1333091880732508196)) (node (lf 12819308711) (lf 132507057873069) (lf 16644276252) (lf 12819308711))) (node (node (lf 22541666230281) (lf 1925315) (lf 140203706269886) (lf 15034081376)) (node (lf 6375858207) (lf 14564368585) (lf 3162439) (lf 6375858207)) (node (lf 1053937981860438178) (lf 7315431461) (lf 3539325) (lf 1053937981860438178)) (node (lf 8389091373) (lf 110620845065368920025317422) (lf 138549740404776) (lf 8389091373))) (node (node (lf 1433745) (lf 778319) (lf 3227907) (lf 126458870415456)) (node (lf 11208532131) (lf 999920078253867162) (lf 3391829) (lf 11208532131)) (node (lf 12819243183) (lf 136905372803303) (lf 2031623) (lf 12819243183)) (node (lf 17114325179) (lf 141303419347177) (lf 12482797626) (lf 17114325179))) (node (node (lf 15944596496389) (lf 101553901283135817486237712) (lf 3326223) (lf 15944596496389)) (node (lf 774711505958748292) (lf 139103053717709) (lf 3391845) (lf 774711505958748292)) (node (lf 97318524526761) (lf 16040943843) (lf 2031640) (lf 97318524526761)) (node (lf 5167980613) (lf 141303956185305) (lf 14227767360) (lf 5167980613)))) (node (node (node (lf 10000375941) (lf 8560226109437932765320) (lf 69826438225983) (lf 17047249022)) (node (lf 2214830101) (lf 990910679573217428) (lf 3178801) (lf 2214830101)) (node (lf 8560118009301034123400) (lf 9445746397716005191888) (lf 3506545) (lf 8560118009301034123400)) (node (lf 1515689) (lf 132507057627309) (lf 102265856147496) (lf 1515689))) (node (node (lf 79791760605864921497911300) (lf 6241787981) (lf 141304358969585) (lf 2031695)) (node (lf 18143888220177) (lf 16711885001) (lf 3408201) (lf 18143888220177)) (node (lf 130303739125925) (lf 1603340847549022244) (lf 3441023) (lf 130303739125925)) (node (lf 8388976669) (lf 132507192058031) (lf 11543273516) (lf 8388976669))) (node (node (lf 1187857) (lf 1827023) (lf 3449251) (lf 139653010145376)) (node (lf 15235113123) (lf 53332555767885) (lf 3539285) (lf 15235113123)) (node (lf 16040452263) (lf 136905372803273) (lf 11543085080) (lf 16040452263)) (node (lf 35738356162593) (lf 9445818464106941382832) (lf 13893058618) (lf 35738356162593))) (node (node (lf 117108525670533) (lf 6107603027) (lf 3473689) (lf 117108525670533)) (node (lf 10846892702916925472774) (lf 8265136760400524181660) (lf 3539301) (lf 10846892702916925472774)) (node (lf 132503030833321) (lf 1941613) (lf 94568469331996) (lf 132503030833321)) (node (lf 112713432342661) (lf 140754200232120) (lf 2031680) (lf 112713432342661)))) (node (node (node (lf 13221666949) (lf 876621) (lf 14093884496544365527102) (lf 123158724870216)) (node (lf 121506840682651) (lf 14967054535) (lf 3350935) (lf 121506840682651)) (node (lf 10994520702001000833058) (lf 843875) (lf 3449251) (lf 10994520702001000833058)) (node (lf 1531963) (lf 1957999) (lf 109962437656616) (lf 1531963))) (node (node (lf 9887797112474236461060) (lf 15906513101) (lf 141304224751841) (lf 17046683727)) (node (lf 35736342700049) (lf 136904298930377) (lf 3539273) (lf 35736342700049)) (node (lf 792728653582860428) (lf 13208400242012121219110) (lf 196615) (lf 792728653582860428)) (node (lf 35738356244511) (lf 1974385) (lf 116559775957036) (lf 35738356244511))) (node (node (lf 5435957257) (lf 62127843418185) (lf 3178761) (lf 139653412798566)) (node (lf 3020234789) (lf 139103322218715) (lf 3375457) (lf 3020234789)) (node (lf 62126769446959) (lf 1117020816129196200) (lf 1597464) (lf 62126769446959)) (node (lf 581699) (lf 974931) (lf 131953878499386) (lf 581699))) (node (node (lf 18143619751945) (lf 1794259) (lf 3391773) (lf 18143619751945)) (node (lf 15503532199) (lf 15101321435) (lf 3457383) (lf 15503532199)) (node (lf 1080961229026328744) (lf 8389533805) (lf 13087506460) (lf 1080961229026328744)) (node (lf 12027628456416746422278) (lf 8523833435) (lf 1597519) (lf 12027628456416746422278))))) (node (node (node (node (lf 9518817198302440767492) (lf 44535120437257) (lf 17181941996) (lf 15436636262)) (node (lf 1269787) (lf 1531274456545771588) (lf 3424553) (lf 1269787)) (node (lf 22542605918217) (lf 53332690051105) (lf 3309935) (lf 22542605918217)) (node (lf 12349374612) (lf 8389500973) (lf 123155772080156) (lf 12349374612))) (node (node (lf 581639) (lf 1794253) (lf 140754603065534) (lf 139651399532616)) (node (lf 990879889489084556) (lf 1827015) (lf 3506497) (lf 990879889489084556)) (node (lf 129205167038635) (lf 15504007331) (lf 3441021) (lf 129205167038635)) (node (lf 4362559517) (lf 69826438324327) (lf 126455112319016) (lf 4362559517))) (node (node (lf 647199) (lf 15906480269) (lf 1157564758855909600) (lf 16644735060)) (node (lf 15033704604) (lf 14832853147) (lf 3178833) (lf 15033704604)) (node (lf 4228243495) (lf 1044962122311188646) (lf 1597447) (lf 4228243495)) (node (lf 69823216705567) (lf 1657386792527724592) (lf 138550008840236) (lf 69823216705567))) (node (node (lf 7674638256168252833928) (lf 62127843385361) (lf 3211535) (lf 17047683198)) (node (lf 11611218085) (lf 123709890928797) (lf 3514795) (lf 11611218085)) (node (lf 62126769446953) (lf 16040960235) (lf 15033171992) (lf 62126769446953)) (node (lf 1859779) (lf 1859795) (lf 13422362688) (lf 1859779)))) (node (node (node (lf 4630585349) (lf 1477224663142137864) (lf 2089087) (lf 2031811)) (node (lf 14631010459) (lf 121510599237843) (lf 3195179) (lf 14631010459)) (node (lf 1333091880732508168) (lf 1585320401457250336) (lf 3441009) (lf 1333091880732508168)) (node (lf 1564857) (lf 139104127639725) (lf 138548935098396) (lf 1564857))) (node (node (lf 40133852274697) (lf 1053962173398220994) (lf 141304359002361) (lf 15436734566)) (node (lf 1318945) (lf 16711885013) (lf 3211591) (lf 1318945)) (node (lf 1417261) (lf 195720318304324) (lf 3359103) (lf 1417261)) (node (lf 4362444829) (lf 132507192090855) (lf 139649252048936) (lf 4362444829))) (node (node (lf 1695889) (lf 909391) (lf 3252619) (lf 131956428636256)) (node (lf 11476967587) (lf 1810525) (lf 3424597) (lf 11476967587)) (node (lf 16040468655) (lf 132506789404873) (lf 16912449543) (lf 16040468655)) (node (lf 139650796044462) (lf 9445818464107210014928) (lf 13087752250) (lf 139650796044462))) (node (node (lf 46731190542357) (lf 123709085524113) (lf 3375385) (lf 46731190542357)) (node (lf 1368103) (lf 121510330736797) (lf 3424613) (lf 1368103)) (node (lf 132503030849709) (lf 16040943787) (lf 16912449560) (lf 132503030849709)) (node (lf 5704851525) (lf 141303956185273) (lf 15033172032) (lf 5704851525)))) (node (node (node (lf 11074117765) (lf 8560262142083443769480) (lf 14093884496544902529118) (lf 13422420040)) (node (lf 6241361941) (lf 972894631594852500) (lf 3277117) (lf 6241361941)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 3539313) (lf 8560118009301034107016)) (node (lf 2039993) (lf 139104127393965) (lf 11274813480) (lf 2039993))) (node (node (lf 92918464454789) (lf 7315529805) (lf 141304358969569) (lf 2031823)) (node (lf 35736342732825) (lf 123709622493385) (lf 3424585) (lf 35736342732825)) (node (lf 130303739125901) (lf 195720318058532) (lf 3473791) (lf 130303739125901)) (node (lf 1423205655862673436) (lf 8855513644349823500462) (lf 13087637548) (lf 1423205655862673436))) (node (node (lf 5435957261) (lf 1958095) (lf 3482023) (lf 131956831289446)) (node (lf 1017906985415508131) (lf 68725987057749) (lf 3359067) (lf 1017906985415508131)) (node (lf 16040583343) (lf 136905372803241) (lf 12482723864) (lf 16040583343)) (node (lf 1441187619047604256) (lf 9445818463007429755056) (lf 116560715481146) (lf 1441187619047604256))) (node (node (lf 14295474325) (lf 5704933395) (lf 3490073) (lf 14295474325)) (node (lf 10847144907794593103878) (lf 1826911) (lf 3359079) (lf 10847144907794593103878)) (node (lf 132503030833297) (lf 7584194667) (lf 102265050841116) (lf 132503030833297)) (node (lf 117111478853765) (lf 136904768684216) (lf 16912449600) (lf 117111478853765)))) (node (node (node (lf 13221798021) (lf 745551) (lf 14093884494345342271550) (lf 126457259802696)) (node (lf 121506572230805) (lf 1827033) (lf 3375425) (lf 121506572230805)) (node (lf 96218878664867) (lf 876643) (lf 3187075) (lf 96218878664867)) (node (lf 12752216234) (lf 62129856929895) (lf 11274936360) (lf 12752216234))) (node (node (lf 9887797121270329483268) (lf 14832738501) (lf 141304224686305) (lf 17047347326)) (node (lf 53328528744465) (lf 1794139) (lf 3195211) (lf 53328528744465)) (node (lf 1062946280693907596) (lf 13208400238163494748198) (lf 10469212167) (lf 1062946280693907596)) (node (lf 69823350956091) (lf 62129856716849) (lf 123156845821996) (lf 69823350956091))) (node (node (lf 5436219409) (lf 62128917192781) (lf 3326217) (lf 16644964464)) (node (lf 2751766533) (lf 139103053766869) (lf 3408225) (lf 2751766533)) (node (lf 35737416605737) (lf 1925227) (lf 13422362648) (lf 35737416605737)) (node (lf 680003) (lf 1007715) (lf 16644522042) (lf 680003))) (node (node (lf 153933775577108) (lf 1744981) (lf 3522845) (lf 153933775577108)) (node (lf 15503515811) (lf 17114603743) (lf 3506535) (lf 15503515811)) (node (lf 1080961228892078224) (lf 7584194637) (lf 109961632350236) (lf 1080961228892078224)) (node (lf 12027736546106338197510) (lf 8523833403) (lf 1695939) (lf 12027736546106338197510))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17f22dbc0090b6d1d4e17c82fb0d511d4601680bf01091d3e01981108e9b1b1c05480430a35184e2dd85c307220024309474b84ee0a223a4c42f0bf11d1e00580090a3104ee3628745031602a409d840a8e8b01cc28d474387021bf2393c03302ce1c3237bc6c500191b6636285208cf3097c354460f896e139430746158182183a309c00b09cd0f9e1f382a88c1f00cc13186e90c17083c14283108c0f06942df85c30182059c0eb46058e0604422ffc0d90cf115f605c82d90afa1baa2fec00b0b9d17ee00585108bcb002c30145b78016146a2cdc43d0bdd15f613184730e4d15de1e384870a1d1576125846d03b9151e06e86f68a63058c1e345258a4a15d40d285768a4b069c0d785b089af0d341f8444f83b2135c227422f848a090414c41ff839a067a0f1c25303c5077612581dc83fb092c0fe41dd83ba07fa0fec1dd03f9002e005822e80130024117400d8c160032290c6050019147e309800c8a3b1574006451b8c1e003228cc5e50019144e303800c8a2315f400645018c2a003227ec59b0019139e2db800c89b717ec00644d98bfe003226bc5fd001912762a3800c83b3076400641e583ca00320f0c1e10019079e0f3800c800f12740034499893a1262241c49d0905118e24e846288bf127422f422389b6088a240c51b090112c628d84b0895b148436c444b8a42112a025c51f009512ae28f84ac891b12ac24644b78a3a12da232c52508c912ee27384ba8987144c28844b98a2613f2234c51309710d962988364858714c416143e58a320f921b2c50106c90b0e26b82c288cb136416142238986088a025c46500951146234804a800f11440034691832a1a4225fc24f097d054e12b815288bb008c22e40f7804a03da07ac02501e909b6124826c875b093c1d64035804600d20ffc02703fd07f601381fc84d7092413543bb839a10b21dbc257076d0c0e12a830283f307840fc43b984ae0ee2195c2570775080e0f3832a83c7078c101449b813e126a20fc255083d1d061d1873f863a0cf239ec201068911ae235804a8897112c00346bb80c61aea281c123033d12fe11183ad097e14842814505858a10a20bbc127033d05ce1d8842682db05b40b9805282df05dc0b7805285070a0c143446b8a0a11aa39dc2c703410a0e1f1828306651ce612b825306911cde0e6842881c30384091813c8e6b149c2014733864e0fa2398c19b0315131626282228e5f066c1fb472d87ee0fd41aa84448e570dd4205472984f20ab414a472789c20c421cfc39f0ced1c9616b82888e470f8414446ff83de1bfa390c2b307e9125624a804a89e313c419746bf880613c635f84f088e714742394479810a116e22d84788e3f0abc14a471d83320fd2233c4670095122603b818488af115c24447158e2a061238dc04b098e147c232471986b20ad41fb471781ce1c22337c6150cdd1c5600d807a8e270ad41fa44878a3a121a375c06f0dd511de34f831088b303bc23b810f08b2122a388c43b0d091c3e21e86548cff04440eb867f090d1c3613180c1041e075c33f84b68e17098c18844c18982088a384c19503051c1e26686ee8e0b122428984748e0713b4242470181b2060a37fc31d065d1be61a886f906611bf60f783368df7030403f46f9863a197237bc31d0deb0e0419846f386660f8c14546f1856a0fc2377c1ef05191bb606085708dd702e4374c0330109091e12380a881f303e40c946e789ce11da372c2630419126e163808e8393012c0e4846b0a0a126a17ec2fd04fa0aa20b8c17100a51b8e18e83308dc305a413483c682a70d9c1dc815702a6067a02cc05b00b2075a20fc2c906051076105805d04110f6618e83eb0679055620f83d90839053e0aa814f02291b7e29384cf8a3a133a36bc0530243048436b4493892604ca36ec3a307811b6e35b83c68db312fc11146d78396067a36ac42f08111b4e0d285e08da310cc367c2ff08511b3609181a28d970bc413c82948d5b0d541f844f78d5a13da364c42f07e11b1e07281888d8b03940c1447d8a4a11f2361c241047e1012360c3b3084d1afe28985288d7b13c428984d08d770534029421784a2094c10b447f88b611fa35cc3c7066e1ade28684ed8a4a13b235ac0e303051a761c9840688f7148423d44918a4a1242266c3110d3a1332247c521091d180e301800c89df147427745cf8b9e0032359c19707e91156251845508e601fa358c27d07d11abe34a84dc8d5b14c428546ab873e1aa6025822308ce148425f46a7832e1a9615783f48d470b9c14a46a185e2102234fc4a709cb139c272469d8a4a137a34dc5230a191a661e184170d1b1a54285452f8d1a14ba27dc51d09f51a5e16c80bb06191a56298852e8cdf19bc0c14693855e0fda348c0fd03260d1c1a4832502ae0ee2347c375080d1a36298849e8d1709e4154445d809600d4232851f08b912ce03b818888db12cc229c04b08a611b2344c0690309134e22c84d28d0b0d5c34245238a4a148a343c19707e51a160cd83f28d0714c427b468186ae0fca33fc51d0945113e003804b08961484233444d800e113c226467d8a2613c2254c45b095119ee29284cc8cf301a40c44677800e088c226851b098119d604581a2892b119428f84948ce7039c0c14671818a014a337c0e301d20032336c5d10bae19ae0f78286845b033c096822d0019) (q (ReplayFast.packedGroup 6 0xc740f981f1073e07f4257844b01b61e3a1cfc33f067603c41cf446d88da07f23cac79509a91f0e149829500db00740fc402b805601b4042437b86f61f0a3e4c26300660df43e481ef07be0cbc3bc820e8fb3065c39047d789860f1a3eac1b10b62060c07580e50b9d1f4e0cb81850ed603943df47d1832e16fc3b5818501ca1eda3e7c06f016e1ba23e6c58900e6144a3e2c2d70f8a100a3e5c197030d1f261be803303de1f22392c2d70806149c26784ef0e491f2616b82630806083c25b85268f6b065c3b5818500361ed2392c1970ed6061406c806906620f8c39247c78ed603ac072800c8f8b149c267828c8f870c7c30a47c1808202a23dfc0730c0505260a4814502191ef60a284be8f770c7c197432189820c84226453f8a7e15ec35447b9835217b21d4c3a908311ede2c380730a410e0e019820c85b70b6c1c184028f4f0c843d347b581ca14620efc77d03be1aa23d9c02b01be04423d8c02d01ee043a3c7c2bf0f1e0dfc25647af86fe0ddc19684c5000e09dc035828a8e371c6c13547ad8c76002c004851e8bcb18ac2f240b5805a02d404247ab87260e5c319800b001200323d4c16102ce16ca3d3c0db06611e96049807a8f4703340c947a180e614723cfc0eb00191e7607585208f370b4418647998046020a3cbc23504660a323cac45b00fd1e4e0f281e707d11e46124824d061d077e0ef81db051502fe01680bf01050b0e13a82d105f20b0a0dec3ff05f606f20e2c3ff038a0e9420c478f857e0cdc0f884ac8f17029c3c585aa8ee716843b9478d832e1c4a3c5c5950b2e1e260cb81a50ed606142c9801b0d8a13f23c3c37f09811dce004800b09f91d7e0df8772814f029c2f0875f0cc91e161aa86f08f071db41e2477b8566194a383c2630e0d1d7e37d85f68e9b0af43af46fb834a1aae3b585c701d61a66072851e84770614066801b0a3d029e11d80a68d1b08041a543bf861e0efc0aa42bf86ee0c7c19841c787420ddc1e141bd838e106a053c409014e17d20ddc3a30d31029e2ef80a70cbe1e041c9840a814f177c3c085df014e04ee0d3858c814f177c05386590c8e059c2b686370c6a1534306840b06ea0e3c1cb874d0b6e01a415f813b0cce10cc32880c10ef60c740de81bb0df611c423a84ed09860cbc1e186e103e21aaa09dc1bf07461dcc09bc68d0785029e09d863708160e3c1cb874d0b6e06043a2832701fe035c1f481370596029a3c0c1a50b8908ee11d87808bcb00242f247818aca175c2048197087a10bc21d85ed0c82192c32280c1037e059c0eb849f09461a5423984870ee6190c3b0861b006618223a3c5eb0e8d1dfe15985ee8bf700242fd477d80460202373c6e700fd1dee37c81d68eeb07040e184508dd701bc16c87750dd51de627684b48eeb11c433d86ee847708ec204475b891a116c30446f7862211e623c84e88deb0ad42e8461581ba0cc2304c11101b2061c03480808c0f0d9c1db459b818202dc2c3448b82ce030430a81d684771d6c21e842f0876122c2ee85f30cc606fc3038621032e1d8432b831d07d6193c0df83ff032e152c31886090ed6061406c80690036166c24f84a109461a5433d84ed08e6106c20c86f306621d441d383ab04761d4a303c64f0182065c3b5818500d2006c37486e7094e166e37b860689171d6c24585cb087a17642cd85db063a065c3b5818501b201a400d86fb0b9e11c436284ed0dea16c2307c263078a145c287851508b6183a2cdc5cb0bb203040cb81670ec2174430a81d70372064c3b5818501fe006c2e7448b8eb6122c2cd87750be11dde35b83c28eeb1d240cb876b030a036400d87750ee606e40c980cd0a311dd618e853309da1cac19842a986060aa23b6c4e50a291b6603782d90511166e3b881970ec2166c01985e68b37166c0cb87610bce098c0f7820f096a19ec276818500d21bca245c48b0eb514be0cb83f689171db40cb848b0a5e0ad41fb87710db11be625184730df51b66245852f032e059c21786d9037206fc0c980ef021a1214276872b0df11b660cb8167085e10f436c849f09461a5423987750ee61dbc32a47758ede1932245c77109151dce1ff875c8a5f059c217861f0c4e0fac1d183ff037e106429786d88edb1dc43b64615894e139425184b708e618523b8c0d90ed51db60b3842f087a122c3b683ef06a2187431380c1037e075c25184730edf061403486fa8edb1dbc3b6448b82ce10bc21e80330222122c22b86e70976139425286d9037e185432a46d9887610f430381d7034e03042c381970db201cc0c2476f832e1d823b6c1670c3a189c0cb80c1037e0fdc0eb84a3090e043407781930542073c0ab83488ed7065c0c1476989861d8a35cc1610702098c35c476783de0cca3b2c2d105aa13123b1c39d07851d6e2048557085e15642b883ff037e10ec21781970eb61c043b1475b8ab215ac0b38571032e0e8c3ae853709860f0c1c0875a8ec7065c344843d0ace065c217843b0ad21d842af856b04c615640b385710ac214f42ad81ef0ec614542798539078e0f14379833306c20dfc1d284d107b611a420d820f00621d4a3b1c1ef04c612ec26982090dde1bcc14581dd05a20b5427583dd095e1a5420c83a109591d8615a875f86a20fda3aec3eb074610623adc555030603943acc0eb0a391d5e25b850e8eab03441f445fd8012) (ReplayFast.packedGroup 6 0xa408e85e082bb0d541f8411d832e1a2a07ac409079a102a079c263061d00a60cb802880631d741ef833a805f0a841a340298c0a00c41f685fd0b9610ec21785e30bba176401787f10052098c37a40cb87f61f9a014c30f09d2138424684b700520e741d185db019603bc07e859502ce1dc408640cb869207ec15a85d104120abc0f785d680530c3c27484e30986116c26e8683078a05640b38595019600a404185568197045407780fd07b2176a017c031056a0abc2e885d703de174c2e685450bfa1764302843b0bba10bc2f18031056a174415785d70b96155c06083ed005e03cc13182f905f604743ea8595019611a433e84c3041e0f14014815902ba045c23380d90f1d032e1f58263018215142e685d3094a138c0dd831108a2119c16a8481095a0fec19180cb067a1a0c28581c6819711d407a80cb07ca0a0403f411d8ba617342a280f304c60bec08e84a509c60c4416a81bb0aba1d4c10484b70a1e071e1bb83c0837707040ae81d6823b11a42618209078a05742ae40f384c60bec1d183a5074215743a982d503d60c443738208805f098c0608169005e03cc1e2841503de1c32079c5170a1e145422d84b709ca182c04240318bfa172c302843b085e178c2ee85d90a8a17342e983f704ee00c42e8835106b2176c2ca831d07460fac0b3811d05f203cc13484f7078a07f43f784b106ee1e1a079c16707d60e8c18e81c103861dd407984b10d0607f428584f7038e19e208ec5cb0c0a10ec2ee842f0bfa0fdc01885d106b216540b385e306a2176c1f583a3063a09dc0e081c30bb215142e685d3023a0754160867907f60ddc0dd42c187d613ea0eac5fd0bb2172c302843b0bba04740b3842f0bc607040e185450b9a174c1e281d50a1a105c27683fb07fa1fac3b6411d84d20b02018c5cb0c0a10bc2f182770bfa176421d85dd07ee0c1c2ed83530b2a00c40b38263023a0c3c274848d0ee21d3c2ab411d8b96074c13b403182ce07040e185450b9a174c20884150fea142c28b850d0a1e123427684b7023a00c43b88110823b098c2338309091e0c7c1bd837706ca1e9c08e4307840a181421785e30b9609dc0e081b90bfa10ec2ee85d90baa15142e685d306720e8c1f581e306160bdc27f85d70aae064c3ea80ef0b2a03ec0298307063a07bc02a8753067a0ddc27c84ed0f750c2e1f583a304c607040e185450b9a174c0ea841707f60ff416083070d510b0606181690f060c3a0eac5390a6e1394261830f03aa0f1213bc605085e17f42e5843b07ee178c2ee85d90a8a17342e982770b2a0d4c1ac85db03c617441d183eb063a098c160816902ba0c1c33685390a6e139425c84c3067a0f04077837709761d4c0f481ef0616175c16786b784f20a4a336c3a30eba05541fd8752860f098c18e837f03da1b7435b832e8583174413183a3078a142c28b850d0d2a12a433d875d02aa075c1f082f7060e13fc33642778b96181421d85dd02ce10bc2fe83f70bc617642a285cd0ba61fec13b83a3074a0e842ed83510ba2098c3fe81d70946129425384b7098613941e38311061e0dfc16082fb0dca0c223fec5fd0bb21fc42e547e787fa1aa2184c7530aba07b4104427782ce178c2ec815504ee17443fa87e70a2d09de17d81670a8a174c10283510bb60fac18e8277078a142c28b8683095203cc06181d684ef059c134830904ee03ca3fdc1670a761f9e25487e68dcb130401884b103ba1b923f5c37f0d5112ee29985390a6e13b425d84c30666083c1e280d9005205640894681864a0fa227dc0f307fa13ec29a84168cf309a433c46058aae172c3f585dd032e0fcc3408355069a16542e885db063a00cc3fd8407030616c41ba80d902be181419847fb8fd61a742ee47f787c60cd23f5c7eb0b2a172c3fb816307de16c23fbc7f70ba21fac2ca819b0ff2176c2fe85d904c61fec1e2850d09da1a942eb868f0dfd1fee2e585fd0bb2155c06087eb0b2a066c3fb85d10ff2176c131839d0746178c21282f7061e138c261868f078d1fe61a983f289ef13dc1e2469f8d3e075a3fbc7eb0b2a1bc61ac86f08feb098c1e247f387020f0a3f8c0c10aad1fb633d82888fd71a3c2e585fd0bb21fb42ab87eb0de217423f6c5570b96059c2fe85d90fd617441a885db063a1fbc1e1839d0746178c21381b90fca1fb425047ef8a1a1fb6276877106611fae060816704c600cc1e385170fd3116c04147e78aae1f9606081d68fc30304019808289ef13dc19d476d8e020cc22fec76d0fc2172c2ea82e905d60b742fe838f0a491f8e27a848d0e9d1f8621e84068fbf10f439047dd8c220f0a38ac2d904c602ec38a43f1857a0fc23edc43b0d0d1f560b380c10916183c0dc839d0746178c21784268f9703643e5476d887a102238ac3110eda0f1a383c19703091b9e23484e28d7b059c3a7468b83521f5233bc3590e5d184626184a48a9f1ed42d944ff855e1a2a257c1ef0dde1af419b417982a2034c096417182f205c2236c1990e410fbe073876a817302e41f7827f01260e7e38a876a84ef075c25c84a481731f6405c40f3867a0cec079846c8173194c16c80b900de09dc2d6835706b21984383862484ef194c375862506aa19841a8865b017201bc13b87950db109de18e86390c22153c1ee827504ee1b9c27f84f3073e0ccc19780df01b60dfc1bb8676873f))) (q (q (ReplayFast.packedGroup 6 0x101c31d413d82f604f431d41f7801e11720e7c01f03f105ee0bd85ea812f025c317417b81da06c438b85ba81db03b42d0409781da168407e83530e71025604b8095061903b6076863681ef0fb407b40ed8bd61ddc2dd817b03ee10bc3bb81050456089401d83bd073201440cb876b030a006c07680cf019a064c0e781a30936102a0fbc7d90c5a00ec2f5816704a6095412b84ff0c561acc15a86190ac600cc24580c10372183c215863f082a03cc0cb875b09d105d60f7837d050e1b7c201404f8c220f1201dc03b032e18da01dc5eb0c6e00ec319825104ae013c1ab83d1079e05d421d85bb02f706c431d404f82f6013c31d417b836216ec114822b044a06cc0c281f708d1013e31b803b0c660144027825104ae10ec1e9877702f5085e1f3834a83ef01cc36284d88323030c2294015802a050a01dc03b0c6d03d60c8834a80770e341b986330456089401d839b03ee1b6c0cb80f5042d0c5614d83e8842f065c08280510ed6061400d80ed019a073c0c9421189da1bfa07ac0f50d9a068a0fbc22b044a0e6c21d810500a2013c128825702f60f5201dc38d0c66094c11482570d461cf401d862f069a0d14193876b01d6079a01dc37507960fe408283150c320d540ae862d00761c94315403b84a6013c12882bb0422085c0fb803a862b0f2c1fc825304aa1b8c12882550dfe1afc277862d0a4e110420182cf05660c5235fc2d70d7e1bfa1e5c63f086a0f2a3bbc76b01d6039426c46e389fe18aa1c6c38d0b411b6e21883ca8d9b126c0c2438d8e12038c38480e909b10dce114805104560dcc351812d019e1dac31b4373845608941cd813506e6048c31d8229045608940c485eb036611a403984d886e718ec2f581a90ba90cae17982e300150c8e21e8782827f098c36d413d84ae095431f842f084903860cd86b480831fb4091804101c204fc3f7813c829b1ddc371413f82de0e5409f413d8082048c0ff813901ca04f40a0876b02b20dd432f866707f20c8c32c40e18d9a048c020800b0a060ca4070813f06e605bc0a687ed0655038609186cd00160ca407280d70a06010409e815901c20e3409c81ff01fe06342fc85db0be10e3607086cd00160e342f940e18d9a002c1c680e10f8e197a070c6cd00160e3402080e10a0604e43df87ed01ca06e4091813d02b207fc3f347bf8f7e03943b547bf8fda1b3400585030272059c091832901ca035c0ff818d0cce176c32c41f381be07cc3df47058066043c040c70501011fb6091832701fe039406b468d82a60d2a0b6c3670d1904e609180410fda1b340b687d50cca04e43b547ef8372140a195c1ff065505b6091804102d91fb6072813c82db03940a040e182da03823f5c65f06fa19923f3c5a90b5e17442d3404180821b5a3eac397071e002a3e5c0e509651efe1be83368f77007c0f047ad83361fe23d5c42f0f1f101c12284088f0f17e421b85ee8873199c32884390cbd1b3604586cc8e9701ac3a5477787461dda3c1c2eb081107560f781d487e319ec29183f08ef3022c0d0477586d6067a3b6c38b080d1ab61ce868c89f7191427d86ac85830d5416047538d6a160c28f46fd8e061bf239fc4d509ea0a2c2ff83328e7b0e541c687ac8d73022c16641d581ba1ae20bfc35303a905f60be804d02fd0a0612782808cf3092433c444f893a113a38fc24d0ea514fe2c0853e83ab06640ea46fb8332112a0a7c199029d0576220815c85870ff4161455d83521bea013c0270ab9184e35186128e1b123c2f743af869e0eba37ac0770f7d1a8e1c787aa8b6f18dc2db45df8052177a081c63f00121a8a069c0d30205042e041870502151b9621d869c8dbb1d2420446af871e101a351c63f0016140234dc1990e3119b625181d68c171ad42c185008c0b09e432342a7854e0a7c10945fd83de0a2a1e6c2cf0ddd03ee07d81cb03250aa627f82a9044e0b141e6806d052507560ea83f684cb099406183108bf7061c07180e903c908fe14b8295047e07e22edc3eb07460df42e883c30372142c0c9868301de1cfa2e9c37d05ae0f0c34d840287570fac0e083ab0831071e05d82d9038d17461fc837d0645173639880e301d214722c1c07301d21cc22a2c2cf081114de329843b0c9d1456330842f0cc513ee324843b0c8913e62e3842f0b9112061be848109e613bc269852707e113de2f9843b0bed12ee2fc84350be5123e22085f289030df437141c7838e0c32210c3eb0e810f2e12b825508490ee606086e88687023c0d141158ff203f41a98343077212041e58114829f0d4c1fb81d50ff203f42478115029e0f2c07e802f07730c940c984210771075607e82a103a912e60f783c50a1a12ae33d84ed0de5123e1a983f70542120607e83530e7207541a3832703261e4c0ab803700a511a62c185fa88970d4c1fb441784f20aac17287c2882318dc1c8838b0b6d0fc6391840286430a2c1f1832e863f0c7c19043ed890211421f2c2f30722102a1d7c3af064a1cf21ecc4ab098d0f3613c871e86b30d4c1ac81e286f7030416b830c86ef106c357830c86cb01dc3514137826e106219ec06b00e2112a19dc3c70eae083a191c75d074604da185c43507e508261978779041100a601485ca861301a43e5430786b20b0615d83f685030e941d086a884ef0de435441fb84c61b720eac3530691071e3f684de8053) (ReplayFast.packedGroup 6 0xe4c30681550126100410d83770e3e102c1af860e84370ffc1fd83fd036e126426240bf816603042a6879102e2086c24f84a109461a5427684730c1a1f8405f82cf05aa04f43a8807100d60a1418f872b066904f630683bd027a0bdc20586e30822171412a81a50bbd04f63c8830f083609b41fd813d099102fe059821b094603041888509093e1a5423987e10c1a05c43c8854d077a02fc119c233046e1dca05fc0bf04b709b426484c7095a012c1fd83a8843702cc06081d702be086c10ec2cf0f05086e06081d702ca056c0af81710f2215341de809308021424186831108a211ac02584670962125c26381b707fe096c13681fd043608741198237067e098420c87730a690cfe18e833709d613cc34184d3067e0a34078833c84b703040eb803304b61fa429d425b8c1a0ffc12d80330a9a05940ad83a7004e07bc36f84b4857f075c0dd83bf02d21aa429984ed057d0efe0eb8169077d09561718254872301bc03f437f8306159c3d0879d01ca15ac2aa87a90d760e042af814d0fa909c635a87a0816702cc2b5856d0ace1e742a8870700d20b6421d87850abe1a3c25741dd872210320c8c1950d6906060ca81848177005c36080a904e20322059c5670ada064405d82d90aa206040598552830318ec2e640b38ace15b40c880bb0a7a156c2b087bf00d206040b382d105aa098c0f784b9074a0e8c1d08765098202cc25880f30e3e077420e41918372065c0c981850306033400d851c817715b42b3853d0ab615843df806906fe154c0cd863b0aa202ec0c882f905f61c642af870b09ba13a426f8695095219ec0eb81bb051a05a40f5c1eb0ecd18ee07087a086ff1efc034856d0ace14f42ad837f0303157c3b581670302006c3b08569029a0e042aa80e50a390dfe257837f0c751f563b085688f7f1c1c2b6463b8dbe128426f850d0a66030c28486ef050218ea22fc32d051900d61468311010a01743cb820704da00d422f84ca8e7710643df841a8b7706cc2c3449588121e3c24a4537880214dc2dd4225859e0b641128408892b1cec17a416b892a05aa12fc2d504be0c421dfc1bb03ae1d9c17d83be8df31be43f247bf85f60a023cec43b07ca102420382e3071619c23cdc4e906211e0e37185c48ef70b3c37146ef87fa0be4377841a804307d4010403187461a0c34a80308b7710243bd878f0b751dee200864f0a6e1db233cc67904f21c6427f8303044e0b7c3e147778a4e1dce27784cf0fee0a1a36dc0e7031519e61ac83f68a630e0413185308a130bec36d40c38186075c02f831082ab093c1268154827f0e040b1813f0e8512fe3db879d0315098633c83ad097e142413084528b63171c0d485b083230b6405d837707c206423b3c2810196106220ec16903ae128c25b841c8e731b1439c81828a230394288474788121e3c20382e30716179202bc31100ae026213ec27d011d1cf620884468d9706a40d885df0b8a062402086ca8e7303ac289469f81d60622344c0eb09b507e602e831081e7059c34f80f283231a240e340b38166064200cc01903f11cbe1fc82db05010f7e204878f080e0b8c1c58772868b13441ef83448e4b010426d423f847e007c14b44b5896a082a387c409080e1dd4307470380821e4a1f3c2df07cd03b6076858482e30be43cd41438726050a08bc171022d0eae07180e90a310e9e20c83ab074e1c7a2ddc2e30b7505460b7814282070e2c08140d3833e064c0a880d28ddf074c186413d861a04f416884ac851f0b7c176828f0d020fa4004800b03cd1b8e204840b0726111a36fc1ef09da19ec14186ee8db702cc18646d78822102a366c0e301d2146a365c0eb0a35061e0c380e9047d1b0e0cb852f07ea0d3422242578d6a061412b8182868f0c9c1a346c18026007c10a46bf80ee1b2a35dc6c503aa155235cc34d0fb51a4603c87928ce30024005851c81ef0c9c1a54025804a03da335c66907d6196a26cc57309b2164a31fc5bf071e16ea1a3c0ff068d18ee0b387f48c6f0f74335410385c6040a319c35305661cba317c3db0ecd0296204878f080e164405285c88c5b15c41f585688c570e5c179840a8c330e3c2db461188661e0a307c2e305e616da2f5c4310811175613e82cc8b77002400585208b4310243c782df0b6d158e204838f05c6179226cc2e3071e1dca1f6c3ed0e1e19a21f6c42f086e194a1f3c2ed0e8d0cae36083b3031a0d2201dc03b0655010601d804087ab00ec3ea4139807604e20b8c03b02e1002601d8008801700ec00543cf80761aea0b7c03b02dd0f2e01d86d6878300ec34840538076014a1cdc03b0ce10296171838f0205024605280a9058e02421c6c293003a0a521b9c2df05da16da036c293052a1b0c03643458cfa0cba12bc01b0a35095613e86b884a70f6c1c0861484a30e743ee42358e061af2115c77b0cc908a622086b2844b10ec2c5417b8c8e16341788664827b0c3411a830e81db0bc416f82ed08d1014632c83570cad00ee31b825304aa13fc315813d02f618ec076825700a205fc0cc862f0e32186401d87df0c5900ee01d83a306ea098c108c3c1012f0844286405181da0664112813d007617ac04b83a302f618ec21e862d01da1c6430c8563027a08a401d8263018203b4028822b0b76058c02781b9037e03e42ea812d033d08a633980ec809f013c0eb422582f6)) (q (ReplayFast.packedGroup 6 0x137c33d85230e96100c044838506f20b0c354414988a6132c16b83f902e20c440a486a904da0de40dbc1ef0eee100a0a4c38504661cd2078c2d707f20df420185d30a561054272837a800f003c221856d000e02ce0d88664800f16ac003809983661992003c09901821534059849f0942128c25386950cf6148c24384e502aa05c430686650cbe0fe416b841908061d2c188839d06c20dd412c823707a6088c26281590a0e1ecc0a4810d075a03c400340b3813202cc0b4c66502cb06a42ef40b38fca056c0b280c10a9a05a429985390a4613943c881710166183433282d708061424188823704ed05a60ce87e502b605942a681550166106c17d846b092e06dc30680c10a9a1f940ad816502aa106c17d8467083205a40de82d708360bec17c81550f8a0fc425781f109be096c188416985ae056c0b2833d02d206f61b083850e3d05a6201852709de1e9a059c3f90cc902662d580c10a9a059c30686650fca0fe416b849f09420ddc04c86950a460be416d873a801f02cc0078093032e0e7a007c0b3001e161c0b481bb81c2160c2904169801e02cc3e885870e0e1dac3db80cf019a03442d2815f02d206942ec41698a6e068c1f483bd0702027c152814d08161a343264145816e116c1c841198d8a12fa059c00f0ca1016e09f859c8057016c2c985730d8a0464383400f805602cc00780bf035e1c1c0b4876b00360514006c0e10e2200320a2c069018205140b5c15f019505a638380690182058c0654057894e1394060807100ad05162d4857308760f7a007c02b001e02fe0dc81bf005202d60cf80598e0e1dac00d80cf0f25003e01580b3001e016405f870700d2030c05a80e1059e1024112843b0265030e060875102ca11cc33640bf818205a4045c1d7094611cc01a807e80b302cc015800f05a20b5405f805901160ffc061849f0942128c34a867b08e605540de8419038a0e840ef40c38182075c0b380c2826b15ec03981d88187016c3c44059859e00a4204843b0816030c11285c300b201040c4813380e60032061c02905b20304061411b8ae6164c020811980e613f2061c7070ed6016c00d80c302ce032e22a81d6818715cc3818592817f00d40154059844a170c09a86750d45003e060800f006a02fc02c8479018502fe25184a708e613940fc8084816b164c37285a8813305a4134847703ad003e007805b809603843b587170036139a007c00f0052030402d81d70f12059c045c76b0e0e065c04380e501a2170c1f4843b05360fd2043c01b0f25016e1ff837705f6129c272803500ad012e070873101d2039c273400f8182012c01a8071010e003c02f805b0ded021e2a183ef0dca15040b3854a80e30bec284837709be19ec391400f80961c1c3b5801b001e03843c9400f8e0e1dac00d80350182021c26e84e909be1a5422d867b02aa0214146872303b6003c1bb841905f201c40a2845d03d605aa043c7070ed6006c01a80c10f2205c402b80710b26166437285a904be0afa038c19d0802056c23584970f4a06da02bc31102e2127c25084a30d2a19ec239803e809703040eb849f0942128c25386950cf611cc27285090622086c1888171006a00fe3cc8155010a0a34391879703b601c201ac0690e0d00ae01a81bf037200ac16782d90bbe163401ec1a10e1e102c045873c805700ac059854d006a07040e181bf0372177c0d082570b56057c01e8055007e06bc2c6403f833e1c3c045844700a60f9409585b6807b067c08c81a1010e183431a80c1035e1634387808b088e0f942db835f007a00fc0f8838906221dcc270403f846608e411b8492807b1c7c35480cb061a09d423284de8057087405980c10a9a00d40e081c3037e06e431a85df0b8a05dc0d086e3010e0b1c30782f50b1a08c43c7806f088e0ef438b85ab0dd600ac05a847108e611f427080568057114c02584cb08c209b43cd845b08fe00ac01f8098806b00f42c681af006901c6103873b04b500d601e858d05b202cc0378635018200d432f80710a7614cc29c84a908b619ec27281d703760214146850901861c2c0b381f680e300d432f85c5007a163416c80b300de153430680c100e2128425184a70cf611cc2728723010a05c4284831104be106402e828080e303040eb8167017d00d601e858d05b202cc037854d0c6a03041de80710a7614cc29c84a908b619ec27281d7010a0a3428483110186003c3cb820704da00d4263815b009501c61de803d0b1a0b64059806f0a9a183431a80c10236128425184a70cf611cc272828d010a05c4284831100ba1e5c038411b807a163416c80b300de03040eb811b09d2137c22d867b09da021414680590e460ddc0f882f908320ef42a6860d074e1ef41b083630661046e2c680c105b201bc188811b0f2a1e5a08dc0c105b20c44061850902e217141de854d0c1a18d412d86eb017f1c5c2d54071840e096a01ec0b3017e111c31a860d0a9a197c14185c502c6024c06081d70a8a030425384e504be05c4250867b0922127c34a81630a120c4413487670e760f841fd874b080e0a24262837500e2118c003803d023604ca141c4090d5e183a05fc257017d098612a86d684af065412b421b80ba020a05fc5ab0166030405f84dd09d2137c34a84a90cf613b40eb815f02b605942e2877b016603042a6821b03e20a0c146421b8b8a) (ReplayFast.packedGroup 6 0x50e0d9858d037e177c0d880b30d95021609b8085028300943324085810a009e0d885c30366162c0d480270bb9021601285ab06fa0c741d183f902ce17441e1814d03a6142c28b850d0d06116c2768523010a1d0209bc0250ad904ce2888574823710f423640cb816e01bc06540258236009204bc3690405009604b8001004a11043424097804a025c33081b30362162c07081330095025e0128001012e0014319865a800b066c0828004812f0fbc0cd8105026e1c6404b413783361d4c0d885830005025e04b80050c49025e04b858f036215d204bc3a3012e06cc2e34025804a046e0878000817b102405e8406821f10f43ec40bd871e0b7423440b1860a08ac11440258002017c01240a3817a128a02fc1970145009605880250b5a017c0838000821307bc35e84ab0909041e3308167032e1d34312803303de1d6c26a84f50e0e1dac03480d90de502f623984870c1102c62b78025804a0422013c041020d009601381b3036206a4014800f801e046c0c44023826e075c1d280b1017a008c39782d30805001e0b384a509860f1c25084ed0f4e07cc251848707f204dc1d2802308060b4c16d83a100020c1400384c5095a120c26487b104d5008e0b38001060a14b429385290952123426784ef0986075c3d383c7016202f40118025021d009e02f81d906fa06a401481b1036604f4000400787f2059c09b83a5074200cc0f7807d0676036c12e8267004e100c16984c10d5211340588006804f14b429384a9096e075c10580b1004d04f60cb876b0e0e1d3406c801b00fa15fc39285b880fb1bf435e402d8e0a136a011c02300fa1e5c016410782661e7c0c4405f832e017a016c02d00661c6a042c32f0806041c142808480bf017c098c0050b59017e02f865b024b06cc08bc76b0e0e1f3407281b10b81017e02f866102131f1c0d885c280bf059c08480a100bd04260b385da810706e40e9819308b2020a04cc0990add03c607c851a81d3102416e8411080d025e0738381012d039e0b187f281c703440f340c787d20d0c16581a2818703ac072851a8147110439040a181ba0e040a640718d9a16aa035c31d0c29003e00780e701c603a4273400f8b2603ac07840018002003c328405d83521762007c771081e09fc000800f0ca60474207800104fe003c32981b1081e09fc000800f0ca616ec04985bf00821edc38340578ca2065c3b587070326006c0668520800f01ac0654001800203640c480570212001c2d5858d03221d1202bc109000e06bc01bc1c50b55001e207827f0002001c01b8109022e1994060854d01b2062403480c300ae0b3c16882d500ba029c06380a100e2127c25184a70d2a11cc27286e90c1a04f42ef865f07fe1cea038c0d90fca056409881670b8a050c32f405d800200dc0848117081e03640038665031201a402b82d505b20b3c06180c10812111c02e849f0946129c34a847309ca1ba409e858c80bb01a402b82d90fca04c40594057818603042a6805d00e2015c04287e508de11c423981670d2a19ec27081550dde0a3418881db0f2e07bc12d403b81460b8c01d83d5024a05020a4c1bd0b1d04e62228686806f06fc2ef80010ee21c0401b813881f706542d64037881e000400381b90ee2199406c803701ba171201bc1890342126c37140078002001c08b819701f600dc09cc1950b5500de06082d701b20624034805d006e021209ac7450b1903ee0038001032e03640d881b3037e03ec0c441178ada04260cb800681f7177c059c5c50166163202ec0c30212015c3f2403785ae11c433d845f07e1001e3808001881e09fc0038197081e09fc0078001006e16b400383ef0b8e1d4c0d7858e807f060c02e8184806f103c13f800f0002001c01b8029034a017a01bc40f04fe003c000856f006e030401f82d90b1e060c0c2801b00d2147c09c816b0b8d017e0c181850b8e017600d8698807f103c13f800f000e00042b780c1011218940c286df00d211c437440378372064c11d8182800b06c40d981850d16060c08d801b00050006207827f03be103c13f800700020b5c00780c1032e0014188803700be0174132803f021606c404485b8807f0614034808508ea115c0884037836203040df85df03720b5c01f810b0b261c6407d80f90b72014c38584e70b8603a401b8357022d042e3398183030a006c078c0e509f900fe06081b9081e00fc0c980ef011216e401981d10215022615a872c807f060c0c280e5007e06cc09a403f83a203c40c180e5030a006c06087910386070424e8148800b13a422d876e8003103c13f81df03660b5c1fc80c103620ddc0d4824d05f6177c0f58185030601a400d81f10006046c061800100ae13a43f2845b02b6059c3be8088800719cc35a84e680030b5c0608311036606c41fc818503e2006c034837705f20bec12680c3007e1f940ad81670292000400180050a86039422741f18b6a039409a41eb881e09fc0cb8006807f128c23984a10cf6127c34a80c1018600fa04cc1b3013215420efc00f0ade001c0ecc197036607642a8409983621a2c0c280990aa907660c187070f4203940d88554816701043a24007801e001c05981c58e2e17120dec0730a3d026602087a0800f003c00380b3013105c60d885ac8133026433285c5037e177c2c680410e8a1b2a044c2d707f2119c23d814909ba)))) (q (q (ReplayFast.packedGroup 6 0x6bc2c2405b800e00941f5814f0cad013e02780050146016c2d140a3800e00942d483eb0d72169a027c005009e10ec35380d7009e02fc00280870146186c01283eb0d72187a051c43b080e0e2c20486e5014e028c01240a782b616f40d780ec814700cc37283eb016203040cb86b9014e028a058c6b90c99013e04380bf01ae013c02dc2af04f20fa43b5805b047d013e058804f0c9e1914060802503de0f6c1ee87070e7e01a422d86e8809f00cc00381670a92180432087e50182098c39384a50cfe03cc02781ed065a130c17d82f90dc20a0206bc10f000902c630d80070c41028e05181d6814f057c2e04075833205aa002c00502d200140834051800e02c4330403f80ea02a2017c249049600fa002c00500a20abc13c840f005e017e1b2858f035e1aaa028c005081e09e415781b30362065c01781850ed60d9403c8132807f0c3c373820c806b0a4c1c681e0805f0abc01786c303c500be15782790551001601a840f007e0fac02880050c8600bc0c8400587d6001c002865b0cc200be1ab80fd02fe00bc1da8114807f037c01ac05f01ae029c1ee83db010e00d42d68625032e00cc0f7803f0b8e057c3ad873e806b065c07a8035036604740c1857f00821a2201ac1ef006a134433e87710c5d00d61ee8035051503d607a81b10b7103d60d885bf05ae18dc0c184d101b219f4317405f80be037c1f582b300a3066c1fb844b0c86001c02840df804a0014324405f810e017c3b880d707b6037c013866081bf001c30d86490b460df411a833081af0094053c649014306c4045c1b30b7a1f4c2c24087810e065c2b64087826e159413c8183030a01f61f4805b81a21a42018c1950306061435a8086800f001c018802b84ae16aa003c031000e04dc1de840f004a065c1ee83eb0fbe01f4049802b0ed61c1c06c808b0ec2016c1a986fb05420f0202dc05b0b49022e2d380e10f9901f60cb859b00fa1d840a7859d0b4a15cc13186d905b2133203ec5a70b121c5c0d785c08063059c0038137077a103c045803107ba028403e8651088e1f94250867b09da1b642c6828304a6171203ec0a1011600c41f58659081e04dc003840104fe01f42ef80df05d6029c3c0839b0202030c0c48745064e047c06b40df8062103c09b800701160fac32c80a100fa04ec2ef407d82ce0ef403e40a18062022c1f58659081e001c09b83bd04fe06e40df85df01be111c387849480630424000808b026e059c003840104fe00c405085df07fe03d42c682eb014e02bc1cd81d70202127c251869508e6121c20d841905ee0e7407b86230dd217fc3a740f784020ac410b40f58142036e0d385de814300c404581090002059c0038137077a103c03ec0df0396014c050858d05d60e6c205812506ea054c06d80f50c46037403e40f584de0804158831705fa0d2c0b6832703ce16dc0fa8039054d036e0c680ff0e8a0612050c1cb012602dc0eb84a308e61f3c311820105620bf41a180a108160ba42db832506de03d2050c15306d616dc1cb817901ee04b2018c1090002022c0b38007080209fc32c80310bbe1d7c29d81a7095216340eb82eb015e029a018c08b0cb2042400081190396014c02a80070c6a18342a6830502ce02842e280310b1a02cc175839b0f8100c61d1813702ce02dc06d81d7093e129401884c303fa0f640a041258b1a171405987c0821306fc2ef8125037200040458137000e103c06fc19f03420ef406f858d05d61de420583750eea054c2db862b047a09042e2817901ba01f4311820105620d2c109832703ce1d14009818881bf18d4306854d0126036c311820105620bf404740db80de07bc3e7810908e2036c06f867b09da0a2c19082750f5d04960df81250bbd002e004800b0f2504960dc81198116059c0d086590142171428181770186080c28d818907d201cc13e40d3835e1712045c13702ce001c012819707d6034c2ef81bf024a1f7c3b081190c3a03040454119832e001c3ef8137004a0fac06985df037e069c24581a5023216fa092c1670fbe19343f284a109da094c39c85c081a7065c0b381050306061406c806901a61f7c3b080b50372059c08486f90c39034e06987df03721be43264007800e19940b28007020f1994041c1b3036202062e280b3005b030c0c44007877a103c0cb802d000e0644098402d805a15742ef402d800e04dc0cb8761005a1dac38380d900e6020431284db036201042dc408180d200cc04086bc805b103c09b8007005a020c0cb87610b1e15fc0d8848b0b760df409e4083877a06cc05c8107027100b60038197026e1d840b381b9032603bc07f80830e0e01a4039802c810704dc00381970ec206e40c980ef024a059c2bf8033010504960b381b300de1c143124007877a001c1f5840f024a19aa09bc137081e18b42b681bd0ada065c0d1856d032e02620dec14f0aa5068e0c1818501b2068c191837e834706140c1801b04fe01ea0c8c633088a1eb20b6c32502d904560cc811482c30584050403187d600c20b5c2af0cf103a621f80e882b71a843a34155848a136200cc243003105360ca82710309050e093834282830f0c1e2823704d5001e0a081b1000e00940e24085832a171405986da804706a42ab40078282009c00381b1036606a40078594800f04dc042816707f20094306854d0c6a1fac0a180070045) (q (ReplayFast.packedGroup 6 0x19c0078011085e101c1ba84090f56000c00385df0a4a06940d386e5071e01542b9858b08d2166c0b382c503ae09442124067801e0044217840905c60c8c049840706ea0b3c3d58003000e00342ef81a502aa18fc060806702ce075c25284a70986139418682f70ec61092033c6a30c260e2c2e1400d801e0034008c003001e001c2d580110b1a06bc2e280670cbe012e0b380ca8023003c200800304fe00442ef81a500961712008c0930102003c03786110ca2030400185ab0022197c003816703ae128c25384e5094a130c24384a109da122c311806b001601c4167830d05ee07fc1b783ba80e3102c1b581fe80d70bcc395806b00e2185432c80ef07860c6c356400d885e015a001c00f04ae000c217840708121eac13f819b01c21eb439080970d620bd2001c00f04ae10bc378800f04ae0c8c0cd858301c206ec0c18003001a136c06c813e80cf10c434e400f84fe003c332855d0ed61c1c2ef801b006a01ea007c27f036606c40d485df00ce00d40078574806310d401840678352020c2ef4059832e16bc33187610cba151c2e486c5030603ac280404d8336182a01bc435069a013426b803707660c2c14e818d0855015e0e6808e80ab10cc2ba87ab017901361a6832b061500de21a84d7069a0ecc1a4829d084900d60e6819f0ed61c1c067803480630734028401d832a19ba003c001000e06e4018801d034e02d42f1401d8002001c00e40318002001c333401d837216440cb876b0e0e064c0668034802706940d380a4802310c4204840705c61042003c037000e06e40478431085e1b440e980570b1a197c01881a7035e16ac2ef85c50afa140c0bb81210c4601f416c869706220bdc12c842d076e08043c9802d003a004410a821306820c52003c037002606740d280070372021c217827f0b8a00c4025c02d0e8a039401d840b0f160f5404d83010ba9004e2ef81b9000200dc36881d303a202840dc8779033e021c21780750c6a153432f804b0146015400981c90296051c02c8189005a03642e2810d090e143c07340138372021c21780750cbe0134018819f034202b402c8189005a033c11685c502fa04b400b801307021dd420582cf013a0c3403384e304b21f5a02cc087085e01d432f81a100d200d404f807f00b21cac23a87690859028e04980c900a604ac094860f001604d4123840a8143021c217865080b3067c06a82a307d100de0038665037200dc05084350cc2028c2c781af0172171c1f785ad0afa016431240a38372024c3b58707032e1e8c0a440a183720142047c42708121414042c78f010a101a043c42708121e3c20382e3010b0d9c005407d828a13a203ac43107ca17ac21385050762002a038c0dd021900de32980370cc901be180825480bf0324048405b815601fa003c00702c9016615a852e80a310a414f86b2809716ac0388195031601cc07840398592023a010c0410a020056039869e800f06c40d9827f000e15d42c6800f8ed61c1c075807a800f00540d881b30372012c0cf81270a061de400780350e0e146c06185b700860f2c003865f0f92188c01c8020800f0e54003404b8372067c0d8804b019e1dac2e2404b89ce01cc38385c4802b06e40d881b30002005201ac0730f2500560cf803500ae005401b80b2807b0dbc0bc401580b2199a007c015001d00de21b86ce802b005405983ef01c2139c2c18574806b1c1c0404025886a1e1200ac04b0109001e02180eb02a100162d881b10da5000601280070b1a013c0008005055a1afa003c007004a013c000827f081e06bc2e286e306e618141f4832900a1001e012804f007a0094003816702c600da003c025000e00140278001056e0b9404380b703ae129426181af0b8a102c1ba838f072e16dc1e1827b074600d43998658800f0004012805b01a500060128647000e197c0278005010e017c074800107ba0fac32c834f04020ebc1a3801500de163200ac0e90ca203040d786d90b8a13541c984a903ae146c01680c302b20052037c60f0e8a062405d851a80bf013c0128647000e197c0028087081e06e40df85df01d206843288001083e0f741f584130cb20ebc02f858d0c1e098202fc06f038d016e01281b9037e177c28180518d2200b2027c0250cca06cc01281b101020592012c0050d36009413c876b00fa1c1a013c2790ea9009600282b5004e013c20086b3032e1dac383843b0ec2006c03d802509f6190c3e981610b790096003802507d6195a013c005056a103c02d8027000a0ad4028864904f2017a013c027000a0ad4207805a804f001415a815d0366009c03a827906ca15cc0b381970bb61d8408b4075800a057401380070141016e0cb872c809f028c2d1403d81d2197a002c04f04ae02c413f804f0c46021c2d5803300ea19440608005081e00f42e2805b0b1a01dc016405b881e021c002804f00ea02c432880c10b56188c019827f007a171406d86e305be0dcc1788142807b100402d81a5035e06e42ef858d02f600f2058c04f00ea188c043864700020f6c1ee85ab0066194406081ef0e7e116c24686e900d2062406c80c30222057c2e24075809e0014074865f000e181432382ab05ca0a4c20b82410815016e0af80dd0cfd013e002840f009e016c08d807480b7013c002871100b5029e2c180e10c05016e0cd83ef01c2061402d85bd0dea) (ReplayFast.packedGroup 6 0x48c00b402981ca005a011c0eb002d006e2b780098ada01440148559000215c4004801b0ad500262ac80010ae215b4028802900ae154c04d8687032e010c2af80810aa200242b2818503aa008a040c56d00a200a434380430abe1acc02b8553000215c404d80a70aca020436a40a782ce1a3c38a4051885e02ba014c559014e15b400085710d0e1acc028829f084a0f2401440a78ada065c2b683f507e6015c15a806a80af029c2b8856d085e015c2ac8717029a149204dc0b7014e15c4203840901360d9c06540b7815602be2b880a780021562014c4070ab20734014409b818e02f4338409381261542032c1b10366005c0328550812f1b1400b409383661562048c3590d2500a601481a90add001e003855280ab1c5c00b404f814e0fd2020c5770e9d00fe13c80c5052900d614c822f039e062200bc017009e16f200bc0170b8e17140cb84890aea06cc2d940178802005c02785bd0d4e1712017c2df04f601b200bc5c5002e13e2013c2d70901007633483ed004e00742d740278876198c3a4805f005e172401382630ae200cc01a84bd09d2083c02a870a806b116c24683b906121af2017c53101ba145c24686bd0ae1009e05786ed0ae2017c05b859101761f2c01f8500802b17b400a85bd004e06942eb40278002192c3238027006a1612013c093039a009a010c14b005d005600a85d7008219240108585034e17b2020c0150f72175a00ac5ed002a000432540158e6e00543248041058a102200ac5ed036600542c240418c92101c3c7838f0bc9005602080150c05023e06380bd001500be01781c8811b00042fa403b809e008c039851901ca1dac2fa4023809e01cc001851d01ca008c2b7803b000215c42b786d50ad9008e00180730a3a0104011404f8aaa000c2d9402f805e0242024c19700f900be01786390bd2013c31e81b300121602023c2790f85011604e83f4805f17a401780010c7a02342b0402f8b3e17a431a802f0c62065c12782490002059c31e83c50eae0112017c635032e00bc21d87850c2e092c12486a50c520c740f7868f04110116217824b04921c4c30b83830ac100be04d863d012e185c110821f043201240238045049a17a4047862904f2002403d853f0d22062411f81810ac203142cf80b7006600ba04bc5e90c6a0004021863d0d92158415d8096819702fc21240b381661022064c3050605017618c805c818f0b7402e40c585560172061c31300b902fe17f805c817b0ba402e40bb85ce017205cc0c500b902d6175805c81670b9402e40b1887e0172055c43300b9029e15c805c814b10f402e40a3886e0172050c2b700b9027e15e805c813b0acc02e409b800217a2048c0910ac1025e0018628812318a400185e8811f000c2b0405d80ba17ba033c0790d3d0176047805d011e019c04881b30b0e025c07584b2812f024402085208123023c2df81b10bdd020e0cd8082811f19442f7800107da1a9c033408d820a001a044c0dd0e85019e32085ef0006159a01cc2d703de0df401c83e107c6019a01bc3390c0d006e01b801a810f0ce404b40838896006a040c28f003501fe340801a80fb1d8400d407b8e66006a03ac3b5003501c6193801a80df03f400d406b86720d6a031c33906b9010e1a8801a807307bc16b8175068a0a1a013c4290072068200dc6590036018c321401b832e060c0c2801b004e144a01fc043007d018e2f880030ad1012e1e183c70746098c3c3400d8e0e012c2f9800d0f0a179a006c06f0bda07bc03585ef00d2012c2f986870d0a0d342f8831d0f6a003403183330bee13cc26983cd081101be02586a680d7012c3ec40638b660b5c1ab8355001a179c1c384ae80971ed424785f3086a12ec27b83f90e1a10ec2d981970ed6012c06c85ed05ae018c04485e680971dac025870680cf13c420140658f961d642594063870e06da02fc0010c96000c2b840598036146202ac2cf00a9012e00d851901ca033c068804b0b6501560f4804d855e1ada025c0770af2031c0d585ca805706d42fb401f8d061a54210875d01de06e40c94017800216ca006c5b301ba165a004c279001201dc14c84b307d2007c0714005800a17dc2d981ad0b95002617784b304f21d5417082f100160fa41b8800903fe147c28c81a90b9d002617782e1001212cc00b807705ce09e41f4837103fe017c259801f00ee09e414b82ad00ee060424484b30e0e0bbc17082e705e2002400b868107d20d741b4836d06e207fc048806300ca063c1e8800c804318ac2b18406800f00ac00381970215004e049808c80230e5c30c4007800e00442b981af0b25004600880210026053c0cc830703c60abc13c84ff084603e43488186804300443538013800e000c2c281af0b79004600380d30b19003e3b685a0800f000c015800f085e001a007c00f000600ac2de859303321222007c17100560664007830700ee17ec1578186801f000c0d88648800f102417880a70b45000e0008003001e178c0d486690026069c2c880070cce013400883ed0a2a16bc0608020801f000c0008667000600040078591035e17240d98669000e1b941f78663009616ba007c0010006001c333800f009a0c8c2d7865501820044331802182ce122c0eb8627094213b402c401188760f942048103080d003e00180010cd206c401085c8801b11242134003801a))) (q (q (ReplayFast.packedGroup 5 0x294024800d04c6006c1c0801f002a007413c82af0106165c0458033067607a4026807f07cd01262f38049008e003400f80150576006c33b804a80d3007c3538014808f007c00a87490d4d011600f8015033219dc03c80b7044e0b7c0234039811a02c200fc01f003600343838069032e1dac02c80e100e2165c03e85e7011213cc26985fd04e60fa2013c0730a31007e00f80450e9217dc01c800d0e0e1dac03480d9004d007e3c6801e808b003400d8045009705842cb4045832e1c6400f4039803e027c01c86770b2d00e601c801b02c2003201cc01f013e1e1c359401f803e179c00d800d070207bc37f84f309a6012c0cb80b9008a0a3401c82cf0dba17da025c5e7001a006c1c086ff09de143c00e8105011601ac0258686817301a42cb81970756062a022c7870089007e05c85e70036007c00683810dfe13bc28781fb0efd007e0cd800d0746006c35983810dfe08442758263014a17dc1fc801e8173007405c80bd80d614ba05cc597013a006c00681d50bcd009605c8024816b02d4012407380e6009205dc2f1004902de20780c8806310b401840b1884a00c2056c4290061028e0518030815710c401840a9885e00c2007c01d001d005600a85ec814f02ac018402f805e005204ac301006100563238001006202542178014812b19240d8801b0c8d016e056809500b502660e68030812f015c14a40938152009201fc06d007d023e01185f6811b02fc0184075803a0ef4046843880c700741eb83d300c601d2005c0b10016031c204400b8162024c005808f03b9024e058876c8123165c00185a28117057c05385f280ef01dc01240078116001c2cb408b806200042cb4079812213fa036c0bb0049017e01280b7002e1e4a018c6670bf2017c018803b804a01dc38340318bf2199c0d7801a804b1634012803b0b0900960cb86a50062163c2178024807701e42bc4031803606c42bc40258b2200042bc401d832e0ef40068031004a000402f82c10c4e007435240318362006a012c0310bbe0ef400680250ab900be0018008804b0ef40068435001200940018014804b009421a86a504f20abc017806d031e0bb40b9800a804715bc00186488037153c01d802301160054001801a80f3000c2a8403b8802008c045801500061c1c01d80788117065c011808b00be153a045c42f0a9e026401180030116192203cc0930add019e02b82988047065c04b879300f2008c0c5405780ae062401181e4805300a43dd401780ce005a002c12f000900460088016807b04bc01e402d805a005a05bc7cb002d02be2818016814f04bc3d4408182de005a02bc6c7002d014609783988087) (ReplayFast.packedGroup 4 0x6c4020400b803a002c0188018803b002c00c8015000615b4051809d0e39002e014801d0016029c015400b803a00a400c81b50bee002c0468039015a055c0298195006610141b3803700a201bc11e805d075601841e78112806700a400e81b50bee00e40638084803b01340148019032a0014046801c8053015400cc019001a06bc019800d0052006401a80a7002d00d6019800d005200640598017802e069c2f04033801a06cc00c40178132005c05787928053003400a8003003206cc014401f8086007a00cc0190aa600cc0484019801a013400c80230cca028c0cb804e803300340d880188053026c2b7402580ee019c014818880330134022804b002a01d40368077012e006402b80a10186009401a8048809b029c05a84088097011400a806d001a01dc00d80970312019c2b6865f0fd6028406c81e902ce0cdc3f18622808b00340018041803615b2006c00d0be9006603b804500da019c0508018807b098c020401d813200740cf803d03250126029808100c5011e05d80770e5100c602a8195035e00c2022c07700da025a00cc019012500fe03b80fb030900ce03b803e803f02640cf400d803600342fb801f002a065c0da803180ee061200ec09900610036023801f002a007403480a50092081400682af008a02f2006c55900d2)) (q (ReplayFast.packedGroup 3 0x197a008c0190d4d002e004800d0016005c00881af001a0e040b380dd007a000c00a80bb081202a40238622802300340b380090006005400b800b0036007430283e9004200942058011010e025400f80130599009600d837306521a440164021801a006c2a68003002a0304012840b06ea004413d807b0d22019c0c481e901b20cdc27a84f309de12a422d84e50a1e075c1e186e1034e016c010402580360dcc03f829100ad007605d80248013002400b4019815202ac32f4017803217dc00e81af003a00642fb8017011d007600c808f0076199200cc00d036600640068003002a06c402f40198ade15640328559011e) (ReplayFast.packedGroup 2 0xc000800c8007003400181af000d000e0028003032a060438486b500b100160028003006200ba002c0070006041400281b1007e008a002c003000e00140ca809901f20eac013818a800f0154001c0070012005c0068003002a002c00c8011001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 5 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h52 h58 h64 h75 h90 h91 h96 h107 h122 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z1799 107),Z3158,Z4085⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z2124,Z3501,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u91 Z961 91),(R u107 Z2420 107),Z3801,(R u91 Z961 91)⟩,⟨(R u90 Z1328 90),(R u50 Z2766 50),Z3969,(R u90 Z1328 90)⟩⟩,⟨⟨Z87,(R u37 Z1880 37),Z3246,Z4110⟩,⟨Z689,(R u107 (R u75 Z2205 75) 107),Z3615,Z689⟩,⟨Z1051,(R u57 (R u50 Z2497 50) 57),Z3868,Z1051⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2808,Z3989,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z287,(R u101 Z1937 101),Z3307,Z4133⟩,⟨Z777,(R u37 Z2278 37),Z3665,Z777⟩,⟨(R Z1127 u94 94),Z2621,Z3899,(R Z1127 u94 94)⟩,⟨Z1562,(R (R Z2880 u52 52) u64 64),Z4012,Z1562⟩⟩,⟨⟨(R u71 Z365 71),Z2026,Z3372,Z4163⟩,⟨Z891,Z2362,Z3760,Z891⟩,⟨Z1195,(R u37 Z2703 37),(R Z3949 u76 76),Z1195⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4063,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1839 u44 44) u52 52),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4095⟩,⟨(R Z620 u5 5),(R (R Z2140 u44 44) u58 58),Z3512,(R Z620 u5 5)⟩,⟨Z982,Z2444,Z3825,Z982⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u50 Z2772 50),Z3975,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨Z141,(R u101 Z1895 101),(R (R Z3260 u123 123) u125 125),Z4114⟩,⟨(R Z704 u94 94),(R (R u107 Z2217 107) u123 123),Z3619,(R Z704 u94 94)⟩,⟨Z1060,(R u121 Z2532 121),Z3877,Z1060⟩,⟨(R u30 Z1504 30),Z2821,Z3995,(R u30 Z1504 30)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u7 Z1962 7) 37),(R Z3316 u96 96),Z4138⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u101 Z2317 101),Z3690,(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1148 7),(R Z2645 u123 123),Z3921,(R u7 Z1148 7)⟩,⟨(R Z1579 u27 27),Z2886,Z4016,(R Z1579 u27 27)⟩⟩,⟨⟨Z440,Z2031,Z3385,Z4167⟩,⟨(R u90 Z904 90),Z2369,Z3764,(R u90 Z904 90)⟩,⟨Z1202,(R u101 Z2732 101),(R Z3955 u76 76),Z1202⟩,⟨Z1712,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z4068 u96 96),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1865,Z3227,Z4099⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2150,Z3528,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2461 u44 44) u64 64),Z3829,(R (R Z996 u28 28) u52 52)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2793,Z3979,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z160,Z1905,Z3292,Z4124⟩,⟨Z764,(R u107 Z2254 107),Z3645,Z764⟩,⟨(R u30 Z1087 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3881,(R u30 Z1087 30)⟩,⟨(R u30 Z1515 30),Z2834,Z4001,(R u30 Z1515 30)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1988 71) 101),Z3327,(R Z4150 u60 60)⟩,⟨(R u65 Z847 65),Z2330,Z3712,(R u65 Z847 65)⟩,⟨(R u71 Z1167 71),Z2681,(R Z3939 u76 76),(R u71 Z1167 71)⟩,⟨(R u30 Z1608 30),Z2908,Z4053,(R u30 Z1608 30)⟩⟩,⟨⟨Z455,Z2056,Z3433,Z455⟩,⟨Z921,Z2374,Z3780,Z921⟩,⟨Z1215,(R u101 Z2745 101),(R Z3959 u76 76),Z1215⟩,⟨(R u50 Z1729 50),(R (R Z3099 u122 122) u123 123),(R Z4074 u96 96),(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1873 37),(R Z3233 u64 64),Z4104⟩,⟨Z674,(R Z2168 u122 122),Z3604,Z674⟩,⟨Z1023,Z2485,Z3839,Z1023⟩,⟨(R u91 Z1429 91),(R Z2802 u114 114),Z3985,(R u91 Z1429 91)⟩⟩,⟨⟨Z180,(R u37 Z1909 37),Z3298,Z4128⟩,⟨Z771,Z2261,Z3656,Z771⟩,⟨Z1115,Z2594,Z3885,Z1115⟩,⟨Z1553,Z2856,Z4005,Z1553⟩⟩,⟨⟨(R u7 Z339 7),Z2011,Z3337,(R Z4159 u60 60)⟩,⟨Z864,Z2342,Z3735,Z864⟩,⟨Z1182,Z2693,(R (R Z3945 u76 76) u96 96),Z1182⟩,⟨Z1659,(R u57 Z2919 57),Z4058,Z1659⟩⟩,⟨⟨(R u90 Z486 90),(R u121 (R u107 Z2093 107) 121),Z3439,(R u90 Z486 90)⟩,⟨(R u91 Z945 91),Z2385,Z3786,(R u91 Z945 91)⟩,⟨Z1227,(R u50 Z2758 50),(R Z3965 u96 96),Z1227⟩,⟨(R Z1761 u114 114),(R u57 Z3106 57),(R Z4078 u96 96),(R Z1761 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1814 u67 67),(R (R Z3179 u58 58) u64 64),Z4086⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z2126,Z3506,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R Z966 u67 67),(R Z2432 u79 79),Z3820,(R Z966 u67 67)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2767,Z3970,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R Z1888 u5 5) 37),Z3247,(R Z4111 u60 60)⟩,⟨Z696,(R u107 (R u75 Z2209 75) 107),Z3616,Z696⟩,⟨Z1054,(R u57 Z2499 57),Z3874,Z1054⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2811,Z3990,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z290,(R u101 Z1938 101),(R Z3313 u96 96),Z4135⟩,⟨Z778,Z2299,Z3668,Z778⟩,⟨(R Z1128 u94 94),Z2632,Z3901,(R Z1128 u94 94)⟩,⟨Z1563,(R (R Z2881 u52 52) u64 64),Z4013,Z1563⟩⟩,⟨⟨(R u71 Z368 71),Z2028,Z3380,Z4164⟩,⟨(R u90 Z892 90),Z2365,Z3761,(R u90 Z892 90)⟩,⟨Z1197,(R u37 Z2712 37),(R Z3950 u76 76),Z1197⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4064,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1842 u44 44) u52 52),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4096⟩,⟨Z635,(R (R Z2141 u44 44) u58 58),Z3514,Z635⟩,⟨(R Z991 u28 28),(R (R Z2456 u44 44) u64 64),Z3826,(R Z991 u28 28)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z2781,Z3976,(R (R (R u90 Z1340 90) u94 94) u122 122)⟩⟩,⟨⟨Z155,(R u101 Z1896 101),(R Z3262 u123 123),Z4115⟩,⟨(R u7 Z713 7),(R u107 Z2250 107),Z3620,(R u7 Z713 7)⟩,⟨Z1064,(R Z2537 u114 114),Z3878,Z1064⟩,⟨(R u30 Z1508 30),Z2824,(R Z3996 u60 60),(R u30 Z1508 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u7 Z1971 7) 37),Z3319,Z4139⟩,⟨(R u1 Z825 1),(R u101 Z2320 101),Z3696,(R u1 Z825 1)⟩,⟨(R u7 Z1149 7),(R Z2646 u123 123),Z3931,(R u7 Z1149 7)⟩,⟨(R u91 Z1590 91),Z2894,(R Z4050 u96 96),(R u91 Z1590 91)⟩⟩,⟨⟨Z444,Z2033,Z3386,Z444⟩,⟨(R u90 Z907 90),Z2371,Z3775,(R u90 Z907 90)⟩,⟨Z1205,(R u101 Z2736 101),(R Z3956 u76 76),Z1205⟩,⟨Z1723,(R u57 Z3010 57),(R Z4069 u96 96),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1866,Z3230,Z4100⟩,⟨Z652,(R Z2164 u122 122),Z3530,Z652⟩,⟨Z1017,Z2479,Z3830,Z1017⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2794,Z3980,(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨Z161,(R u37 Z1906 37),Z3293,Z4125⟩,⟨Z768,(R u107 Z2255 107),Z3651,Z768⟩,⟨Z1099,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3882,Z1099⟩,⟨(R u30 Z1516 30),Z2837,(R Z4002 u96 96),(R u30 Z1516 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u101 (R u71 Z1997 71) 101),Z3328,Z4151⟩,⟨(R u65 Z849 65),Z2335,Z3713,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),Z2682,(R Z3940 u76 76),(R u71 Z1171 71)⟩,⟨(R u30 Z1609 30),Z2909,Z4054,(R u30 Z1609 30)⟩⟩,⟨⟨(R u90 Z483 90),Z2064,Z3434,(R u90 Z483 90)⟩,⟨Z924,Z2375,Z3782,Z924⟩,⟨Z1220,(R Z2748 u125 125),Z3960,Z1220⟩,⟨(R u50 Z1732 50),(R (R Z3100 u122 122) u123 123),(R Z4075 u96 96),(R u50 Z1732 50)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1874 37),(R Z3234 u64 64),Z4105⟩,⟨Z679,(R u107 (R u75 Z2200 75) 107),Z3610,Z679⟩,⟨Z1024,Z2488,Z3854,Z1024⟩,⟨(R u90 Z1435 90),(R Z2804 u114 114),Z3986,(R u90 Z1435 90)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u37 Z1911 37),Z3301,Z4129⟩,⟨Z774,Z2263,Z3658,Z774⟩,⟨Z1121,(R Z2615 u52 52),Z3886,Z1121⟩,⟨Z1555,Z2857,Z4007,Z1555⟩⟩,⟨⟨(R u7 Z340 7),Z2022,Z3339,Z4160⟩,⟨(R u50 Z868 50),Z2346,Z3756,(R u50 Z868 50)⟩,⟨Z1187,(R Z2696 u114 114),(R Z3946 u76 76),Z1187⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2920 57),Z4060,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R u121 Z2096 121),Z3443,(R (R Z488 u73 73) u76 76)⟩,⟨(R u91 Z948 91),Z2392,Z3787,(R u91 Z948 91)⟩,⟨(R Z1229 u96 96),(R u50 Z2760 50),Z3966,(R Z1229 u96 96)⟩,⟨Z1765,(R u57 Z3116 57),Z4080,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1818,(R (R Z3205 u122 122) u125 125),Z4090⟩,⟨(R (R Z572 u28 28) u44 44),Z2135,Z3509,(R (R Z572 u28 28) u44 44)⟩,⟨Z970,Z2435,Z3823,Z970⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u50 Z2770 50),Z3971,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1889 101),(R (R Z3258 u123 123) u125 125),Z4112⟩,⟨(R Z699 u94 94),(R u107 (R u75 Z2211 75) 107),Z3617,(R Z699 u94 94)⟩,⟨Z1056,(R u121 Z2525 121),Z3875,Z1056⟩,⟨(R u30 Z1502 30),Z2815,Z3992,(R u30 Z1502 30)⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1939 101),(R Z3314 u96 96),Z4136⟩,⟨Z799,(R u101 Z2304 101),Z3670,Z799⟩,⟨(R u7 Z1139 7),(R Z2641 u123 123),Z3907,(R u7 Z1139 7)⟩,⟨Z1568,(R (R Z2884 u52 52) u64 64),(R Z4014 u60 60),Z1568⟩⟩,⟨⟨(R u71 Z369 71),Z2029,Z3382,(R Z4165 u60 60)⟩,⟨(R u90 Z895 90),Z2367,Z3762,(R u90 Z895 90)⟩,⟨Z1199,Z2722,(R Z3951 u76 76),Z1199⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R u57 Z2929 57) u58 58),(R Z4066 u96 96),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R Z1843 u44 44) u52 52),(R (R Z3210 u94 94) u122 122),(R Z4097 u60 60)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z2143 u44 44) u58 58),Z3515,(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2458 u44 44) u64 64),Z3827,(R (R Z992 u28 28) u52 52)⟩,⟨(R u91 Z1372 91),Z2783,(R Z3977 u60 60),(R u91 Z1372 91)⟩⟩,⟨⟨Z158,(R u101 Z1899 101),(R (R Z3263 u123 123) u125 125),Z4119⟩,⟨(R u7 Z725 7),(R u107 Z2251 107),Z3642,(R u7 Z725 7)⟩,⟨(R Z1072 u69 69),(R u50 Z2560 50),Z3879,(R Z1072 u69 69)⟩,⟨(R u30 Z1509 30),Z2829,Z3997,(R u30 Z1509 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u7 Z1973 7) 37),Z3321,Z4148⟩,⟨(R u65 Z840 65),(R Z2325 u125 125),Z3708,(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),Z2678,(R Z3933 u60 60),(R u71 Z1163 71)⟩,⟨(R u91 Z1592 91),Z2896,Z4051,(R u91 Z1592 91)⟩⟩,⟨⟨Z451,Z2034,Z3390,Z451⟩,⟨(R Z913 u114 114),Z2372,Z3776,(R Z913 u114 114)⟩,⟨Z1209,(R u101 Z2738 101),(R (R Z3957 u60 60) u76 76),Z1209⟩,⟨(R u50 Z1724 50),Z3095,(R Z4070 u96 96),(R u50 Z1724 50)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1867,Z3231,Z4102⟩,⟨(R u30 Z664 30),(R Z2166 u122 122),Z3545,(R u30 Z664 30)⟩,⟨Z1021,Z2482,Z3831,Z1021⟩,⟨(R u91 (R u90 Z1422 90) 91),Z2795,Z3983,(R u91 (R u90 Z1422 90) 91)⟩⟩,⟨⟨Z164,(R u37 Z1907 37),Z3295,(R Z4126 u60 60)⟩,⟨Z769,(R u107 Z2257 107),Z3653,Z769⟩,⟨Z1109,(R (R u50 Z2566 50) u58 58),Z3883,Z1109⟩,⟨(R u30 Z1520 30),Z2839,Z4003,(R u30 Z1520 30)⟩⟩,⟨⟨Z334,(R u101 (R u71 Z1999 71) 101),Z3333,Z4152⟩,⟨(R u65 Z856 65),Z2340,Z3715,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2690,(R Z3941 u76 76),(R u71 Z1174 71)⟩,⟨Z1614,Z2910,Z4055,Z1614⟩⟩,⟨⟨Z484,(R u57 Z2070 57),Z3436,Z484⟩,⟨(R Z938 u27 27),Z2377,Z3783,(R Z938 u27 27)⟩,⟨Z1221,Z2753,Z3961,Z1221⟩,⟨Z1751,(R (R Z3101 u122 122) u123 123),(R (R Z4076 u60 60) u96 96),Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1876 37),(R Z3235 u64 64),Z4107⟩,⟨Z682,(R u107 Z2201 107),Z3613,Z682⟩,⟨(R Z1044 u5 5),(R u57 (R u50 Z2490 50) 57),Z3861,(R Z1044 u5 5)⟩,⟨Z1447,Z2806,Z3987,Z1447⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1934 101),Z3302,Z4130⟩,⟨Z775,Z2266,Z3660,Z775⟩,⟨(R Z1123 u94 94),(R Z2616 u52 52),(R Z3895 u76 76),(R Z1123 u94 94)⟩,⟨Z1556,Z2859,Z4008,Z1556⟩⟩,⟨⟨(R u7 Z341 7),Z2023,Z3351,Z4161⟩,⟨(R u50 Z877 50),Z2358,Z3758,(R u50 Z877 50)⟩,⟨Z1191,(R Z2697 u114 114),(R Z3947 u76 76),Z1191⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2921 57),Z4061,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z557,(R u121 (R u107 Z2102 107) 121),Z3452,Z557⟩,⟨(R u91 Z952 91),(R u107 Z2409 107),Z3789,(R u91 Z952 91)⟩,⟨(R Z1230 u96 96),(R u50 Z2764 50),Z3967,(R Z1230 u96 96)⟩,⟨(R Z1787 u43 43),(R u57 Z3117 57),Z4083,(R Z1787 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1831,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4094⟩,⟨Z599,(R (R Z2138 u44 44) u58 58),Z3510,Z599⟩,⟨Z973,Z2439,Z3824,Z973⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u50 Z2771 50),Z3973,(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1891 101),(R (R Z3259 u123 123) u125 125),Z4113⟩,⟨(R Z702 u94 94),(R u107 (R u75 Z2214 75) 107),Z3618,(R Z702 u94 94)⟩,⟨Z1058,(R u121 Z2529 121),Z3876,Z1058⟩,⟨(R u30 Z1503 30),Z2817,Z3994,(R u30 Z1503 30)⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1941 101),(R Z3315 u96 96),(R Z4137 u60 60)⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R u101 Z2311 101),Z3689,(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u7 Z1146 7),(R Z2644 u123 123),Z3912,(R u7 Z1146 7)⟩,⟨Z1569,(R (R Z2885 u52 52) u64 64),Z4015,Z1569⟩⟩,⟨⟨Z386,Z2030,Z3384,(R Z4166 u60 60)⟩,⟨(R u90 Z901 90),Z2368,Z3763,(R u90 Z901 90)⟩,⟨Z1200,(R u101 Z2729 101),(R Z3953 u76 76),Z1200⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),(R Z4067 u96 96),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1844 u44 44) u52 52),Z3211,(R Z4098 u60 60)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2144,Z3519,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2460 u44 44) u64 64),Z3828,(R (R Z995 u28 28) u52 52)⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2788,Z3978,(R u91 (R u75 Z1373 75) 91)⟩⟩,⟨⟨Z159,(R u101 (R Z1904 u69 69) 101),Z3291,Z4123⟩,⟨Z758,(R u107 Z2252 107),Z3644,Z758⟩,⟨Z1076,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3880,Z1076⟩,⟨(R u30 Z1514 30),Z2833,Z3998,(R u30 Z1514 30)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u7 Z1974 7) 37),Z3322,Z4149⟩,⟨(R u65 Z843 65),Z2329,Z3710,(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),Z2679,Z3935,(R u71 Z1165 71)⟩,⟨(R (R Z1603 u79 79) u96 96),Z2906,Z4052,(R (R Z1603 u79 79) u96 96)⟩⟩,⟨⟨Z453,Z2055,Z3432,Z453⟩,⟨Z917,Z2373,Z3778,Z917⟩,⟨Z1212,(R u101 Z2742 101),(R Z3958 u76 76),Z1212⟩,⟨(R u50 Z1726 50),Z3096,(R Z4072 u96 96),(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1869,(R Z3232 u64 64),Z4103⟩,⟨(R u30 Z671 30),(R Z2167 u122 122),Z3602,(R u30 Z671 30)⟩,⟨Z1022,Z2483,Z3832,Z1022⟩,⟨(R u91 (R u90 Z1424 90) 91),Z2799,(R Z3984 u96 96),(R u91 (R u90 Z1424 90) 91)⟩⟩,⟨⟨Z179,(R u37 Z1908 37),Z3296,(R Z4127 u60 60)⟩,⟨Z770,Z2260,Z3654,Z770⟩,⟨Z1112,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3884,Z1112⟩,⟨(R u30 (R Z1525 u26 26) 30),Z2855,Z4004,(R u30 (R Z1525 u26 26) 30)⟩⟩,⟨⟨(R u7 Z338 7),(R u101 (R u71 Z2000 71) 101),Z3335,Z4158⟩,⟨(R Z859 u89 89),Z2341,Z3733,(R Z859 u89 89)⟩,⟨(R u71 Z1175 71),Z2691,(R Z3944 u76 76),(R u71 Z1175 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z2911,Z4056,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z485 90),(R u57 Z2074 57),Z3437,(R u90 Z485 90)⟩,⟨(R Z943 u27 27),Z2382,Z3784,(R Z943 u27 27)⟩,⟨Z1224,(R u50 Z2754 50),Z3964,Z1224⟩,⟨Z1753,(R (R Z3102 u122 122) u123 123),(R Z4077 u96 96),Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1879 37),(R Z3236 u64 64),Z4109⟩,⟨Z685,(R u107 (R u75 Z2203 75) 107),Z3614,Z685⟩,⟨Z1050,(R u57 (R u50 Z2493 50) 57),Z3866,Z1050⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2807,Z3988,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1936 101),Z3304,Z4131⟩,⟨Z776,Z2276,Z3663,Z776⟩,⟨(R Z1126 u94 94),(R Z2618 u52 52),Z3897,(R Z1126 u94 94)⟩,⟨Z1557,Z2869,Z4010,Z1557⟩⟩,⟨⟨(R u7 Z344 7),Z2025,Z3359,(R Z4162 u60 60)⟩,⟨(R u50 Z880 50),Z2361,Z3759,(R u50 Z880 50)⟩,⟨Z1193,Z2700,(R Z3948 u76 76),Z1193⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),(R Z4062 u60 60),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z2117,Z3458,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u91 Z958 91),(R u107 Z2414 107),Z3791,(R u91 Z958 91)⟩,⟨(R Z1234 u96 96),(R u50 Z2765 50),Z3968,(R Z1234 u96 96)⟩,⟨(R Z1791 u43 43),(R u57 Z3118 57),Z4084,(R Z1791 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296215 ok2296215)
