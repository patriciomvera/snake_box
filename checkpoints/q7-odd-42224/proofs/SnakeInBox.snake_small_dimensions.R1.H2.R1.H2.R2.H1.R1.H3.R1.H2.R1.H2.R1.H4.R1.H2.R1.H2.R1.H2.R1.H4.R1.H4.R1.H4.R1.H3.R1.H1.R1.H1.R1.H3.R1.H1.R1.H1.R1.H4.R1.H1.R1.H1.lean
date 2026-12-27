import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2486090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 6778363941) (lf 745549) (lf 139104396091597)) (node (node (lf 82209907429036952849055752) (lf 1523770) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433647) (lf 120960574849172) (lf 2056403)) (node (lf 118209782145171) (lf 169328549183508) (lf 8265136760400524181660) (lf 1148555359906676926)) (node (lf 4228112407) (lf 69823216705583) (lf 125909316706469) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3408231) (lf 11074084997) (lf 11074084997)) (lf 12282290339) (lf 14027432133) (lf 13503521126143666995246)) (node (lf 10134659219) (lf 16040452267) (lf 189122443133012) (lf 8389615675)) (node (lf 720660063086346376) (lf 100617327796375) (lf 140202833862815) (lf 3252619)) (node (lf 35736342749213) (lf 140200551866543) (lf 131407143297191) (lf 3359031))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (lf 11812520072) (lf 14027432081) (lf 1974385)) (node (lf 1677893637) (lf 11879702701) (lf 1810525) (lf 68727732019293)) (node (lf 120409073885339) (lf 11585104751532957843482) (lf 141302345474257) (lf 3244301)) (node (lf 123708011454623) (lf 12953575585) (lf 16846266603) (lf 3440961))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (lf 837765199746654370) (lf 14698586323) (lf 1085498367919390896)) (node (lf 30238247673875) (lf 450611) (lf 123709890978005) (lf 14093884496544902398014)) (node (lf 10805813403) (lf 138551351525548) (lf 15772459235) (lf 3490073)) (node (lf 6644080675) (lf 125908377247941) (lf 68727060930637) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 11611185315) (lf 1925325) (lf 139104127590573)) (node (node (lf 14026940553) (lf 1753174) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 52232641372183) (lf 1728691)) (node (lf 963870386419859607) (lf 1499191) (lf 69825498701915) (lf 141304358904033)) (node (lf 10805829783) (lf 106115691405495) (lf 1062975421309026468) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (lf 15503646887) (lf 15906480325) (lf 132507192090799)) (node (lf 10403111059) (lf 8781505959783715651750) (lf 8255168603) (lf 8255266875)) (node (lf 87971199090824) (lf 104465887019158) (lf 140202699579551) (lf 3326211)) (node (lf 53328528777241) (lf 7084410014100092207262) (lf 130857387475110) (lf 3522871))) (node (node (node (lf 1253513) (lf 3252619) (lf 1253513) (lf 1253513)) (lf 32438613270563) (lf 15101206673) (lf 62129856913457)) (node (lf 5704425477) (lf 132504104607919) (lf 51133398294557) (lf 1711436586065690716)) (node (lf 981871590655615122) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3260687)) (node (lf 106113677893777) (lf 17248559281) (lf 16040943787) (lf 3547567))) (node (node (node (lf 148437157003280) (lf 3539327) (lf 148437157003280) (lf 148437157003280)) (lf 1053944579064422562) (lf 14698569875) (lf 1007735)) (node (lf 47832447000599) (lf 3959873587) (lf 121510733455517) (lf 141304358985967)) (node (lf 14832378013) (lf 35738356244535) (lf 1053968771944571042) (lf 3277083)) (node (lf 87650737709102135901454371) (lf 21878194247) (lf 68726792429613) (lf 3227987)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (lf 15369281669) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 1966192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 122060220809366) (lf 8523800631)) (node (lf 1677893641) (lf 93694038668630720082395158) (lf 12913288357932669026334) (lf 141304224686273)) (node (lf 12819095707) (lf 106115691372719) (lf 61029808365607) (lf 3309873))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 1035927981531652258) (lf 1712209) (lf 140203773485287)) (node (lf 1220629) (lf 62126769446959) (lf 14967087323) (lf 16980599003)) (node (lf 50031738724379) (lf 4362543159) (lf 1843297) (lf 3514795)) (node (lf 53330676293657) (lf 35738356162593) (lf 1925227) (lf 3522875))) (node (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (lf 58827831861283) (lf 1728595) (lf 13577312605488510992432)) (node (lf 117108525670547) (lf 132504104607917) (lf 53332555767837) (lf 17249050861)) (node (lf 18143888236557) (lf 12550774941) (lf 6913040483) (lf 3490065)) (node (lf 123705863905425) (lf 55531042086981) (lf 62129722712165) (lf 3227975))) (node (node (node (lf 11678236816) (lf 1277980) (lf 11678236816) (lf 11678236816)) (lf 59926403964965) (lf 6241820693) (lf 1007715)) (node (lf 10256777044239291965458) (lf 12282388643) (lf 123709890928797) (lf 140204578824415)) (node (lf 1302559) (lf 35738356211759) (lf 59930430971941) (lf 3490077)) (node (lf 11476983971) (lf 13356277897) (lf 139104396091627) (lf 3490133)))) (node (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 7315628109) (lf 69826572574823)) (node (lf 5570207763) (lf 12819243183) (lf 6510272597) (lf 2056315)) (node (lf 84122774184073) (lf 93696104730989123407757334) (lf 140202833862875) (lf 1157563658807279808)) (node (lf 14966841503) (lf 140200686117023) (lf 108202919607636519910162470) (lf 3424565))) (node (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (lf 96768164659336) (lf 62128917192721) (lf 1080995317913796782)) (node (lf 1946329107) (lf 62126769446929) (lf 14967070931) (lf 17114816699)) (node (lf 102815008792731) (lf 1531963) (lf 6510321697) (lf 3211529)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 7449960491) (lf 3326271))) (node (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204361732267) (lf 6107619411) (lf 132507192107217)) (node (lf 117108525670533) (lf 16174686353) (lf 68725718556749) (lf 2089087)) (node (lf 10478164982626875818004) (lf 16980123821) (lf 6913024035) (lf 3227927)) (node (lf 8265006124671624773776) (lf 13758931077) (lf 68726792478765) (lf 3244363))) (node (node (node (lf 3288473609) (lf 131952938975276) (lf 3288473609) (lf 3288473609)) (lf 11879686309) (lf 120960574963908) (lf 811059)) (node (lf 100615985504407) (lf 837769598262853778) (lf 139103053717709) (lf 1153061709118554334)) (node (lf 6375612447) (lf 69823350956063) (lf 13134568224772871192612) (lf 3178789)) (node (lf 1351717) (lf 114362498449544) (lf 139104127639725) (lf 3342681))))) (node (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (lf 55528357404677) (lf 876635) (lf 139104396091565)) (node (node (lf 10805715085) (lf 131954281152576) (lf 10805715085) (lf 10805715085)) (lf 3288719403) (lf 1761367) (lf 2056371)) (node (lf 118209782210711) (lf 1387139474911428628) (lf 9298167940976811278492) (lf 141304359002353)) (node (lf 6375596055) (lf 69823216672815) (lf 129757741859012) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (lf 15503515811) (lf 14832771277) (lf 13503584177088541573166)) (node (lf 10403094675) (lf 12819226791) (lf 189121772027928) (lf 8523833451)) (node (lf 87971199107220) (lf 105015642742935) (lf 140202699612375) (lf 3260675)) (node (lf 35736342749209) (lf 140200551866527) (lf 130857387704518) (lf 3408183))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (lf 11812503688) (lf 132506252353741) (lf 62129856946257)) (node (lf 5704458261) (lf 132503030849709) (lf 53332555817045) (lf 1711436586065690716)) (node (lf 102815008776339) (lf 11585104749883086422042) (lf 1153045214564942032) (lf 3162383)) (node (lf 88521223381137) (lf 17248559295) (lf 15906726059) (lf 3473729))) (node (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 14295916691) (lf 9445818464107209818288)) (node (lf 47830433718291) (lf 483379) (lf 139103322218715) (lf 14093884496544365527102)) (node (lf 10537361549) (lf 138550948757660) (lf 15369789603) (lf 3522841)) (node (lf 2886000675) (lf 125908377182341) (lf 68727060930605) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (lf 15369281699) (lf 1925339) (lf 130307497500845)) (node (node (lf 11879587985) (lf 1835104) (lf 11879587985) (lf 11879587985)) (lf 3154468903) (lf 103367511432038389123694614) (lf 137454121795762)) (node (lf 963870386419851410) (lf 34638441930791) (lf 69825498701911) (lf 141304358904001)) (node (lf 12819112095) (lf 106115691405487) (lf 129757741613220) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (lf 127005338427555) (lf 15906611405) (lf 140203907735783)) (node (lf 12013723795) (lf 1450033) (lf 6376087579) (lf 8255135803)) (node (lf 1269787) (lf 100617260679318) (lf 1008928926708973726) (lf 3350935)) (node (lf 35736342732817) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 3359035))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (lf 58827831877675) (lf 16174948497) (lf 62129856716849)) (node (lf 83418980732527781374738436) (lf 12953460909) (lf 68725718605853) (lf 1711436586065690716)) (node (lf 981886983952621714) (lf 12953542829) (lf 1153045214564843680) (lf 3293455)) (node (lf 123705863938193) (lf 17248559265) (lf 15772442795) (lf 3178821))) (node (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 1744981) (lf 974947)) (node (lf 47832446984211) (lf 3691405331) (lf 139103053766813) (lf 141304358887647)) (node (lf 121506572181645) (lf 35738356244527) (lf 1876069) (lf 3326235)) (node (lf 11208532131) (lf 15503909063) (lf 68726792233005) (lf 3277139)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 1026915284114751620) (lf 6241787981) (lf 1957999)) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 118211594469526) (lf 7986798679)) (node (lf 3825410069) (lf 93696104730989123407855654) (lf 12913288357932668993566) (lf 141304224555201)) (node (lf 14966579355) (lf 106115691372703) (lf 61029808136231) (lf 3326257))) (node (node (node (lf 145136608681988) (lf 3285391) (lf 145136608681988) (lf 145136608681988)) (lf 11879637157) (lf 62128917192781) (lf 140203773485231)) (node (lf 15944596496403) (lf 35737416605713) (lf 14832853203) (lf 16980598971)) (node (lf 10404368998033204142098) (lf 3825655833) (lf 53332690051153) (lf 3547567)) (node (lf 53330676293649) (lf 11806208975238511067168) (lf 7449976939) (lf 3244351))) (node (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 5839167571) (lf 13577312605488510795824)) (node (lf 86321931657349) (lf 132503030833297) (lf 68725987057741) (lf 17249050845)) (node (lf 51129505521691) (lf 16980074669) (lf 7181475939) (lf 3358995)) (node (lf 123708011454617) (lf 1459212463857246212) (lf 68727060930667) (lf 3342663))) (node (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 1007699)) (node (lf 87421443301523) (lf 12282388627) (lf 139103322218701) (lf 140204578824383)) (node (lf 2214846491) (lf 35738356211743) (lf 13134568226422340206660) (lf 3522845)) (node (lf 12013854883) (lf 14027382921) (lf 132507057873069) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (lf 1324087980348203042) (lf 6241755149) (lf 62129856897071)) (node (lf 1812127763) (lf 16040468655) (lf 5839167513) (lf 8523849851)) (node (lf 88520954929289) (lf 93696104730988573316399126) (lf 123710025195679) (lf 3162371)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3473717))) (node (node (node (lf 9731907717) (lf 3441009) (lf 9731907717) (lf 9731907717)) (lf 11812520100) (lf 1513262256791060496) (lf 1144046262788374702)) (node (lf 5704425491) (lf 11215908654132681342992) (lf 16846151899) (lf 16846250171)) (node (lf 120407194837147) (lf 11584834533905444192282) (lf 6510223393) (lf 3326217)) (node (lf 123705863954589) (lf 11806208975238511067168) (lf 109412288176133265261609002) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 5839151123) (lf 132507192107185)) (node (lf 702645114753925252) (lf 132504104607889) (lf 68725718556701) (lf 69826438225983)) (node (lf 10478164982626875817996) (lf 16980123805) (lf 7181459491) (lf 3277079)) (node (lf 8265006124671624741008) (lf 15369674949) (lf 68727060930661) (lf 3260747))) (node (node (node (lf 3288604689) (lf 1409068) (lf 3288604689) (lf 3288604689)) (lf 15906218149) (lf 120960574963860) (lf 679987)) (node (lf 118208171548823) (lf 3825508373) (lf 121510330736797) (lf 1153061709118554302)) (node (lf 2080595991) (lf 34638576148527) (lf 13134568226422339960868) (lf 3195173)) (node (lf 3020202019) (lf 13289160840) (lf 139104396091621) (lf 3359067))))) (node (node (node (node (node (lf 141839281831940) (lf 3277151) (lf 141839281831940) (lf 141839281831940)) (lf 6778298373) (lf 181426532859980) (lf 132507057627309)) (node (node (lf 10805715081) (lf 1572928) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 5839151175) (lf 1859795)) (node (lf 819742003801809042) (lf 169328146415636) (lf 9298154428528259072156) (lf 141304359002337)) (node (lf 6375858207) (lf 69823216672799) (lf 129757741858980) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (lf 12282355879) (lf 15906513101) (lf 132507192090855)) (node (lf 12013707411) (lf 16040452263) (lf 1794139) (lf 8523833435)) (node (lf 84122707067016) (lf 855784546461073558) (lf 122610245099679) (lf 3285391)) (node (lf 53330676293663) (lf 140200551833775) (lf 130857387704486) (lf 3424567))) (node (node (node (lf 10268844169) (lf 3424627) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 132505178579089) (lf 62129856946225)) (node (lf 1946329093) (lf 12953460911) (lf 68725987057755) (lf 208915598884972)) (node (lf 120407194820755) (lf 12819325099) (lf 1013431976714698912) (lf 3211535)) (node (lf 106113677893785) (lf 141300197744817) (lf 16040943843) (lf 3506497))) (node (node (node (lf 918828892453707908) (lf 3441023) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430763) (lf 14698602707) (lf 1153054011731607728)) (node (lf 30238650343447) (lf 417827) (lf 123709890977949) (lf 14093884494345342271550)) (node (lf 14832345243) (lf 138551351410844) (lf 15772475619) (lf 3195163)) (node (lf 6644097059) (lf 1026937276964839556) (lf 62129722466349) (lf 3342673)))) (node (node (node (node (lf 10872832132) (lf 3408225) (lf 10872832132) (lf 10872832132)) (lf 11611185285) (lf 15705260236) (lf 139104127393965)) (node (node (lf 14027071633) (lf 1867876) (lf 14027071633) (lf 14027071633)) (lf 4228243499) (lf 122609976533143) (lf 8523800679)) (node (lf 1253401) (lf 34638307581975) (lf 69825498701855) (lf 141304358772929)) (node (lf 14966595743) (lf 106115691405471) (lf 1892455) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 14832738445) (lf 132507192058031)) (node (lf 12013756563) (lf 35737416622125) (lf 8255135771) (lf 17114833147)) (node (lf 32437673631771) (lf 104465886920854) (lf 1144037465621479582) (lf 3416479)) (node (lf 53330676293661) (lf 1581121) (lf 62129454243941) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 32438747488291) (lf 132506252353681) (lf 62129722499121)) (node (lf 86321931657363) (lf 11879686289) (lf 53332555767885) (lf 208915598770268)) (node (lf 1286173) (lf 12953542813) (lf 1153045214430625952) (lf 3326223)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 9224444023324234498218) (lf 3227973))) (node (node (node (lf 1433745) (lf 105563317338136) (lf 1433745) (lf 1433745)) (lf 26941055131685) (lf 51132995624981) (lf 974931)) (node (lf 47832447049751) (lf 3959840803) (lf 123709890928845) (lf 141304358887615)) (node (lf 14832345237) (lf 35738356244511) (lf 59930162520101) (lf 3391773)) (node (lf 12013838499) (lf 15436792007) (lf 110016382146554406048989228) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 6241755205) (lf 62129856929895)) (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 122060220711062) (lf 7986798647)) (node (lf 84626873552489231146975240) (lf 93696104730989123407855638) (lf 12913288357382577635358) (lf 141303419248833)) (node (lf 12819095703) (lf 140200686117047) (lf 108203214782563847118798918) (lf 3375413))) (node (node (node (lf 145137145552900) (lf 3309935) (lf 145137145552900) (lf 145137145552900)) (lf 11879637129) (lf 53331750395921) (lf 140203773452463)) (node (lf 1677893651) (lf 62126769446957) (lf 16846135515) (lf 17114816747)) (node (lf 10404369013426501148690) (lf 35737953558553) (lf 6510338129) (lf 3383707)) (node (lf 87046200935750735069642768) (lf 1441187619047669808) (lf 7315742819) (lf 3277119))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 6107603027) (lf 13577312604388730732592)) (node (lf 117108525703317) (lf 12953460881) (lf 53332555702301) (lf 16980484317)) (node (lf 15944730714125) (lf 16980074653) (lf 6778806307) (lf 3178773)) (node (lf 123708011454609) (lf 14295867589) (lf 62129722712109) (lf 3162443))) (node (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (lf 11068532859376786243596) (lf 117112149942421) (lf 1007667)) (node (lf 100615582834835) (lf 12550824099) (lf 123709890863261) (lf 140204578693311)) (node (lf 2214846487) (lf 69823350956087) (lf 13134568226422340206628) (lf 3178785)) (node (lf 15235080355) (lf 13960265924) (lf 139104127639781) (lf 3211609)))) (node (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 1324114368627269666) (lf 7315496973) (lf 69826572574767)) (node (lf 5570224147) (lf 11745452199) (lf 6510272537) (lf 8389615723)) (node (lf 88520954912905) (lf 105015642841255) (lf 140202833862871) (lf 3195139)) (node (lf 1318945) (lf 105015911309471) (lf 108203214782563297027211302) (lf 3506485))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (lf 96768164659336) (lf 15101206733) (lf 1144046262788341934)) (node (lf 1946361877) (lf 11216124835161333678124) (lf 14967070875) (lf 16846119099)) (node (lf 102814874558611) (lf 11585104751532957909034) (lf 12986944728738600452128) (lf 3178765)) (node (lf 106113677910169) (lf 1441187618644951072) (lf 16040960235) (lf 3375425))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (lf 129205167038635) (lf 12470404365078758055954) (lf 1153054011731837136)) (node (lf 954848892909928580) (lf 8855301943827497320592) (lf 68725718491165) (lf 14093884496544902529118)) (node (lf 10478164980977407000588) (lf 16979959965) (lf 13060772241828668530722) (lf 3408153)) (node (lf 2617548835) (lf 14295801989) (lf 62129722662989) (lf 3293515))) (node (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 15906218125) (lf 117112082825364) (lf 13651140118577370775602)) (node (lf 118209782161559) (lf 1387139474911428628) (lf 139103053717661) (lf 1153061709118423230)) (node (lf 4228112411) (lf 34638576148511) (lf 130307497681093) (lf 3211559)) (node (lf 6778298403) (lf 13960265864) (lf 132507057823949) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3293535) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 1794253) (lf 139104127590605)) (node (node (lf 11879456905) (lf 1736788) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 6376054807) (lf 1859763)) (node (lf 963857191877664914) (lf 169328549068820) (lf 1826911) (lf 141304359002305)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 125909249589412) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (lf 15503581351) (lf 14832738501) (lf 140203907735787)) (node (lf 14161191059) (lf 16040583343) (lf 6241869851) (lf 8523833403)) (node (lf 87971199107208) (lf 104465887019174) (lf 140202699612319) (lf 3293443)) (node (lf 35736342732825) (lf 140200551833759) (lf 127008761233574) (lf 3473719))) (node (node (node (lf 1187977) (lf 3539315) (lf 1187977) (lf 1187977)) (lf 32438747504683) (lf 16175079633) (lf 62129856913489)) (node (lf 5704491029) (lf 16174686383) (lf 68725718605909) (lf 208915598884956)) (node (lf 837756402579759250) (lf 12819325083) (lf 1153045214564941984) (lf 3244303)) (node (lf 123705863938201) (lf 141300197744801) (lf 16846282987) (lf 3522881))) (node (node (node (lf 253969) (lf 3473791) (lf 253969) (lf 253969)) (lf 1053944578930204834) (lf 14430134419) (lf 1153054011597390000)) (node (lf 47830836387863) (lf 417811) (lf 139103053766869) (lf 115457101795695841518534718)) (node (lf 10805813397) (lf 1564735) (lf 15504007331) (lf 3244315)) (node (lf 6644129827) (lf 1630279) (lf 68726792429645) (lf 3195219)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 15369347237) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 14027202705) (lf 1884262) (lf 14027202705) (lf 14027202705)) (lf 7449468971) (lf 122060220809414) (lf 8523800663)) (node (lf 2214797333) (lf 65424633159703) (lf 12913153249393756520478) (lf 141304224686305)) (node (lf 10671579287) (lf 140200686117051) (lf 61029942616103) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 8707854109071898083468) (lf 140203907735727)) (node (lf 7748434236364146507923) (lf 62125695688749) (lf 104576584825608357357961242) (lf 16980599019)) (node (lf 32437539397651) (lf 855784546461073558) (lf 1144036915530088606) (lf 3449251)) (node (lf 35736342700049) (lf 35738356228145) (lf 197919610052710) (lf 3440955))) (node (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (lf 58827831894059) (lf 1080987069898653840) (lf 13577312605488510992464)) (node (lf 117108257235091) (lf 16174686381) (lf 68725987057749) (lf 16980599021)) (node (lf 18143888236565) (lf 16980123835) (lf 1859683) (lf 3457297)) (node (lf 106113677861009) (lf 1613893) (lf 1941613) (lf 3211591))) (node (node (node (lf 1433759) (lf 1245208) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 46734814781461) (lf 974899)) (node (lf 10256777031044749778962) (lf 12550856883) (lf 139103322218709) (lf 141304358756543)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 59930430971973) (lf 3440925)) (node (lf 15235063971) (lf 14027382981) (lf 132507057873125) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (lf 56628540137507) (lf 5167947789) (lf 69826572574827)) (node (lf 1812111379) (lf 11879702695) (lf 999917328870719638) (lf 7986667575)) (node (lf 88520954929301) (lf 93696104703966975552176150) (lf 123710025195735) (lf 1157564759124213952)) (node (lf 14966579351) (lf 140200686117039) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3375473) (lf 84122371432581) (lf 84122371432581)) (lf 11879620745) (lf 62127843418129) (lf 1144046262788374758)) (node (lf 46730922074131) (lf 62125695672337) (lf 14832853147) (lf 17114816731)) (node (lf 87421711769747) (lf 4362543129) (lf 6510338081) (lf 3178761)) (node (lf 88521357631641) (lf 1441187619047669792) (lf 7315742763) (lf 3309887))) (node (node (node (lf 9887797112474236461060) (lf 3441021) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082665643) (lf 5704933395) (lf 141303419363565)) (node (lf 117108257235077) (lf 16174817457) (lf 68725987057693) (lf 1153060609606910172)) (node (lf 10477894764999764770828) (lf 12953428125) (lf 7181492323) (lf 3211543)) (node (lf 7084274890716363292816) (lf 15369609413) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 3288473613) (lf 105564659515436) (lf 3288473613) (lf 3288473613)) (lf 15906218155) (lf 121510330671253) (lf 811091)) (node (lf 118207768879251) (lf 12550824083) (lf 139103322218653) (lf 140203773386943)) (node (lf 4228128799) (lf 69823350956079) (lf 13134550210374361710628) (lf 3359011)) (node (lf 8338730055520019054755) (lf 114362498449544) (lf 130307900350637) (lf 3227993)))) (node (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 100344827939109294114897932) (lf 69826438324327)) (node (lf 82814444134824463330082835) (lf 12819226795) (lf 6510256153) (lf 8389615707)) (node (lf 720660063086346376) (lf 105015642841239) (lf 123710025162911) (lf 3227907)) (node (lf 18144022470681) (lf 140200551866551) (lf 131407143526599) (lf 3522869))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (lf 11141415048) (lf 16174948557) (lf 1144045712696983726)) (node (lf 46731190542357) (lf 11216124826914795126800) (lf 9224371956933029675162) (lf 2072701)) (node (lf 120407060603027) (lf 11585104751532957909018) (lf 123710025212113) (lf 3195149)) (node (lf 123705863954585) (lf 12953575601) (lf 15906726115) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 14430150867) (lf 1153054011731837104)) (node (lf 1237015) (lf 1466419) (lf 105180088500219139439820828) (lf 14093884496544902529086)) (node (lf 10478164982626875768844) (lf 105565599924380) (lf 15504023779) (lf 3424537)) (node (lf 2885984291) (lf 15369543813) (lf 62129722662957) (lf 3342667))) (node (node (node (lf 5436219409) (lf 1490998) (lf 5436219409) (lf 5436219409)) (lf 8707655931444491223180) (lf 990909030104334484) (lf 2056419)) (node (lf 100615985488019) (lf 169328549183524) (lf 139103053652125) (lf 1153061708313116862)) (node (lf 6375596059) (lf 69823216705591) (lf 130307497681061) (lf 3227943)) (node (lf 3020201989) (lf 13960249480) (lf 132507057823917) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p2486090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c4240495586560ca4151895494a3206c2ba4a4f80920fea526c5570ab222ca525c33506d20ba41d988cb1141292617082fe92cf0cdc18348a181d21a5c18a42bb85762284034481b92ce206a3d0c5db0d891d7e425875e8ec710a423c47338e661d8a3a2c74500d11cd63d087350f7a0eda523c5510b292916461830494871a0423d41938326052a520c101065528fe35688948fb31f642024a3d834e0eda515c0a9145528ee15a83bc947306c41db4a3786ce0c9a51ac0fd065128ce021812694630b5c3334a2f823608e23ffc221064d1f6e3ff8725880a1c943ed4a2d8d0227aa0f8c29d03e209a2515c18f02951d864088760945319fc2b088b70dad289e1ef858693f3157c4fc48ef837e23ba512c0fd0655288e2af893c94430ad42f18a1e933326643624a1f8d420da43628a1d919e0ed250dc575143319c4362490d8cea19bc4864a178362245436247d5886610e420280570faa213439e4a1581860c1a3f9c8610fe5284e0e78a1185aa0f323dac069070e1d2441987b4941f084411f4755831a022c03840cb800a032c38d884d0ea928361f084789417157c4b24a0987c21032503c21107c6161a502c517140711942474a0181f201c24ffc1f905fd27f61ba83b491eb23d43d549fb88c211e24fcc20b0b09217e42f88610f2927de163807093eb17bc4f9c5610b0527c606b847c93df00fc1ee83fa92eb1ab44ba49ed891a0fda4f5c3d508f10b2616d82c900e127a6225807093cf022c14d807093cb186428586e293c70b8c17f49e1842e231a4efc2b9087219524eec69b0d89276e171830513b3236436249d79096215a4eac191028d274e1f589130d0a169a372c2150452223c2a8868d0b2d1b8e37286690dc52746353833c939f19bc33a86e08aef19c433a8577139b230c17f49698c5e0b1c33247ef899e1fba3f8c2a5053609023f7c72f060a19d433d86c708e6215c398c84b0fdd1cbe3cc879d0e5e1cc442b87f112d1272e16589b093931a441bf8314938f19d436349c5854609024e1c3db0b05270622a84c708e526fe30c864e937b0fac24b49bb8fae10124dcc2e906d20cfa3b8c7310ee126de1d083a300e126d638289b38a3a1bf24d8c209047126be3408490935b03544d5c4fd0e57117c23d438d8e561f7a1c5c38b071926a628586e0934f0b0403849a5873e0ca2192c22507360c924d1c68508f5268621e854c933f1abc358840c933b12ac253853c9337035408f49998dc2265e4848850932b0e5c1cc8070932709040f5824293230894038498f81aa21c24c6c2f705ea00324c5c20b047d26262af8582930f18242c2476d90aa1db24c2c93b060d260e2fd858493030b3c301866692ff150c2a6818d03ad25f6167824292f710a421386d692f308a411f49778d5a1b5a4bac62b0df51e5e183872d8e5a1e5a4b9c369076525c635c834892270fac249472d8e5a244a4b7c69b0bd21b124b6c0cf08c611f24b5c6a10d8d25a623986730d8d259e41f885892cb0f6c2c3496384120b0410f823c92c30884178832a92bf0e5437d495d918615da1c6c38d00e1256e11283910659256611082f10649255e14c8955831601c24a9c20b0b0d1dce39987728f1320fc3c44951844e01c24a7c92d0b0d25361628070929720e440bc855102d2526121824103d6084a4a3c46108f525161fe83fb08420f924a1c4d702bd24b63428563125a11f24a0c51d092124fe26d86ca927b0fac2d348838eae21e6427876490ef21dc16582cf110521de43b82d710f10bf61d982fd1277229c3df4939819e049249bc84f0f0524d622383fc926706f403849318b061a1423c492f888e1532496c0cf001924ae1ed83fa9033212c40c492985ae197a493c58f0dbd24960e9888a92470b5c33245918b221b7a486c90d076924860c98148923f0dfc370491d80d210143a2884f0fad246e1db88cb06292466278847a922f13bc23d4915919e0ef2407c811101d244e3df83bc9223214c41c490f921220da486c6df11fb23f442f48239096208a3d4c7330f51242e1f185889213218442f49078d661a2a482c4630d15240e2af85a49203117c24848ff90ca1e9642587a491fb21843de48fb86021e7e399879e91f3117c247475d8f2e21543ae48f78b9e1b12420c67d0d8e210447ac86110a123ce067846308f523c626d86c691df074403848ed908219f2475c2d7037a0f3239bc06900661d0c426873691d31f4c3a6c0690e561d32473c05f0121239610082fe91c707c411848e18382075403848df85ae08ea137c33d0d8a09bc1da48dd85b2010c12048db85c61b2c18088d9915e215a46bc7310fe12356171830091a306c446848d3919e0eda468c3b70d8e233e3df885390aa214a466c44d0a91207e430881e91971ef4464c8610f41231e00280690e3a213c3a2474182be056402c812f0e821c86002871f8e421c7a462c57511871e6c460c83f103522fe17083008f8f1ccc3e348bd89ce22ee27c840c91730e541cf835e8fdb21543f648b789c613cc20648b580d601b41d448b3800a101438f88490fb122c627786d6915f1cbc3cc48ad8d421b12455c44d05b21992454c0050e561ca2453c8550f2d2296167865e914701a415f88a18e8621343c641bb839606ec038489f8452090244ec2190c36165a44dc3db08f12266440887b11220da444bc2b50769) (q (ReplayFast.packedGroup 6 0x24443274b618d8a236417f4b5f867e026c5aec33d067e16dc5adc13316b31dac3ef4b578202119c489419f825a067c0ac48d1899e23425aac4110fb12d4e014800c96a30db41db8173067d0df617480e506f92d3e31386b50df115563ec85550e412d3649b87449697159c11685a48b6716cc48e482f86fe1b7a2f6c5ed080a20ba5a4c1af07791f6e30b86de89bf1f6c26f4b4782f60cfa5a2c4d90bc21b0a5a1c55f0b092d06232868a967f06bc3934b278b7209521bec37d062915ee593857b0bba1f2259ec5fb0dad2cee221854887070e141c18744967320943ec4b37835a0eda59ac1a306da0eda599c0c311a905de0bb81790dc12cc635383810c3a1b7a2bdcb270af60f443e44b2f81862c6a596c5dd0fb12cae1b784cc9653186434686dc964f17442a98574964b0f5c2c14b238d1e2222487c90f0ca12c8649d82fe947b0dbc51e4b1b91aa0dbc58d472d8e5a235258fc36f163b23540d88b1b92760eda587cb0f09252c661bb83790e4d2c5e353836f13512c562de8638962702840834b1192961942587c1030a5a123a586c6a7135113363538b088987130c26687de96171a9c1b783b511fa2c224d4c68f13512c2634686190dbd2c1e2188654960b06440cc84be96071424286891c83d309242ac81e8813f115c070809e9603009c00646eb81860c022d1c49509261bac34285a295ff037c4e44afd8866247257dc49108ca103257cc0050f0a095257bc24b11652bd6342848e9583242436f4a558c1a10324edc4ab0e3d26ee12388c692e31a4418948618c62168a42ac4d7035a0562427c44d0e121532426c2b10ba62472425c44d0e12199a424c74d1015211e31885650b99211606f8ac09087118428c86bc864b0bbc104822106560c9c07c839b00e2010c166823881e7033c07a80f3023e0c9441fc04300e120f61708807060220ce45387a28d7b1af425f482d8ac21a2a415c2ef073e25c2414c04508960242217c3d5087a13b4217482585ca0b9c390414380720242079c2f708c603cc0a180ae90231b3436284cb09ba1a743ec48098d0211f2403c2e106291ff617083128ef329ac39087790fb2179c10347fb8d42276a3ddc6b114a91ee63dd87b88f271eec3c947878f761e1a3b5c7bb0ed51cee3dd873a880b20242024069901201a2002c80900091fde40488068e4720cc391445d909211723f5c84910511fa642487f68eff21243bf475990921d623e8c8490fa11d2e427874a8f93213c4dd471d909e1c7239fc84f0e7d1d0e42687428f171f243c547dd90961f723bbc8550eed1eb642a87ac8ea320443a8441f9022107a3a3c8110e8d020641f80808fcf20fc41e47e1907e20923a9c8610ea512be43084ae83d321840f4409f90c2027a33ec8470cf91f76422867c8eef210c33e45bb905a16ea3a9c82b0b7512be3fd84ae8ea31ff4257445d8fd211723a7c7eb08b91d2e3f3845c883f1f8420f44058fba10120f4c77703d1027e3a9809e81031d3c04047478ea20202034c74b00d11d0e3a180688e4f1d1c03440058e4e0012391c723000925ce1988972913b1a5444e4a5588c22952192c2ef0649272617489c895cf0e7c57348e3853a238a131c2a104c52bce224807095e30e5438583cc95df18642a8859695db14742a34aeb87d6168a527c3eb149d2ba63ad87498e9201a255cc4db15712b9e35c87008e3b1c740024ae5807208e2571c7ad10aa218a3d8c7c90f612b8619f87950f5721843d549578116255a56fc2cd134d2b762b181f695b719fc2d24ad982020ca238dc005040e1c6c426877891db1474473c4470a85204e43088ec8e5310942a642c385a60b0c038455d800a157439487bb102520c602288e68e3f04cc002871f0ecd1f5e22485448c43101431087d7109e20c21c6c405071a1e1a3c1c03d024d10b60218a8b025210b401280648ecb213c3b287830266000c12a4ad782060ca256ac6830df92b4e25a84b10df92b463638acf91b20c1a566c5c70dfa0894565c683064d2b2628e870093af083411c479993ae1e62563c6270df52b16211842b0cc52b0e2ff858a8eeb1dd40344ac1816204823bac743109a1dd255fc5ff157b083c2c54abb8c621bea55cc0c715012ade34d86c68ef7213c3bd4ab587d612523a4c8330e91275e4eb896a91cf112c4734ab38c0a198a558c3e507fd2abe31586648a0b05342824aad808e0242555c6270be6198a554c51d135e1bf2553c3eb091d2a9607b849095470ca419380f913212a86112832694fb1a6c53e4a9f8cca199c21585bd08192a7601480dc953712cc258848e953301240934a97884e108c1fa4a9581622a4e024812895230e4c1c88070929b0b544a645c78dfe1bf434185c7064e08a431c4a8f874a0e9c0384a8d81fa049a545c04301212a26223851d0a9529ee53d8578950f010c0944a85844e2a0e31a85a4941f01045074a8194fa0c0253fc0df092129f63cc89d70d8d29ee1e783fe94f301241214a778abe158431f42638b92098a12dc25b03ed29d616c8a73808e0902538c323048129be171830494db1a6c3704a6b909a1c6c00247cd90921f32534c2290b4a1bb41934a6780920902532c5670d15298e30086d694c31a8452fc4d70d8d1f7e3ef84048ebb0c043ae811494bb098c1a44a5b85c20c5a52cc2e306d2228252bc4fd08f5295627384be94a7) (ReplayFast.packedGroup 6 0x205440c8439103e20ec5238cb311d114ce10a8229111e1a3430c85ad18aa208440f881710a620dc655864f10f614cc3668cbf86b2224a65ec10108ce124265dc5db0bbe32e64498cb786b221ea63bc2cb148231dc006804113ad31de3ff8c77139532d6645823b18f30824006493d845224f4343822918f132ce2ef82af0ca132c61ed89f2937f1a1c56b494b8bbe32ac4a589be95af2a4456b8070995f0bbc112839b064d32b623c847b005602840064cab8402177c6304ca985aa00e41214ca7866621fa652c009003e2f0c01582430b0e0a5c2af8230932f265c2664ca38ace088c2d2487d98622f82436c32b032a0c9a435c87d10d621b2650c69b0db916ee30a824b0b7529162ef8201148a318264fc2f3020d327613f8362993708041824c9989ca12fa64bc6690d893256283853c990b281c1f18c850ac2324e27d8c9189d210325dbc47d08f60f3c2608bb70ae5323e625882a991b08941d2832696cb176c5b28c62991708ec010824099130b3401c8c87841a090a3ffc2f10ffd321650380d90d0a11fa641c463014211fa640c5c9069131fe02083df07f131f60fd872098f7178c4ee4c4b8152312a63cc327048231de0238a90921f1a3430c85db0b5a243c3288367106e0c9c40f821518a91b6e36d853c98eb0104639c211048531c6212844e921f1a6c2ed890e98db16b46364c6f86fe2c32636c5db16d131ae42b88190af110a621483e49037176c40d8c6298d30fac1fd4c6790ae25ba632c62f0df5318e2ed8c6087071a441c187450a1a1b82237c6c310ae20642bc846f108131862a885ad0ae921ae198886a98b3176c34d8c5898bf1a345774c5185e6314262cc6c318a71a3462c4c519522314243ec33718a621f2628cc5100e131760388995079a063437e4c5b8b7a18fa62cc61910a2207c62a4c5785d20dfc18d4c558aa216b42cb4c53866621b2628c0ff0651313e0238242989b2bf432587529897063c083424f8fb2093c3934c498a321adc37e453590b21f9c42889090b5a18644df85350db92b0634d868d0c3227745b48851075e2b02623c4cf0d8d311601183e48a5f14bc2a24c438476021c11f4c418d36297a61fc337076d29061798a40987b084461dc20b001930e6453885305fe19d436546738ce61b72570c2e30d422b8417f4c378bea181c2064c358c0217c42064c3387d616a25a0c6b7168111a623480a3097d30c634e85d70d8919de33b85728aab154c2aa4c2f879e1202616c2d5058a2a440388c2b81f20cb2614c0b106092f962658be4984f08042f482ff184b19d436247cb94d61f2c1e94c238c6a0e5c37d4c2181f2049a60fc1290312049260ec229048204a4092818913ed306e23d847901620f3c4ae830698330a241428596982f08a419349758e0625d260ac04907f9304e0fe8205104a1c7405c8300839307f439041b9839206e2608c6250aca2baa607c6250aca16920dcc1b900e13036223866493d32abc60489e89817147438486f8981318ac37c81990df5301e09d84be980b011c1fc4c0385560902600c7a31192214c3de878d076d21360fd8bd48f1b0dc41b9874d0e861e3442684c509a62f343ef82bf17ff1a742ec86c4909b1d0c3c686c70d9a1a7434f884d123a17ac15f4bfd83620ef2487c5ad121d2fee2ed89dc9037206c4ee4bf994da23f451c4bf78e8a217438e8bf58f3e2fce0fe82fe97e30ae4426c5e110992fbe0cb810497bb0c045ee86c68f4f1e9c2cd4bed8a3a123c24a868108ce04140ca86fc8b470fac2d14beb898e2472487cb090c32243a5f4c0d509012f9e2628be58d3e1b1a5f1c5e10d992f8636386c5083213143ec4bdf876a0ef45c48371036624725eec0b117b7130423d4bd992ce0bfc060882497af13c42a34bd58e8a1c9c38e8825016a0c0256ac189031a2b525e9c08d07ed2f460588128979f0ddc1bc891c9797174c5e54bcd8562213448e8bcb8d3a1b125e4c2b90562039c3da4bc787b6162a5e2c61d0c2e24725e1c01f005208fa5e0c023005a08fa5dfc2a707552ef622f889a9777124419582a303320eaa523c5ad0d1a18645234aef8b5a2bba5dcc0b108f52ede40d86cc976b27741ba88d297670fdc1e785729763133c3664ad595aa0ca25d7c493091e065c5d6c0a102092e565ca8a38884f109c1f24bab961219c42ca40578e861cf402b4ba982522e9e050810a97471a8c5d143bb86ee0ac41dd4b2d8ba22cb25d2c45f08f12c0e30c8b090dc61a8c5814ba38d4a24725d0c4e708f52e7e35286dc93e30f744f84afd88722bf25cec28d0f692e6e333865d053618fa5ccc1ad0a792e5e0d680c7077a2e5649d83009727030c41e4b9190261e525c7c4270b152e3651f8b3c92231abc34546c98d9224443294b8b86920d340a44b8986e606941db4b87833a04a25c2c2a3054a1bea5c1c20506052e063488331018e2e024fbc2d913ed2e061ba883c96ff0b841ba83148e7f05640af817d00b21cfc3a24a37842a28da474c8e907d12df60c4810496f7111c1ff47a78fc21e9a5bcc4ed08861532579c5470a9a14845794b7789c214642a34b759012109c5214b7388b2116c4594b7185e22dbe179800c95670b4c2228ab296d70f6c5b5858696db147447c4ac78d761c241cf8ac696d71a1423e4915922a1b325b4c9dd16cf24443284b65918221643624b638d8a))) (q (ReplayFast.packedGroup 6 0x103461b86950ac220b443f858905e20bcc5a94d618abe270c61b846109ce226a669ca8f0dfa1bec2948c698c5e01c2617c6690f41303e0dd8af2827f148c232813f097d2fbe15a8bfc976f18ac2d248fb992e2edc42e80b111f52c7e5f7848e94bf19a452f4a4189e22ef247bc85711ed231646282fe888301041ec8c68807700ec1ec844107fd246661785789223179c26f42718d2221fc346888f0d1e22246ab827091bf02c405e891910e109c6445849f1222224c4458d61110209c4442868f0d2221fc346888f0452221c6388a4110ba1e7c46f80b1017a21c41ab887b163e008c4488c0f19a52c7e33782ff11ca07e4505888c91bf2354537802303f2237c4484a418d1e31c444388890d2221fc346888f045229044498ab713ba130444d888d1a0225bc16b8cb510f509c6334866f066e06c458f836f1a92030405a87bd0f7e1eac4538853067a0cfc17f8ab713ba077c2db8271094e1de26b0c68f0d2221fc346888f04522444449888b0cd219bc1778ca1064e22141b38337093e28e44438c710f7e229c4298bdc92231a4443f868d111e1a3c44489111aaf08a45ab83eb140a169c2b28567081a355c00649119222357e24f888a92231afc348868d0d1e1b6448888869abb11e4015847a963f0cdc58f49ab816202f44d58870811f022404782409ab723644ee4d5998220fac47c8a9709621032587c47b08f200ac1ea8b71001a10342b384bb89761a2a488c89308d631c443f8889111e2c3c277891108f129f653e82fe8d7b139423286bc9107026c099888301e1355e1ec843d07e9244648b802b16ae0fac1ea800d140a103417885671221355601583f69aa70f7c0064b0f911e222443f8c71110e0fac59788f9161e12ec258868b08f211ec0158b709aa319bc590cb210779353e4478889144622326a6c3db0901352e443887109fa224a6a4c36f076d351e177832a965f159c34283eb122623e458784b1165d351624f88869a871dfc58c4d4183fa2f5269fc0c711a934f61778a349a7706cc69cc2b9077934de0748b929a6b34d43634b698c322da269ac33f076a34ce2538bf09a6313145f84d2f83ba231a696c255068534ae2f08d2989ba1b32693c5e30d89339e67383069a4b118c0064d2381ea0caa690c369166d347e0d9874c99db0ba4676449781be125a68ec79f13c525c619882e106ea25c268dc7c9055a0acc3a24a4b834e292a68cc9fd119e277268bc3010162120268ac2b51621344e1708331139b32ac10089cc9623177c65585ad16213446170833105fd343e4368caf00e134361da88cf12dd342e49d88be86330c64337831094371e6c45788c110ae286a684c22d064d341e43186de9a0b19e433583129a07030c437425b8446096a680c88d1122176c4494cff89e2151267ec69b135133de2fb8cf699f70b844504cf98bf2103267bc60b081933d61ea84fb08f133ce1ee80d908f93096612830099e302f40d3879699df22544458709112133b61bf897099d7229c4298ce9938e0c02673c0c510491f563ea865499cb1994212865e95c308045704ce383fe2092633c8af18cd33862f7858499bf1a8453788d90d952a962338aa499bb1d6c0784cdb8bce336626986cc99af131448e4775836230fa0dac775036933561b383690dfa1ae4440425b85ea159c104825a99a7324c23d4b7f8d222dfa2f9c6050be610322e1c6bb0b860d2235ec1410d7933463428582999f28fc664c4e70dad32fe3848cbe8a6b1a3429a4b9386662e4a05bc3371665027e05b809e922f117c48b4bcd85722f325cac337172932b61988cc895cb08445724b2f8d0a32b256ac337165d0bae1d38ad483d30bb40f4409f85d6027a49ec2cd1279315e3488c56999b157c5924a558bfa2c92421c4e1108521862fc8a54908f1ad442345b58aca21822aec5b50ab9042e60f810a99970f6c23e4cc986d220f239ac7350ff9331e46c86cc998b01ac021810b024d330e27084ed081933062d68bb68a23202c2884c4d8c9a313265fc44d0a96150c0458a9e98e3221c22f888896df01f403d86528a670b2c43d4023994e0cdc4428533111a008c440838905de23a43ff8329195e040400682111851008e01188e895cb0f7c63f8c710b1518de5078b6f064d008e31b86a7194e14cc4468337110a20dc44780231652089411088690f3e1ec45728c298552314456b800d0d0e289a572c2e303f2084400682f30202119c1948367067e04ac61480ae8c6f329c299888d066e2214283850b111220dc01182210c6e084465e800c8c6f329c19b88850a6622342858889106e008c11285070c6e2b5c3448321092118de19b888505530b546274023911e0b8c19c86410db2008c17887ff0416158c1b381f7099a0914133c8690f622742011ca41001a08441338a91065a040c19380710d0e18dc011426785aa2b92011c211058a0e441548239004616242e1827704cd18de108863d0c6e0b142de82390046162265dc0d9001932ce100887a99430e2463bc2ef064d24f61068ae48a670cdc4428533127a223c34686190b5a32cc40a8cab10f623a4447868d18ee1b944118865194232fa659c9090dba32843538893137f0d3c440493d906e23a624e8888906f08a447445338a1614344448cbb0a6631dc43d8837111e23a61f5893d0b4e0b5416289be906f18642d68cab1296) (q (ReplayFast.packedGroup 6 0x152c2a1819d0376130427984e3076621c4239840d0506067c09883d10b62247211bc497000609c444a86930a3a14c433786e911262a0444380c30dd61e7445788d710ae33e44488cef046d34b6624840c846f19b433484470a86130423986cb079e173c2c58b7b046e199a67cc66f110a1ba44498a81110e1bac45788570f821e543d580c30cd22d1455c8c970d8e21c42f184c710f633e468bc351110133e6334866f16a2325c5e58bf10e5a0ed40d7836b1239330635a840c91f71bfc4558a8e8dd3125c447869510fe000c13888950d261474086866d0cde1ab438289171aee32ec4d98887074a030c375879d11ae1ba42fa856112ee130423983cf0b051ba631c840d09c62e3224bc8fb04e21ba444a858d000619bc442887f110e1a5c37588af10ae330444684971a9d330643f8697111209c444a8531021a0fac5f68cef0e0a30bc4494497842a19bc37588af10ae1e5446480030d2e22242af8cc10c6218ac2d08891092e224c4418c96892f14743828d7719aa103418c8465092d33062af8aea99771ab438286f891bf18ac46f48fb88d609c43748895000621fc34b888918e2147455346e99b0623ec3748887000630266ab8adb8936222246fcadb18151ba64498229000609c433788df060222bc42b8c090cfe1ad435b85a5081a1ba437884ed1add30266048d85185e223246fc22911bd3026298889119de18ac2238c09115625a403848df816202f446f88710d0a118452985a507aa3286318840c95eb0fac57a85a691f7000c6ab8d83111223ec516c49b110d23ee0018a2d11f52f6e0688cba95fb18c42b285aa945b2a3c1d286ad09de1c14458804708922bcc2a183ff039614644bd8cf9117123ee38286ad11621bf437d8c490a4218c431a840d00e210944bd804707fd000e00187939a8a222a275c4eb09fe103216dc8e50bd22762002c5f50b11000e00286930006360c447879315fa0b6a2ccc2150b310b6e34a887f11f62f6c38586830d6a1adc6468ad7081a0b6c5164bdb8d2a21fc47d870b05ae334c4af80470896199c154862707fe09ec1ea861091f72234449845f0cd619bc4488d010b5a23ea587c5fd08192bf66c18003000a1e4c54088928f27223c34a887f072a1a4c33787070d5a0d6c1ac895f0dfa21c443d8523017a0c043cd88c10f26223445dccab112230d431388bb12ed1e4e3568d610d272224349888e8f2308a4078cc8b16e100160788d830f261e44002887f021a2bf4315845f07d62ebc6ac4afd9126340464b885d0f3e22fc05880bd10e2117c1f58d8108f616d46484793821a00143c94a5f8a461032441c5cf0bc616143dcc20f10f51e4e22f83eb07b62ebc23e4791821a2c3c6c742bf8bf221ea078c0031b060434334866f11121a5c43f8229072a3284193832d11021a0c34482f31af2362c083888d032e1bf438388931a021b1442e879f11ca235443d80bd06ae21c2033c4c50ef10016114845f16ae0fac24785a70b6a148c2b3800d08821032001cd83110a222c57e8d17111e1a54660864111d2120c0d886690cde2a0444680030162030405e80b510e2019c45782ff11ca07f400287210f2221f442e885b0f8e203c5fe83b706ce0a1c15f807f01e11e1e294849081e3117c6c0847b098213a429e840d0a0e1ad4313870080cf117c334885717b61b1a001c1b104e219a433783010f2a1e7445787ab0ec21f0442b8bfd076e1b143638a5f10fa30c414384190bd213143ac87df0f0e1e4c3dc82bf00ce01e41c3811501e2220c0018d2c9983345c447888b15fa3634058889111d2117c35f866b150222346808cc09b1b1afc334866f060222bc42b86c51502340268bcd8311162bf4474866f1a2e18ac6c68d911b270c040588d5995d635644d14d9188be043433488af10ae1b1c1f58aeb09822ebc4d14d8d845230ca5facbf510b9345e6c1888b15fa23a44488c1b88be19bc54083eb091e22342da8523185e103442e83d5152e1e7c68b4afd9126360c3568d8d111e1a4c444888515fa2244381869510fe334c16c866b0cde3584023844b111a26ac33383ff13020c042e783cf10f61e6c10088c10af12bf66c18893111e1ab4445846b0d2631c44448695112606c4138810d0cd619a43378d61111a26ac2d68d87060221ec3ca879d115e1eac3b8880f0f820ef469d83b705622bf423d8d5d183607f4102835d06a6036c440809316a2231a57ec89308d613046a584f909ce0564206817d0b621ed43a681311016145628a8afd0a7936364498d83021a36246c68d8f88be0fac2478baf0b6a148c45d847a9b1b224c5878d829b17157c5038b710d152c3e22f83eb16ae123c2da852311762c3a6c4c8e91115361e10082b51aa136162af8a0b140e30f45b889049b0709c444a4d8188be33d26bfca09174935f627689a09af70fac5f64d7789e635da6bcc70b0c56257a6bbc60712ed35d61ad887087c30f84305858a85b70b6c2258a9e9ae713e42738d718c4e10324d2c2ef134935be21e8542922f1c1448b4d6d94360bfa48bc51d08be13bc48b84911aba151c050816701b535ae05080da9ad318ac32e4d6787ba12026b2c6b905de1a2a540c46b0cd219bc1ed8d65111e1a4c638889b08fa13040588a809acb19a4337855f1416270c0fc85cf16c1358e3818b3c9ac3117c1ed889b1ac211f427c84e7111e) (ReplayFast.packedGroup 6 0x12460d8a4f140a16d44a283d908190096335823710fe327c4468885066219a43378893004a0b6c43d4025846e21fc34a888f0a621c642cc862b11261a5c44488850662000c43786690cde0b3c0128ab910e2168c4188c3312a303ec4a84025846e21fc34a888f0a621c642cc862b11261a5c44488850662000c43786690cde221c63880250d8e21743cf8d928cd7166411b887f193e223444287031122015c659887a80af0cc4335866f0402177c6c382b505fe06940d981ad0f3622bc3c488c10f8209d42bc8c6b00ad32ce65985990e06224439fc23710fe2214198826b082e19b61ae8870882f19b433781ad172e031c26882b905620c043ce88af0ee2235c3e0815f08e60edc20b80190e7d32fe30685f9081a148c2328aa6996716643818891046e21fc34a888f0d2e222464f888d110a0cc4001886f0cd219bc4438c71135a21c40d68d8710f632cc1a9888106d20edc3de87bf0f56229c19e8301048a02c442388bd08f532ce30685f9081a148c5534c9f8b3208dc43f8695111e000c4378697193a22224c3c20f130d32761f580491446168c1fd822301ee354a64bc123025203ec41f4c6b86e20ac41da4c47838601c2127c6690cde0bfc12788af0f82215c5c486c51a621b1a5e8c25d108d093e334866f05fe354445781a503661f0442b83b50d8a1b1c5e583710bc2335a126c669188d08de2cc800310de08dc07e8271000621bc11b80fd044a093c021812703a2093444546f58d061a0419486f509212bce0e1811f127b034c066800c849f03f450880710d121e1a126c00310de08dc07e8049024e2694440808b049a07e4121424d800621bc07e8049024e070c438808b00e6067409280b1044219b4334866f060a1e543ce87ab0ee2235c49e800d0792024c0678367110e0cfc19e84d1026204b4239815f082e00641278721049a094448e493d80920c7e0148242846f000c43786690cde1a4c114893d063e222c5798893046e03e407a8a83008607444d88a6510f622442f186c510ba1e7c5e8830495e70c7c445800310de1a4c11b80f91506010c11480f503a201b4094870515e62f0c27b84ef01b90c7e001886f0d2624f411b831f01f203d44498a830452010c4d8887b0cd619a453a8979011e224461e83ff0bc622341e78c6b0d8924f61148c9706560cb45b88a8f141e24f4659888c992f07e411480f918862a0a532c9f7113d08de3498229065608dc5b8431f800621bc349822904e203e454180f511120124120808f01160ffc094831f08eb1264443431f8d5a08a4646831f07ba11d4532800c80af105c00c8056950708a450880710d0e2a0a4d8c93d059a26c40064c8d8ffe0c9c006868917860f7423e4be989fa2fa2418c1c31061303624184cf16cf221c63880249503162430585f7081a13844fd422d845a169a508ca8f1545262e110898a922f084402d802e91c324ec1d941d980da076245dc82d141100de01b8128901301140e181288c6f2d9c36245998b322254348887e8b33000c44a886f0d1a1a3c4478889092f08a407e827186560cb4134c03b16e108de01e8229065a0cac3c88bc312ae047a01dc03d0f0604944ab80290471009626084d7131e11ea001c27100060cdc6538895110a0e5411b8693004a1c344d98683191a2b5c4708a10804b222c6a284970c6e000c6538271112a0cdc44282370d26223c45d845f072a1ffc1e483dd00761a0c35c86b50d6e20246468ad719e63574134840d004a00a416a842b193900ee1ca87ff0792010437e895f0a4614a4309894d0b32334c313803b08191666449888d0cd619a44488d010b5a2d8c64b8b65086221440fc83f7103e08e41f385989177000c6538271112a0cdc4428497111a18dc11b888f0d260e5433786ad06b20d6c37e895f10f621c42918201017a0c143cd88c111751ba629186fc8c6f125c44682370d26000c19b888504e2225438388930cd2329c3858891111e2d94100887b059607e41ca87ff07920104121449780060cdc4428ca704e2225411b8693072a1ffc1e482110c6e089461443c996e22b6400642378006329c19b8885106e000c19b888504e22254653839504520cb4086832705e6041c0cb823707921e420cfc0bd10e1000e0cf800304e2225438684970d26223c28e869510fe0e5437e86ff0d061ad46468ad70c72238416a8af0892f067c0018271112a1c3408684970a3a08dc6bd44978e1a222434b887f04520e5411b832d064e148464f423784520e5456586fc833f000c1388497112a1a4c28e85310cd219bc11b888d033e224c37488870dd622bc42b8c2f112233bc223854309821b2c2e785e90cce23ee167887a8dd323ec0cf8237092e223c34a887f000609c444a86930a3a117c24886e902061c24317844700e232fc270854291f7067c4498237111a125c447869510fe000c13888950d261474298866f122e221c37588af10ae30bc4488cef11f5245e0cf8237092e223c34a887f000609c444a86930a3a117c24881030dd21c244fb8c0c8dd3224c44680030cd619bc4488d010b5a30bc42e88570f3e20641808573016202f41e78a5310e1067e11b888d092e223c34a887f110a000c13888950d261474086866d0cd219bc3568705122e26cc4438367073e0e9454780c30dd6220403987950f3a22bc3d5877111ae1f0419f833d0892)))) (q (q (ReplayFast.packedGroup 6 0x9521dfc09501950b6e285822913521b741b38613064e1a1c2d2424d834206ac393423799ce0bfa117c93b13c508b6069800c84572cdc47e8b1683e72d1c5af41d38ace08b2010c021005a0fe209ecb231129046e09e80ae810f08a45078b70808b00ac2c3402583860482001c003004a21bc11b80450d26223c3468695112a21fc1ca80fd06520cb434186fd170a14a402bca1300e1011611b800310de00940f98893049a225402281cf038a074c0de813f132a21c444586351846096437f867f0d021ae435b840d0a56220428384d7033a298442d880f0a7a10c41f589130b5603dc08d822b13da0f640064045845e093444a8237000621bc0128045112218ac02b8397132a0efc0218c97024e090c4c980f716a5015e2cc83cc808b07cc4498025049a22540438995072e011444685db000621bc11786690cde1b1442e8c970f3e02c402b8304810f021c11b824d112a096411782db081a000c437804507d601242208944810f07cc4498045111a176c3bd4045804a000c437824d112a08bc04383990089166616485290dfd021e11b824d112a08bc01283cd000621bc04380fb1299021e1e6855f024e25345428529135e021a117c24d112a08dc001886f004a222434b822f10fd01162af83eb008a2bac2da85990dee280c206459987d60f5c1fd42db8d6e1ba212cc6b5157507ce012800310de08dc12c86ad184604fc44c887f0d2e07cc235888905b626542cc80f7192e0d6c06e8029195116660018a3310dd0b6e44c887f0d2e2224012800310de096411b86ad184604fc2cc41f391121ab44438c7105b618c42b286fb0df21a2c1c7891301ee123417c81f315f92266012800310de096411b86ad184604fc1174599879a1bf4294894c810f0f3437e80870a5201c2117c395079a08bc07c894c84b32254126c025000621bc348887f0d1e222407e824d039e2a441174237804a08dc447868d112a000c437869510fe1a4c1ca80fd06522dc41968783039e06f44c84237800621bc01282370b3211ac12c8049108e21fc34b888907d6168c527894501f600b44a68242908f08a46168240808b157c5118aeb008a0a940384831893222222ccc025046e1c1c449870b000621bc44382591a0216643bd81cf037a01c431a822718651dee012800310de2234334866f0d8a21743cf8a930162035c0678c9b001a21ec11182cb19691666001886f004a222434b887f0b32073c0de8a828b33222434b887f110e000c437859900491cfe52886c48b330e5411780f505460f1e06b803d025109661e38258882f1adc2918700878f000c4378c9d046d096612c888885472dc4684800c84b308dc012869710fe0e542af800310de08bc07c8a69129a1e42126c22f024e010c5484237804a000c43788950d2221fc347888901fa08bc54883c7146508be194832d16e208bc3c1813f839e24ca02bc1f905510096012823710fe1a5c4448695111e000c437859900ae222c126813f1121093628e862b1816081c37f86810d721ad424888b5081a03ec22180710a860a64562413f849a22342cc800310de08dc43f8695111e1a5c444802500ae222c09f8893110a147466a8331185e21743e383b7033a152c57a8ab508922542126c599000621bc11b887f0d2a223c34b8889004a015c445813f1126147444283310cd219bc12686310c6a23bc2a58aed084610342728b7710e22ae4443424d8b32000c437823710fe1a5444786971112009402b888b0a3a1be437f86810d72124445a80fb00e20a8c481413f8a3a32ec318863511de22dc57640578b3208dc43f8695111e04fc448862b110a015c44980250d2e0cc4001886f0cde09644468417049a21743cf88e50be7229443d424d8cd21b1c1268b66882f166411b887f0d2e22240128695111e18ac1038885066219a433785cf0d8a21743cf88e5062317cc43d42598b3208dc43f86971112009434a888f0c56081c442800310de19a460686c710ba1e7c68881f91686093e2fe85ef0819081e35b85230df104fe4428057112608dc43f8331049e1a5c4448695111e1664337813f111a30bc10281fd10ba1f1c3cf8d3b18d62e2418087450e3a02ec60d8886827f221402b8893046e21fc198824f03f2009434b88890d2a223c001886f0b3219a4337855f181a1b1c42e87c70f3e34ec6358b8906021d14103813f0b09081e00d855f03f21904198887b1132225c0fd86b906ce335438e86fb0a4602ec31885871412221a09fc88500ae224c11b887f066219a4001886f0d2e222460686c710ba1f1c6358b891a761d143bd824f0cde1e7c180801b10a223242b580250b3209ac67b852308ca335424880df040e077418840578b321ab4012823710fe1a5c4448695111e015c448862b0df2148c61a897707d6304454b840c80af009411b887f0d2e222434a888f110a0cc42cc813f111a015c43d825905b6221c65f841712ee19ae275887085b71ab422f88bd08f20fac4bd8a5f11f1096635686310bf2211c5e886fb0df209640cc83a8827f2214012823710fe1a5c4448695111e0cc4001886f0b3219bc16d88870e7e21ec15a8b9710e21ab41f58a230b6a088c52784eb12f60f7c206813f00190b6e11b887f0b321ab434b8d61111100962cc802511161c1444986d919de327c11b887f0d2e222434a888f110a0cc4001886f07d6) (q (ReplayFast.packedGroup 6 0x201c04a85989053035c49647a992ba3442012c0251129166619883b5076e1ff403d82851a5d1646198869b05c22ae41ba85990b221e543de88511a2222fc41489dd156e006c05d84c709b21de452681dd0cfa1ea44b8459185c20dd44648909102616444b848ff86ea2324484892712e120a61ba83b7105205d40bb88ff16fd26a619883b5076e31ac03d899b834208da4a2c619103e24245d547f58412088c11e43f18d4e2cac585886905720ac43e3879f0f620edc1808b5107e10096012888a800b158400243f1818e06d2049cc6711c9013e2308ba0804b22140278093004a1fd4235810d10fe0dd419888931112273c67e88690f3e1ea41f88d108feb024c22f8025009e21fc1ba83311126273c43880d50fea23245bf804901be11ec0b4899a8feb1a6c19882e10f2a21445ee422b842a315a027c093146e0dd419887f51112142c4a281ad04562cdc39a87bd0f7e2324484876d114e2dfc4d486e301d603b435186a50522280c45f81dd018a1c7439087450ece1f6409a84d5009e056a4a2c87117d20d741ed887b06aa2234440820115051fd651b833106ea024c08689ad10e206b459b87350f7e229c241833108d6344445f81dd0172031438e87f509450fc64b88b7f117e02541f842378e8a1c9c609823688e307ec38e4093910e024c012847111091dee09280df18ad14e65c383b888e321fc44984cf08e114de1a8887a88e30dd455b885110ba24243e38a6d0a6e0cc41db445786621dea0dbc7df002622a2049c887110a20c451b83750662251443884830cda21ec04984710a721c5a049c33106ea024c3ca87bd117e2e2405d8a6081270cc41ba810d119224245bf8093111a0804688879d115e235c3e083b5076e2e2456282b3055a14dc05d84570dc211cc1e88ba2812723244b8821506622dfc06f890900920dd4086856b1a9e024c10b8d11117e07e40ff80b1017608f438e81210eae06dc07789f70a1a224430c86e2958b0ed45c482b3055a2ba40774abb81922e0a541c9e310be2c5a4a2c1ad1289298619887950f7a22fc68883b5019207ec15982ad118d024e19883750f2a22bc46487c116fe25c45c483b5042a086415582b30e4e08f43ac8211041603bc049800c94af18645884a37804a21fa511c2f70d15279e2b382f5120d273e0d684d7092d268e1ef858a9323114c22b80ee928b221c3bdc0c70e2f342c1db46e9928a00b41fd4535818e22fa295c1a51a3d125e4698ab682370bdc08d407d80fa06d208dc46702350fc600d81dd01950b6e350852a804b009444a422d81ea04920ecc9f705b203e44aa8c20814f0ac448e402591162214053871711261a6c0128229092e09c444480f909320b6c443886310a62adc62084c110e2035424089a30b4a169c1f8824113ce04a2012c893111e07641f688890a16009443881ad1882135c42d880f0a7a012421883fc804b224c24c88870d36009407a80f9009224ac3bd83ab1a02224429a89dc804b1264012888683b3223c34d80fd045a1ba44388049035a3104093885110ba24243e38a6d16121b7c1dc85071122184c15584910cca1a2451b402581aa04940918025007a2dc44aa40a7910a07640538497045209c4444887101ea142c0d68475009232344bc824106ce07e41558957077204a43de87bf0162242445389cf06090766053849704521afc0a68271111203e424c88871a9603540ec835513461a242d28bbf064d08b64c880cd04591dee024877a93cb186468a477b93ee27bc5114485809224aa1d5c88d07f6262c6a941d981aa295a053c0a700921dec0ec899507da223c44488710aa206b453080f501f2279444086a706de0b8c58b886910c6219c3e387770fc20ee424282ab148e0eac44849e585de32bc03889af1122279440a8cab14d30d4c43d4a61809224e64b081251272297e06b800c87570eac511c993001907663bd80fd0092049c5118225014e15ac4b0899114be076419483c90d1200a424887550485297e02480fd12c2049c69e8957048600a41a982129447351c0ec832c8ef70124053856b144608b44ca80d509fa2fa41ae8809025211ec1ee86891546255c4a440a78ef6029c1f68a51911a01244c583fd07f60f7c0068b7101ea049c51bc08d12a9029e4c8888d009203f40938a1303b2255c0538c75127207d2509c04901fa049c194832d0d122dc411284910eaa31d2053c04901fa049c17786b31a7a25544ab808d18ea090c1ff80dd0b02029c345477b8ef62232116c0fd13222584116477b8092288c4c5800d1426034c1f68c1f0ef5288e07a80cd0249284e49e89908a570b8c29548c58cea19c44624a0f8ac217324f2c619103e242462a8a3713c9280e1db87bd0f7e242445389cf05fd27b61cd8070935f112c1fe499588ea22224c8c0fd122e24cc092495181fa117c5b88bbb065107d617780fd08be351c00681f5120d24ce01f8b70922f03f40928123010a255247ec665112123e61178d48916b082456f8238875703e402489f70482090c19183210042112c55141d9831607641d54899844a08e2414c3b7076a01ec15681b48ef70f7c48b8ae513ee31d2337c03d01a619ba012c04300491ba61b3836f1a7a2202337c11f036e311a2dac04913ee20a44c98b01048516662ab861f0eee341a295cb9113c511063d58813067e0d0c2a9836b169a) (ReplayFast.packedGroup 6 0x251444086a705c623544f186e1067a0cfc06481df02a5276e5c1864102f2192c0a88b010a620ed415c82b1083d24364868874883f0edc20f8880921b1a9c42486e08c970544322c64105ba000220fc1b510921a9c17186e107e32b8c5a8415382fe276a0a8c641170624340a887bf114e34fc44041518c8224345c18179076a0edc0d0807b160214c444086a705c6031c1f88301111e1e543ce82290f56242419f86df02a604c40a886130c8a192c5e28903083e0f444464849876e0ed403d884885b7000c16d473586621cd22eac2ef1a1d16ee19b8cf08b3317542dd42fb85f6166247fc00311fd1cd6001873497a30cdc5ec45bb8d5216ea5ddc2111949252e2d6894a907b000c41e4b938d2e34da5c3c00319592dfe0018b92815f0bcc05749af808e26ba59fc2f11a112ba61988b7e900f000c40347fd80061ff2526c55f130d2436000817917060d4c43d80c7112e0ad43de87bf1212229c1838301040219d4486888d161229324a2c0bb05ce0c02441c01900b11876081807082f30dbc000886f110205e416ec35510e105e61b3836f11020dd443f82ef182e34f41f6800117062c041d680c702f21efc453830703f201241a9823f07fa090c11282dc82f30dbc440837510fe0d9c5c1817889130ae4129c1ab077905e61778c17111e34f41f6804906a621ec15a89e5077a0eac0ce80f5024d00060008892810f1b8c4a286750d4a0c54244850e800322445c180870186000459f887e80032e0c000808704a6223c114817913ba176c5e841799706094c34d885110ba24243e38a6d0dbe0edc0bc861d15d1021e5c180010d362c04298808710fe0b8455c840113ba2adc6808b871106223a5c3cb83160214c42c8846d170d021e5c18001143a21ec5808531179e2774680820f177622041f8888f0452021c43689a78476310c4d34bcf8d36214442e84011212266c58486df111a29364478613149900061bc837706ea2e0c580853110fe2f3c4378001111e08a457489dd1a02220e2af888295d321743e3879f0dd62854574820517a3126c6a74ae985ca2ba25e7c36f11020dd443f82ef06ce34f460b83ed111e2b445284bbb8d3623c45d5c35110e12e86428885d12121f1c36f86490769287615a8a1d18f52e1e1ba869b1612217c45f45bf8b7e15a2129c69b04a62c245a2c85f16652cfe45f88af0f82215c5d0425381861a6c30c8b0910d2218c3e3885319d60ed412983b69647068c5914aef85c21baa574c82517aa1cc469c499b8f8e1e7c1da83b705720ac44cd4ad18c32176c34d89dd10362d3442882b90562207c4848aef0dbe07741ba8b8684371dfc10d49c18b9e2772424c17903691cc60d18b3e8d930cf421bc1e30439100634d885110ba24243e386df14da0ed41db861d02f20ae40da4253968a131c15881a304a5000634d837706f2000415c8b190e9a202c00e8bf113ba2144484849b0a1e2ca2129cbf105721d1449b82b5179a1f24428885d0aae1d4c3cf825305ca1baa00ec0c3098e0074568400186f20ddc06186190d36000420084d90bc233ac364849b10c610dc4248b2880030de41bb8ae901861cc40d783bd0f7e1f044298aeb19d61d7c5e580010026131c392849b19ba0452398c37906ee2ba430c869b16321d343f2801d179e174c5e588590fce10ec329401d8186131c363885d10ae1e7c39886eb138200744124ba18d362d141ba89fd18d60edc3638bcb0572068c5f54aeb90a62f2c5754497834e125a467c8cf11e10fc6171836f07e12e1e6a1821a97070cdc1384b5f8cca199c2f8863e826f27dc5a98225047502be07f8137015d2d4e4fb8c4f00e12d2e03b88a295631ffc1e44a659812223a433cc35081a0cae27986d6823308a45e18b71065621b408c8a64907f012449a812501fa0fb20ecc1d9129119de33b847284e309c4198887e8fe30fb449a46e58e1e2e0a31dc049047e090c14b89f711de03ee07d812685bb112416e427190de2c0436c846b0dca08a4024827112f2090407a80f9187a27dc14c87f10c7620fc0388409178611245584299809208a412085a516961a1c006832717860a6441f47e184520904155869b0bb62774428885d12121f1c36f83b90c2606745a5812917860032372c86f16be0124580888f170a03f407a80f911120fb41d58453126a224437286a7110232bc5a98221116a279443d46e58b5a18642a88b0910c6219c40b87770fc232ac16f82e30dca21ec44089b11a1d2b06024888f01fa03d41f683ab126a2b044484b8584e2049c11288ee907f23bc091812901f220fa560c5ad0bb62b025c1c5fb1452260a5b3c4c70d8d2d7e1ba887f06de22041b382ef10de0c9c1b3836f110234f45808221045208941f68b5391de01246108129024e01c405084491aaa00325a6c61918d92d1e63b888096733084038401f803e00ac5bd4b23835e1d1258bc2e911012c0636c83ad08d61e4a2ffc5ff0ccd2bf62d08660909321242874af590a62ffc575449789b6125a575c8a719d60c042638b3895d31a6c0618337142a1e5c45781af10ae2adc5a28bcb17d52b9619b80b706de22bc3e0889695bf1bac6718a14958b0a144514a838cea0c12530c5610b09293611489028f2700943c9886e946f1a9428486e094071d9c09a49ad82b602e409a495d9712346c5ef492791ca17a466345998036))) (q (q (ReplayFast.packedGroup 6 0x264a0d5c86f0092007c00186d9075a009427788f30232003411081d9116a21ec0d589e5111e0a645df82a283b306fc61041ab90de007c00186d9075a009427788f3023200341108b7103ea0c9443d89e5111e279c657886d0baa118447784490a5d046606b8d6681e71c3c59e407b80061b641d6886f004a14c4449869b01e621fc1ba833105c2344453e8795115e229c46489090f82215c03d87fd0dbe0edc4ee81ab03422f9426e82910b6503ce449801f00061b641d6886f004a14c402480f302320f6c5bd889103b22f3c50e89dd10f6173c55e41d990de007c242836706de284c44083ed05de305a08cc86f0092224c00186d9075a009400f888d0aba09c422389350c520ffc01681d912a20fb408c8c1c83b321bc00186d9075a009423681d884e3224c00186d9075a21bc012853107c903ce437804911261a6c00186d9075a009400f80f3078e0f6c1ff844904e22204171859113ba1b1c1cdc5cf098224c2138c271073a27b2079c86f0092224c00186d9075a009400f888d0aba0f24079888105c616444ee896f1a0221ec2238935059e18a41ff889f005a25441f640f38aba21bc02480030db20eb4012801f073a0e6c477807101e6049c2da8ac10fc222421e4c893111a1574437804900061b641d6802503b22204171859113ba25bc680887b088e24d4167862913260ffc44f802d07920fb22c8c86f0092224c34d80030db20eb4012885110ba24243cf86df060a184c058812501ea0a6456041d990de000c36c83ad03b200922aec86f00061b641d6802506ce0dbc44081d985de076460b88910832223a236c39d073627dc4778071008629c40934271867209c21f2c8911a022f3c4ee43c790de0dd443f836f11020d9c00186d9075a009400f8271878e09c45a343c784422d1a138c22511de03cc1e3800c82a700b4006401f80061b641d6886f004a221c0008891003e054c449827103f21b92138c1531126007c44380011122000c36c83ad10de009438785fb145209c433b87950f3a242446b84470b06199c32e83cf0536184c477892f0a96130427b850710e2031c339847282a7007c2b588870002224400182710db20eb443780250a621a6c0a981f907ca18a443f82e1157201ec4538853117e25144ee86c708da03243bb859103c2157203dc0030f7e1e8c43189fd076e1ff403d82850c8918a6024893512f218ec1f643e5910e000444880030db20eb4437802506ce0dbc1ba888110fe0bbc0ec415390de000c36c83ad004a221c0008891003e05dc298815310fe01244c5800d01ea2e120ecc0491a7a305c3f84177807e0f7c5bd41538d36000c138837505c2344455c8795115e232448487c10ffa1b8436f82911091007e44380011122000c36c83ad10de009400f888f02a61c3c22381d90cba199461a89f709c606fc4974153910e0004448801f111e223400182710db20eb443780251126188443f83e503f2080443d82cf02a6173c0248447126a2bf411e415385c20dd434d800304e2277468c8bb510a2215c03d88c912121ff45748177050a054a310c88f0232012460e43e58d360004001837505c2344453e8795115e131c26c88c912121f0442b87fd0dbe27f461882850c41076638786250c5a23bc45b854c803f223444380011122000c36c83ad10de00942c685510cfa224c38781d910fe01242238b7b13020f3c43d82011a221e543cd88c911822ba42bc80df0b9e19745cd84090c520f94477801f0241076644380011122000c36c83ad10de009433e88930e1e16340248447107e260400f8b7103b119f644688870002224400182710db20eb443780250d3619f443f8375009224d45bd83e7079e1a9447f879510a234442b889dc8d4b154400187a903f2080443d82cf047a08543d387fc8cfb163444380011122000c36c83ad10de0094024893507da03f45c2467793c60c1c44080c705b9192644b893b1a2100de06b80368c2f1aec1a4457b809e13bc3878c35148622c220cc68d15a1079620c8b5c82a71d24034875b0f02264410e81e50fb9021e272840c8003000c0a98001010e220405b8ad50d4e2b941718795034e068c3d5890913a20cfc59886df0dc212ac59186170ec9054e000836f11010546114832e8003054416e800082a3021c05f86d908d60eb40a880030f26054c3de87bf1212229c18088bf0cea21fc2bd8b0914c915ee043815102a61efc453876d00020ce4534817986f2251405f81a715be1d9c58c804d02ae057c264813482a7021c0d38151077a000415a8a6882a30cdc04340018c82000c000411b8202046a043c0030c8205e4043857b02a615ec0438151160214c4320817900022e0c1f8464582ee06d21f8c871112e0d741da83b710ea21cc15c82b105d21a9c0da83f1121915ee043864482ef05d40bb86750629093646487ab121209343bf8b2b05d21a9c3648cec810f021c3df88a702a22e0c29a887e810f19040bc8b83112e0ed41db81a105620ae40638151160214c4320817900022e0c43f887b05c22e0445f824d0e8a1d343ca879b0f3e1d643bf880b11922424460899112e2021c32486e30dbe1a94243850e810f2424043888f043a29340ee81e5111a15ec352867c88ab11543a8464b87a2177433b4087919218640438b0882a319040bc81510c96276c0a9c7bd0f7e1eac48488a71706) (ReplayFast.packedGroup 6 0x29ea12ec2ab0ccd05fe00f807b110e0004448836706de220400183ad0db21e4c387844702f20d544388353088e1c3c17786b3021a0eb40a685bb0556199c61a85f109c6150c2d9897f0a2e12f41f68b3f00da29720bcc88d040204f64c0887a80f7007c449817908d604f4445825d00f621fc19a8691093a22246388bbd098219da03dc89304ba007c09e888b036205e419b826700f630fc4e7817f10e20a24440426782f2097400f813d11160dbc440826710e21274144c2ef08d622246388bbd1b02107c648426786de22041778367003e04f419b817904ba0f6c449888b0362135c2da80bd188207e4675885d0f7e1e7c3b9858b12ca099c0ac867f10f604ac13b834884e3158c5ed425d803e04f444581b11126223419b82a310f6097461f89cf02fe06aa12ec01f11260a8c43d813d11160cdc1b785d503572eac440413d84e2007c19b817903560bec1ed889308d61a6c12e885110ba24243e3879f0b0e04f461f83b503f20a241f2427182f206ac17d83db04e221ec1078a8085f71a142b08cc3113509c60bc81ab07b6097442e87c70f3e099c43884f114a6226c5ed868512a5099e00f8337034e02f41de896705660c9212ec17903560f6c4498ab7073627720d5c53102f211ac449801f111a000c19b82a310f606ac43f837505c20f1c17d887106a222040bf8419187e0ed459a8971035e2b120d5c01f111a224c151887b066e000c34d81ab04e221c41a8888102fe0b8c61f83b5166a06bc133801f066e05fc1da8c3f05460ac459189370b2106ae00f888d11260a8c43d833706ce0dbc1bc837711020d4443881a7017a09741de85bb03561efa12ec01f054621ec43883bb11220b3c22380bd034e2204177833700061a6c08686d9075a228c039807707b221744348ab713ba13042e786610c261b74283854503ae06240c3806f02a218fc12e861687b31e7c3b983070602057c0ab820505ce132c4128a0285470fc4151413d8db21b7c371868d0d1e04f4283888f18e22a9a141c221001905e6449888702f2000400f8401092e220406183d90505125e0bc801f0802125c438853707b3007c06183d90f7e229c4298ceb15be2ffc26384d90fb10f6600f869b0936000c61f83b50a5e068c0d782ad003a1c9a0bcc17910e21aec1ec887a8d77007c06183370d7606bc15983bd0f2e1efc0ff8ceb09b22bd235dc01f066e0ddc1bc869b16321d3400e8adf08da356a0bcc01f01860cdc1bb837906de000434d81a711e2136c42e87c70f3e1dcc1de815f02f22d2a352cd5f003d19f624d801e85072b540bf88d505c6068c0d783b50f2a228c3d5828313a10f661b78d1683a70fac5ab81d307ea0ff400683d9188919de1ba8bf91472141c3de87bf0922232442980df138e0c522eac37706f206c42ea42fb85c20dd434d85db0f422ed4428885d1742068c46487c70f3e35b417d88be8ce7127400f4645914e18ee05e88be8c530f5420645cb86aa036c00582f70146028434584910ad2102c2e5852d03320d222ecc13502ad175605e84d7188233ac42e87bf0f3e1dcc1de823700ee250a2dacc41017a2b3a2d9c447135e25fa2c8c2e30d36000c2ed87a110a22e843d589091ada274436f81fd164d0eee34d87a110ba1e7c3e38337034e09c41de83bb06f20ae411b422f86de080411788968abb0ad410085ba8a5f1a6c46883b7076a068c0d782ad0e921d34402846d0a1e2662255c4c508d90c960ff81fb064911b62f585d90fbd107e35d882c88330dbc34d87a311921e943d688530f7a219419f8c3113ba2adc51e8a6d09562442133c8a305120a0c13386de88030cdc00f42a3866e25bc1008d0d10ba0ab415187c7034630fa138c27102ed0fc61bb8379066e25bc100885d05461f1c3cf83bd07cb2f4439841e58bfa160a0bfc17f066e069c05e8b1a82ff0b8c1b7833700061a6c3de87bf0f5624244538853067e29b446a89dd12d605fc25580b503c90f2605e883c878f0cdc0d380bd0e2d0c9619b837906ee2f52151c96f05662174393879f17a106ae0fe8205040206aa14cc6050ccd09c60fe820504020cdc0d380bd076e1efc0d5c8a710a60c044ee8c3117ca0b9c3bc407b866e000c03d4177866e069c05e8985076d01ee2858bf8803f06ac448807b03f221bc00186d9075a009400f827107b605dc4a742718356224403d81f910de2234100887b009225f2126c56119c107660678a5e835701ec0fc886f00061b641d68025003e076427788f30232003402481f5111a08040d5887b10fe0cc41a98881049a223c3fa8963055623bc4fe87bd0f7e232445389c9108a22fa126c6d910de007c0ec807b00060eb401281f903ea22340d5820110f621fc1ba833106a622042988b2b161621a415c82b10f8e266c20f41d98c8201ec0fc886f00061b641d68025003e14c4449804903ea2234680841913ba223c0ec897910fd07d61ed896510522daa0ecc85d0f3e1f1c0018375066226a4200407b90de000c36c83ad004a007c03d84ef11e60464024800d03b22244387892f037e07d20ecc1d910fe0cc41ba807b00061b641d6886f004a14c4138888113c623e43ca88af12121f04598824d07e109c603d81d910fe0cc41ba8d11115e1f0444b8a6883b321bc00f80030db20eb4012807b09de23cc08c8049001a07640fa88910356262c44641f593ee)) (q (ReplayFast.packedGroup 6 0x220435c839f0c2d1a3e38488ec8cef00741db819d15b613d63848a8885031bdc45541919abe064400e887f0d1a2dfc45780e50f820a020c8c871003a0eb4384887f0cfa2dfc44480df0a3a2aa424888e70d0213d433b81908d1b2bbc43f428190fe22445778c6b050119f65c9887e8cef147435c86bd1ae2302a339c39f064d17562fe865c8a5f234c36241918a3a0642161c4430c0a0b0a0c8cc0b0c4e0a9c1d481bb032214bc2068465193114be27a8b3a8a2721ec15a8cee89ff069c05f8158803b007420c44a589e611563068976888b25ec3038988803b126c000801d147e0d9c20fc49f111226d4445401d803a224a207c04d0e6d0fce30084ff12ed0e1e2e482a10c710bf63818c49081a1804279897685a7017413f429b89a2056200ec419003a357a14cc1a3035e2e720a0c44505a60a6200ec367003a1ae4440836b06da02dc457821b0d321ae444082e3066e2ae424d86b50d6e224444488710baa103200ec49b003904e61778150803b0d9c29883bb0c26222428e852f08aa355c65e888f003a102c31985c9053605040b8836d110220ac09c81488537030c19b8455050e0dac440882b027221c40d384db077a059667587be8273058409c81650fae01c20a0c141016e0a06457821b90ae0a8c2074141866e14c422a8309000222043da8387105606bc15c87b30f6e04ac1de87d10fee1f141f4851305fa086a00ec51d0a5e11546ab8cbd003a223c309864106121afc1d6810d081a18e42528a05050201b403782a505420a6c1f3821b06da22044158141096e075c1b2854507e6258c4eb800c84370cdc0018001081e22bc41186eb016e19e417283870b3a086c3d9440f866e1f0442b841e803b14bc3208455080e102421e8639050201bc150801d06da2204415814902ca05842a2401d881e101c29780c3066e1154184867310e205240d3882b003a220415c872c8ce7103c06183370612000427a8545033a007415c83bd0e5a1efc4408387114e0d443d98adf10f50076061833700021c9c3da86a1016e1cb400e88af0c93215c5e6452f86ce000424d852e8c2f1c2437d862f10e2125c0dd884e8a5f14c41cd44558a5e357c30b83ad021a21ac43f837106e62bbc45787c110ae115231fc40d081e247230bc53111021ae41b3800109360e6a161c7090a421bc416186628bab1c2428e85b5888613d42da45cb99ee21ea2dac6ff0a9218bc0dd4591837613d4466457b96ca2232297c36910fd125e38486fd0df6148463444558546107e5e582ed123a2f345a4441980022252200c2ab15590fc625e892087cb312c4d2437589b20dd21ecc2630df50eee4458ac911110e6e6778379936622221bbc13910e10dd62f586cc86df05f403b87b4864b1ae444a42fd8d3e131c22a42ed89b22f8a151c69f16cd087e176824913a107de10f81f685130b8c5c888d484b7007c0bfc0c900f707fc183401f8e4220940fd82fe8003000400f888d00f60a24000801f111a0f6c03d8bbd111219cc0bf888a82f30804324416784b6223a00fc17910fe0dd4000846b00f61afc00f8167078e352a0b3c17910fe0b841ba801f000211ac0b3888b093a2e546388bb882cf05e443f8375003e059c13cc3c710e1001600288bc82f301ec000817904f22ef4144c8bd0daa32c213cc01f00f600040bc8d8904cf0f6c277817f85f6226c2308c370b0505e603d817910e205fc117c35d10f505fe0bf817910e22234445801f036201ec1aa83371102080447c417f80f61afc000846b02f2352c438888d02cf007c19b800100f60d541ae888110f608bc448857b0e1e059c4974179911a05e4445801f034e02f419b8b1b1102099c177800100f6043436c835310f608043cb82ab093a05fc13c88bd0da61b542e2865e84f30bbc359846b111231c40bf847b1aba2cbc2e5426780f6007c448855d14d105fe2358c71120d05e600f814d111a01ec00083ad09de05fc13388910af61c3c22380b11162173c61a860308c211e46ae83cf16e205e41af89670f3623042bc854f120d099e03d801f034e223419b80bd0aba2c6c12ec87b06a622020bfc4ef0d0227ac4cf400180f6007c4438001112205fc2fd825d10fe0cd41ba869116021c3c2238a2904ce199c4c18871055607e40d383b30f7e229c50a425d910e0004448817f00f6097443886a504cf17ec3878a2909ee29544cf80f284bb221c00f8d5f110e007c05f81a7029a1004000889102fe01ec2fd83ad0e1e111c51486670cba260c52a8583055607e413c802d16e20d7c50a86b30f3a22bc07987710f82130427183b302b210341b3812b190105fe4438001112201ec00f817f10fe0cd41ba869116021c3c223826710e213dc0bc8b931a22222445787c10a9a150c0ce8517076630d412e42678002224443f86911602111c03d870f06ea007c19a814d034e02fc0bc82e11a220bf43ca88c906260854223870f021a0eb412e8c3514ea138c4bf41d381d222220bfc8870002224403d801f0db20eb4200817f00061e4c387844702f2285445787c103a621c427b854d0a8606741d9825d186a145c56d41d3803e221c2008003075a1b6403d879300022244387844702f2285445787c10f3623043ce8761018605fc44681a7076619f444481d3111e099c08a80df088e1c3c12e8c350c0217c428b8afa84cf1544018825d0b9e) (ReplayFast.packedGroup 6 0x14400e8887017e2ef4474411b803a221c64288e908be35942b1800d17b6046a0e9c2e30d421b1450b885110ba0acc15687ab0f8e1e7c5a888d513c61d1406080b508e1007e2f182b517de285c3df86750d3e229c42983010182007a05fc87b11261b6405f8cef0a26178c13788810d420b8c0e9426f911600744438c8505f60fca05fc3ad017e0d820e9c6c510a221743d587c70f3e2d441de889711aa278c0d7836b0182213205fc88b10f6224c00e8887029a0e7c37d8613017e22442f182b501e606741d440f3922a0ef43df87c310a61f9c3628bcb0ca61a7c20984de80a3014443d887f01e604ec0e9888c8277080468840f381e6222c00e814d0d7e352c43f86ad075a1e5445788c90f822fbc448870306aa04ec4408a591111074e0a6801d0d7e352c13782ed11220a040e9801d177a221a176c6ad1ac509be1b48355110103ce00e814d0d7e352c43f86ad075a1c141aa867d110222241b48cfb0f46232445387ad0f7a0ba41b486ad003a221c38288b103922e1c68880c1016a07ec1008721111a03cc61b889108c2146425f82b502560ecc19d82470e61007e5ff86c50d9a19d426987d9060202d400f41dd86e60dc469d80e510ba1e7c45f8d1101823502088c1dd0e3503965fe8d3b0f19014602881b110f621fc449800305c20bb415982ad180209bc18a83b701ca1efc453811085db06c45fe87bf114e214c52488bf17fe07ec0ff80b50e4222a45f0869f08da22cc269891484df0dcc1b882b30f1a2364088ca4903f60bb2028c87f1116224c43d805111020ba41b4801d039228844488111062a228418c86951112085446f888e82231a843d188c90f5a214c3de826e80a3007443f888b0392224c43d80510db2000c170811119de144c2f1828106e21cc43bf83f1111a344c10088e50f2a1e6c4648789062e10dc13943f387e6082c4b243f3801a263448243f1803a221c44584f105f60f6c4b2848104162f6a088c19d003a221c44581c910f60444448828106ce0fcc1f8888c87e7344c4478259189235f420643f1911621ec00e81c902222244140801d110e1ae44458367033a1bec1d4c4f1181e268417d89c30c66183a176ca4903fe2f52140c2ed112d04460ce801d110e222c278892e817f1ae405f8111050226da1cdc3cf0af1044637d8c49092e189c16c8b0f109502061008b6480a3007443d887f1126222c0e4839b056a178c1de87bf0f86229c42986cd0656344436288bf17960dc41b981fb03fe1a7c08880b517aa22cc209805101010e6e00e888b110e13c436c889119de111c1bcc969181d0cae1db82ed9196201a0e4c0df01d222246388940832308140e441658a4e301a09cc225074a0cba054c39f0dfa1bec1f88639015204e200ec01d083102fe3848b4f0df21bf43178087136d02de03889b718c9021e0dd8591010e2332041c165076d007605b8083066e357c05f801d034e0edc3df87051126136c6754083866e020a0a2c44b0ccd020e0418d5e814f25dc5c685f1186a119429184bf0dfa0d1c4ea800b05e615a45a0408b92ee30d410384650a4618bc25f86fd068e27540a283a88107000405b80a7032228fc041849b083e222454783eb0892147450285430df213cc6504083800202dc053808b032228fc320814d0936107c44483a5073e2a3c224851d197a1be42a586390b7a17244ab8083075a0d7c13f820d18f106460d3801d1126064434c86a11102126c1cf83788513255c0428240832b01c454786350df505c65478496826b19642a1408b9122022c56d4105958e0e7c696408b814e14745a780b7029a0eb408681350d021adc20684430a96150c248810303ae022c0824135814e14745a789b319a611342a5854312ae0414206846509220c8c53a4105880e2a7a070c15f083a1b2a053cadb000202dc08280e1147e26d428e8cbb054e069c1d6887f026a220433e82890752130427984e302e2065420685b10b7a18c44478695111e21fc174851d01c232ec30980bf034e00740868bed0a9612441f383ef08a2334444685ad0aa2165441388210f8e1fb440b87770766192c35582b9014d04d600e835310f61a3415a88e081c3069c00e887f1126136c1db81910f7a1efc33a86690d3a1a7c35088c90eda214c18a84ff05da03940708b5902690bf64da851d19760a9c17e828909e90bf617e851d169e26d420684e308ca0d1c25f42fd8c020caa082c0011122041451f8adb0a3a2d3c43384e30d1d041644980b7034e007408288810d420642082c8910a620004235810d0d72126c444839b088e13d46bd868f0a3a0e8c4db8957010a2a7c33383ff0966124417e810501562d0217ec57d085200242df4191919e0eda05bc3370322185c6af887103220d541ae82fd110202dc45787c1003a21ec15a83b3033a2b6c27b8aec85fb064433b889109ee25dc2f883f3081a0bf454785190396233233bc19110e2357c0008a3f003a0eb427b83550cfa19da09dc35512ee0fcc2f8840d040e119429184bf0c5e1bf409d83a88cfb26d428e8aed031632ec15383a88cef19f444446178e0a357a144c18b0751064644981911abd086e35082888323064430b88711122030c10d87bf114e214c50a80b705da220457581ff0a6d086e00e83b7076a225c0d182b110f6086c45780b71a2d185e06186770f7e229c67580b70982))))) (q (q (q (ReplayFast.packedGroup 6 0x2c408281618df618bc37e817109e206ec624852100be05bc515814b015a0ca205fc36d06d61904002826b0e5a228c03981710209019e002835111020b8c350826b003a014444581b1017e0edc3de87bf0f56229c429833d067e23544f1896b0d8a077c2db80970182019a05fc01d110e02fc35b86b51b02103205fc005003e0d9c1a8888106da0dac171801d00a2222c0d88641110e09ac66986fb0dfa01cc3138523114610345fe872d09f61efc0608bbd114e2f545f9888c803f001400f887f06a622041b4835d04f1007e43f801f111202fc44982e1112203a40028163034e068c438816106a233ec44087a311921a843d688530f7a34d4362416391262244195837302c221c405e88bf115e1f0442b83bd17ca2fc46948bcc817f21fc00f8162816f02fc05b416385c20014167888901d21a5c0b181f91a221e5446488a1062e0d9c1b48215110229d435c84970209058e17080e90d2e0074443823b042a0c5c3d188a7117e02f44388105017f111c2788378810f083c04340b7859e111c2d98aab1985007e449887f003a221c002845f003e223405f888b016e22440b181dd02c21efc322887082c706c4170832b0e6a1dd406f82150f7e1244453852913fe269a0b0c00506d2345a05bc0bf111606c41708005059e02dc45782ff03f2058205bc0bf111606c43e0885717fa30fc3c6836919aa01cc05b41618476090c10a80470e6a0da466a80b7910214a435c80b6817f007444381c90a3a335419583c7033a2f5c438401f90fe0074002820f02c222440b18871017a0f1c00f88bf111622bc3e080be82c70014107801d110e25941388b6a82c3083c443808787b62b0a00fc01d110e005617d8964800b021c00a80051112007c0b08705020905864448871003a221c05e81050d5a21ec1d688b10b9e22e41af8c490df630d461b85bd1122223415a8201060e1e6c3c488c104e632ac122888f105618d40544105893a222a053ca0903c9001600a887110f600744438087020a029c3818004814f00540438105003a221c438887b014e001644882b50aba16ec44681f90009029e35686d9117225d437d8d73014d041643881a710f6224c08282b50bc60ef43df88a710a602f46124105820a224c43881a710f60c2436c8cef09ae02f467580830f7e0ef415982ad02361ed40be88550ede1dc4457885b19d1046e4b588d911a90416449801d110e117c43881a710f60eb40868105056a178c1de87bf10a61b3426084d7111614742a184910a8e040c04681d6820b21c4449801d1122014444584d7110e069c43d80bd19d6020c3df8367077a0aac0828bbd111a17a4663811a820b2b4c281808b88462a7a028c051110d021e00f8015003a221c43d887101160ad4043888b0b76157424e81f9111a2224002cbbd07b60012043c2b5034e0074443887f0d5a1c140e488b10b9e041417080bd02c2223409d82010f361d7441e878906e20dcc04341618e0a1ab44588c3710860d1c6244135841608ea082c01d110e13bc382887f0d5a0eb4440867d14962222045c01d110e22444388105075a23a438186ad0116139c45e8c350c4e2d3c32f852913ed04164488703003a221c43f86ad075a222c0e488b109de0bf461a888908c2146425f810511020d1c09a86fe820b1a5c0d3836905d2246a072c42b0c1d02fe42b80e4810f09d4029840e80a314743478b4f1985007e00a83ad06c90056028801d110e21ec00a84fd003e223404385cf0bbe25dc3818890810f0074443801f111a021c44581b1040213f435683551102278c3cd88af11821f045f788910e061b5c61a846102ca27dc05f8367074a2a3c0b08105076505863568703111a27a4023844b111e0fb42a8839b07f1041635684fd0e061b5c61a82070a4619643dd816302c2100205fcc350e061ab437d86fd12ea18bc32c8523111e0fb403885510af20f3c60240878402007444384fd0d5a1c1445883550b9e22044f1879b115e23043e0808711220ad4630888f017e06746be8b77181e10341d28258817f0ecc1b386fb1892096431a840d03761ca2043c7050d5a05c461a85f100da1464043401f803a221c27e82ed1122099c1aa88811116007444381b1056a13f439680b11a99005643d805106121b64449801f111a17a410080bf002a1a6435c8105110102fe10085e9003a221c26084f109f613a461c888b081a1efc40681b103a616c45fe8c3f124e1b3415982ad0f6a05f40c286750cf219ec428885d10ae12bc29e879f10322f445aa8578802b014443d8893003e223410085e9003a221c18486d9017e06c40e9811b0f3622bc46087c110ae2ff461f86c517fe1b3415982ad0f6a19d4338869f09a606042bc87d9079e1f3424083d3016200543ae411b840217a400e888711ca309c183867910ae02c440c8918817f21ec44982010bd202fc44086a1020b27644f140bf91260ce443d82010bd2007444383090db202fc082879b115e1e243e08273077a0a641da4105840217a46138bd110ba1f1c3c583bd076a09cc1468730817f0e7c445887b0db2144c15a86fb112218bc08281bb16f1007e028887b11260074443801f017e19fc34086990d721adc35a8881141211fc0588bdb11aa082c45788f70b11007e00e88871126130427884fb09d2222c206801f02362244440824d12d607e468e885c817f) (q (ReplayFast.packedGroup 6 0x14c43848cef00c202f402c8889002621745e58be5015200441de85bb0f7e1f044538ceb0ebe0c0426e811505ca0b9c0db4011912609ac009885d17962f9405480bd00c6007444382b9015a05f40088675017e1b141078d00802302f43ae83010f3a1dc40ab8159083600443ef873b006502fe4498675002b1b1400a8d00815302f403180e301ce02b41de85bb0f7e1db44538ceb0602137417280a8802702f403187c700262f241de40ad85620ae43da40599126018405e80631102007444386d908be147424880df00b1018e46a836d02361cb445784dd0996192202cc4830a620c2400e888704d60ce405688930026217400e8d0110221fa42504013817a1f1c3cf87330ee60ef41838301022a0ac415c82e505ce004c3da8a6b02fa1cf40ac815709ba0162030c893003a221c4388061018202d4031888906a22204350836b06da02fc079c6c5015a340205fc2e30006214442e87ab0f8e1e7c1de82ff05721d145ea887900cf07840ef881306861164099406390e214c41b38893110e120c52083bb06a222346808613110203cc35082e306d60db415c8bf70f410186135806111120d440b0888080c329041a8888d11021a8446a88d90f410146449801f000a21fc028801d0db2069c0d181b110e2222c67781c906a22204350836905d2020c40380c1016a1e8c45387ad10a6344419f833d12d6077c253871e80a321fc449800504d601440b283c70355014643f889300a2222c00283691102017c0028369110222fc3ce88af0ee21f0442b83bd0f1a01dc4a18baa80a3001400e887f06d222040e4805100bf02f45d5405185c2000c45f875d0f2a22bc01888c90f820c5c1de82151805007e00e8887000a01441ae887106a602f4440805f11162c74002801f00a20074443805f11160d9c47486ad0dfa1bec22f85230a5201842fc85c90c661714038868b059a2dc410682d280c322f422a840c80bf1ab41a9835d09de129445885f9081a118428c8c490f762754051847a80a3007c00e8887000a224c028889100ce01840ce81a7034606bc0d88871111613c41a88aed1102222435082e3010602c409c833f025605bc02f8063151e312466080be8273020c06082e30d42000c3d787ab115e1ef442889e3076a1b141588bf117aa11640f087dc817f2204350889118921bec37e852102821034031816f1456052c1798151027218e2041c2e30d42235408d8795115e1eac3e08857067e0ed469986c480c3001400f805100ce224c448801d110e09ac0868165076e22043df86b9073e1db445388530df61bf45e58195111202fc1a88871017a12740bb8be50602020c44582e505ce137403088b30b92005c415812b02ad06561a8851d10e2222c0b8c0bd09ae020a033c01d00ce06c40d3887106a222044498891021e04120b1c5ad11190416350888b110e235445788570f422234056c20f0029019e4498891003a221c1358067111202b434086b90d6e1ad4440840d06d60db403480b1017a21c427d83d508fd02b603388891126224413580ad10e202f424e888b020a05861b5836d00d104160868881017e0d9c37d801d110e01842e483e5105502fe1778257191e04e2054c72511661da400b85d880c31bf42908071189210340548061105609dc21740ad86ce019c44488931122000c00e826b06a22204171836b06da01a405880c1016a041444988810d421bf437d88910a42050437e85211892221c27885311102053437d840d00c602fc03681cb0c7205bc515814b015a054205fc8930d42184c4488071032a0b04150888f02c203cc36282b910a21d1438e8559017e204c22c863e82c3173c680820f04fd01a617186a10006235408d872d0f2a22bc15c87ab10ae01a45e586c50f0a2fc422c84a704360d0c0f3825480cf224c4488309003a221c0338871017a058434c86b90d6e1ad4440811b098202da0b0c3670db21bf44d985071116135c675811b0f7e203469d83bd0a7a0ac432687b50d9a05f442e877310a9019e00e88871126058c03340b791aa22bc42b8d7f0f422232033c01d110e117c1b38891075a043437d86fd1366148c294888b06a22204350836b06da019c05880c1016a02dc0a0c2590b9216f4319888f00e2017c166827f03f2083c2bd40b791020b8c3508891081a13ec03180b700e601b43a286390e3a362c4468bf50f4102fe3508bcb0ba6156c128875310a102de03881db02de28ac0a580ad0271019e46a811b0e5a22bc26984c50c91014644980bf003a001400f8067034e02f4028826b02ca020c44084d70d720e7c05b888a817f224c00e8067017a221c05f86810d721adc35a8881081a046c26089ea817f0d9c00e8005003e019c0d380bd00a2222408280b78df618ac1f6801d110e0eb408680b680a3014444584d70236020c44083670d721bec37e8cd30c4e148c0a0840c80cf001400f801d110e09ac086887106a222040338161111606c405f816482c30b3c0b086b70d6a103430282c30886198c37985b482c313c4167816102e2072c22688cd15561bdc28c8ab30819059617186a1076e1ef43df87ab114e214c19e833f11aa278c4b586c503be16dc04b84a701821de20b0c3510dfa05842908bdb1626256205fc871003a221c05f81638d021adc35a8cf5081902fe002801f10e20d44440836700ce222400e8887017e) (ReplayFast.packedGroup 6 0x6f4610441b851e2eba20bc0f5134905ce3508a1f035e14bc0b980c08827010c5084411854a08c2207c30105fe02e40c8440185e6348a073c41107a6039c21d42678c26099a0d3c223034d042e174810a8633073c54341f580920c620c1c22905ae29d45488182819f0f6c0fa8485041608440f3800d08be033c23e43f384a21bea1f8c2070d150fb6147818087d7094437c43e587ce16521ecc5f51961087e38882d70be209fc32f4171843e05c21eac6d307990f1e344813f039e0e4455143c595220f321ddc36701be201a1d9c3c5185625321d4c02b02510e9611481a685eb0b8454a8c9a84bf00a406d41f785ea097c0fb439b85aa2a2a1c3c42b0ec5045601881148703112c6024379963e124a1bac5070dcd01b62c6806c86df16341c3436d950a223a0c1c183111d0dae5db888e86cb163458a4017802e223a1aec445111d0d562c68b5e86a7328c4474351982e223a1a3ca4d111d0d162c686928687240c447432f9ad2223a195ca4f111d0c66423888e860f2ad444742fd906e223a17dc9bd111d0bb6619888e85cf304444742e5999a223a16dcb43111d0b4e557888e858727e444742b99416223a159c9d3111d0a7e489888e844f089c44742998b42223a111c223111d0a3e1f5888e851b18b444742878c6a223a140c631111d09fe312888e84f3167c44742778ace223a114c229111d09c62c688e284df163431c42318b1a08c2133c5ab111d09662d4888e84af169444742538b4e223a128c62b111d09162c6863c847716342b4421b8aca223a103c55f111d079e2c683ec83cb17bc32e41e18d42349a0efc04901fa2a344ad813e83bb1ab41ca87070df9055e353815683b7071454941d783221f620e9c02d07fd01b6225806d0cca316c0a241cb807a31ca09ac221026907260fc8a7c83770b8c1a141b78e0625da0d8c6a7123d027e097809e835f0cfc47a86c483571b1c25586c4834f012411f41a3809203f449c41a197fe0dd415187d8804b000c232848f140a148c0124193897a064a0cac00305c61a9c40941838f22305a0c0c46701ee124a0bbc4d701e505c6353833f13a204b409789ba82cb33f443188531881058618b8313030203ba0abc0830036274419f86df0b72077c04b8af882a32f2c5f28d2b123a2f341294117822e02845be414b83ea281c61d4141994e03a41e441399956230c05a4133800a2252095cd6d118a19e439f410f8d4e20ba085c6a1102504160fc820110ee090a080c8d911c903ce2f186cc81cf1f343f140e388961992060c2b9056206d205fc6510caa186c03e40b797ca0ed41db81a1179902d617188e4815b06b41de40a9800a21ba043c345053e0982041c381067a0a3c36f40798bb62d9450d8a8280d3101c205861080cf1b7437182871745018e085812480c30624083405f8b021a2a02cc183100d01461b882ad076900ce35c83d91055007e34382f3140e003200bc229182e1a1c2d340158bee2982009c5930c9d00461798ad8800b001400f80110e0a222c474801d110e26ac1a988810e0a222c58e801d110e0d4c44084830e0a222c0d8870311221b641b5836d0cda004c26088bd0b621cb446a82b90f3a1d343b8880f101605640988514802700743818705111600544438353110219b41b6836b06ce117c35680170a46004c20b847b08160534440889108d200cc0a3888d00de293431c4017803a221c22f847b003a222c4438353110219b41b6836b06ce22443568033002e2232019c14d003a221c22f8483000606c4086872d11aa0ae43ca874d103e1f4c6ae83e916e2036c345810116ae153c197888f042a16b42cd40178d5a117c5d28d5d16e222ea00ac01d110e117c382888b0d7e21fc1a98881002a02c405e8d4b08f500561b48b1c8027148c3dd4011800a09ac44980110026222c0d8816511020d440b88870802700444498005003e1b642988cef0026069c0d1887106a2220408780828027007c38480111126001400e888704d6059461f88810f7e229c429805f11260c04183867503f20052008c005003e007444386d9002206740d381a3036221c44458cef06a21c24440836b0e622c8c43c80130162030405a8721002e224c350888b110e222407982e30006214442e87ab0f3e019c4f1401789e22db428e848107de33fa009c1051125004600e888700221adc35a840d0066007c36c800504d6224c00886b70d6a1ae4440836b06da005c445801311d1005e2068699003a221c2988cc319de005c019c0b116e9005e05b806911110046449805106121b64008888b006602f426b8ceb02361efc1de8287002e21744e383010f3a1dc44a1836f10a9005e14380bd0f3e1dcc183830112862154172801700ee05f45ea40338022222c4748005003e0eb4008871910e20d44440836d06d6224c350888b003a221c2418013018202d4019896b0982134c2628bbd111a21f42aa872108ba07f416d4033816a0304171864100060074443826b10a2217442d87ab0f8e1e7c40783bd13c6228c03f8087111a07f40198403133a2be41a140338e461eac38f874f0686204c2a98af88027120c1b6836b11261a8400f83ad0e321904445800500060074443826b11aa046c396879d115e1314451876110ae01e408a808701be168c446888f0aa221f410d809d08b900464498005003e0144184826b0db2))) (q (q (ReplayFast.packedGroup 6 0xc7e02b8885000222541798a1104d2023401d8483080208a40f3804307f909a61668057110a000444a826905e603d45198a10859b015c4428001112a0bc420982cc84d3003401e820d04ca2ce401d803d04d200dc23a42cd80160bc411089b114210b060358954852b08a45088a8f0d0e0cb41b68a0084d30b3402e816b88920242091c1d100860244094812302d614720d1c6891545062e024837483030bc41058c43142100b61c0802d16a5047624c803a81fb0f8c108802e80bf0cec33a83408077222407e8961063e00ec0c0800c8077222418f80fd12c20034552836f04d2245c08e8467144a08a40d18955011a070c03980b1042a0b040c58957033a00ec14a8001110e225443889a50dea1bbc37b84d11102017c44683910b5a23f21c8c55105c6000c1f3859b104e20843cf87730fda205c18281f9040207f410281370e82192c448431f85820dbc4ab888904d2245c08e831e84d30b0444480fd063a09a21b7c88901fa2a6201dc88901fa00ec5b882cf12aa2a62167c04303a2049a01dc889058203f43c1803b03a20c744aa42c1911203f40d1832d044a28d4344801112c2003401e866f09221e0c0928755153a090a14ac0571109017e121805f07fd0996160889883e30dbc3808ae70d6a07c20fac1d10251050e01e8c86826b0bc4110820b15ba04d414a89f7059e03e4196839d049a0992013c0270285077e1718a4483b724945494123885a147206ac9250251015e09181c501aa048c02b83c5187a22340fa855103be2224443845303b624f40f5820908d221ec4488cab102a0e441ca8389112a065444043918246076c49e81df1112107c4ac41db83b6048e02b83c5187a22340fa855103be222402481f910e210744408123110e2a7422980c70bf229bc3ca8195112a12641ca83b28247015c1e282e3187a22340fa846b024602c431881eb041211a443d8a451121048e549812306320f1c1c889f116e22a8a20ec3c500ae10740068029195e048a2fcc95b027e047a20fc47500920ece49283b2883b0bbc02b83c5187a22340fc81f503d611a4339834f1122225440d8892878b03d44ad813f15310ece02b8129005203e44a680f503f207d420e85ef094a12ac4488893112a003440d820b1119015e20f8057024e17e420f83b3008608d41e240578bf208941d980568bf30ecc616862c80af03e41918056883f17e420f441d8c860f321d9c41d07660894110813f024618f444486490c8a12aa324c8950766085411082250246107409f863d03ea079c32484df094a18c449e8893112221c426d8c5914a119261d98221044a048c20e813f0c7a2224322c4990c61190e610894c8c7b03f451985d4824704fc18c8a0102450ece1d98639809208e231ac4df11211076499841d0472107c19081268c630764443441d926610744a6462d8472107c02183c484b707440df807081ab035454941a190a6096c0d0462b84d60d7a312c1d1089214fa183c4490a39094e1298307042a037c2ec461b888e147230bc4cb11e517e6162813e8bef08445134411932610422f7c4df124a0f322f6c1c1079917660018a5a8bab2a445508ad6852f0a5c11845d38862190c5d945c9888e0ffa12dc94504b516fe0cb81208b77132c36b442187fa10841fd45b993ee198a159c21501be0aca236c46d19b116de2c2865f054a29da2dac4fb07d514560e085150a7d16ce16c806c8b570b5c54f44238a42108c29f45a989e61b5a2d3c12f026222ca2d2c1970a41168e12888a48b4307040ea80708b3f145c28f45938abe2cf21bac44707f90c3606f830d06ea12422c8c6a111b5163633386ed0cc115f64fb86648af734443cd88af1182215c50c85788ad30214038428d89be07540e0828c8acf1184270889a816704bc059815883cb09fc0f2448f88be123a1e9c3d30f9a1f62031c72b11e6018a2b2cd03110d157e4cf855f0cfe2c922afc6b1186d157600088848977053406d43f788920fda25cc4b90975156e0e080708ab311240ea853e8aab111c1fa455389da14722a7c4b1097211e22a6c2071385123e147848e8a9713dc5a74549888e199a13bc2770446094a2a3c3fd07f61084206428d80e20b2414686648a8b249428e41af8d4206ba041c6a70105029e20380a682f30cc40bc4543866214d2019c39f00650e6e0e7839a821f1a4408741b18d2206c22a0c43f0ba914c61998aee892f1c4424b45038a62140a280c5310a01113e298844e8a5b14c4296453f8a96222a297c5451115149e2a4888a8a43151c445451f8a86222a28ec54d111507460e8888a83ab075444541bf837e222a0e0c1c11115145e28b888a89cb139444544e389c6222a270c4e11115146e2a0888a889b113444544498892222a223c4471115146629f888a8a2b147c44545138a42222a27fc51b111513ee28c888a89ef147444544438886222a276c4ed111513ce279888a887b10f444544f58e12222a278c4f11115071e0e3888a89df13dc44544df8e2a222a265c4ef111512f6387888a895f1c1444544ab8e1a222a0e6c1cd11151296389888a894310ac5c744978e061062172c60705c9094e1478252890b083c16d4471929a0f32234c2d714cd106620c888488b322b44404455800204ca222c1d70bd910de1f7847c885f0f6c49644298016002406d441f827e0894517895a883b) (ReplayFast.packedGroup 6 0x40e1c4834d156221c463a84db18b22232016c86f044a00b41ca8103079903c6437822501e22bc4081c49f0b4103c643780f1093e137a078c86f044a127c2d080f107990246112886f0122047404783950205047624b8225023a2bc40ee86ad18ba02343338c350a4620c208ec0c3092e0d3c440835910f6089444a810306aa0f3404680710312063408e888d0bf616dc61e82f3058104762a8820114de12643ca8889032a11442484103892e03c62d98a90812321bc112809111020e24078409188d6089404883950e0e1ab44af808f06b60d941378409081614044bb409190de0894048836701e3127c047409190de0894048408f894a023c2ad83cc812322544488091152201c408e84a50bd902460618103111a31d444a86a705c622440398047055207e4107887b023a0c140ea84490f2a0d6c04887ab10e2019419f89d1080e1024098812d048e092c31f400f807603c40078326823b008c5a284cc820722440ef8cb681ff01542d340f1805e03c2047c1d5094a0f3203dc38911020e5444a88931122008c04788690f3e1ec465b838911020e5444a8a9100e60d9c4498d7505c602f403d81708113132c044851c81f335746b5847a81eb265c0f0408f86ce0e542668894808b126c437403b800e0086010886e805f001c43780210556005c00382d70596253416282d5112221ec017803b042a088411a8233011e22340228c510019023e0018a571956225440a87070d5a207c4af861318a901161c98c2901ea157c1ef89a30bee079c1fc8607186e1a1422784ff0652138c01ec18f097d00ee0038017005e25341c982cb10f60b5c44882ab065a065c0ee889514ae00ea017c94d07260b2c43d82d711220aac437803d112a0114196886d032e03d40b1802e808b253416a82c511260b2c43d82d7112208cc022888d011e269444080818d420202047c3930206065c44485c7093a12aa022c3930ffe31440068041185203d41ef89a303ce0ca41fc8197084a171c22784aa807b253416b82ab007a023c022888c811f224c5a68890808b0e4c07a8328807b224c16b88910c320b2c43d85e3129a0e4c15580ff0206063c0f3803d044208cc190800d121e223463f89a30862194c41c8853084a183c2e181e1110100f64498891169a00ee44680f510d900be17788810d06224444985e30d422da444a81c70e0100b624f84aa802f001c43780170043002c4424017800e08a417e8889001e0d4400b868916e201045e18bc110de28b421b83fe801f0e4c548894d14e5002e00083370265001e00388910c4200bc02b8885000e003c4488001112a00ec24181e7004200f4024802d044a002c03583a71422068c0478b70801727dc5a980710016252201ec8910076120c01bc1e7031500b602b88850002225446e8a11151e2dc41968c8b01f227da010c037044a00b412d80210d0e0bcc5b88321187a00f4022811e804300dc112825b026a015c4428001112a2844010804305b2113419181cb0b1a024457985fd00c903d634385f716e100de09a8401187a003401e823e805b04d44408057110a000444a802d1422008402182d90646090c0fc8af310e2049c092808d016218c42c684d10b9e17ec66f8892805b1a1c1798b71064230f401e858700560492010c057110a000444a8a110652010c16c80f5187a090a007c89100ae221400088950076120c17789a5195e19cc1168a1101f208a40f3802c8017112c0104007805e21ec02b88850002225401d8483056a003c00382ef082e19cc1168c3d045222340f385ad1956177c40c883b160e0082003c00f005e21ec02b88850002225401d800b0d122dc401b8295000e023e4f88474806f0bcc5b8802905e2054c01b8689023a11f4443403796e200a401e81f4801700bc02b8885000222545088043006e002c07a8af306bd00de02b8885000222545088043005e21ec440800f187a2234047800d005204a402b88850002225450880430076120c01b822905120d4201bc1c310e2079c0ef80c7006e221a047c87b187a22342ef8057110a000444a8a11008622040fc82b50ffe0d9c0478c6103be207405887c70a71023e02b836103de015c4428001112a08845088c3d04ae184c3ff86ed05021bdc144808f06ce21ec44685df11020b8c0fc82b506be13ac2938181152a0c120c0c79b115e1f9c3e086530a760ee2007c02f001e0e9402b888503a2000444a8b71142200ec0c0800d01ea12641674181841a223402b8885000222541108180841b21ec02b8885045a22040e88001112a2dc41068a10845b2dc402b88850002225420b82830ce508360ef80b1018e202443841d180ae2214000889516e22844021823f00ae2214000889516e228440218221001a18c4116400f805e003a0e3c6130c6d003e01e887b00ae221400088950076120c1d281e7001e001c50881d107520fda003c0070076120c0f3803d07561a2417789f11102221c0ef80b1018e2a4c02ec1c710e1003e01d8483074a0d14007887b00ae221415a8001112a0174508868705be1a2417785f713e22204446888719562c4410081df0bbe15442d68453102a207440c8615018e204c3c5883b0d561f5413a405d8076120c1d281e7007a11d401bc3dd17a600da017c2cd04d20c7c006803d041a099412d833b03b20f7460f802f00ba01c219dc4750075)) (q (ReplayFast.packedGroup 6 0x1522165c007194d067e1ad819f117d06de16782cb09e606da165c2cb059a1032167cc35059b13ec271813485971ab425e82cb0c4e1be2165c5f10c4e12f428985b90be214640db41a1914e0682160c45f199500be223802e857716d444a402580920b9c14780250a8d09b6136850d1899061602181dd198900ce0c2803282a3130426b898f090102de3e0885718d634ac0a88373016d0836106887085570a341ef832a82970f6c4b6814a85532e24393429f89e221c203cc5ad00f1035e06b8128853b0b8c350817c852b071c30d41cd839a21c2149c4a50b750a4622f829e836714cc0d9428d84ee0fb4006428989be068a120c2a704b50406170809281db0dcc1b882e1114604043c6406190fa336c030406d81da01b20a9c52b02a505260a48240805711dc015842684d70f742658478836706cc43d41a5834a21ea0a1c14310f503e613580f8824709ac09142838b4621ea13ec48510f5059e0b3887a81cb09ac072408784d6021a034c26b00d109ee430887a802b005443d426f957e21ea134c34710f5099e1f0887a84cb261c43d4263939621ea130c26b129101961358064848b09ac307423f84fa21ea11ac26b0c2108ce305887a8463183443d422d84d60d8a114c60510f50886301887a8427182443d420f84f621ea104c20910f508361ab887a83eb0a9c13741f183fa081457c41ef85220a4c3fe4059830a01620f4c3ed051e09dc4f7800c83c31a8c3ed41dd824e028409441d38d0a27c421741d19192242467686df042a099a0e4c2b704e9071e223828c83871aa42d341bb89ea13dc37f41b986f623243d587fd0516017a099c447026506ce1078a788357068c258853e834b0dfc1a588808347111c2a2418d8d3617a4365418789c60606279840c82fb178c5b0417188c2226a0b1c5e3198e29220abc79913c5021622384fb0cca10344ab842b0109054e5ff81ab0d3e11b45ef4149932608c209bc5570b3104d622384f50a3d04ce12d853e823f0ba41bf89d0823b133c361411385a221ea081c34b10f503fe26b8b9881fb135c0d6891481f3098c130829d04ad03d61bf80f481e314245cf40c3834a06cc3a2402d841600b204ecca710dd0246171840304961aa40dd833d02fa1c7a047c00710fd02364a68a668113089c53340858a3a1bbc297408189ea152a03dc81f1192227410c83711a0901b61b9831480d71e7c3e3899b091231ac1b9823680c31a7434f87d880671944019864e80b7157c1f8403b93c6055c46a403989be1522019c07f0575009e35c8026805f13d4169402d8ac62592013c4f507e5008e27389fa803f0274074845c802f014c02682e902e10046474886e801f35144374007801e089401d802f002e001c437802d110e007c1ca80230022222424e84ab00f50046112845f002201c430e878680230e545588c89072a2ac401c806b00222244110822510f6009c38384ab1126016c1b1803305de1ae457381f104de102c5c5405b80722f6c1a6805b01fa2204040888c806721ec449887106c605dc4d28857091a206465583aa804f21ec1ca80111562224456683cd0a4606e40a48871006602f4440836303be1ab4446895f04220f8c61b826f0b8a1622011c395005a221c110822515e21c2c0dc806105d601c404680850046051409b827b03a6084a011c5ff0cce090c2fd857f1aca0d8a00fc007002e00bc01d800f005a21bc00f8023005a221c1ed80271522011c22583fe804f088463a800d005a221c1ed82251562079c1c08c508047221c1128215111a008c449849706b60d641a7887110f6220405e820114de1e543ce81e90ee2009c0368355011e0f34038843f035206340c3899f0f7630d420686d70b6213040af815900a603fa011c225004e008c26f807b8b420f32011c027112a01ec0118870804f2a441e185b28047225424e88890c82008c2d982a908962ac41e5802680f70d341ab888110f60b8c2f482010126044c3fd4023875a02f424e8c411112217455885d50f3e010416f81050609007e0038017005e00ec007802d0442089410a802311260d6400f40618d12118c22f80610651007e10a8225044200b40118893048a2244443886f10f6022403d835b10f600b4443822110de21c405e834f1102007c0ef868508c61184446800d187a30dc485401f90f621c443780bd04420894440826103be22342af802d110e088411280910796007c36b8a0f1179007e2af801f0d160ca42bf81890ad2090a048c55f005a221c1ea83cd0da2024461e82f30d160ca42c08c828123161434380f90651022611284a50996023c2d0835b069e0c745488871110202f40ef8089111a157c36b8c3708c21a2c2bf82428047224444a88870d36008c1c480af111a0d2c43d85e30d8a21444848b2918ea0f6c0068ab108c622240f3850b0b420f3444d851b07e9008e44888950d7e221c4378881015e22340488871017a030c42e879f14de23540fc802306c60f8400a85670819030e44a8891015e223434d88870d8a07842e7887b041e2f1a048c895112202bc4468091110d02be6298bfa81232f6c1718c7507b6003423180af08fe01c426084f10552008c0e4402d8442089410a886f0186024444980f1112200b444a849b1112040c440811d06ae21ec2f181df0ff622340fc8c28823b224c438836309b63164446820f1851) (ReplayFast.packedGroup 6 0x1304223823f049e095425884b5096e06ac443856510de164424d8881111207442ac85150b420e2c164866505420d2434385f7131908fe06d8893046a173c260823f09c201a40d585650b22090e0818880847f10ac20685bd043d08d615d86590cb616f4003842b01b6027414c85ef081a0d9413f839b008608fc12182350422019213fc2a7124a196432b827e8577001c10f829990fe0cc4442427f8a7e0664038427986760cdc038421f888e137c491402b80922a4c01585c883470d6c1ab8519033215f20cbc25903060aec206418f86520d62022c0451111060e17e803d85e21032011c0230e2228fc128835706760b2419b80e300e1008e3888279004630d4494402384f21c4401e82c901c6199403881830046068a0c1c0db044e0bb44ca403d8d62087c0c18197031e00f43dd827e8307060c230827f88ca0e220c1c6b1043e2c1413f81830711008e1f7802283071c44475818284ff149417d403d832e00f213cc711043e09fc13c843f0cb2103435886d684f30dec1b786cf0c02087c6ba834f04f230540c1c18301b6013c00880da84f3060c13f840d053209e4230846908f61a2c05284bb00120be21bdc0db06f60a3c4ca437b86de180410f837b07190dbe3888a30843f0dbc27384f9043e10321b7cd7501b60e241478a9b152e0dba1c6c3f5188a0ff21c4c99501b50e06170830486f71c442c943778492240209ec341068a01c418e844b05b2051409e82510b9e17ec44682010aa2011c225887f02761e6c4608a7a86c3141c06f82fa83eb0b4c0fa41298152251a019c61910a2216440f89090fce227459480331611013e22f8291091e106c0cb804f06c100fe01f80d302510dd61f284948077214442e879f007507d61ad81f506b1066e1bb819a86e30c8c1ab414d829a18aa1b7c14d0a010db60a68502845b053411640dd829a0372032c14d00c9051e0a6814682df05bc438422f845e21c21b5c4ef10e10d96272887082d305a443840d381a621c206cc0d910e105b60b68870838b0714438436389fa21c21a6c34d10e10336066887081a3034443843618db214b21afc70111290d6e37c889486b31bf444a43578df622521aac6ff11290d462898894869712ac44a4281850222521a3c63311290d161d0889486830e8c44a433b8732225219bc39711290cbe2918894865b14a444a4287850e2252195c38f11290ca61ca8894864718bc44a43218c4e2252128c25111290c7e37b8894863b0e7c44a430f8e162252186c70311290c26383889485fb1adc44a42f18d6a2252076c3af01d90bbe32385d285d70c3c186406b866201aa0f8c20103e10506184814085cf0ccc31d428385d20a0a036c69700d90b6616c80e280730b5c01c414585b205120e9c6af03a507ee10889a28303060436b41d38bea283a0a5c1d3029505d626084e10b22031c443411185c2002c00181fb112e1ef43df88c9114e068418a83bf117d0306170800b00060da435081110f7a03041db8b5102ea1ebc3d2831482231a841b482e1000623243d58111062a026c4dc41539a2222bc3e08c6b10ae1e6c3c482e100160ad444b827516420dcc03a815303690b7e68888af10ae1e543d588c905c2000c1b486a102ae26e44568315094e17840f941118506288408840b7816e150a154cc6b0551038626e80e085a713ec44a42d1801621ba167c4af11290b3606280b9116507b62a88579079e15520c6c201149223640c6403b92121eac1718003007506ae0c48447124a06aa09ac1ed08d618c409a40a78812029a07dc04914f225340de80fa852b12640b0428582fe251463e82fe85070da4189426b86260a1406140b7915e02da12fc197024d096627a889484ab159c1ed89f5081a029c3428026849313dc44a40c18d421ef442883b7076a1b1c4568d31018108ee43f8ca7117d08a667688330a69074628b853e838f324c43841bb89be0a520dbc349110104d60f68bdb014a097a054c4e910e1021634286a703a1009e2768a0c800b0b8435f856b0aba22140138895066222446808005015222040428201149205e415a892702fa15ec3cd837306e22c8434f869d082a1e2448e807504e902a61708369115a05cc4cd885c810b2214198802711221afc2b58d0105c2021442e853710e202dc40888af081d0216198806b010314dc4384037867a0cfc12a81310719009e4428331004d00be16789e2804f06242ae8895026a02a4013808109ee1034221853f0a3e096c215862f0cc6255c0dd4027811e02a401b8135005e103422188850aba22540c48251004e06dc3ca88c90ffa08541b5867f07d60fcc042832e836f04ec1148282804f157444a888506ce0da40138880805f157444a8189169e144c4fb802f006e02a209ac55d112a221427d81b710de007444384e1026906de223855d112a062427d8969026502a62ae8895015222120c4c64109be157467740db836e22540c4886f01b6221c16684bd09c60b44165823b11022ccc3ca8593111a111c28e81c70aa20654229859f111108ee1a782d08347089c12c4189897a0b3427181a305a1036e16884bd059a138c0d184bd059a138c2c982d106b6118420584470c3609ac28f8947038e10a406d823b014a12e208bc24915ed04260c481170e560422166c2cd05a306dc20c42cd897a30d416642cf8f2a1eac08f42cd85ae)))) (q (q (ReplayFast.packedGroup 6 0x25143e38d3b1a220644154406b89ae1b3442e806b011d0426198808e820f26740ad40b5861a224204cc20503fa000c17186a1115a214442e87ab0f8e1e7c5a88d3b0602032c04c8097088100164468005069602d451f80db1122057465b834f110204242d08107078209046538138821302d451f8005069604241e6894d06a20d62084c005016a05d40ae8a3f031e35d41b38ca710fe04241e44175800a02d451f818f02ba05d4446418f8696063c14b81ca82eb28fc1a58175052206fa0bac3671aea02f41a78881196e036c4488a3f069608c4124817503aa14820aec005016a22341a5886f069e35d44408925196e015c0ae8887099614841a8824908e2061413c415d81b6224406381df02ba2a64549835104922e9a120c28706ad08c6444887f1726221a0eac18703be0a020dfca2d111102d64498005016a06fc1a5835905e20bf42068325110208c40ea8007194e02f4120843d1a02147c260859084830b5c1514231800a07340df80b506960d6417e82f1048107560df8005016a0d2c4378925079a14cc11881d48483108c2064231869608b4192835883ab2494549816d0a4106fe00280b50696051e2ac8278816b00141a8894d016a041c0e540b5837e329c11881bf049200144468247028e02d419c822c816b2234002824906a206fc0a3808f05d21a842f488890d2e03a4169834b039a126c10080b5110e1e543cd88af053e23244608857062e08540ea861b00e222446308240828f17a4444808f11020c9424d82e10402221c472879b1182051c0f38cab03da2242123c249111a00140df82311112023c34b80e906a20b4c1a5820d017a126c17082e7110e1e543cd88af1192230442b8317042a040c44086a103aa01c41208551042e042c22d8247112234042d68c610b2215cc10284dd0f95091e191821e8483051c143867f04ad07560ea84490a3a13042d58d010d9508c60df8ca7000a0cac44086a104f2075418f81bf04920d2c444808f0266112416c87a30a3a340442984c10d9506fe1a88005069606fc002835104820924118827884830d2c194810708e108c60ea818510dd06fe238892510dd064e34f869d07a50606178828106ad05be2248544828f0d2c1ab8359050e0a041a882d30b4201c420684490aa504ce1b3832b162e2282084c0df01d20ddc444407580ea13b4270840d05e20a040ba407584920ddc084852080970c9417d403d849207341a585590a7e148413c843d06ca00f41ac401386a21482002c08f110a0014437833508a9001600280130c2e221406d889100ea0ad451f82cf0b76173c265888d040204ec689879b0f1209d40258147029a046403d800d06a60d0409941478c2e132c02e898f05ba05bc0c9852080eb28fc16785bb045e29a415f823105a2103416981470f75004e0098005110a221c00e886f01b622441678a3f111a001c43f807502ea09040c38d13050101d60028885110e001c43f801301b6224403a888882bb0b3c51f81be80eb1a5c15a888d0bbe007443782010662344c09d82e10f2a1e6c464878900da09cc13a807500a6013403d836706260c5414581e301d6231a03dc2cf147e0d641ab8351026501d6446813b115e1f0416e888112e6091c03a81b4802700144428887111a007443780db11220b3c51f8007000608bc063887f0662150c3ca881f002609240ba83590482184c1b38187107a0a0406f85510b5a0dd2009c01d10de001c117887f0a861e54464833101b6224444481810a861e5400182e108a6154440985ad00f6232403688af0f821224009874d09521442009c5430f2a000c17084530aa2204c2d6807b119201b406388af0f821e6c3f388c10f3a235c3b887f309121d343a187270fca1cf400985d10bba247426484ad02ba220c23940138b5a154422980030aea15cc0c883d101d610ec24580130bb106061678a3f030206fe1ad8133050206fc0c38520830321fc1708003059e28fc1a882d3026609ec1ab83670626085412b821b03010a9e0248ba915310016002888c8547111c153854883af34444a28c310546075a002c0071126001443f4299931e2a4a0a3c4cb0c2e051a12dc2510be504ce143828104b601c40c3830680df01bc0994241859e28fc12481750a4209041ac4225850217320e0c325068a0dc2071c30f01c6339414c402b80560a22083c3290696015c0e085a1044a256c1938acb05e6063c1248106854f011428f41f3850e096a099c351026505ce16b834b054d03061b4800b0d420b8c19882df02e603042f080c911aa2e1c08d8795098e1eac0f941478a4206fc0a342538492094a18ec27906b10bee195835885f327c4024826085db104432f42bb8d623322153c2510cca3394226829885430bc41ac429984f2060c11f429786a22532148c24906b109fe1288356847f0944187835683970ca41a583cc801300245e18297039508d623385f700190226044813e8347037c14841238bde08b41c5844d024505d6124835a808b01140ba842b081a16f42e0818903450116022817583561572022c365096a12c40c480db112608d42e7804510fe0d6418e817511010116270888706ca12cc25a84b1031208d4022888906b20d9c0638a7f1079011625a84b103120d6c2708887090612c40c48659064614fc12d804483a322fc04741ab81b6224c26f82350b9e) (q (ReplayFast.packedGroup 6 0x17a41008cdf019702c4056c0491526307c4a6808880f3135c170892680ab018444682010016224c2f4805500f2026202ac00b038a015403fc299110d01de1a6888080c3023c1708077111a0804030886f017a0c143ca88c9000a001c04e849f110e12746388889009a002c51f830900fe06041ac88bd065e1b5c1c3840c80ff0b84001804d06ce068c18a40779aea002a030c00b009a01544438a3f061201240f4806104f209041ac813f04be01c202ac04d0092002c002846b0932222414786e901f50136446804d0016001403b807f00a708042a8889310de02642f484d7035202f43ce879b115e1dc4460885702be35142bc86cb00a6015423581928133023c003809d149101fe100808f1126001c04e85e9149201e64578857069a116203bc04d0016001444680771122023c1708007013a273203bca3f061221bc0478007013a003c0cf849d0f2a22244648077019a24041dd835880ef28fc184833706e1018e06f807680c3015c0e78184804b28fc18482d5129a09e4012404d911a018444880050016015c43f804d0092080465582e1103a20643cf8857060a05dc05880c71126221c1848a3f15260c64031813f04f222f41a3835680c32234005804d0092015c16b80190292002c187832306aa0b5c32f8049000a098403081c10459018636a8c35023202b2026cd7500ae01240e2804d1122224c1008a9500f1013616b830f00320f32005c00b110900961968358803327140a4400b801621bc03f8019000a22340308201035a023c1988d11115e1f0451d8025110e28fc44880b5029a013409e827e809b224405a8201011e34443cd88c10aa228fc0248097027a079c1fd8421079e15e42e782bb0dae103423b83210cbe0d5416389f70eaa16fa012c04d011e0cc417084991112009444882b5172d013604780c709a2080400181ad0662344c6888891016a1e543ce88af093223243b887c111120a6c0af8053009a025c4408973050604b409782ad13c1025e51f813d038203341ac407f910a002c437888d003201fc51f800501320c3404b8363131e1b5c4a38c34812f2214047833102761e544648097100e037c1868a3f08ea22240658323064219ac0668a6315f50336186832f065a30d40a2807081970c3451f835706b606644fb865f186a02b619789948133023c44280191122223403f8179012f0da404ac2dd110101fe00c8005111a2214030c89300c2023a03bc21506350186198813b05c222bc49387c110ae134c2628c3112b900660028019110a0184117889104420c3412d88fb147e023c1988a69110201b444386d7117a0c8432f406d8d2a06b42688543018e1e543ce88af11921dc43e082830536057c4b98219025a2d2a030c08f110a001400c888d00ee29a444082e906d206b4001833108ae2cdc39a88870f7a1efc3e188c90f56229c3f388d51a2202c406280b903fa064438e877d00fe22f4395888900da018404a82b103de06e41458653067a10cc0e14095843a08dc2d689de80ff06b41b48331166e1efc4538d110e6a08542d8807f0432086c140825680ff2cdc3df88a711aa031405c81fd0e3a1df40c887c30fce1ef43d581f1043a017c2d68131025a2cb44ef823680ef08bc00c406b81a6033400640618ba217742b68b2d16e61aac3bb4019910a002c4498885000a2234035808f06620b840018099110e006403085d70bce15c417f87950f3a22bc46487710f82215c5c48be70fbe1f245ef876b02720edc1b4878d110201dc04084d7135a250a030c08f10de01840658151079e15ea030c86f0092023c198889111f61b34428885d10b623243e3879f101e344445f81f9040a07f407e40198132000c04782e1066203fc2eb85e70032135c26286c101021f24440836900c21efc3d18bdf02720eda030c8a70f5a344445f89b9012e111200cc09901fe179c2eb808f066221bc00c885110ba216c46487c70f3e1dcc4078d11117e08140fe8095035a02b459b82cd01da01fc0834019912201242f385d7011e0b8447d896b17ce1b1c0308881080a19c43e88835010206b400c81f903fa111411e82cd042a33ac3df87a310422f7c2ec80eb0211006617f85770f3a0f4c3b880c50032250a083c077020d03fe047833110de224447d812b03f208140fe80cb0d9a214442e885b11921f1c3cf880f009222fc07ec23d012a085407e8b370172176407688a900fe1fe407f84870945032e0fe8205011e0cc426b80cb10a22174464879f012a22fa065c4d7115a056a04ac08f0662032c04a880706d2056e04088808133000c04782e1066221bc44888fb0132056c2eb85e70ade15c417f87ef0f2a22bc06480bb1192215c24c8be700c222cc3ac87eb02c2085c2d7415b899e000c04782e10d9a214442e88c90f3e34444a28abb03f207f439184990eb6058410a86388133000c04782e1066221bc44888fb009202642eb85e702b6214442e88c90f3e34444a28abb03f207f4391823d09321d6c10a816082b7133c04781d717ce1b1c0308795115e101433887d1103e1f0441a8bdf0932042209cc3b104d50426001889111120fa401285951832188a04cc4cf00060b8409586cd03f208140fe885110ba08f4464879f042a2514391875b052901ae4468885000a04242ed806b0bb604e404780811102026416f4139811e176c5d8885d0f3e) (ReplayFast.packedGroup 6 0x23542c887950bae179c3d5808f05c60014353801f06fe08a408f828b03c600da019ca6f025e07c2015c02b000a00cc2ae8049003e00144468925152632e40ec806904c608540574033800a1574015801f000a2234437808f000e329c65c85db02062204456837f007500c60688078805700142ae88910062249401540319122137c00f88fb011e001c4378ca705c2111c0218039054602f402283110376186c28b819d1112079c07483fd00621d72011c00f000a013400088870046023c442801f0a6600140a1828d041a06940b288888047023c011888d0aa2001434d801f0bb616b4019811c8047012400f808f05c2133c4428533000a2234448846914f207ac55b8143020a003442e81dd0f3e008c0e240698446098a026c00500020134442406794de217c087404d803e32e2011c0c70609007e011846b00ce01a402680050d36007c44687a110ae20642ef86190aa216b45b28b4d16c615cc10182b701cd01a60478067000a1a6c00f888d0f420214026c067011e001c002869b003e22343d0885d0f3e0004442807f05c201a2011c04d00ce221c002869b111a023c170802280cf019c003808f112601340028001110a007c44682e1011212941a784cb11020dfc049809b017a0ccc0a0883d0346222204dc86f124a07a454c85a5054d024e4e681df013a02c40ed4089800e023c00280890126043404cc49d009e2222049c08f01120014170888d04020004442886f03d202b444480b1060a1e544848c6f137d0226002801f05c222344a58a571956273421c8433055e205440f890918be0c2c5814067910e001c0478893009a00140008885003e223410082e1018e0c143ca879b119223046558067011202744928049069e2a4c54c81dd1102037406f822b178502260028001110a0134047809310de126c4448089137d024e0008885124a0d3c54c8aff1101022611482b3139101fe002888d013a0402026c0050002221402681cd003e01fc34d888d0f4221743cf8201011e0bd404c4085800a1a4442c87e710ae20644288909103e007c34d888d0bbe18642a885ad18c62ca444e86510c9e03c4136407f800a00044428d751125019e6a2807f111a08040018005003e177c4a5861918c2295c21c8433102a0abc40f8909148e03c4581808507d2142c0338385011d02163e787d30f921d34351850d165101fe4ca828f10de0014000888501f60124374404389be07340214053851206ac01c402f851e2424464837f036227240428360803f001400f888d011e001c170802f013a024a017c053005e007c002808f05c20004442889105ae1afc0448005000222144468c4110ba1e7c034c0cb1935014e446802f003e001434d808f05c2008c4438007112217a435f820100060004442855100fe014c4378099013a137c05e87950f3a1e6c10f8039103e242440987611182184c2de804500d211440f686290c360f9c0f385c9033a1674175811480ff0b5c35f807f0113137c091407f911a1544002869b05c2008c44382d70bd208040018c4109ae214442e885710b6232440f879f1032203c0248469193615e4130821501620f3c4f780d7024a0ffc1f3819d01be10c42ce86db0635008e2f480c7127e236464d401f91260014000888500fe0d3c44082e30d4e223444880230aa2221c06d802f011e001c1bf808910de027405e819f035220f43ca879d0f5606543b8811f002e0cfc125815f0262135400f87d881130014000888511220b5c01182f90092117c13081e713dd01fe449888d1122036c0178005000222140638201011e0e0424c87951112232403082d7000a0d3c024846901f62204130821500521dea017c00500022214448804d03120734017888700870a7c30d402f800a0004442804d039a22440218893011e001c017809d152602740b68288805f00140008885111a063426384d900ee223410082e105fe1e54464800506fe27240178ae10496026c0bd8b5a809b010c4498005011e0b840008885000e22341008003012625bc04e885d038a1e7c64d807f0162001434d888d0bd2133c23785510159010e00280011aea2212005c2fd065e0d62002c043019a01340058005111a034c26b80890bb61b3442e879f05ce023a044c007059602f4448887f04760c3c3ca879d115e1dc442b849d048602f40d484d702b2000c35080b30b2204c407085cf0bae096c39285510216127c3a7407981b20032021c0d310de03b4005804d00f2013400582430016013400182e30086221c1e58533152607641048a7880870334005804d000a135c44685db0d9a216c40788571032214440f88c9011e221c07f88870a660124021819d039e04fc13c80890aa2318c0fc8239042a0a942cd859706aa0f9c1778c94808714cc54980fd008503fe005804d0a6622342d68a79015a03f610481d880f301e444840ed90de01340058243019a2234026800b00f222442ed80c70ff607e4031c53314f1010e1e6836704f2010c11c8063024d01e61878113000e012453c8079041e0524075c3230cbd038e44381c50531034e026820d00150336449804d196e002a03cc2510226038a030c49f10dd01561848892809b018402a804d111a00144498007011e027403c404d911a0804026800b000a224c04782e1019a2204192832b047e22440bb885d0f3e032c18240cd89ae))) (q (q (ReplayFast.packedGroup 6 0x314011809d001a135c005809b112212ec05089010a9e0db400a810101e607e4567400b829602c4062809d001a0b5c009830f0052002c197833b175a2402014c08b06d9004e620885d0f3e0742006c00d0052224c015834b007a07340038a93054e05b4009402b827a00240478053112203d403b4029801a224c437820d011e00a444885e30056221c29888af10ae277401e81be80570a7c06c802d006100a60e681550312111c01c81ab0276149c28b81be801b003407181c509320086024888903ba047c07d401d859203ac038400d80c200344434015828a018c01d400d800e224c04e800d0046005400e810511210076016808f0062005406c80350982044c0fc8162802b00b401881c701b100360a2812b002a103405481428013001c0068083001200bc167804f00f60264056840d01ce0a0403f8151010e04ba006c083001200bc0328020801300bc041803f112200344428029110e21fc449802b010600a4443800d110a0074449802f007e224443f8331000a220419280810bc60ad40d081530f7e20e40ff811100a20ef41b38373036a0154039800916dd00ae19880b6801b0034041805b005e00a407880ab014e1414015842b009902ae1a582fd05a6189418e400d8106003402d40a7805e020c1a5816f0a8a09e421e81810819024e16983650a41016e04e886f005e21fc04180f100b6094c01e87a3114e0b9a02dc029037e21ba017c0830aba00bc02d8d75124a024a02dc86f005e046401480f1037e09dc147815900b61a2a017c02f1126029c34d855d1126020c055892501260032055c87f0052221c43780ab0bc61b1446c85308157049c096402f90fe1a442ae8029110e02ac09e886f013a040c4408b33093600bc3ca40ab8816101c05386410052221c449855d10fe020c2f1824513ba035c42e879f0a6221bc492800d0092021406a40a78aba224416b80830c6a00a444384470a92014c022813b10de167c56d4099859e046427182d30a4207cc1ad404f8232013c2d440659aea32dc167811901e2015407485a101320cec13c894d020e0194023816a81330b3c08c835903020b4c2064093805203c40838049152602160ee80dc807f094412c844701a6043c0cb40098c260022006c1cd0092077401f800d00fe069a041c029110e126424f8889018221ba01dc02b00750156143805480f3178c5d8405b892602ac1bc4055844e03f2014c01f000e01e401488930042015407880850126016c04180ad09ce35d404c84bb128d026627380a5128d020e08c80e9196e03c4076834f01f2020a049c0f1010a118469280ad01d9020e08c80f1199e0894206407982be01e40af809910dd01e608e811501fe01d6041840c80531afc070802902ba057c0fc809d10fe00844378a4906961e5403a88c9111204cc0c080f100fe01e40b98d2501260394084402990fe0084170809d02be03c407081f9025202c40148135060622bc42b814500fe00c469281770d1622440538182825307e4437809d01e2051452488af10ae04a424e8177111222440538251061e05840c1832f06b504a60a281f905c20274078811f08c604a40b08891053a05f4440869914450586078813b0125057e00f8893013a03840fc887f149222bc42b89c1023905760a280e0801301c41a8835e800300240004159846a0002060c2ab0001001600280c0814f029c0004027804e00020aac255000105460e98000829f0934000414b858200020a2c7b90001050e0b8800082830f64000413d8366000209dc24f000104e61098000825f09a4000412d84fa0002095c2670001049e2e580008247332c000411f987a0002016c02d0001016e02d8000823b153400041198abe000208ac5670001044e4b28000821f0794000410b800a1c6a084c89b0001041e2fb8000819f033c000410593ea0002080c4a1000103fe172800081fb0d0c00040f1840e0002076c2c3000103a61ae800081cf0b6c00040e18572000206ccd4d0001035e0fd800081a715040004015802a0002068c26f0001033649580008197099400040c5977a0002059ccb1000102be4f98000815b30dc000409b97760002049c9c3000102262c98000810b281c00040838bea000203fc20b000101e6108800080c708cc000404f8c0e0002026c5830001010e2c280008077162c00040378ac6000201ac561000100ce2fd800080570f5c000402387b6000200fc14b000100162b58001800e00ac011887f003e00142ae8cb70086224c446802b000a310442e879f05ce214448487ab10b60b8426b80030d3601342a88841000200dc00f803b11020dfc041811f161a043c584833f146e187c097874b0e9e00cc39c878f07061c94062814f02aa00d415e84350e8d013643f804d10de00142ae801f015a03f4031404d805623a4015810d000a01340278892809b0014021802b1882214442e89090f3e0b9c437804d110231bc0f48888809b00142ae801f02ce0764056402f805e222201bc46b004600ae0158887009a00dc034c007013901360028001110a007c65c8005000222140478043018e00ec440804d00a62242026c00506fe0b84001888d0bb62fec0d7885110ba1eac484879f023e020c0f080328087007c0028001041a221201bc01f000a0004442820d006e00ee00f80050002040c44240379102223402684db018e) (ReplayFast.packedGroup 5 0x34434e85eb12b9008e448802d004600fc01989f7023e012a009c06b0025005e03c80168013005c0368008800b001400b405d80ba004a000c0010299016e05b801680af0a1400b40558342005a029cb97002d01460ee8012809f05fc00b404d8a86005a025ca790025005600a80bf001101264a28016808f005403e4045802a06d2020c4c3002d00fe60f8012807b1cbc00b403b8432002201cc217001100ce07b80128063126400b402f899e005a016c049002500ae05d80168053032400b402788e6005a012c1210025008e09280128043163c004401f802a03ba00ec0c7002d006e009825900de006c4fb80450a91006e009800904b2111c0c5851f0492079a00bc017110d006600482e1035a0da469087350f7e085c45382ff117e006c05c810a802f00240678012802b0434009c2d1001d00461868088801f0004442400d80021572005c009081607d2000c00d00ae00240068011124a003c00580011ae90046006805700260044443800d10620024024800b061204640128a67003205241528356802700444ca8009001a0124009861910fe0044443800b0232120c07d802103f2047c0e2813f037a03dc06382c5011a0494033801904e2028c05281b6802700344488009001600cc388804905ae0bb423440118012033c006c0070012002c006834f11020b8c6ba8cb70006003c44380db112221bc05e809d10fe08ec24d87950f3622bc44488c90f56242404f8789026e0044676837d0c321a9c1bf8219042e1b9c00b833f0262143c4018801100a1c843e4874903fe17940e440118016129408c8249028e0a42007c00b094a013c08c811500ea0a4a006c00f001600440a088bd0189002e44980130016002406780128017015c004800b124a0034000c0491526000404240138026002c006801f10de221c05e84db003a2244034888715b60d2c124804b0ab2220413c85910522178c00a8182803b004c43788870016007c1a584470936222412485150ab2147c022801c803f003400f886f017a00a200fc013001a136c44340138012009c0f3800d003e004c00584ed0696045401180cd07ea011c28c827906aa10342de80b2803f002401381e7001a1a6c00984c10d8e21743cf802d019a010469281230162007a009c10901b21a142318012804f002c01380c5098200ac0a5402788be009c08a834b049215642068279054100ae0588029956e21743cf801f90de001c11d4013820e12ea005c00b0026222400f84748027224c006800b003e221c0638049027a03ec04781f905c20c144578857188205dc448800900ae0b5c187822d03820522005c0111126001c007814b0162)) (q (ReplayFast.packedGroup 4 0x24000805d06d61b5c04980ac8013003c43f800500060b74026879d11ae007400486410232002c26081870daa00d40578043079e047c01382f708a21a2a005c00d059e046436b800b01590046006800500060b3c08c81390dae061c01a80ca800700f4007800910fe0b841988011056a014c0028483012a003c004887f05c20cc400882b500a6000c1b488970f7a1efc3e288c90f56229c4078283062a01240278039007622a438e80910eae030c020801f00b205ec29e833f00be10cc35581168023003c002887f066208bc00c825c801300340078009000a02d444880db002200c40008097111100460068891002219ac0b4814f005a014408f4009801e001444880db10fe0cc41178a6900122202002c00f001a21fc1988893002e006c02d805d000a220404082b50bc601540a987bf0f4620e40fc8c6b112e0ef41b38373008e011400a865300e600842ec802d01be0094009803703ee01c41a8819a8037005c006801b1121005e43f8023001e224c00b833100b600a200bc00f05c20cc402a80170f7e217469d8b8918d61e7c02b87268053224c0ad800f005e0cc44b5811b02ae0da4428802911921ff401580390215008e449889110fe00cc0588023007b00c44444033801e00bc1988ceb117e1efc457803d10ae0f3c5f386c70d9a) (ReplayFast.packedGroup 0 0x3800d000a046400182cf0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486090 : (runProg 6 (evenMask 217) (s2486090,get4 s2486090 0) p2486090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h90 h92 h94 h100 h116 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z882 26),(R u37 Z1875 37),Z2793⟩,⟨⟨Z360,(R (R Z4062 u60 60) u124 124),Z360,Z360⟩,Z1129,(R (R Z2169 u108 108) u122 122),(R u121 Z2940 121)⟩,⟨Z535,(R (R (R u26 Z1311 26) u30 30) u58 58),Z2377,(R Z3263 u123 123)⟩,⟨(R u7 Z722 7),Z1568,Z2577,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z945 84),(R u101 Z1932 101),(R Z2829 u39 39)⟩,⟨(R u65 Z415 65),(R u71 Z1171 71),(R (R u44 (R Z2244 u36 36) 44) u60 60),(R u57 Z3112 57)⟩,⟨(R Z594 u108 108),Z1381,Z2418,Z3322⟩,⟨Z761,Z1594,Z2639,Z3572⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3833,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),(R u100 Z2050 100),Z2859⟩,⟨(R u26 Z454 26),(R u84 Z1209 84),Z2329,Z3166⟩,⟨Z635,(R Z1471 u30 30),Z2475,Z3375⟩,⟨Z794,(R u94 Z1635 94),(R u101 Z2734 101),Z3616⟩⟩,⟨⟨⟨Z289,Z3881,Z289,Z289⟩,(R Z1070 u69 69),(R u121 Z2096 121),(R Z2908 u116 116)⟩,⟨Z496,(R u57 (R u26 Z1239 26) 57),Z2356,(R Z3234 u64 64)⟩,⟨(R u94 Z681 94),(R u94 (R Z1548 u90 90) 94),(R u121 Z2519 121),Z3437⟩,⟨(R u1 Z821 1),Z1755,Z2767,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z891 84),(R u101 Z1892 101),Z2797⟩,⟨⟨(R u71 Z367 71),(R (R Z4144 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2188,(R u121 Z2944 121)⟩,⟨(R Z544 u67 67),Z1341,Z2385,Z3298⟩,⟨(R u71 Z736 71),Z1580,(R Z2592 u122 122),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z952 84),(R u101 Z1937 101),Z2836⟩,⟨(R u65 Z424 65),Z1177,(R u37 Z2290 37),(R u57 Z3123 57)⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1390 u92 92) u123 123),Z2427,Z3327⟩,⟨Z771,Z1600,(R (R Z2645 u116 116) u123 123),Z3579⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3854,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,Z1028,(R u100 Z2055 100),Z2866⟩,⟨(R u26 Z460 26),Z1217,Z2336,(R (R Z3182 u30 30) u64 64)⟩,⟨(R Z647 u69 69),Z1499,Z2485,Z3386⟩,⟨Z798,(R u94 Z1647 94),(R u101 Z2742 101),Z3620⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3886,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1075 u69 69),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨Z503,(R u57 Z1248 57),Z2362,Z3239⟩,⟨(R u94 Z694 94),Z1554,(R Z2537 u97 97),Z3446⟩,⟨Z833,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2771,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z906 84),(R u37 Z1906 37),Z2804⟩,⟨⟨Z386,(R (R Z4162 u60 60) u124 124),Z386,Z386⟩,(R u7 Z1148 7),(R (R Z2219 u108 108) u123 123),(R u57 Z3012 57)⟩,⟨(R u44 Z561 44),Z1362,(R Z2406 u39 39),Z3305⟩,⟨(R u71 Z745 71),Z1584,Z2607,Z3550⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,(R Z969 u67 67),Z2011,Z2843⟩,⟨Z440,Z1191,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨Z609,(R u26 Z1395 26),Z2435,Z3337⟩,⟨Z777,Z1614,Z2700,Z3596⟩⟩,⟨⟨⟨Z263,Z3873,Z263,Z263⟩,Z1041,Z2064,(R Z2881 u64 64)⟩,⟨Z473,Z1223,Z2342,(R u94 Z3199 94)⟩,⟨Z654,(R u94 Z1534 94),(R u57 Z2490 57),Z3397⟩,⟨Z802,Z1729,Z2754,Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z3977 u60 60) u124 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1083,(R u44 Z2130 44),(R u57 Z2923 57)⟩,⟨(R Z519 u3 3),(R u121 Z1276 121),Z2368,Z3251⟩,⟨Z705,Z1558,Z2554,Z3456⟩,⟨(R u65 Z849 65),(R u100 Z1848 100),Z2781,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,Z935,(R u37 Z1913 37),Z2811⟩,⟨(R u1 Z396 1),(R u71 Z1163 71),(R u44 Z2224 44),Z3105⟩,⟨Z574,Z1366,Z2411,(R Z3316 u124 124)⟩,⟨(R u71 Z751 71),Z1589,Z2617,Z3566⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3827,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1017 84) u92 92),Z2031,(R Z2855 u103 103)⟩,⟨(R u26 Z446 26),Z1202,(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨Z628,Z1447,(R u44 Z2448 44),Z3352⟩,⟨Z787,(R (R Z1630 u30 30) u64 64),(R u37 Z2716 37),Z3612⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3877,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1053,(R u57 Z2076 57),Z2888⟩,⟨Z484,(R u84 Z1227 84),Z2346,Z3211⟩,⟨(R Z675 u30 30),(R u94 Z1541 94),(R u57 Z2503 57),Z3425⟩,⟨Z808,(R u100 Z1751 100),Z2762,Z3665⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4013,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1113 94),(R (R Z2164 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨Z525,(R Z1282 u90 90),Z2372,(R Z3258 u123 123)⟩,⟨(R u7 Z714 7),Z1563,(R Z2566 u58 58),Z3488⟩,⟨Z864,(R (R u100 Z1867 100) u116 116),Z2788,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,Z883,(R u37 Z1885 37),Z2794⟩,⟨⟨(R u71 Z362 71),Z4075,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1132 7),Z2170,(R u121 Z2941 121)⟩,⟨Z538,(R (R u26 Z1312 26) u58 58),Z2379,Z3292⟩,⟨(R u7 Z723 7),Z1571,(R (R Z2588 u116 116) u122 122),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z947 84),(R u101 Z1933 101),(R Z2830 u39 39)⟩,⟨(R u65 Z418 65),(R u71 Z1172 71),(R (R u44 (R Z2247 u36 36) 44) u60 60),(R u57 Z3116 57)⟩,⟨(R (R Z595 u92 92) u108 108),Z1384,Z2420,Z3323⟩,⟨Z764,Z1595,(R (R Z2641 u116 116) u123 123),Z3574⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3835,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2051,Z2862⟩,⟨(R u26 Z456 26),Z1212,Z2330,(R (R Z3179 u58 58) u64 64)⟩,⟨Z637,(R Z1472 u30 30),(R Z2482 u108 108),Z3382⟩,⟨Z795,(R u94 Z1636 94),(R u101 Z2736 101),Z3617⟩⟩,⟨⟨⟨Z293,Z3882,Z293,Z293⟩,(R Z1072 u69 69),(R u121 Z2100 121),Z2909⟩,⟨Z497,(R u57 (R u26 Z1242 26) 57),Z2358,(R Z3235 u64 64)⟩,⟨(R u94 Z686 94),(R u94 (R Z1551 u90 90) 94),(R u121 Z2523 121),Z3439⟩,⟨(R u1 Z823 1),Z1758,Z2768,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z894 84),(R u101 Z1901 101),Z2798⟩,⟨⟨(R u71 Z368 71),(R (R Z4150 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1141 7),Z2196,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z545 u67 67),Z1346,Z2388,Z3299⟩,⟨(R u71 Z739 71),Z1581,(R (R Z2593 u116 116) u122 122),Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,(R u101 Z1939 101),Z2837⟩,⟨(R u65 Z427 65),Z1182,(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨Z599,(R (R Z1391 u92 92) u123 123),(R Z2430 u103 103),Z3328⟩,⟨Z772,Z1603,(R Z2646 u123 123),Z3589⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,Z1032,(R u100 Z2056 100),Z2869⟩,⟨Z462,(R u84 Z1219 84),Z2339,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z651 u69 69),(R u94 Z1528 94),(R Z2486 u108 108),Z3388⟩,⟨Z799,(R u94 Z1648 94),(R u101 Z2745 101),Z3632⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3943,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,Z2117,(R u57 Z2920 57)⟩,⟨Z509,(R u57 Z1251 57),Z2365,Z3245⟩,⟨Z696,Z1555,Z2541,Z3449⟩,⟨(R u65 Z840 65),(R u100 Z1799 100),Z2773,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u90 90),(R u37 Z1907 37),Z2806⟩,⟨⟨Z387,(R (R Z4165 u60 60) u124 124),Z387,Z387⟩,(R u7 Z1149 7),(R (R Z2220 u108 108) u123 123),(R u57 Z3013 57)⟩,⟨(R u44 Z562 44),Z1363,(R Z2407 u39 39),Z3306⟩,⟨(R u71 Z746 71),Z1585,Z2613,Z3551⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3823,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u84 Z997 84),Z2025,Z2847⟩,⟨Z441,Z1196,(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨(R Z621 u5 5),(R u26 Z1397 26),Z2437,Z3339⟩,⟨Z778,(R Z1627 u30 30),(R u37 Z2703 37),Z3609⟩⟩,⟨⟨⟨Z264,Z3874,Z264,Z264⟩,(R Z1044 u5 5),(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨Z477,Z1224,Z2343,(R u94 Z3200 94)⟩,⟨Z656,(R u94 Z1535 94),(R u57 Z2493 57),Z3401⟩,⟨Z803,(R (R Z1734 u33 33) u36 36),Z2755,Z3651⟩⟩,⟨⟨⟨Z334,Z4000,Z334,Z334⟩,(R Z1098 u30 30),(R Z2142 u58 58),(R u57 Z2924 57)⟩,⟨Z520,(R u121 Z1277 121),Z2369,Z3252⟩,⟨(R u7 Z707 7),Z1559,(R Z2562 u58 58),Z3458⟩,⟨(R u65 Z851 65),(R u100 Z1851 100),Z2783,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1914 37),Z2813⟩,⟨(R u1 Z398 1),(R u71 Z1165 71),(R u44 Z2227 44),(R u57 Z3106 57)⟩,⟨Z577,Z1367,Z2412,Z3317⟩,⟨Z754,Z1590,Z2618,Z3568⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3828,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z2033 u36 36) u39 39),(R Z2856 u103 103)⟩,⟨(R u26 Z450 26),(R Z1203 u20 20),(R u101 Z2316 101),(R u121 Z3149 121)⟩,⟨Z629,(R Z1468 u30 30),(R u44 Z2453 44),Z3359⟩,⟨Z788,(R Z1631 u64 64),Z2722,Z3613⟩⟩,⟨⟨⟨Z284,Z3878,Z284,Z284⟩,Z1054,(R u57 Z2080 57),Z2889⟩,⟨(R Z487 u90 90),Z1228,Z2348,Z3231⟩,⟨(R Z676 u30 30),(R u94 Z1542 94),(R u57 Z2506 57),Z3427⟩,⟨Z809,(R u100 Z1752 100),Z2764,Z3666⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4014 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1120 94),(R (R Z2166 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨Z526,(R u26 Z1302 26),Z2373,(R Z3259 u123 123)⟩,⟨(R u7 Z716 7),Z1564,(R Z2567 u58 58),Z3489⟩,⟨(R u26 Z869 26),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2790,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3754,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z884 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2795⟩,⟨⟨(R u71 Z365 71),(R (R Z4076 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R u44 Z2172 44),(R u121 Z2942 121)⟩,⟨(R Z540 u67 67),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2380,Z3293⟩,⟨(R u7 Z725 7),Z1572,(R (R Z2589 u116 116) u122 122),Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z948 84),(R u101 Z1934 101),Z2833⟩,⟨(R u65 Z421 65),(R u71 Z1174 71),Z2276,(R u57 Z3117 57)⟩,⟨(R (R Z596 u92 92) u108 108),(R Z1388 u92 92),Z2421,Z3324⟩,⟨Z768,Z1597,(R (R Z2642 u116 116) u123 123),Z3575⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3837,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1023,Z2053,Z2863⟩,⟨(R u26 Z457 26),(R u84 Z1213 84),Z2332,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z638,(R u94 Z1475 94),(R Z2483 u108 108),Z3384⟩,⟨Z796,Z1641,(R u101 Z2738 101),Z3618⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3883,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1073 u69 69),(R u121 Z2102 121),(R Z2910 u116 116)⟩,⟨Z499,(R u57 (R u26 Z1244 26) 57),Z2359,(R Z3236 u64 64)⟩,⟨(R u94 Z688 94),(R u94 (R Z1552 u90 90) 94),(R u121 Z2525 121),Z3443⟩,⟨(R u1 Z827 1),(R Z1763 u97 97),Z2769,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3759,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z902 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2799⟩,⟨⟨(R u71 Z369 71),(R (R Z4155 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1143 7),Z2214,(R u57 Z3010 57)⟩,⟨Z546,Z1358,Z2392,Z3300⟩,⟨(R u71 Z740 71),Z1582,Z2594,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R u101 Z1940 101),Z2839⟩,⟨(R u65 Z430 65),Z1184,(R u37 Z2296 37),(R u121 Z3132 121)⟩,⟨Z602,(R (R Z1392 u92 92) u123 123),(R Z2432 u103 103),Z3331⟩,⟨Z774,Z1606,Z2648,Z3591⟩⟩,⟨⟨⟨Z261,Z3866,Z261,Z261⟩,Z1034,Z2057,Z2875⟩,⟨Z467,(R u84 Z1220 84),Z2340,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z652,(R u94 Z1529 94),(R Z2487 u108 108),Z3390⟩,⟨Z800,(R Z1657 u92 92),Z2748,Z3635⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3945,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1077,Z2124,(R u57 Z2921 57)⟩,⟨Z512,(R u57 Z1253 57),Z2366,Z3246⟩,⟨(R u94 Z697 94),Z1556,Z2548,Z3452⟩,⟨(R u65 Z845 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2776,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u37 Z1910 37),Z2807⟩,⟨⟨(R u1 Z389 1),(R (R Z4166 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R (R Z2221 u108 108) u123 123),(R u57 Z3014 57)⟩,⟨Z567,Z1364,(R Z2408 u39 39),Z3310⟩,⟨(R u71 Z748 71),Z1586,Z2615,Z3563⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3824,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R u84 Z1002 84),Z2026,Z2850⟩,⟨(R u26 Z443 26),Z1197,(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨(R Z625 u5 5),Z1400,(R u44 Z2440 44),Z3341⟩,⟨Z780,(R (R Z1628 u30 30) u64 64),(R u37 Z2706 37),Z3610⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,(R Z1046 u5 5),(R u57 Z2070 57),(R Z2885 u64 64)⟩,⟨Z479,(R u84 Z1225 84),Z2344,(R u94 Z3204 94)⟩,⟨Z657,(R u94 Z1536 94),(R u57 Z2497 57),Z3412⟩,⟨Z804,(R u100 Z1749 100),Z2757,Z3661⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4001,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1102 u30 30),Z2152,(R u57 Z2925 57)⟩,⟨Z522,(R u121 Z1279 121),Z2370,Z3253⟩,⟨(R u7 Z710 7),Z1560,(R Z2563 u58 58),Z3469⟩,⟨(R u65 Z853 65),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2784,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1915 37),Z2815⟩,⟨(R u1 Z402 1),(R u71 Z1167 71),(R u44 Z2230 44),(R u57 Z3110 57)⟩,⟨Z583,Z1378,Z2414,Z3319⟩,⟨Z758,Z1591,Z2620,Z3569⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3829,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1019 84) u116 116),(R u100 Z2048 100),(R Z2857 u103 103)⟩,⟨(R u26 Z452 26),(R Z1204 u20 20),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨Z631,(R Z1469 u30 30),(R Z2459 u64 64),Z3372⟩,⟨Z790,(R (R Z1632 u30 30) u64 64),(R u101 Z2729 101),Z3614⟩⟩,⟨⟨⟨Z285,Z3879,Z285,Z285⟩,Z1058,(R Z2086 u33 33),(R Z2906 u116 116)⟩,⟨(R Z491 u90 90),Z1232,Z2349,(R Z3232 u64 64)⟩,⟨(R Z677 u30 30),(R u94 Z1546 94),(R Z2511 u33 33),Z3433⟩,⟨(R u1 Z814 1),(R u100 Z1753 100),Z2765,Z3668⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1122 94),(R (R Z2167 u108 108) u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨Z529,(R (R u26 Z1309 26) u30 30),Z2374,(R Z3260 u123 123)⟩,⟨(R u7 Z719 7),Z1565,Z2573,Z3500⟩,⟨(R u26 Z873 26),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2791,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3755,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u20 20),(R u101 Z1891 101),Z2796⟩,⟨⟨(R u71 Z366 71),(R (R Z4137 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),(R u44 Z2177 44),(R u121 Z2943 121)⟩,⟨(R Z541 u67 67),(R (R (R u26 Z1314 26) u30 30) u58 58),Z2382,Z3294⟩,⟨(R u71 Z733 71),Z1579,(R (R Z2591 u116 116) u122 122),Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z950 84),(R u101 Z1936 101),Z2834⟩,⟨(R u65 Z422 65),(R u71 Z1175 71),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨(R (R Z597 u92 92) u108 108),(R (R Z1389 u92 92) u123 123),Z2424,Z3325⟩,⟨Z770,Z1598,(R (R Z2644 u116 116) u123 123),Z3577⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3841,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1025,(R u100 Z2054 100),Z2865⟩,⟨(R u26 Z459 26),(R u84 Z1215 84),Z2335,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z646 u69 69),(R u94 Z1476 94),(R Z2484 u108 108),Z3385⟩,⟨Z797,Z1642,(R u101 Z2740 101),Z3619⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3884,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1074 u69 69),(R u121 Z2106 121),(R Z2911 u116 116)⟩,⟨Z500,(R u57 (R u26 Z1245 26) 57),Z2361,Z3237⟩,⟨(R u94 Z690 94),Z1553,(R u121 Z2529 121),Z3445⟩,⟨(R u1 Z830 1),Z1765,Z2770,Z3699⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,(R u84 Z903 84),Z1905,Z2803⟩,⟨⟨(R u71 Z370 71),(R (R Z4159 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1145 7),(R (R Z2217 u108 108) u123 123),(R u57 Z3011 57)⟩,⟨(R u44 Z559 44),Z1361,(R Z2404 u39 39),Z3304⟩,⟨(R u71 Z742 71),Z1583,Z2601,Z3546⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,Z961,Z1957,Z2841⟩,⟨Z436,Z1186,Z2299,(R u121 Z3136 121)⟩,⟨Z605,(R Z1393 u123 123),(R Z2434 u103 103),Z3333⟩,⟨Z775,Z1611,(R (R (R Z2672 u20 20) u36 36) u60 60),Z3593⟩⟩,⟨⟨⟨Z262,Z3868,Z262,Z262⟩,Z1038,(R Z2061 u103 103),(R Z2880 u64 64)⟩,⟨Z470,(R u84 Z1221 84),Z2341,(R u94 Z3193 94)⟩,⟨Z653,(R u94 Z1530 94),Z2488,Z3395⟩,⟨Z801,Z1712,Z2753,Z3644⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z3957 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,Z2126,(R u57 Z2922 57)⟩,⟨(R Z515 u3 3),(R u121 Z1274 121),Z2367,Z3247⟩,⟨Z700,Z1557,Z2553,Z3454⟩,⟨(R u65 Z847 65),(R u100 Z1845 100),Z2780,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,Z932,(R u37 Z1912 37),Z2808⟩,⟨(R u1 Z392 1),(R u71 Z1161 71),(R Z2222 u123 123),(R u57 Z3015 57)⟩,⟨Z573,Z1365,Z2409,(R Z3313 u124 124)⟩,⟨(R u71 Z749 71),Z1588,Z2616,Z3564⟩⟩,⟨⟨⟨Z178,Z3826,Z178,Z178⟩,(R u84 Z1008 84),Z2027,(R Z2853 u103 103)⟩,⟨Z444,Z1198,(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨Z626,(R u26 Z1406 26),(R u44 Z2442 44),Z3351⟩,⟨Z785,(R (R Z1629 u30 30) u64 64),(R u37 Z2710 37),Z3611⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3876,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1051,(R u57 Z2074 57),Z2887⟩,⟨Z481,(R u84 Z1226 84),Z2345,(R Z3205 u122 122)⟩,⟨(R Z673 u30 30),(R u94 Z1540 94),(R u57 Z2499 57),Z3424⟩,⟨Z805,(R u100 Z1750 100),Z2758,Z3663⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4002,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u94 Z1111 94),Z2161,(R u57 Z2926 57)⟩,⟨Z523,(R u121 Z1280 121),Z2371,Z3257⟩,⟨(R u7 Z713 7),Z1562,(R Z2565 u58 58),Z3477⟩,⟨Z859,(R (R u100 Z1866 100) u108 108),Z2786,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),Z1931,Z2817⟩,⟨Z410,(R u71 Z1169 71),(R u44 Z2236 44),(R u57 Z3111 57)⟩,⟨(R Z593 u92 92),Z1379,Z2415,Z3321⟩,⟨Z759,Z1592,Z2632,Z3570⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3830,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),(R u100 Z2049 100),(R Z2858 u103 103)⟩,⟨Z453,(R Z1205 u20 20),Z2325,Z3158⟩,⟨Z632,(R Z1470 u30 30),Z2463,Z3373⟩,⟨Z791,(R u94 Z1634 94),(R u101 Z2732 101),Z3615⟩⟩,⟨⟨⟨Z287,Z3880,Z287,Z287⟩,Z1060,(R u121 Z2093 121),(R Z2907 u116 116)⟩,⟨Z493,Z1235,Z2351,(R Z3233 u64 64)⟩,⟨(R Z678 u30 30),(R u94 (R Z1547 u90 90) 94),(R u121 Z2516 121),Z3434⟩,⟨(R u1 Z817 1),(R u100 Z1754 100),Z2766,Z3670⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4047 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1125,(R Z2168 u122 122),(R u121 Z2939 121)⟩,⟨Z531,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2375,(R Z3262 u123 123)⟩,⟨(R u7 Z720 7),Z1566,Z2574,Z3501⟩,⟨(R u26 Z881 26),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2792,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486090 ok2486090)
