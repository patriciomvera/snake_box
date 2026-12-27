import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2366294 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103915996946589) (lf 3506485) (lf 9518817198302440767492)) (node (lf 7822230220957683957892) (lf 1053962173398220994) (lf 11275305000) (lf 7822230220957683957892)) (node (lf 55528357437477) (lf 140202833862875) (lf 1884367) (lf 55528357437477)) (node (lf 11879686313) (lf 17114718443) (lf 11879686313) (lf 11879686313))) (node (node (lf 1368199) (lf 140200551866543) (lf 3219847) (lf 1368199)) (node (lf 102814874558611) (lf 1843409) (lf 105565196386356) (lf 102814874558611)) (node (lf 1368103) (lf 1153045214430625952) (lf 17047486560) (lf 1368103)) (node (lf 1482805) (lf 2056437) (lf 1482805) (lf 1482805))) (node (node (lf 112711552966797) (lf 1153027620096835744) (lf 1753223) (lf 112711552966797)) (node (lf 12819112095) (lf 1098995421161226388) (lf 15302312036) (lf 12819112095)) (node (lf 1044931881915957384) (lf 1071984270166999206) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100617260679318) (lf 17114816731) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403111059) (lf 15503909063) (lf 10469998620) (lf 10403111059)) (node (lf 10805813393) (lf 53332555767837) (lf 125357211287616) (lf 10805813393)) (node (lf 3288719403) (lf 16846266603) (lf 3288719403) (lf 3288719403)) (node (lf 68723570860085) (lf 17249067233) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 1204359) (lf 106115691405495) (lf 3440961) (lf 1204359)) (node (lf 14429708439) (lf 14832738501) (lf 102266124582956) (lf 14429708439)) (node (lf 99517145063587) (lf 140202699612375) (lf 125358553464916) (lf 99517145063587)) (node (lf 106114751733905) (lf 140203773485287) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 9731907717) (lf 7084410014100092207262) (lf 3441021) (lf 9731907717)) (node (lf 981886983952621714) (lf 14430150867) (lf 14362771508) (lf 981886983952621714)) (node (lf 127005875314855) (lf 15772475619) (lf 1884284) (lf 127005875314855)) (node (lf 1387141674136010772) (lf 2056419) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1302673) (lf 1859779) (lf 1884295) (lf 1302673)) (node (lf 14966579351) (lf 122060220809366) (lf 105565599039546) (lf 14966579351)) (node (lf 129204361732267) (lf 1908841) (lf 129204361732267) (lf 129204361732267)) (node (lf 138001528610971) (lf 208915598770236) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 46732801187861) (lf 1044949476048404616) (lf 12215189544) (lf 46732801187861)) (node (lf 123708011454621) (lf 123709890977949) (lf 14228676692) (lf 123708011454621)) (node (lf 12819226795) (lf 9224444023324234498218) (lf 12819226795) (lf 12819226795)) (node (lf 68723839311925) (lf 3195139) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 873787397950718084) (lf 106115691372719) (lf 3424597) (lf 873787397950718084)) (node (lf 10805764245) (lf 1712335) (lf 116559775957036) (lf 10805764245)) (node (lf 99517145063557) (lf 1843297) (lf 15034138720) (lf 99517145063557)) (node (lf 12282405043) (lf 17248936173) (lf 12282405043) (lf 12282405043))) (node (node (lf 11342585993) (lf 1441187619047702576) (lf 11275395112) (lf 11342585993)) (node (lf 121506840682645) (lf 14430134419) (lf 12080611380) (lf 121506840682645)) (node (lf 8486285992611741450374) (lf 1603340847951945764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098977826827436180) (lf 1859763) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 10805715085) (lf 13758931077) (lf 12215091228) (lf 10805715085)) (node (lf 53330676293663) (lf 6510288981) (lf 15436562490) (lf 53330676293663)) (node (lf 1417261) (lf 128108608659625) (lf 1417261) (lf 1417261)) (node (lf 9224227824150619963546) (lf 141304358985951) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 14295408787) (lf 1695949) (lf 13087604776) (lf 14295408787)) (node (lf 123708011454609) (lf 121510330736797) (lf 1884227) (lf 123708011454609)) (node (lf 1450033) (lf 15906726061) (lf 1450033) (lf 1450033)) (node (lf 68723570810925) (lf 3514795) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 3424613) (lf 11074183301)) (node (lf 10067542152) (lf 15101206733) (lf 15436447788) (lf 10067542152)) (node (lf 125906229436549) (lf 123710025212065) (lf 2080982) (lf 125906229436549)) (node (lf 12282388643) (lf 1153052362330144944) (lf 12282388643) (lf 12282388643))) (node (node (lf 95118293082253) (lf 1153027620231151792) (lf 12886007872) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 1531274456747122708) (lf 1695926) (lf 8117288054694580748428)) (node (lf 97318121824393) (lf 8707908163813707907236) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015642742935) (lf 16443547829) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 14027202705) (lf 125908377247941) (lf 14362574876) (lf 14027202705)) (node (lf 106113677910173) (lf 14832853147) (lf 13893107776) (lf 106113677910173)) (node (lf 8707655931444491223180) (lf 1908965) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 35738222026805) (lf 1153061709118554302) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 12147925125) (lf 1794255) (lf 14362673192) (lf 12147925125)) (node (lf 11476983971) (lf 995415378645057692) (lf 14228774996) (lf 11476983971)) (node (lf 11879702701) (lf 15906480301) (lf 11879702701) (lf 11879702701)) (node (lf 103916399599773) (lf 3457321) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 1106053) (lf 864795044787617948) (lf 3522869) (lf 1106053)) (node (lf 12282159251) (lf 14027432133) (lf 17047027752) (lf 12282159251)) (node (lf 55528894308389) (lf 140202833862871) (lf 1695868) (lf 55528894308389)) (node (lf 106114751766673) (lf 17114718439) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1630343) (lf 140200551866527) (lf 3375485) (lf 1630343)) (node (lf 120409073885339) (lf 15101206673) (lf 13087703092) (lf 120409073885339)) (node (lf 100616656707747) (lf 15504023779) (lf 15436906596) (lf 100616656707747)) (node (lf 169328817643556) (lf 2007267) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 918820095555379332) (lf 1614019) (lf 15033491552) (lf 918820095555379332)) (node (lf 10671579287) (lf 9003002017000365523092) (lf 1884342) (lf 10671579287)) (node (lf 1044931881915941000) (lf 1044962122311188646) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 104465886920854) (lf 17114816699) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 7748434236364146507923) (lf 8486466157489704943750) (lf 17046929436) (lf 7748434236364146507923)) (node (lf 12953329821) (lf 68725987057693) (lf 15436611648) (lf 12953329821)) (node (lf 12819243183) (lf 15906726059) (lf 12819243183) (lf 12819243183)) (node (lf 68723570860061) (lf 17249067201) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1335431) (lf 106115691405487) (lf 3522881) (lf 1335431)) (node (lf 14429905047) (lf 15906480325) (lf 105564659515436) (lf 14429905047)) (node (lf 99517413499043) (lf 140202699579551) (lf 15436775508) (lf 99517413499043)) (node (lf 12953460905) (lf 131407411994799) (lf 12953460905) (lf 12953460905))) (node (node (lf 11342520453) (lf 9371810785588483047582) (lf 3539325) (lf 11342520453)) (node (lf 1286173) (lf 14698586323) (lf 123157382692916) (lf 1286173)) (node (lf 127005875298467) (lf 15504007331) (lf 2080998) (lf 127005875298467)) (node (lf 846776247694688404) (lf 2056403) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1433759) (lf 1613893) (lf 1106044) (lf 1433759)) (node (lf 14966841503) (lf 118211594469526) (lf 116560715481146) (lf 14966841503)) (node (lf 102815948431523) (lf 7047258153) (lf 102815948431523) (lf 102815948431523)) (node (lf 7010609527555859234970) (lf 208915598639164) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 46732801122309) (lf 127556637982856) (lf 102265856147496) (lf 46732801122309)) (node (lf 12953329809) (lf 121510733455517) (lf 1753283) (lf 12953329809)) (node (lf 12819226791) (lf 1941613) (lf 12819226791) (lf 12819226791)) (node (lf 35738221912093) (lf 3416479) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 10000343173) (lf 106115691372703) (lf 3490133) (lf 10000343173)) (node (lf 87970997764232) (lf 1695943) (lf 14362705964) (lf 87970997764232)) (node (lf 125905424130181) (lf 12986944728738600517664) (lf 15302574180) (lf 125905424130181)) (node (lf 12550840499) (lf 16040960209) (lf 12550840499) (lf 12550840499))) (node (node (lf 1187977) (lf 1441187619047702560) (lf 11543830572) (lf 1187977)) (node (lf 121508719730837) (lf 1744981) (lf 17047126068) (lf 121508719730837)) (node (lf 1384489) (lf 1603338648727093284) (lf 1384489) (lf 1384489)) (node (lf 9002857884217955877012) (lf 1728691) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 10805715081) (lf 15369674949) (lf 105563585773596) (lf 10805715081)) (node (lf 53330676293661) (lf 14967087323) (lf 12483264570) (lf 53330676293661)) (node (lf 130303739076749) (lf 1908967) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224218816401005428890) (lf 140204578693311) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 10537312389) (lf 1679555) (lf 11274936360) (lf 10537312389)) (node (lf 2885984291) (lf 1008927827197329612) (lf 1884355) (lf 2885984291)) (node (lf 35737416605737) (lf 130307900350637) (lf 35737416605737) (lf 35737416605737)) (node (lf 68723570810909) (lf 3547567) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 13221798021) (lf 105015911309487) (lf 3457381) (lf 13221798021)) (node (lf 10738647176) (lf 1712333) (lf 11543740460) (lf 10738647176)) (node (lf 6641602578041397330052) (lf 1153045214564942032) (lf 125359358771296) (lf 6641602578041397330052)) (node (lf 12282388627) (lf 1153052362329948336) (lf 12282388627) (lf 12282388627))) (node (node (lf 112711552868493) (lf 1153027620231151776) (lf 1597575) (lf 112711552868493)) (node (lf 8117414157133615939724) (lf 1098999269653364932) (lf 14228570196) (lf 8117414157133615939724)) (node (lf 792726454291169416) (lf 9003056068993060733092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 855784546461073558) (lf 16443416757) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 7674638256168252833928) (lf 117111747289221) (lf 123155772080156) (lf 7674638256168252833928)) (node (lf 12953329823) (lf 14967070875) (lf 116561118134336) (lf 12953329823)) (node (lf 8707709976289488486540) (lf 15638241449) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35738222026781) (lf 1153061709118423230) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14295408773) (lf 1925327) (lf 123156577386536) (lf 14295408773)) (node (lf 8338730055520019054755) (lf 1008927826794610844) (lf 1753295) (lf 8338730055520019054755)) (node (lf 11879702697) (lf 130307497500845) (lf 11879702697) (lf 11879702697)) (node (lf 106115557138605) (lf 3391797) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1335429) (lf 851282596235411612) (lf 3359035) (lf 1335429)) (node (lf 14429642899) (lf 14832771277) (lf 98967589650476) (lf 14429642899)) (node (lf 55528894341157) (lf 123710025162911) (lf 2080975) (lf 55528894341157)) (node (lf 12953460909) (lf 16040911023) (lf 12953460909) (lf 12953460909))) (node (node (lf 1122313) (lf 140200551833775) (lf 3391869) (lf 1122313)) (node (lf 981871590655615122) (lf 1712273) (lf 13893009460) (lf 981871590655615122)) (node (lf 127004935774371) (lf 15772459235) (lf 15301836900) (lf 127004935774371)) (node (lf 169328817643540) (lf 2007251) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 918828891648401540) (lf 1630403) (lf 15301927012) (lf 918828891648401540)) (node (lf 12819095707) (lf 1098999269653250196) (lf 1491068) (lf 12819095707)) (node (lf 1400875) (lf 1071984270166769830) (lf 1400875) (lf 1400875)) (node (lf 855784546461073558) (lf 16846250171) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1220629) (lf 13356277897) (lf 94569274638376) (lf 1220629)) (node (lf 15100813469) (lf 68725718556701) (lf 12885917760) (lf 15100813469)) (node (lf 16040468655) (lf 16040943787) (lf 16040468655) (lf 16040468655)) (node (lf 35738221977645) (lf 141304358772929) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 1597587) (lf 106115691405471) (lf 3547567) (lf 1597587)) (node (lf 118209782145171) (lf 15906611405) (lf 13087637548) (lf 118209782145171)) (node (lf 125906229436579) (lf 8265145767599913156766) (lf 14228095060) (lf 125906229436579)) (node (lf 11879653521) (lf 140203773452463) (lf 11879653521) (lf 11879653521))) (node (node (lf 1122437) (lf 1581121) (lf 3383707) (lf 1122437)) (node (lf 121506840682651) (lf 14295916691) (lf 125356405981236) (lf 121506840682651)) (node (lf 127005875364007) (lf 15772442787) (lf 2080892) (lf 127005875364007)) (node (lf 1098981675319574692) (lf 2056371) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 1695919) (lf 14295867589) (lf 2080903) (lf 1695919)) (node (lf 8191210140627843104918) (lf 122060220711062) (lf 14362820666) (lf 8191210140627843104918)) (node (lf 129205167038635) (lf 15638257893) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224227824150620029098) (lf 1711436585126035516) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 10537312403) (lf 127557309087880) (lf 105564391079976) (lf 10537312403)) (node (lf 15100813457) (lf 123709890928845) (lf 15033983072) (lf 15100813457)) (node (lf 16040452263) (lf 68726792429613) (lf 16040452263) (lf 16040452263)) (node (lf 68723839311917) (lf 3449251) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 11074084997) (lf 140200686117047) (lf 3408225) (lf 11074084997)) (node (lf 87970997764232) (lf 1827023) (lf 123156845821996) (lf 87970997764232)) (node (lf 99517413499013) (lf 123710025212113) (lf 1884374) (lf 99517413499013)) (node (lf 12148170899) (lf 16040960177) (lf 12148170899) (lf 12148170899))) (node (node (lf 1384585) (lf 1441187618913386528) (lf 12080701492) (lf 1384585)) (node (lf 121508719730829) (lf 51133264076869) (lf 12886392896) (lf 121508719730829)) (node (lf 10920940892388331929636) (lf 9003074085041039229124) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1098981675319459988) (lf 1126034062429536434) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 11879456905) (lf 14295801989) (lf 13892812828) (lf 11879456905)) (node (lf 53330676293649) (lf 14832853203) (lf 17047175226) (lf 53330676293649)) (node (lf 6936768500368374268044) (lf 15638257833) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224227823600260169882) (lf 140203773386943) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 12147990677) (lf 1794253) (lf 13892911144) (lf 12147990677)) (node (lf 11208532131) (lf 1008927827197329564) (lf 1597564) (lf 11208532131)) (node (lf 97318524526761) (lf 15906676941) (lf 97318524526761) (lf 97318524526761)) (node (lf 106115557187757) (lf 3211535) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1122439) (lf 105015911309471) (lf 3482023) (lf 1122439)) (node (lf 10738630792) (lf 14027432081) (lf 17047060524) (lf 10738630792)) (node (lf 8412490009117514285188) (lf 1153045214564941984) (lf 15436873824) (lf 8412490009117514285188)) (node (lf 12550824099) (lf 1153052362061512880) (lf 12550824099) (lf 12550824099))) (node (node (lf 95118293049477) (lf 9445602264933595480224) (lf 1695879) (lf 95118293049477)) (node (lf 8117414157133615890572) (lf 990909030104334484) (lf 1753270) (lf 8117414157133615890572)) (node (lf 1044931881915957412) (lf 9003074085041038983332) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 104465887019174) (lf 852056) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 10134659219) (lf 125908377182341) (lf 125354795368476) (lf 10134659219)) (node (lf 15100813471) (lf 1810525) (lf 14362869824) (lf 15100813471)) (node (lf 8707709974640019669132) (lf 1908905) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 68723839311931) (lf 1153061708313116862) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14295670933) (lf 1794243) (lf 125355600674856) (lf 14295670933)) (node (lf 1351717) (lf 1826911) (lf 15302516836) (lf 1351717)) (node (lf 12953460911) (lf 1067481769849749676) (lf 12953460911) (lf 12953460911)) (node (lf 106115557138589) (lf 3424565) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1597573) (lf 1564735) (lf 3408193) (lf 1597573)) (node (lf 12282224791) (lf 15906513101) (lf 12215222316) (lf 12282224791)) (node (lf 95119098552483) (lf 140202833862815) (lf 14363033684) (lf 95119098552483)) (node (lf 11879686289) (lf 17114718383) (lf 11879686289) (lf 11879686289))) (node (node (lf 9731907717) (lf 140200551833759) (lf 3416479) (lf 9731907717)) (node (lf 981886983952629915) (lf 15101206673) (lf 116560312827956) (lf 981886983952629915)) (node (lf 100617059377319) (lf 15369789603) (lf 17047519332) (lf 100617059377319)) (node (lf 169328347742228) (lf 2007219) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 9961593105864873607174) (lf 1728707) (lf 1884167) (lf 9961593105864873607174)) (node (lf 14966579355) (lf 122060220809414) (lf 2080950) (lf 14966579355)) (node (lf 102816082665643) (lf 1071983720075411622) (lf 102816082665643) (lf 102816082665643)) (node (lf 1414164371881812010) (lf 16846119099) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 46732801122323) (lf 127557309087940) (lf 98967321215016) (lf 46732801122323)) (node (lf 106113677893777) (lf 123709890978005) (lf 17047224384) (lf 106113677893777)) (node (lf 11745452199) (lf 16846250155) (lf 11745452199) (lf 11745452199)) (node (lf 35738221977629) (lf 17248821441) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1597603) (lf 140200686117051) (lf 3391829) (lf 1597603)) (node (lf 118209782210711) (lf 14832738445) (lf 13892943916) (lf 118209782210711)) (node (lf 99517413531813) (lf 9371954918371161129118) (lf 17047388244) (lf 99517413531813)) (node (lf 12953460881) (lf 16040960233) (lf 12953460881) (lf 12953460881))) (node (node (lf 11342520453) (lf 35738356162593) (lf 11274616839) (lf 11342520453)) (node (lf 121506572230797) (lf 14698602707) (lf 15436513332) (lf 121506572230797)) (node (lf 6715398561535624495238) (lf 57731139018789) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098981675319574676) (lf 1859795) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 927837191354318982) (lf 15369609413) (lf 92369446043676) (lf 927837191354318982)) (node (lf 1318945) (lf 999917328870719638) (lf 125356808634426) (lf 1318945)) (node (lf 1053937981860438178) (lf 15638257893) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9224227824150620029082) (lf 1711436585126035516) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 12147925139) (lf 127557309071496) (lf 11274838056) (lf 12147925139)) (node (lf 15101075617) (lf 123709890863261) (lf 15302418532) (lf 15101075617)) (node (lf 16040583343) (lf 15906726117) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311901) (lf 3482023) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 13221568645) (lf 140200686117039) (lf 3391845) (lf 13221568645)) (node (lf 10738647188) (lf 1958095) (lf 125355869110316) (lf 10738647188)) (node (lf 125906229502117) (lf 141302345490653) (lf 1753212) (lf 125906229502117)) (node (lf 12550856883) (lf 1153052362330144976) (lf 12550856883) (lf 12550856883))) (node (node (lf 95117487743109) (lf 869299194305052832) (lf 1491079) (lf 95117487743109)) (node (lf 6936696433977169445004) (lf 1531274456747122756) (lf 1597622) (lf 6936696433977169445004)) (node (lf 10920940888539839889416) (lf 9003074085041039229092) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 105015642841255) (lf 16443547861) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 11879587985) (lf 15369543813) (lf 116558702215196) (lf 11879587985)) (node (lf 10805829789) (lf 16846135515) (lf 13087801408) (lf 10805829789)) (node (lf 8707709976289488486564) (lf 15638257833) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1548349) (lf 1153061709118554334) (lf 1548349) (lf 1548349))) (node (node (lf 14295474325) (lf 1925325) (lf 116559507521576) (lf 14295474325)) (node (lf 12013838499) (lf 1008927827197264028) (lf 2080963) (lf 12013838499)) (node (lf 106114751783085) (lf 15906676909) (lf 106114751783085) (lf 106114751783085)) (node (lf 103916399665325) (lf 3424553) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 1237127) (lf 140200551866551) (lf 3449251) (lf 1237127)) (node (lf 102815008792731) (lf 14027432081) (lf 12215287860) (lf 102815008792731)) (node (lf 8412526037914533249156) (lf 1153045214564843680) (lf 15033401440) (lf 8412526037914533249156)) (node (lf 12550824083) (lf 1153051262549885104) (lf 12550824083) (lf 12550824083))) (node (node (lf 112710479093893) (lf 1153027620231053472) (lf 14228185172) (lf 112710479093893)) (node (lf 10805829783) (lf 1098999269653364884) (lf 15033876576) (lf 10805829783)) (node (lf 1044928033423917192) (lf 1071984270166999238) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104465887019158) (lf 17114816747) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 10403094675) (lf 8412670172895966150788) (lf 15436316700) (lf 10403094675)) (node (lf 123708011454623) (lf 68725987057749) (lf 123158187999296) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 16040960235) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 33539064504365) (lf 1148555359906676926) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 117110136348821) (lf 1925339) (lf 15436415016) (lf 117110136348821)) (node (lf 29140078370853) (lf 123710025195735) (lf 1884239) (lf 29140078370853)) (node (lf 97318390276241) (lf 16040943847) (lf 97318390276241) (lf 97318390276241)) (node (lf 106115557073053) (lf 3473717) (lf 106115557073053) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def p2366294 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50215dc2530575 0xa02297c3550252 0xfea298c3bf0782 0x6341ce4533884e) (w 0xfb41fe4535854e 0x14e613f82f88a6f 0x102a207c427081d 0x107420d440b87e6)) (q (w 0xfd220ec3ff0837 0x402383e90842 0x11e21384248003 0xfd611983e9880e) (w 0x10a21f8c3f10825 0xc40a044138a6e 0x3c40274421831a 0xe402d442581be))) (q (q (w 0x14f607f81a28a77 0x13a03fc07f0365 0xb941e541b381da 0xfc61f884008a7f) (w 0x10440d1832f056d 0xf2c21483ed07fa 0xfce1f98402865f 0x100617782e90501)) (q (w 0x422a0c2a90591 0xaa416545438336 0xfa61f482348a8b 0x11ea2a3c18b0739) (w 0x26a2a4c46d01de 0x107c20c454b81de 0x153603880108833 0x422a7c2a10641)))) (q (q (q (w 0x1c404c44e989d2 0x14ce29984068aa3 0x6560ca806f035d 0xebc193854d0581) (w 0xddc19a4327876e 0x9ac141825e8a9b 0x109c20b425f84da 0x109e060804e882f)) (q (w 0x8440e1455382c6 0x13a2abc1270aab 0x914135420d841a 0x156e00885598486) (w 0x13a2aec21507b1 0x101c11a455f82f6 0x6040a1423587d6 0x9841654181821e))) (q (q (w 0x15861e181d487d7 0x4fa11ac23507f5 0x89c0df43fb8252 0x11fc13084788ac7) (w 0x67c0ce80108acb 0x7940f4849a8acf 0x126e093804e83cb 0x6fa091c1230381)) (q (w 0x3d40a145698412 0x86402741438282 0x87c0df456b842e 0x5d60ba804e8adb) (w 0x15be24385690915 0x14b2105c20b0419 0x39404a420d8786 0x15ce0a581d28ae3))))) (q (q (q (q (w 0x150a2bac09f009d 0x7c427245438332 0x88c02745778916 0x13d400842218442) (w 0x86e10d81cc8447 0x8fa27ac2530669 0x51c2ba457987ce 0x86e0a3821a8aeb)) (q (w 0x13c04f821d039d 0xc14027421b8436 0x15f620f84108af7 0x10740d1457f8852) (w 0x35c02743338666 0x160620f8428883b 0x68a131c35704c5 0x22c1f5458383b2))) (q (q (w 0x115c2c3c2a90b0b 0xb4422f845908a2 0x9841664589877a 0x13a2c6c08b0b17) (w 0x16322c7c18f02fa 0x117c23185918606 0x116a2c9c45108b2 0xd0222dc5930b12)) (q (w 0x113a2c4c3830252 0xc8c094845d0696 0xe0c130833f068a 0x118c22f845908a2) (w 0x95413544518692 0x1ec160445d805a 0x116a231c3b704a6 0xc9419a445188a2)))) (q (q (q (w 0x21c027432586de 0x164e15782c688b7 0xc1c1ee42ff85fe 0xe0c1ce858f0432) (w 0x165e04482c88b2b 0xd3c19d4305860a 0x4fa2ccc32304a6 0x62411f41138226)) (q (w 0xb64052418981d6 0xd8c140405f80be 0xe9c0da4363851a 0xd3c1a141ab8356) (w 0x7020dac32304c2 0x4c2a1459b8116 0x22c0e080970136 0x6ce06e81b28b3b))) (q (q (w 0xf320efc1df0a79 0xfb61fe83ed0852 0x131a054c0c30151 0x6fa061c52b0b0a) (w 0x184054459f8116 0x168604582ca8153 0xcda2d1c08d0381 0x107c1fb45a5869a)) (q (w 0xfbe1f783f887ef 0xae21fcc2d10779 0x7840d2457f8afe 0xcfc19482808b4f) (w 0x9aa2d4c26105fe 0xe94162426b806a 0x7841e542bd857a 0x6fc0b58426858b)))))) (q (q (q (q (q (w 0x7640d244278382 0x16b61b583ce8b57 0x16be27381e90a59 0xae22d8c2e30795) (w 0xc3a1f8c1a507e2 0x16ce16582cd055e 0x2f22dac383067d 0x50205ec03901c2)) (q (w 0x38401880930372 0x89c112804f031a 0x16e60a580fa8b6f 0x16ee083814b02a9) (w 0x16f61fe85810795 0x62c11f41a5834a 0x170619185b48b7f 0x6f42a1802f0225))) (q (q (w 0xc32017c3510252 0x22c04383db05a6 0x44e0de81c3075a 0x4e410280b30125) (w 0x6fc11f823b032e 0x49c027808701b6 0x44e10a81890226 0x49e17d827505e9)) (q (w 0x14f20c4c3590669 0x68a17ac1f10b7a 0x9f417942fb8b7a 0xe8c19c45bd84e6) (w 0x41417d4339867a 0x170e0f884e1067b 0x130219ec1f10679 0x11f422284fd0226)))) (q (q (q (w 0xbd40a881a1067a 0xb742e183e305ba 0xcf607181268227 0x13f614b82910739) (w 0x85c02780310139 0xd6c27e823f0432 0x24a2e1c3e30316 0x170c2e2c01f003a)) (q (w 0xf8c0c582410166 0x171e10a84688b87 0x24c0df802d0a85 0x8ec0598469010e) (w 0x10c42e3823f0b1e 0xf8c19e85c308ea 0x16f416e82f5024e 0x1cc049433d8566))) (q (q (w 0x70c0df81390a86 0x5ec0278227010e 0xbc2714139831a 0x50c008402f8872) (w 0x13c039806d0062 0xbc11282270b6e 0xbe1ad843909b2 0x6340bd841d0271)) (q (w 0x12d421c84d9005e 0x16f4089833d08da 0xb74159812705ea 0x44e13b8538805f) (w 0x81402780b30b89 0x90410782170432 0xbbc1024139847e 0xa020a1c3c30a62))))) (q (q (q (q (w 0x16a0bdc28d0702 0x170c1be433d8062 0x4e414b827b0736 0x81417780b5067a) (w 0x3bc11f8241041e 0xf8425a818b0542 0x4e601781510342 0x13c00f801d0135)) (q (w 0x62e18f8295060e 0x13a107c56b07b5 0x22c04d433d8112 0x3b41d98426883b) (w 0xc0c045809b0592 0x10e426c84dd006a 0x894113804e8a73 0xb241d981c08a87))) (q (q (w 0x16de181808b0252 0x14e407782150b7d 0x4e6017813907c2 0x65c0ea8005029d) (w 0x814089805f0102 0x27404d80b300ba 0xc1c0b2818b00aa 0x8fc1ed83d9062a)) (q (w 0x8541f280ef0476 0x50c21d858e80ab 0xf7202fc1510342 0x21c02f8297052a) (w 0x8ec02a83ad037e 0xf940778215047e 0x1560a882b30342 0xf341b6818909c1)))) (q (q (q (w 0x77c1fe841f0852 0x14c42648289051a 0xb741d483a10786 0x11b426c84d703e2) (w 0xc0c26e405f8272 0xbc02a805f07b6 0x44e1ea831e80bf 0xa9c0898359072d)) (q (w 0xf341b5836d09c2 0x77c1fe841f0852 0x87c2a181b30992 0x7c416e805f044a) (w 0x154236843909b2 0xbc1f08139005e 0x9b202fc4b500ab 0xc1c2c7801d0046))) (q (q (w 0x44e07783e5063e 0x99a0a1c56b07b9 0xe7a0b2c243048a 0xb7415081130b5a) (w 0xa9c18a81428317 0x50e1c183e50b2a 0x6ce01080230689 0xa4413d837d072d)) (q (w 0xf940d9814304e2 0x3fc23e41df8706 0xdb41f6427b820a 0x16561f681a28a73) (w 0x50c19182930b69 0xe0c1a981b303be 0xf9425c818a8287 0xd6429c85228317))))))) (q (q (q (q (q (q (w 0xff420f84290316 0x50c0f882dd0346 0x544017805f00aa 0xe7c169817a80ab) (w 0xd64089831f073a 0x9ec23a84710a92 0xa841f2831101fe 0xbc02f813900aa)) (q (w 0xa8c298820e805f 0xf94181831f050a 0x84c108804e80ab 0xa24142826680bf) (w 0xe2c19e82cc8227 0x16a414083150546 0x98417f811304da 0xb5416982c68273))) (q (q (w 0x98408982f30287 0x38c077812682f7 0xa341af82808317 0x24a0efc39d073e) (w 0x4b42bd420f8106 0x4e42ce82cd0066 0x62c0bd82610116 0x113428c84c706a6)) (q (w 0x4e6295850509ee 0x21c24d417b8566 0x139a13dc1bf037a 0x74a017c02f02f6) (w 0x5ee01e80af0ace 0x10942b5838707b9 0xe6a16ac31901e2 0xc7a18cc38106e2)))) (q (q (q (w 0xa8414a845501d2 0xe2e05582f8867b 0xcf61388279067a 0x10dc16a80550979) (w 0xf9c159833d096e 0xa3c01c82f880ab 0x5940ef42d580b6 0x77e1bc839a82cb)) (q (w 0x15615980550271 0xbca19ec2a50a75 0x73a1cfc27104f2 0x159a1f2c2d705b2) (w 0xb641f280b7007a 0x2dc2ba815a807b 0x49c01e82f3051e 0xb12147c39f0b7a))) (q (q (w 0xb4428844258b02 0xe7c2b5813888ab 0xa34179449b8566 0x16f4093803d051e) (w 0x8f41f18138807b 0xcf40ff849b0273 0xacc093818b030a 0x8f62438055086e)) (q (w 0x49c0c281ff0271 0xcc24d82b30316 0x121c02a823d003a 0x7441d681ca80ab) (w 0x36402781470273 0x7fc1cf803d015a 0x174040403d824e 0xe401b854b013a))))) (q (q (q (q (w 0x62c151803300b6 0x9c413c82f8806f 0x114403485a680b7 0xb14215840d0806) (w 0xa54148831e80bb 0x72e03481a481b3 0x15425a41d183e6 0x2c401e4055805e)) (q (w 0x7e40bd403d81ce 0x10040a683c502b6 0x5ee15383188163 0x44142801505a9) (w 0x2b405082f302be 0x61c01c814b06c6 0x86c0e681cf07ca 0x65c0fc83c3043e))) (q (q (w 0xce2056c39f0b7a 0x9c6125823d86ee 0xd2419782b709c2 0xb4417d83bd01fa) (w 0x10a420f841103c2 0xb7405684c9058a 0x137c21c82b300aa 0xf411b40ad89ce)) (q (w 0x61415981ff0412 0x7c01081ba807b 0x65c104803d0377 0x55416c8362807b) (w 0x19407e80b702be 0x13540f081a505f6 0x85402f80e70072 0xacc1cf85bd05ba)))) (q (q (q (w 0x62c11b40e783fe 0xf40ff80e70566 0xd1201ec055015a 0xef422483490706) (w 0x8c22182d1089a 0x61401e40e78042 0x150a01ec0ad01ce 0x10e427383e102f6)) (q (w 0x15426c84d70802 0xc541cd40ad807a 0x13c04380cd062e 0xe4057814906ca) (w 0x3f40af815701ca 0x2c426481e10346 0x135c20083710872 0xe041ec40af89b2))) (q (q (w 0xff2073c531019b 0x2c405784c9084a 0x10041b8843905ba 0xf62057c4d909ae) (w 0xd941b384e707c2 0x100c0d180fd02b2 0x1324162842b081a 0x2bc0eb81f9016a)) (q (w 0x100402a82dd06e2 0x2b401e84d909ae 0xf140a681cc815b 0xf8407340af832e) (w 0x150c27340b189ce 0x61c21c84d900aa 0xbbc05840ad815a 0x136426b8401015a)))))) (q (q (q (q (q (w 0xf9c12040ad807a 0x2b40c280e903fe 0xb740e8403d807a 0xf2a056c03d08a6) (w 0x20404940b18afe 0x2400f8003003a 0x49c01b805e8013 0xacc0c5800900b6)) (q (w 0x49c0c585790342 0xb4c1ed40098566 0x614004403785ae 0x16e04781be8013) (w 0x15401e80090159 0xf610a849c8013 0x62c2c78087012d 0x2cc219848f0566))) (q (q (w 0xacc0c5823f0476 0xf8c24e403d807a 0x174244403d807a 0x22c2b7405d8412) (w 0x8ec1028493032e 0x17415981a10316 0x154004848b007a 0x49c1f382dd005e)) (q (w 0x154004848b007a 0x732004c2b3005e 0x52c0e6402f878a 0x61c0bc804e807b) (w 0x7cc17281ca80ab 0x23e1f0854e80bb 0x101202bc0570aa5 0x98413540ad885a)))) (q (q (q (w 0x2d6130833e8167 0x39e10a83e3047d 0xc32093c2a3009d 0xa541874149852a) (w 0x5e622a850682b3 0x4c2097c021025d 0xedc2cc41318042 0x62e122826282f7)) (q (w 0x97a0e5c35d0841 0x92419341d18ab2 0x8160cb821a83ff 0x420b2c4fd02c9) (w 0x90c00842098492 0x8de13980108437 0x42121c2470021 0x9f40084245848a))) (q (q (w 0x9262468010848f 0x4212fc4710021 0x13bc008426389ee 0x9ce279801084d7) (w 0x4213cc4eb0021 0x135c008427d8946 0xa3e25b8010850b 0xa02008c4ed0021)) (q (w 0x1c140400d801a 0x3e0078280800f 0x912140c43b0501 0x10f414042458046) (w 0x62e149818a8503 0x97a124c4330491 0x1134131425f8862 0x9ae222826a84c7))))) (q (q (q (q (w 0x9e2139c44904e5 0x10fc27442798882 0x9f621a827c8523 0xa3a142c4390509) (w 0x112c111428f886e 0x4622180108447 0x47a102c1f90409 0xdc41bb800f000e)) (q (w 0xb0a08fc15b02aa 0x3414842a78436 0xe841d582c08567 0xb560ce81d28587) (w 0x82c027809f0271 0x5de0fa81770306 0x60e04f821d0271 0x7d6295812b04c5))) (q (q (w 0x91a10ec3b70575 0x158215dc19f033a 0x3a16cc197043e 0x552017c14b005e) (w 0x11ea179c1f90072 0xcfa17dc51b0696 0x3c159430d8712 0xc3e1d782c68567)) (q (w 0x3c006800704f9 0x144c0808492862b 0x1c006828e862f 0xcc2147c4b9001e) (w 0x129418a43198202 0x16ac0ec8234862b 0xc9e2998230846b 0xcd2159c0070565)))) (q (q (q (w 0x622197c24f069e 0x4540d54189849e 0x90c10483b4867b 0xd8e0c881ae8413) (w 0x76e0ed80d30465 0x88a159c4f90565 0x140c0078007001a 0xe7e19185a486cf)) (q (w 0x12821f2c215037d 0xd021fec1dd03c2 0xd4c200c32b0256 0xe041df83d68807) (w 0x10160f1853e8703 0xee41bb8117073d 0xe7e13085c0822f 0x130a206c2610a21))) (q (q (w 0x321cfc4bd073e 0xdfc00b821b049e 0xcfc13682ff04ce 0xa840da82610256) (w 0x113428285190646 0xcd2208c52b098e 0x1044290441f874a 0x23415883ea8823)) (q (w 0xfae0b6812e811b 0x90218cc36d0631 0x68a210c18503f6 0x10961e484138826) (w 0x77a1e7c3e9079d 0x15120c3c187053e 0x6440e041df8116 0x6fc096845a853f)))))))) (q (q (q (q (q (q (q (w 0x49a1f4c05f037a 0x49e18e8321060e 0x15a2182c3b30609 0x6342af442d832e) (w 0x3e607c814e831b 0x2860cf80a1039d 0x88c01ec19d0079 0x59c07c414f8142)) (q (w 0x264070808081f3 0xc8c1a140818136 0x67e20782b882cf 0x1ec16080170131) (w 0xaa403e82be802f 0xecc065805a8447 0x103e16682cb0b66 0x10c60cc812b0389))) (q (q (w 0x1682219c1ed0461 0x67c20a4439875e 0x4c00c813e833f 0x9c607e8270827f) (w 0xf5a20ac3b709e9 0x170221dc30307c2 0xfac05a443d869a 0x2d21f5c323036a)) (q (w 0xf6221fc37f0652 0x1fa220c38d042e 0x11a203fc3bb0402 0x3ea221c48701fe) (w 0xd1207dc16902d6 0x168a222c35704c2 0x79c272445b8336 0x66412241f383e6)))) (q (q (q (w 0x122616f83ca88e3 0x4e04b80130135 0x122e0cc812b0381 0x2e2246c0770579) (w 0x201fc073007e 0x8bc0e380f302c2 0x67c189400181aa 0x85c1c383d88173)) (q (w 0x34c17080b881ab 0x4f400a81408173 0x7c01081c081e7 0xf0c10f83d8827b) (w 0x67e125833a82c3 0xb020b3c35102cd 0x4440d8422f84a6 0x8c0c5431380f2))) (q (q (w 0xc36194830c8317 0x131a194c353087d 0xdd40c441f583ea 0xcbe191832e8313) (w 0xfaa06ac3e301a9 0x4f42134351869e 0xbe0ce802e87d7 0x53a1cfc39f098d)) (q (w 0x364093414f83f2 0xa4c14b834481b3 0x107e1d7841e824f 0xd9a213c0c7016d) (w 0x16e221fc37906e2 0x123e0ce832b020e 0xcac2ae8441025d 0x11061a2833f0752))))) (q (q (q (q (w 0x33216ac3c505a9 0xa1c1cc40cd877e 0xd2c1de449b873a 0xf1c15d85728947) (w 0x3a051c1f90146 0x42c03f42bb86f6 0x56c1bc811e80ff 0x3ec062804e823f)) (q (w 0x104007832d05aa 0x67408385bb05e6 0x2c00280a303f2 0x54c1b441078296) (w 0x81411580fb02de 0xcb416a83c5018a 0xe4007820b0442 0x28c0fc819d0082))) (q (q (w 0xe60a5800b000a 0x3a07dc3730575 0x7e405d82d505e2 0x52c00580050146) (w 0x41e083811e82a7 0x2c00280a300aa 0x7340e980c50072 0x3160ce814b03f2)) (q (w 0x67403f8057020d 0x14051814b0072 0x312083c1f90016 0xe408381530392) (w 0x5d2083c19d00fe 0x54e00585bb02fe 0x54c0ce807f023d 0x1040a58139013e)))) (q (q (q (w 0x140518107005e 0x27c02a81f90016 0x2c0fc81070272 0x494247407f8296) (w 0x10401c802e820f 0x2c00280a303f2 0xe60f484b4805f 0x56c02a81830989)) (q (w 0x7e4005814b005e 0x2c00280a3087e 0x554085811e8083 0x52c0bb8107005e) (w 0x7e400580050146 0x11dc1a5850882a7 0x7a419381a882ab 0x5bc00484da82df))) (q (q (w 0x3f405b80bb00ca 0x4e40ae820700ae 0x154007809f06f2 0x31408f83c502e2) (w 0x2c00280a303f2 0x10403f802f0296 0x160a981070342 0x2e1ff841b0661)) (q (w 0xbe2918103095d 0x106256834b08cd 0x12e203fc355024d 0x27e23a85010252) (w 0x11d404f807f0a01 0x6e416784fa80ff 0xebc19583df025e 0x14042da81270752)))))) (q (q (q (q (q (w 0x13414a82970a0a 0x13603f81330526 0x140203fc15106f9 0x20c0e0409f86a6) (w 0x13604f804c8147 0x90a04fc1910361 0x2de0868119055a 0x118417882eb06cd)) (q (w 0x94c15e40bb8a1a 0x11840f48452818b 0xa74137410783e6 0x15da014c02904a2) (w 0xe4262411f83ca 0xc8c1bb84148073 0x13e026804e824f 0x163a097c04d0409))) (q (q (w 0x1341f54139809a 0x15602680548297 0x8820a9c04d04f5 0x1342a1415d809a) (w 0x15e026805682df 0x3a02fc04d00bd 0x134006400f809a 0x1e0268006801b)) (q (w 0xfa20bac04d0319 0x1342074177809a 0x3ee02680fa82ff 0xd02002c04d0009) (w 0x840e1404d8706 0xe1c0274183803e 0x5bc1ed83d90616 0x7c01182ca831b)))) (q (q (q (w 0x3f41b58424833b 0xd3c191817b082a 0xb7403281a48353 0x65c1da41a58582) (w 0xe4269820d0393 0x7220e9c1e903b2 0x7a40d441c98786 0x7ce1a485b483cb)) (q (w 0xef2102c3530b69 0x98421e41f383e6 0xe5a105c50b0a0e 0x68a106c38306a6) (w 0xa8410642218016 0x65c2b6422b8a2a 0x9be1c1843a84a3 0x9841c183530881))) (q (q (w 0xe0c2ae427b87c6 0x3c10d429387c6 0x9641408295801a 0xa4c25e425984ba) (w 0xcec00a826884bb 0xacc12b832f050e 0xc8c15782b10486 0x6d40108261069e)) (q (w 0x340078278802b 0xa6418d4269800e 0xa060cd847084f3 0xa1e0de83ad04b9) (w 0x4a41a180f30501 0xeb414940f38762 0x136c0f4850c8527 0xa760ec84d2852f))))) (q (q (q (q (w 0x74c27283fd0991 0xea41d083ab0786 0xe0c22242bb8342 0xa7614e84e4859f) (w 0xa741fe81e90991 0xc3c1a1429d8342 0xd0216ac35704c2 0xb520c5c3470316)) (q (w 0x2f409742d58606 0x15c00c813a817b 0x4ee01580130132 0x3cc09f80570125) (w 0xac09481c30382 0x4fe0a483de81e7 0x2175c033009d 0x21c027400181a2))) (q (q (w 0x5bc0de81bf025a 0x94c0d240d1827a 0x54a0d2c2a9043a 0x2f209ec13d02de) (w 0xe6205ec3c303f2 0xc7a02cc39700b2 0xeac0c682a101da 0x54e04583030592)) (q (w 0x13c1d8838d0315 0x14ba0c5c129027a 0x384027418d82ea 0xf0418483d683f3) (w 0xbce045842c85e3 0xc3e07580db009d 0xb1218dc0710489 0x282162c1e10826)))) (q (q (q (w 0x5b402740a18786 0xd3c0da80b50066 0xdc12c416d8646 0xde1db82c1057e) (w 0x70a196c0870ac5 0x1224296432f8252 0xa040e0433b8b5e 0x664131416782ce)) (q (w 0x6921a3c45b0382 0xada1b3c519076e 0x15f424e81a304e2 0x10ac21482f507e6) (w 0x143c168833b05be 0xd342d7852d06ce 0x4a4079816684e3 0x120c138841082cf))) (q (q (w 0x22c226834d02ce 0x12320b3c519098e 0x161c287427185ba 0x10a41e583bd056a) (w 0x14b419981a30a6e 0x131c1a581030b5e 0x59e0b385270a32 0x4a41aa80f3068d)) (q (w 0x120a079c08b089a 0x146426380f302ce 0x22c130817e856b 0x16a0bfc519098e) (w 0x5b202dc213060a 0x5fc02d809b089a 0x131c28c82b50116 0x4842aa82ea82db))))))) (q (q (q (q (q (q (w 0x69c1ff83ef026e 0x5b4293834b0206 0x94226817f00b6 0x22c04b80650136) (w 0x9626382b50a32 0x120c197803100bd 0x22c226809b004a 0x9626382b50a32)) (q (w 0x59c187812d0aa9 0x113428c808b004a 0x3cc2414025898e 0x962638519004a) (w 0x145a02dc1e90a2d 0x3ce283805b0352 0xc6a09bc2a903a5 0xf441e980370862))) (q (q (w 0xb2414083b5077e 0xedc191808b03be 0x131201bc2a908c6 0x9401b83b7034a) (w 0x4de19183b7026e 0x6d4186812b0029 0x941308585069e 0xe942c240158976)) (q (w 0x3cc09b84bb002a 0x12d401b84da802b 0x56012801509ba 0x8f201bc05b09b9) (w 0xef407e824b0692 0xfcc2be81a3056e 0x10ac214849300b7 0x145c16f848905ea)))) (q (q (q (w 0xde22a8511006e 0x9c04ac0e10129 0x53c013c12f00e6 0x41c08f844b043e) (w 0x3ce15d81e9053a 0x90c0278029000d 0x84096812b0616 0x6d42c5830d055e)) (q (w 0x9842c2808d069e 0xdc01280298116 0xd241cf4037802a 0xdc25f82d1077a) (w 0x9c422c4015802a 0x92c21485b10796 0x7a40d183330a6e 0x40c1a585110a2e))) (q (q (w 0xdc0bc83bc806f 0xde00a85130696 0x87c05780bb0179 0xa7408f844b00ee) (w 0x79c14b8039020e 0x812057c1d703d2 0x9413080bb8872 0xf2c1388450817b)) (q (w 0x14dc12584290b62 0xd2c08181a30666 0x130425d84bf098a 0x5401280af017a) (w 0x1cc04a40af806e 0x98421c81f2812b 0x2ea05ec2d1004a 0xdc01280bd081a))))) (q (q (q (q (w 0x104c2444037815e 0x12fc01c84c50206 0x5405780370982 0x2840138284806f) (w 0x87c0cb80050376 0xaec083829d023e 0x114a002c4b503ae 0xb7c17184db091a)) (q (w 0x92c21483cb05ba 0x140d183330a6e 0x22c1a5810309ca 0x137425a84df09c2) (w 0x160128015006e 0x2c1f0836b0455 0x144c1a581030346 0x7a401281e50017))) (q (q (w 0x4b41f080d8802b 0x92013c1b30682 0xd3c01340378706 0xf2c16e80370646) (w 0x940d185370852 0x15c2013c1e9097a 0x994122808300da 0xdcc200833904ae)) (q (w 0xde1a78389061a 0x9a2047c0e5011d 0xdc04782e905de 0x3f407f8493097a) (w 0x11640728025004e 0x2c00a850700ba 0x2e012851703d2 0x5601c808b01e5)))) (q (q (q (w 0x9e01280290015 0xc3420f824f051d 0x9841a782ff058e 0x15c18e40378606) (w 0xd341f0839907ba 0xf2c1b582dd0706 0x68c29b84290792 0xe621b80250606)) (q (w 0xd4401b82ff01f5 0x131401c844304c2 0x2c00a8133004e 0x2a013c025000a) (w 0x9e201bc0250b22 0xefc1e5828f05ba 0xf84137842905e2 0x40c0d185370706))) (q (q (w 0x9c01b84c50982 0x940058303002a 0x164425a400b800a 0x94002800b09ba) (w 0x6fc1d98584800b 0x974012400b8116 0xfc22c4027800a 0xb0a004c00900ba)) (q (w 0x24283825b00f6 0x2a4075812b046e 0x5dc0de82690106 0xf0c1df83c1037e) (w 0x8b428b8027075a 0x9400282150306 0x1401282150016 0x2413d84bc8013)))))) (q (q (q (q (q (w 0x160028133004a 0x3f40b883270b05 0xd41ab83fb0282 0x2e2004c1d90252) (w 0x13c04a844f00d2 0x714168802d025a 0x97c17e830b0376 0x2342c583b308ee)) (q (w 0x942b2858503be 0x22c218832f000a 0x77c00b82448017 0xc242c940178116) (w 0xc341368283051e 0x98401a83570166 0x62c018818c804f 0x941978183010e))) (q (q (w 0x1332018c00508f2 0xc4103821f0012 0x1423c802509ba 0x2410a82868013) (w 0x1401284790252 0x8c400082328013 0x2b4205806b00ce 0x108c21583f1058a)) (q (w 0x7a424482d105be 0x42c384768003 0x2c103821f08d6 0x10bc2378473004a) (w 0xa4c0df400b800a 0x22c005846d042a 0x14012848108f6 0xb3c012400b8012)))) (q (q (q (w 0x2e00581290012 0x2c25e802708d1 0x11e2005c005004a 0x2c00280250b22) (w 0x9c2db8008804f 0x13a004c0250016 0xf741d5816b0b2e 0xf8413782d50a6a)) (q (w 0x10dc181838306aa 0x2c00484bd08d2 0x8d2002c025000a 0x72422f84d101a6) (w 0xb040ff806500ee 0x118c1db819d04a6 0x130c29585150552 0x7fc2a64009800a))) (q (q (w 0x5cc12983590932 0x2423183b7033a 0x1423f85150552 0x10a402d84988013) (w 0xb7c24482f50856 0x14ac28a8529002a 0x2428582d108fe 0x117a004c00509c6)) (q (w 0x10a42d883cb04e2 0x68c19985370496 0x14ac28a8529002a 0xd2c0d0802f09c6) (w 0x1423f80090a46 0x5616884a28017 0x24291800b0a16 0x9ca004c00508fe))))) (q (q (q (q (w 0x26403d82810246 0x22c0ef80350aa2 0x22c01a80988017 0xe9c0cf82b6804b) (w 0x3f40df857d0762 0x122416282070852 0xd6c29482df0002 0x76427f84f1088e)) (q (w 0x14ac045825109a2 0x2c28582d109c6 0x1428a84c30012 0x204140813c8003) (w 0x1b4039803503a2 0xef4170834908be 0x684012806507e2 0x22c12884d103b2))) (q (q (w 0x142c16884e30a56 0x145426180090016 0x4c2000c0050002 0x6641d681c301aa) (w 0x42958215037e 0x1426185150116 0xb7c0f080b08013 0xc3c049852900ca)) (q (w 0xb4400485570056 0x66413980170a16 0x13441d383b30336 0x85417981bf0306) (w 0x130c045852b0002 0x54a000c0050a2a 0xc0c166802307c2 0x14ac28a84c30116)))) (q (q (q (w 0x4005c51d0013 0x741754001800a 0x5e06b81f8800b 0x168200ec243054d) (w 0x8ba011c3b30502 0x14c0a54025876e 0x22c013c099012e 0x94c1ac82668057)) (q (w 0xc60b98432805f 0xde0b981eb0461 0x114201cc0790679 0x7bc119403f80ee) (w 0x1d4228405381a6 0xb0202dc1ab00af 0x176129817b016e 0x19e0c88083037d))) (q (q (w 0x119408a810b04bd 0x424088824880d3 0x14fa034c069021e 0xc4c104406b83de) (w 0x1b61d183a90656 0x49a032c0650055 0x7bc2d84077869a 0xe001813a8103)) (q (w 0x2ca02ec3b700b9 0x1634257408d86ae 0x3c104408f8952 0x20c04b4095800e) (w 0xde10380368133 0x1e603c81190361 0xcd200dc01b0435 0x6442cf40a186ea))))))))) (q (q (q (q (q (q (q (q (w 0x2be01a81808153 0x2ba058c35d0739 0xd9407c40af86ba 0x31c16d81488167) (w 0x1a603481ac816f 0x28205cc3f50791 0x72c0b740a184b2 0x3d407b81bc8177)) (q (w 0x3561dd8362817b 0xdf206bc3550b11 0xf2206cc27504fe 0x425040f38852) (w 0x2ee05d81bc81eb 0x12a207bc2a50739 0x93414a40fb8002 0x85405440ff84aa))) (q (q (w 0xac404282ca8207 0x11e02383cc810b 0x1472083c001095d 0x2a004c0090102) (w 0x81c054400b81a6 0x12bc00582330213 0x102c00085150986 0x2600481ef0856)) (q (w 0x1a005c4170631 0x138a087c36f06ea 0x26294845f0012 0x2403a802b0a29) (w 0x1bc10740098322 0x22c019809a8223 0x6442cf805f01d6 0xaa004c0090892)))) (q (q (q (w 0x2428a411980fa 0xd6420a40098986 0x49e1f6853c8247 0x49a004c009020d) (w 0x421a410786da 0x8421b801f053e 0x861b78396803f 0x22093c34d0011)) (q (w 0xe0c004412f8646 0x4ce19f80088263 0x2209bc3430011 0xd4c004413b868a) (w 0x5061ab8008827b 0x22094c1290011 0xdfc00441498656 0x54e1c28008829f))) (q (q (w 0x220b3c2610011 0x494004412b8256 0x4b60968008824b 0x220b6c17b0011) (w 0x100c004417b8802 0x5de0bb800882ff 0x220c0c3290011 0x45c00440b5816a)) (q (w 0x60e2c28008822f 0x2203bc0770011 0x234004418b8b16 0x6361068008811b) (w 0x220cbc32f0011 0x34400440298052 0x666245800881a3 0x220cec5870011))))) (q (q (q (q (w 0x1b4004405d80ba 0x136026800880db 0x13a004c0d70011 0x7c09c404f803e) (w 0x15600f805481af 0x5ba09cc01f02b9 0x7c02f415d803e 0x5be00f823680bf)) (q (w 0x156a0cfc01f0485 0x7c12341a3803e 0x69e00f821a834b 0x5da0bac01f02e9) (w 0x7c1874177803e 0x7600f801c8353 0x1b202ec01f00b9 0x7c04a406d803e))) (q (q (w 0x6e00f801a812b 0x5a05dc01f0175 0x7c07f4017803e 0x9040c7805e803f) (w 0x8440d4405f8476 0x8a207fc05f0472 0x32c09c816302ba 0xf641eb839900b2)) (q (w 0x58e09883d680b3 0x21203cc19100f1 0x36c06b408582ce 0xf9429040db81fe) (w 0x3fe00084ab0322 0x3fc0d4c08b0a21 0x2cc13f813e81ff 0x4c41ef40f981f2)))) (q (q (q (w 0x21c07c82d9016e 0xf0c128821f0152 0xc205bc0010956 0x10ac20585110212) (w 0x147c24a81ed0792 0x3fc26f80010956 0x81c204803081f3 0x20c09a81bf07ee)) (q (w 0x49c19b801101fa 0x146c1dc8079025e 0x147c07c836b06da 0x5cc00084ab0322) (w 0x3e607f84df092a 0x1bc10180170125 0xcc00881950106 0x3e417d83b900f2))) (q (q (w 0x644068812d0256 0x48407f80010956 0x46094847b016e 0x64400881a90381) (w 0x12fc29080010956 0x5e09781228023 0x12aa049c19b0145 0x28e0088001015e)) (q (w 0x441de811705f5 0x10e425f40118146 0x4f40988167016a 0x4255801102f2) (w 0x106419840118a42 0x2be14d818c8147 0x4425f819d0a21 0x2de0b381368023)))))) (q (q (q (q (q (w 0x42074c0e90021 0x39400840f987ce 0x3fe1f0801081cb 0x42090c2990021) (w 0xc0c008412385da 0x4de1808010826b 0x4209fc3070021 0xa8c00841798542)) (q (w 0x3be0778010831b 0x420cdc2e70021 0x37400840df81be 0x3c6078801081bb) (w 0x42076c0ed0021 0xc7c00841a98642 0x56618881588023 0x2820d6c31105ed))) (q (q (w 0x3bc0d440a184ea 0x35c0a9839c8363 0x1f402e41b3809e 0x66c06b816480bb) (w 0x3bc04b81a90192 0x7a064c17900fa 0x7e0b381810286 0x17a0a1c05502bd)) (q (w 0x66c147405f81b6 0x3fc1c040db8246 0x6d626384bd026a 0x872010c14f0041) (w 0x6ca0ddc2ab0336 0x3c607c80f101be 0x62c15780cb02b1 0x566263808b0186)))) (q (q (q (w 0xac009806f03e9 0x131c0c8859b0116 0x6440ac859e8317 0x426384b30a32) (w 0x62c076814a82b3 0x406184b30766 0x131c0ac85190116 0x5660b4804e8187)) (q (w 0xe040c383c10565 0x5761ee815d07ae 0x5a61bc83710565 0x12ea0c3c18d0021) (w 0x64c0df416182c2 0x5a40a1418b8976 0xacc0a3804f0076 0xb6c06381cd029a))) (q (q (w 0x7dc1e18193039e 0xa44030818a8077 0x73c01e803b022a 0xf540fb83c30326) (w 0xe6a01dc50f02c2 0xf0c0b1403d80aa 0x17a01dc50f0076 0xbc4283405f83f6)) (q (w 0x5a428780618262 0x1d40298456818f 0x50e0c881350056 0x143c28382270151) (w 0x143a02ac0550976 0x31c02a839b0262 0x3040ac40558536 0x56c0a281c6828f))))) (q (q (q (q (w 0x55c0288146828b 0x144021414782be 0x81c0a38115028a 0xf2421180ad0472) (w 0xec265845703c6 0x1540c281fb0a1a 0x7ec12080e3018e 0x81c0a14043830a)) (q (w 0x57415980cd0a0e 0x143c25d813100c2 0xf24215840b00aa 0x143402184db03ba) (w 0xbe201dc03b0996 0xefc15940438512 0x4f405780590782 0xdac28780518262))) (q (q (w 0xee25d805f0076 0xcb202ac0a90a0d 0x39c28740598322 0x6440bb818f01d6) (w 0xa2c1be405f8976 0x144283808d0302 0x17c287815500a3 0x14428740618076)) (q (w 0x3ca028c05f0076 0x14423b81010146 0x136c0f6850906da 0xec248850d00be) (w 0x4dc0b1403b80c2 0x17e105850e80a3 0x3e4210403b8076 0xdb4082822080c3)))) (q (q (q (w 0x3e4077823e811b 0x2b60bc83968147 0x2da057c1790351 0x61a063c149024a) (w 0xab40cf40cd81da 0x3b406e804e81c7 0x39e091821c81bb 0x2628c83b10011)) (q (w 0x146400481290175 0x2404581968013 0x26e076809a8177 0x22c0db80030045) (w 0x166a001c0bb0012 0xe00480030252 0x1bc04b80490295 0x98a004c0870322))) (q (q (w 0x2404381990026 0x6440df80590182 0x6440134009810e 0x13c002809a8027) (w 0xaa011c1b902d6 0x4f402640278322 0x166c00480228093 0x64424980238b3e)) (q (w 0x1660ca8068809b 0x125a026c2d10099 0xd2c24e84930052 0xc2324069877a) (w 0x136242804d00d2 0x64403e802b0925 0x1360268491090a 0x2da034c141018d))))))) (q (q (q (q (q (q (w 0x21e0958149027a 0x35a026c0010099 0x2fc027409781be 0x8ec04b82388137) (w 0x1420e409781f2 0x1360268486816f 0x2ee1ed80cd0271 0x2fe17180d3079d)) (q (w 0x42060c1850099 0x3412240c781ba 0x252003c00f000e 0xecc15682ab051a) (w 0x6c2012c025018a 0xb4c008409582f2 0x3160bc80f1012a 0x102066c003093d))) (q (q (w 0x3ec24f80290006 0x31a014c3bd0966 0x4f405a404182f2 0xee01d84a6816b) (w 0x1140fe8075084d 0xb4019804301ae 0x99c16981650226 0x25402e801104da)) (q (w 0x18407c817906b2 0x11740d1403381de 0x59c01a814100d2 0xec40364035810a) (w 0x116100804c8087 0x132030c1150099 0x7dc02640698216 0x2561b8804c80db)))) (q (q (q (w 0x46a063c1510405 0x54408e40d382a2 0x3b60a8831681bf 0x47a078c43f0099) (w 0x54405940f382a2 0x3660a880d88167 0x13203bc0770099 0xe40264101822e)) (q (w 0xf601e804c8073 0x38a00dc0690035 0x12f2026c06100d2 0x64401140e38006) (w 0xf6090803c8047 0x1142082c1e30795 0xfc15e40e981d2 0x114201fc2dd05c6))) (q (q (w 0x14406140e581ca 0x28e06b80a280a3 0x30c23c810308d1 0x644032410b88da) (w 0x1962be84690572 0x194168802308d1 0x1b423584050852 0x2ea089c2e508f2)) (q (w 0x11e4168813501fe 0x10a403540bb8786 0x44c06380bb00ca 0x30c116848105ca) (w 0x19605584790216 0x114403a802708d1 0x462013c47900ca 0x19623484790322))))) (q (q (q (q (w 0x11e2013c02708ee 0x7c160406b8212 0x127a00fc2a90446 0x4b404d40bb8002) (w 0xb0204dc1bd037e 0x9aa00dc01b009a 0x1c019404d8106 0x4bc1dc8189018a)) (q (w 0x8607c81790042 0x4ea019c0010961 0x122062c15302d6 0xafa024c1490256) (w 0x10ca084c2ab0336 0x2e0b9800b080e 0x30c28981030981 0x30a081c001095a))) (q (q (w 0xebc073410b826a 0xbc19280070142 0x6ec129817906b2 0x3fc061402f876e) (w 0x44e00184ba81cf 0x34414880e10131 0x1140c880390092 0x4253404980ea)) (q (w 0x12606184bb0092 0x81c02ac0550975 0x20203ac40b00a6 0x143403a80818856) (w 0x4253803b01fe 0xee061804908a2 0x10e04280430169 0x2341038055094d)))) (q (q (q (w 0x55428681ed0016 0xec284811308ee 0x4014400b80be 0x282014c00b05a2) (w 0x136a01dc3b704ee 0xee403c40498016 0x17e1dd822280ab 0x2fa03ac1f1020d)) (q (w 0xedc012407983de 0x2161e180c2804b 0x30a046c3bf0185 0xf8c06140998782) (w 0x2fe10f80c28143 0x30a068c3d50185 0x85406140ff8262 0x44e18580c2820f))) (q (q (w 0x30a08ac2250185 0x8640614117842e 0x46e09f80c28233 0x30a08ec3dd0185) (w 0xf5c061411f87b2 0x4860fe84508187 0x1142070c0e108a1 0x114228407380e6)) (q (w 0x29e05580a6808b 0x6b2052c0ab0149 0x2ac06341238156 0x2c60ba80b08157) (w 0xb601680730139 0x2b2039c0bf023d 0x42c2a040ad827a 0x3de09e80f6818f)))))) (q (q (q (q (q (w 0x26404680070265 0x32c02041258752 0x3a4120817d01ae 0x30a04bc09701f2) (w 0x3e42a340cb81ce 0x13a074c35d02f2 0x59208bc119022e 0xe441c7801105a6)) (q (w 0x54c06e8393072a 0x4ae0a980408253 0x5e407780c90021 0x82064c0f9027a) (w 0x48404b4021827a 0x30401080d90716 0xa340bc813d073a 0x8606480f90252))) (q (q (w 0x101c010803109b9 0x3b42ca80470952 0x30c08f810b040e 0xd84073836b05ba) (w 0xc6146807f06be 0xb1a023c10b0185 0x99a03fc0070216 0x1c007800d034e)) (q (w 0xa341b78359021e 0x84254400782f2 0xb74074847900ea 0x25400385130a2e) (w 0x102006c28d04d2 0x39c007c04b0236 0x2c401884788043 0x3426e81ed0042)))) (q (q (q (w 0x1c28b8269012a 0x1e0bc80e7051a 0x39c00382d700a1 0x264046807e800f) (w 0xa3400380470756 0x39c0b2400781ce 0x1c1ca838f02f2 0x341698040801b)) (q (w 0x1e073800702a6 0x3fc00380e70159 0x860858010801b 0x1c00880d10735) (w 0x3fc050811e8023 0x63c050823e8063 0x45c09280308083 0x11402d404b81fe))) (q (q (w 0x9ac041801280a3 0xe402b805100d2 0x102c02940518982 0x41416d842b0196) (w 0x3fc03184cf014e 0xe841d28207017e 0x1bc0ca80670106 0x644034800904d6)) (q (w 0x14417284c10072 0x144a028c00b0a4a 0x6ac037826b010e 0xe6260803900a2) (w 0x39c06e818d0041 0x81c08a81db009e 0x102c00485130152 0xb9426781050856))))) (q (q (q (q (w 0x130401c804500da 0x144a010c5250016 0x8401cc07d0056 0x1302010c4c10322) (w 0x45405e40518322 0xb404e80df000a 0x13c08a809a80b7 0xb4026404f81c2)) (q (w 0x4b4002402d8026 0xb2002c0930222 0x15c07f817f009e 0xb6260800900a2) (w 0xe2026c0b30379 0x6fa01cc4c10322 0xdc23e4051817e 0x130428980030152))) (q (q (w 0x7ac1e5842b0816 0xe4005852505ca 0x3da001c021005a 0x40c270400b831e) (w 0x440d440038006 0xc00084ac8023 0x8604580c68007 0x4f407b849b0095)) (q (w 0x42c047402d8142 0x214039403781f6 0x3ec01080ba8073 0x5e400681a88043) (w 0x18e072800d81ce 0x137407a80230969 0x2340a780468047 0x6e1dd801a80cf)))) (q (q (q (w 0xe405f804d03a9 0xdc05d4039810a 0x33c05740378002 0xdac0038171079e) (w 0x3fc09e80ad073a 0x18c0f782e502f2 0x11a003c0490046 0xf2011c08501fe)) (q (w 0xb24078807f0112 0x42c02383ab0132 0x42c095403d80ce 0xb2404881ae809b) (w 0xe841d5800d0156 0x134023803d075a 0x1c28b810b0046 0x1e073803700c6))) (q (q (w 0x20c05580a50071 0x64400480d50026 0x84003400d80fa 0x27c041801a8043) (w 0x1f41dd8013001a 0x6d406d805e801b 0x1f4084800d097a 0x18c01080e70776)) (q (w 0x6340084007800e 0x35c07780f9022e 0x28a006c0070232 0x3400380f9001e) (w 0x11a400a8048800f 0x11b2006c003000e 0xc0248007002a 0x12400a8006801f)))))))) (q (q (q (q (q (w 0x60c23c40118006 0x9c0c88059074a 0x2a406280b68027 0x15941fc84790692) (w 0x1c00880290012 0x36006800f0092 0x2e2007c029000d 0x4c1b681ed00d6)) (q (w 0x11b42408469001e 0xc00680cf0022 0x1f401584dc801b 0x3425a80f50322) (w 0x2ec0ce80fa8023 0x7c25e4013801a 0x4c006807d0776 0x694091801c802b))) (q (q (w 0x81c0df808302de 0x1a4040840b00a6 0x3540c8804500c2 0x6e1dd807d013e) (w 0xdb403c804f00b5 0x1f404f801b02e6 0x4400380030012 0x540c8800d0776)) (q (w 0xac28b40038026 0xcc03e84c50322 0x4a001c00d0006 0xe006800300ca) (w 0x38a003c0ff0169 0x4066400d806a 0x3fc02180e28023 0x12f2001c0030022)))) (q (q (q (w 0x4741d6811302ee 0x35c0c781190062 0x4605080ff005a 0x1ec13e40038006) (w 0x2c025401380e2 0x49c01d80ff0142 0xa005c003025e 0x1dc0014015805e)) (q (w 0x26404683148037 0x7e0808002803b 0x127c010c05d0005 0x5c19280248047) (w 0xc09383b704a6 0x740bd8013004b 0x4bc093803b01fe 0xa009c0230006))) (q (q (w 0xee4001401d84a6 0x9e08680028047 0xa014c16d0005 0x154001402b825e) (w 0x5e00b8002805b 0x4a001c03b0005 0x3f42ca40138042 0x5c014803f06d6)) (q (w 0x131400980f3003a 0x34a005c01b0016 0x2c00a40178032 0xa400b80248017) (w 0x4f4001817b024a 0x684006802b01fe 0xe005801b0026 0x1e01580070979))))) (q (q (w 0x4001800f0941 0x1412240018022 0x13c07f813d0266 0xb40c8802b0012) (w 0x1c02b809f004e 0x102001c0010046 0x6440bb80eb020e 0x65402880aa800b)) (q (w 0x260c880230106 0x4f40bd82450265 0x7c004802b01fe 0x40018005005a) (w 0xe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2366294 : (runProg 5 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h64 h76 h92 h100 h108 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1543,Z3569,(R (R u1 Z18 1) u5 5)⟩,⟨Z491,(R u101 (R Z1904 u69 69) 101),(R Z3997 u126 126),Z491⟩,⟨Z877,Z2411,(R Z4123 u51 51),Z877⟩,⟨(R u120 Z1221 120),(R u120 Z2834 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1594,Z3868,(R u71 (R u65 Z126 65) 71)⟩,⟨Z631,(R u120 (R u100 Z2054 100) 120),Z4019,Z631⟩,⟨Z917,(R Z2487 u108 108),(R Z4152 u63 63),Z917⟩,⟨Z1288,(R u121 Z2931 121),Z1288,Z1288⟩⟩,⟨⟨Z293,(R Z1658 u92 92),(R Z3924 u43 43),Z293⟩,⟨(R u71 Z739 71),(R Z2167 u108 108),(R Z4044 u27 27),(R u71 Z739 71)⟩,⟨(R Z1021 u92 92),(R Z2642 u123 123),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),(R u121 Z3143 121),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R u100 Z1799 100),(R Z3978 u126 126),(R u65 Z424 65)⟩,⟨(R u76 Z795 76),Z2342,Z4073,(R u76 Z795 76)⟩,⟨(R u7 Z1132 7),(R u101 Z2734 101),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1507,(R u120 Z3298 120),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1580,Z3616,(R u65 Z25 65)⟩,⟨(R u76 Z526 76),(R u101 Z1936 101),Z4001,(R u76 Z526 76)⟩,⟨Z892,Z2420,Z4134,Z892⟩,⟨Z1225,Z2843,Z1225,Z1225⟩⟩,⟨⟨(R u100 Z180 100),Z1600,Z3876,(R u100 Z180 100)⟩,⟨(R Z651 u69 69),(R u121 Z2093 121),(R Z4026 u43 43),(R Z651 u69 69)⟩,⟨Z952,(R u121 Z2525 121),(R (R Z4160 u51 51) u126 126),Z952⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2939 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1704 65) 101),(R Z3930 u51 51),(R u71 Z320 71)⟩,⟨(R u71 Z749 71),(R (R Z2219 u108 108) u123 123),Z4050,(R u71 Z749 71)⟩,⟨Z1053,Z2647,Z1053,Z1053⟩,⟨Z1489,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1489,Z1489⟩⟩,⟨⟨Z459,(R u100 Z1867 100),(R Z3982 u27 27),Z459⟩,⟨Z800,Z2359,Z4086,Z800⟩,⟨(R u71 Z1169 71),Z2748,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1513,Z3319,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1584,Z3710,(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z573 76),(R u101 (R u71 Z1988 71) 101),Z4008,(R u76 Z573 76)⟩,⟨Z904,Z2435,(R Z4140 u43 43),Z904⟩,⟨(R u121 Z1265 121),(R u120 Z2887 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1628 u28 28) u64 64),Z3900,(R u76 Z184 76)⟩,⟨Z691,(R u121 Z2106 121),(R Z4032 u126 126),Z691⟩,⟨Z966,(R (R Z2563 u49 49) u58 58),Z966,Z966⟩,⟨(R Z1338 u92 92),(R u121 Z2943 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u71 Z362 71),(R u100 Z1751 100),(R Z3963 u27 27),(R u71 Z362 71)⟩,⟨Z768,(R u60 Z2235 60),(R Z4060 u51 51),Z768⟩,⟨Z1076,Z2677,Z1076,Z1076⟩,⟨Z1497,Z3240,Z1497,Z1497⟩⟩,⟨⟨(R u76 Z470 76),(R u101 Z1889 101),Z3986,(R u76 Z470 76)⟩,⟨Z804,Z2373,(R Z4093 u51 51),Z804⟩,⟨Z1182,(R u120 Z2783 120),Z1182,Z1182⟩,⟨Z1518,Z3337,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,Z3778,(R u65 Z69 65)⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R u100 Z2048 100),(R Z4012 u51 51),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,⟨Z910,Z2465,(R (R Z4146 u43 43) u63 63),Z910⟩,⟨(R u121 Z1276 121),(R u120 Z2907 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z287,(R Z1654 u92 92),Z3910,Z287⟩,⟨Z700,(R (R Z2140 u41 41) u58 58),(R Z4040 u27 27),Z700⟩,⟨Z1002,Z2590,Z1002,Z1002⟩,⟨Z1384,(R u121 Z2981 121),Z1384,Z1384⟩⟩,⟨⟨(R u71 Z370 71),Z1755,(R Z3972 u43 43),(R u71 Z370 71)⟩,⟨Z787,(R u101 Z2311 101),Z4069,Z787⟩,⟨Z1125,(R u120 (R u100 Z2685 100) 120),Z1125,Z1125⟩,⟨Z1501,(R Z3259 u123 123),Z1501,Z1501⟩⟩,⟨⟨(R u76 Z480 76),(R u101 Z1895 101),(R Z3991 u43 43),(R u76 Z480 76)⟩,⟨(R u65 Z849 65),(R Z2380 u126 126),Z4115,(R u65 Z849 65)⟩,⟨(R u120 Z1212 120),(R u120 Z2795 120),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1534,Z3512,Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1550 u126 126),Z3570,(R u65 Z19 65)⟩,⟨(R u76 Z522 76),(R u101 Z1932 101),(R Z3998 u63 63),(R u76 Z522 76)⟩,⟨Z879,Z2414,(R Z4129 u126 126),Z879⟩,⟨Z1222,(R u120 Z2837 120),Z1222,Z1222⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1595,Z3873,(R u71 (R u65 Z127 65) 71)⟩,⟨Z635,(R u100 Z2055 100),Z4021,Z635⟩,⟨Z945,(R u121 Z2516 121),(R Z4153 u51 51),Z945⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2932 121),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R Z295 u69 69),(R u101 (R u65 Z1692 65) 101),Z3926,(R Z295 u69 69)⟩,⟨(R u71 Z742 71),Z2168,(R (R Z4045 u27 27) u51 51),(R u71 Z742 71)⟩,⟨(R Z1022 u92 92),(R Z2644 u123 123),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z3144 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z436,Z1817,(R Z3979 u63 63),Z436⟩,⟨(R u76 Z796 76),Z2345,(R Z4074 u51 51),(R u76 Z796 76)⟩,⟨(R u71 Z1163 71),(R u101 Z2736 101),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1510,(R u120 Z3299 120),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1581,Z3619,(R u65 Z26 65)⟩,⟨(R u76 Z529 76),(R u101 Z1937 101),Z4002,(R u76 Z529 76)⟩,⟨Z895,Z2427,(R Z4135 u51 51),Z895⟩,⟨(R u120 Z1226 120),Z2845,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R u76 Z181 76),Z1604,Z3879,(R u76 Z181 76)⟩,⟨Z652,(R u121 Z2096 121),Z4027,Z652⟩,⟨Z958,(R u121 Z2529 121),(R (R Z4161 u51 51) u63 63),Z958⟩,⟨(R Z1335 u92 92),(R u121 Z2940 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1712,(R Z3936 u126 126),(R u71 Z330 71)⟩,⟨(R u71 Z751 71),(R (R Z2220 u108 108) u123 123),Z4056,(R u71 Z751 71)⟩,⟨Z1054,(R u60 Z2662 60),Z1054,Z1054⟩,⟨Z1494,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1494,Z1494⟩⟩,⟨⟨Z460,(R (R u100 Z1868 100) u108 108),Z3983,Z460⟩,⟨(R u76 Z801 76),Z2362,(R Z4088 u43 43),(R u76 Z801 76)⟩,⟨(R u71 Z1172 71),Z2753,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1514,Z3331,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1585,Z3713,(R u65 Z63 65)⟩,⟨(R (R u76 Z593 76) u92 92),(R u101 (R u71 Z1997 71) 101),(R Z4009 u43 43),(R (R u76 Z593 76) u92 92)⟩,⟨Z906,(R Z2458 u64 64),(R Z4141 u43 43),Z906⟩,⟨(R u121 Z1268 121),(R u120 Z2888 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z1629 u28 28) u64 64),Z3902,(R u100 (R u76 Z185 76) 100)⟩,⟨Z697,Z2117,(R Z4033 u63 63),Z697⟩,⟨Z970,(R (R Z2565 u49 49) u58 58),Z970,Z970⟩,⟨Z1339,(R u121 Z2944 121),Z1339,Z1339⟩⟩,⟨⟨(R u71 Z365 71),(R u100 Z1752 100),Z3965,(R u71 Z365 71)⟩,⟨Z774,(R u101 Z2304 101),(R Z4063 u126 126),Z774⟩,⟨Z1121,(R u120 (R u100 Z2679 100) 120),Z1121,Z1121⟩,⟨Z1498,Z3253,Z1498,Z1498⟩⟩,⟨⟨(R u76 Z477 76),(R u101 Z1890 101),Z3988,(R u76 Z477 76)⟩,⟨(R u1 Z817 1),(R Z2376 u126 126),(R Z4094 u51 51),(R u1 Z817 1)⟩,⟨Z1193,Z2786,Z1193,Z1193⟩,⟨Z1519,Z3339,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1590,Z3780,(R u65 Z71 65)⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u120 (R u100 Z2049 100) 120),(R Z4015 u126 126),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,⟨Z911,(R Z2482 u108 108),Z4147,Z911⟩,⟨(R u121 Z1277 121),(R u120 Z2909 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z289,(R Z1655 u92 92),Z3914,Z289⟩,⟨Z702,(R Z2164 u108 108),(R Z4041 u27 27),Z702⟩,⟨(R Z1017 u92 92),Z2591,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1388 u92 92),(R u121 Z2982 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z386,Z1756,Z3973,Z386⟩,⟨(R u76 Z790 76),(R u101 Z2317 101),Z4070,(R u76 Z790 76)⟩,⟨Z1126,(R u120 Z2686 120),Z1126,Z1126⟩,⟨Z1503,(R Z3260 u123 123),Z1503,Z1503⟩⟩,⟨⟨(R u76 Z481 76),(R u101 Z1896 101),Z3992,(R u76 Z481 76)⟩,⟨Z859,(R Z2381 u126 126),(R Z4117 u43 43),Z859⟩,⟨(R u120 Z1215 120),Z2798,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1537,Z3564,Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1551 u126 126),Z3589,(R u65 Z22 65)⟩,⟨(R u76 Z523 76),(R u101 Z1933 101),Z3999,(R u76 Z523 76)⟩,⟨Z882,Z2415,(R Z4131 u63 63),Z882⟩,⟨(R u120 Z1223 120),(R u120 Z2839 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z141,Z1597,Z3874,Z141⟩,⟨(R Z647 u69 69),(R u120 (R u100 Z2056 100) 120),Z4024,(R Z647 u69 69)⟩,⟨Z947,(R u121 Z2519 121),(R Z4156 u126 126),Z947⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2933 121),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1698 65) 101),Z3928,(R Z296 u69 69)⟩,⟨(R u71 Z745 71),(R Z2169 u108 108),(R (R Z4048 u27 27) u126 126),(R u71 Z745 71)⟩,⟨Z1023,(R Z2645 u123 123),Z1023,Z1023⟩,⟨(R Z1393 u123 123),(R u121 Z3149 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z440,(R u100 Z1848 100),Z3980,Z440⟩,⟨(R u76 Z797 76),Z2348,(R Z4077 u126 126),(R u76 Z797 76)⟩,⟨(R u71 Z1165 71),(R u101 Z2742 101),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1511,Z3300,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1582,Z3620,(R u65 Z32 65)⟩,⟨Z535,(R u101 Z1939 101),Z4004,Z535⟩,⟨Z899,Z2430,(R Z4138 u126 126),Z899⟩,⟨(R u120 Z1227 120),Z2850,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1606,Z3881,(R u100 (R u76 Z182 76) 100)⟩,⟨Z682,(R u121 Z2100 121),Z4028,Z682⟩,⟨Z961,(R u121 Z2532 121),(R (R Z4167 u63 63) u126 126),Z961⟩,⟨(R Z1336 u92 92),(R u121 Z2941 121),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1749 100),(R Z3938 u63 63),(R u71 Z332 71)⟩,⟨Z754,(R (R Z2221 u108 108) u123 123),(R Z4057 u43 43),Z754⟩,⟨Z1058,(R u120 Z2674 120),Z1058,Z1058⟩,⟨Z1495,(R (R Z3183 u58 58) u61 61),Z1495,Z1495⟩⟩,⟨⟨(R u76 Z467 76),(R (R u100 Z1869 100) u108 108),Z3984,(R u76 Z467 76)⟩,⟨(R u76 Z802 76),Z2366,Z4090,(R u76 Z802 76)⟩,⟨(R u71 Z1174 71),Z2771,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1515,Z3333,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1586,Z3759,(R u65 Z64 65)⟩,⟨(R (R u76 Z594 76) u108 108),(R u101 (R u71 Z1999 71) 101),Z4010,(R (R u76 Z594 76) u108 108)⟩,⟨Z907,Z2463,(R (R Z4142 u43 43) u51 51),Z907⟩,⟨(R u121 Z1271 121),(R u120 Z2889 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z1632 u28 28) u64 64),Z3904,(R u100 (R u76 Z187 76) 100)⟩,⟨Z698,Z2128,(R Z4035 u27 27),Z698⟩,⟨(R Z992 u28 28),Z2588,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1340 u92 92),(R (R u121 Z2945 121) u123 123),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1753 100),Z3970,(R u71 Z366 71)⟩,⟨Z778,(R u101 Z2307 101),(R Z4064 u63 63),Z778⟩,⟨Z1123,(R u120 Z2680 120),Z1123,Z1123⟩,⟨Z1499,Z3257,Z1499,Z1499⟩⟩,⟨⟨(R u76 Z478 76),(R u101 Z1891 101),Z3989,(R u76 Z478 76)⟩,⟨(R u65 Z840 65),(R Z2378 u126 126),(R Z4100 u126 126),(R u65 Z840 65)⟩,⟨Z1209,(R u120 Z2791 120),Z1209,Z1209⟩,⟨Z1528,Z3384,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1591,Z3830,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R u100 Z2050 100),(R Z4016 u63 63),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,⟨Z913,(R Z2484 u108 108),(R Z4148 u51 51),Z913⟩,⟨(R u121 Z1279 121),(R u120 Z2910 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z290,Z1656,Z3920,Z290⟩,⟨Z704,(R Z2165 u108 108),(R (R Z4042 u27 27) u43 43),Z704⟩,⟨(R Z1018 u92 92),Z2593,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),Z1758,Z3974,(R u65 Z415 65)⟩,⟨(R u76 Z791 76),Z2329,(R Z4071 u43 43),(R u76 Z791 76)⟩,⟨Z1127,(R u120 (R u100 Z2692 100) 120),Z1127,Z1127⟩,⟨Z1504,(R Z3262 u123 123),Z1504,Z1504⟩⟩,⟨⟨(R u76 Z482 76),(R u101 Z1898 101),Z3993,(R u76 Z482 76)⟩,⟨Z864,Z2382,Z4121,Z864⟩,⟨(R u120 Z1217 120),(R Z2804 u126 126),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1538,Z3566,Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1553,Z3615,(R u65 Z23 65)⟩,⟨(R u76 Z525 76),(R u101 Z1934 101),(R Z4000 u27 27),(R u76 Z525 76)⟩,⟨Z891,Z2418,(R Z4132 u43 43),Z891⟩,⟨(R u120 Z1224 120),(R u120 Z2841 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u76 Z178 76),Z1598,Z3875,(R u76 Z178 76)⟩,⟨(R Z649 u69 69),(R u120 Z2057 120),Z4025,(R Z649 u69 69)⟩,⟨Z948,(R u121 Z2523 121),(R Z4157 u63 63),Z948⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2934 121),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1703 65) 101),(R Z3929 u51 51),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z746 71),(R (R Z2217 u108 108) u123 123),(R (R Z4049 u27 27) u63 63),(R u71 Z746 71)⟩,⟨Z1051,(R Z2646 u123 123),Z1051,Z1051⟩,⟨(R (R Z1469 u25 25) u61 61),(R u121 Z3150 121),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z450,(R (R u100 Z1865 100) u108 108),Z3981,Z450⟩,⟨Z798,Z2356,(R Z4078 u63 63),Z798⟩,⟨(R u71 Z1167 71),(R u101 Z2746 101),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1512,(R u120 Z3310 120),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1583,Z3708,(R u65 Z33 65)⟩,⟨Z538,(R u101 Z1940 101),Z4007,Z538⟩,⟨Z901,Z2432,(R Z4139 u63 63),Z901⟩,⟨(R u120 Z1228 120),(R u120 Z2886 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u100 Z183 100),Z1614,Z3899,(R u100 Z183 100)⟩,⟨Z687,(R u121 Z2102 121),(R Z4029 u51 51),Z687⟩,⟨Z964,Z2557,Z964,Z964⟩,⟨(R Z1337 u92 92),(R u121 Z2942 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u100 Z1750 100),Z3960,(R u71 (R Z333 u69 69) 71)⟩,⟨Z758,(R Z2222 u123 123),Z4059,Z758⟩,⟨(R Z1072 u69 69),(R u100 Z2676 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1496,(R (R Z3184 u58 58) u64 64),Z1496,Z1496⟩⟩,⟨⟨(R u76 Z469 76),(R (R u100 Z1870 100) u108 108),Z3985,(R u76 Z469 76)⟩,⟨(R u76 Z803 76),Z2370,Z4092,(R u76 Z803 76)⟩,⟨(R u71 Z1175 71),(R u120 Z2780 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1516,Z3335,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1588,Z3776,(R u65 Z65 65)⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R u101 (R u71 Z2000 71) 101),Z4011,(R (R (R u76 Z595 76) u92 92) u108 108)⟩,⟨Z908,Z2464,(R (R Z4145 u43 43) u126 126),Z908⟩,⟨(R u121 Z1274 121),(R u120 Z2906 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z285,(R Z1653 u92 92),(R Z3906 u27 27),Z285⟩,⟨Z699,(R (R Z2138 u41 41) u58 58),(R Z4037 u27 27),Z699⟩,⟨(R Z994 u28 28),Z2589,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1378,(R u121 Z2980 121),Z1378,Z1378⟩⟩,⟨⟨(R u71 Z368 71),(R u100 Z1754 100),Z3971,(R u71 Z368 71)⟩,⟨(R u76 Z785 76),(R u101 Z2310 101),Z4066,(R u76 Z785 76)⟩,⟨Z1124,(R u100 Z2683 100),Z1124,Z1124⟩,⟨Z1500,(R Z3258 u123 123),Z1500,Z1500⟩⟩,⟨⟨(R u76 Z479 76),(R u101 Z1892 101),Z3990,(R u76 Z479 76)⟩,⟨(R u65 Z845 65),(R Z2379 u126 126),(R Z4102 u63 63),(R u65 Z845 65)⟩,⟨Z1210,(R u120 Z2792 120),Z1210,Z1210⟩,⟨Z1531,Z3510,Z1531,Z1531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1592,Z3861,(R u71 (R u65 Z125 65) 71)⟩,⟨Z628,(R u120 Z2053 120),(R Z4017 u27 27),Z628⟩,⟨Z914,(R Z2486 u108 108),(R Z4151 u126 126),Z914⟩,⟨(R u121 Z1280 121),(R u120 Z2911 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z291,(R Z1657 u92 92),Z3922,Z291⟩,⟨(R u71 Z736 71),(R Z2166 u108 108),(R Z4043 u27 27),(R u71 Z736 71)⟩,⟨(R Z1020 u92 92),(R Z2641 u123 123),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1390 u92 92) u123 123),(R u121 Z3142 121),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),Z1763,(R Z3975 u51 51),(R u65 Z418 65)⟩,⟨Z794,Z2341,Z4072,Z794⟩,⟨Z1128,(R u101 Z2729 101),Z1128,Z1128⟩,⟨Z1505,(R Z3263 u123 123),Z1505,Z1505⟩⟩,⟨⟨Z485,(R u101 Z1901 101),(R Z3994 u51 51),Z485⟩,⟨Z875,Z2409,(R Z4122 u51 51),Z875⟩,⟨Z1220,(R u120 Z2833 120),Z1220,Z1220⟩,⟨Z1540,Z3568,Z1540,Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2366294 ok2366294)
