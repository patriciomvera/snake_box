import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483354682) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 5436448837) (lf 811059)) (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (lf 129205167055019) (lf 135254830104726) (lf 3129466)) (node (node (lf 117108257235091) (lf 136352864600136) (lf 117108257235091) (lf 117108257235091)) (lf 169328347856932) (lf 53332690051161) (lf 3309867)) (node (lf 2214846487) (lf 21475229728) (lf 860233) (lf 3490145))) (node (node (node (lf 872488965) (lf 16912449543) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 647239) (lf 2023607)) (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488437388) (lf 6376104027) (lf 3326211)) (node (node (lf 10268893331) (lf 125359358771296) (lf 10268893331) (lf 10268893331)) (lf 30239992635415) (lf 141302345474257) (lf 3359035)) (node (lf 6509830175) (lf 55531042086981) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 57727112241189) (lf 123709085524113) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702993) (lf 68725718605909) (lf 3457297)) (node (lf 10330573015638421454868) (lf 101717107875993) (lf 1876069) (lf 3227975)) (node (lf 123156108132496) (lf 927851487757353094) (lf 68726792478821) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 16912449564) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 51132995510293) (lf 208915598884972)) (node (node (lf 29139004465171) (lf 1695939) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 139103053766869) (lf 3391773)) (node (lf 32437539397651) (lf 9224218816401005428890) (lf 1062977070778040516) (lf 3391829)) (node (lf 29140078338083) (lf 1044945627757707400) (lf 1067481769849749676) (lf 3473791)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 6241755205) (lf 2023651)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 1417261) (lf 53332287332425) (lf 141304224751841)) (node (node (lf 117110136316053) (lf 15033172047) (lf 117110136316053) (lf 117110136316053)) (lf 169328347742228) (lf 53332690018337) (lf 3375413)) (node (lf 12819112095) (lf 680003) (lf 7047028777) (lf 3391845))) (node (node (node (lf 2483134469) (lf 94568200896536) (lf 2483134469) (lf 2483134469)) (lf 3691307043) (lf 1827023) (lf 25233924184)) (node (node (lf 3288473609) (lf 123157382692916) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 170427993604118) (lf 1153045214564941984) (lf 3375425)) (node (lf 2214830097) (lf 117111747322053) (lf 136355080077480) (lf 3457393))) (node (node (node (lf 1122439) (lf 12080021532) (lf 1122439) (lf 1122439)) (lf 89464347790445215167578120) (lf 5704933395) (lf 8389615675)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 401425) (lf 68725987057749) (lf 3211543)) (node (lf 88520954929301) (lf 136901614280873) (lf 107598382910851810972958756) (lf 3457353)) (node (lf 2885984291) (lf 44535120453641) (lf 7315693613) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 102265856147496) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 12544200348022960848916) (lf 141304224768189)) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 139103053717709) (lf 3326241)) (node (lf 120409073901723) (lf 139100906021037) (lf 1062977070777794724) (lf 3539285)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 7315529777) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 14227767303) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 15906513101) (lf 2056403)) (node (node (lf 1187975) (lf 123156845821996) (lf 1187975) (lf 1187975)) (lf 11068532859376786243596) (lf 48933972287513) (lf 3187075)) (node (node (lf 954862087049461892) (lf 16643981391) (lf 954862087049461892) (lf 954862087049461892)) (lf 101716973625493) (lf 53332287299617) (lf 3506485)) (node (lf 14966579355) (lf 1728707) (lf 66527500738633) (lf 3539301))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 6510223437) (lf 141303956299961)) (node (node (lf 5436219409) (lf 102266795671606) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 14967070931) (lf 3178761)) (node (lf 18143619768341) (lf 9076653869361651925158) (lf 7181475939) (lf 3506497)) (node (lf 53328528744465) (lf 125908377247941) (lf 15906726115) (lf 3359091))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1794259) (lf 8255135803)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (lf 97318457409680) (lf 68725718556749) (lf 3408153)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 130307766132963) (lf 3244363)) (node (lf 15235063971) (lf 99135754527523827993837576) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833058) (lf 121510330671253) (lf 141304224522429)) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 6510338139) (lf 3227943)) (node (lf 18143888236565) (lf 105015911309487) (lf 1612345847780524070) (lf 3211615)) (node (lf 55528894275589) (lf 1925325) (lf 1657384043480219696) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15301640199) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 15906611405) (lf 1728691)) (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 130304812916909) (lf 66526963769369) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 828761849185206420) (lf 12986944728738332016672) (lf 3424567)) (node (lf 1318945) (lf 55530505183301) (lf 8121032745) (lf 3457383))) (node (node (node (lf 11074183301) (lf 13892780056) (lf 11074183301) (lf 11074183301)) (lf 819750800901554310) (lf 53331750363153) (lf 1153058410315186360)) (node (node (lf 14026940553) (lf 12214460470) (lf 14026940553) (lf 14026940553)) (lf 401455) (lf 1810525) (lf 3211535)) (node (lf 48930482233367) (lf 9076653868811560468630) (lf 15772459235) (lf 3195205)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 9224444023324234498218) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 14227767324) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160357) (lf 48933972369477) (lf 16846250171)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 105180088500219139439820828) (lf 3522841)) (node (lf 828750302635278472) (lf 1414197357163462698) (lf 130307766132933) (lf 3211601)) (node (lf 8338730055520019054755) (lf 128106595147913) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 7379454313395251101828) (lf 125355600674856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 990909030104334484) (lf 1153060609606779068)) (node (node (lf 46732801122309) (lf 13893173320) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 123710025195679) (lf 3424553)) (node (lf 10478164982626875818004) (lf 21475229728) (lf 8121032805) (lf 3342687)) (node (lf 125905424130211) (lf 1925315) (lf 1007715) (lf 12080701492))))) (node (node (node (node (node (lf 155653) (lf 1105987) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 6241787981) (lf 679987)) (node (node (lf 112159850864772) (lf 102266124582956) (lf 112159850864772) (lf 112159850864772)) (lf 129205167022243) (lf 135254024700054) (lf 25636585566)) (node (node (lf 117110136283283) (lf 138551887888456) (lf 117110136283283) (lf 117110136283283)) (lf 169328347856916) (lf 53332690051153) (lf 3391789)) (node (lf 6375612447) (lf 21475229728) (lf 860201) (lf 3514795))) (node (node (node (lf 1409359877) (lf 16912539772) (lf 1409359877) (lf 1409359877)) (lf 3154452519) (lf 778319) (lf 2039929)) (node (node (lf 1187857) (lf 12080242740) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 6241869851) (lf 3350935)) (node (node (lf 100615985504407) (lf 136354475212896) (lf 100615985504407) (lf 100615985504407)) (lf 170427993702438) (lf 141302345474209) (lf 3391803)) (node (lf 18143888220177) (lf 55531042021381) (lf 128108474212521) (lf 3375473))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 1008921229322190992) (lf 1024123)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 401453) (lf 51133398294557) (lf 3490065)) (node (lf 10330573011789929414664) (lf 136901614297257) (lf 59930162274341) (lf 3260743)) (node (lf 123156108083344) (lf 1646665) (lf 59930565189677) (lf 3506553))) (node (node (node (lf 79790579942186610048679940) (lf 94569274638376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123400) (lf 12544200349672429731908) (lf 208915598884956)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 123709890928845) (lf 3440925)) (node (lf 50031738724379) (lf 9224227823600260169882) (lf 1062977070778040484) (lf 3424597)) (node (lf 55528894275619) (lf 1044949476249747592) (lf 16040935630) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 1695751) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 7315497029) (lf 2023635)) (node (node (lf 647185) (lf 11543371820) (lf 647185) (lf 647185)) (lf 59926672416811) (lf 66526963769429) (lf 17249042656)) (node (node (lf 117110136283269) (lf 15034081376) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995733) (lf 53332689952801) (lf 3391797)) (node (lf 14966595743) (lf 811075) (lf 8121032805) (lf 3424613))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (lf 3691372583) (lf 1958095) (lf 206716307046488)) (node (node (lf 5435957257) (lf 125356405981236) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 14967087323) (lf 3514795)) (node (node (lf 12282224791) (lf 138555109113976) (lf 12282224791) (lf 12282224791)) (lf 105015642841255) (lf 1153045214564843680) (lf 3408193)) (node (lf 53328528777233) (lf 125908377215173) (lf 128108407095464) (lf 3482023))) (node (node (node (lf 1237127) (lf 12214255644) (lf 1237127) (lf 1237127)) (lf 10920940888539839889416) (lf 1745107) (lf 1007723)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 53332555767837) (lf 3227927)) (node (lf 101715094462613) (lf 136901614280857) (lf 13134550210374361710628) (lf 3490121)) (node (lf 6644080675) (lf 48933703852101) (lf 8389501005) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 58827026571307) (lf 12544200349672429617172) (lf 139105067180253)) (node (node (lf 46731190542357) (lf 15301640259) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 1008927827197329612) (lf 3178789)) (node (lf 120409073868947) (lf 139100905971885) (lf 6644359207) (lf 3211609)) (node (lf 55528894308389) (lf 1695949) (lf 7047094321) (lf 229383)))) (node (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 14832738501) (lf 2056371)) (node (node (lf 1302673) (lf 125355869110316) (lf 1302673) (lf 1302673)) (lf 130304007577771) (lf 66526426865689) (lf 3195139)) (node (node (lf 1237015) (lf 16644694136) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 12986944728738600517712) (lf 3522869)) (node (lf 12819095703) (lf 1859779) (lf 66527500738601) (lf 3359079))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 53331750395921) (lf 136905775456441)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 16846151899) (lf 3211529)) (node (lf 13745439023113) (lf 9076653869361651925142) (lf 6778806307) (lf 3522881)) (node (lf 6509830169) (lf 117111747289221) (lf 15906726059) (lf 3391859))) (node (node (node (lf 13745036271621) (lf 13422362652) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335497) (lf 1728659) (lf 16980599019)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (lf 97318323159184) (lf 51132995575837) (lf 3424537)) (node (lf 720660063086346376) (lf 1116994424628641944) (lf 128108474425541) (lf 3260747)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 139104127639781) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 10994736874783114616866) (lf 120960574963908) (lf 139104127525053)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 12282388643) (lf 6510338079) (lf 3260711)) (node (lf 51129505521691) (lf 105015911309471) (lf 196819561267238) (lf 3244383)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 202317387923504) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15301927012) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 14832738445) (lf 1126035161941164210)) (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 66526426767385) (lf 3260675)) (node (node (lf 10256524826167014998022) (lf 125358553464916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 846776247694688404) (lf 12986944727638820388896) (lf 3473719)) (node (lf 2214846493) (lf 55531042054213) (lf 7047028777) (lf 3506535))) (node (node (node (lf 13221666949) (lf 116558433779736) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 5436416017) (lf 140754200477880)) (node (node (lf 11879587985) (lf 13893025846) (lf 11879587985) (lf 11879587985)) (lf 3288703017) (lf 53332555817045) (lf 3244303)) (node (lf 48929945346057) (lf 101717107974313) (lf 15369789603) (lf 3227973)) (node (lf 123705863905425) (lf 8412670172895966150788) (lf 1941613) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 15033171996) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 51132995624981) (lf 16846119099)) (node (node (lf 15944596496403) (lf 13422362691) (lf 15944596496403) (lf 15944596496403)) (lf 3557187619) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 828750302635262088) (lf 1414197357163462682) (lf 130307766132901) (lf 3244369)) (node (lf 1351717) (lf 128106595131529) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 15944059559941) (lf 136350717116456) (lf 15944059559941) (lf 15944059559941)) (lf 129204227498147) (lf 120960574849172) (lf 1139548160517701820)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 6863008549520194945170) (lf 15101321375) (lf 3457321)) (node (lf 10478164982626875768844) (lf 2621488) (lf 7047258185) (lf 3375457)) (node (lf 99517413499043) (lf 1925339) (lf 1007699) (lf 12214255623))))) (node (node (node (node (node (lf 286725) (lf 1597575) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 7315529805) (lf 1666398938913718322)) (node (node (lf 112161729912964) (lf 11543273516) (lf 112161729912964) (lf 112161729912964)) (lf 1053937981860438178) (lf 135254830006422) (lf 3129438)) (node (node (lf 99516071190661) (lf 14227767375) (lf 99516071190661) (lf 99516071190661)) (lf 1387137825643986964) (lf 53332690051105) (lf 3440941)) (node (lf 6375596055) (lf 565315) (lf 8121032777) (lf 3539297))) (node (node (node (lf 2483101701) (lf 10200776728) (lf 2483101701) (lf 2483101701)) (lf 3691323431) (lf 1712335) (lf 206716307046488)) (node (node (lf 5435957261) (lf 13893009460) (lf 5435957261) (lf 5435957261)) (lf 3288719399) (lf 6376087579) (lf 3416479)) (node (node (lf 10671562903) (lf 138553498501216) (lf 10671562903) (lf 10671562903)) (lf 170427993702422) (lf 1153045214564942032) (lf 3522875)) (node (lf 2214830105) (lf 97926090784102505085681668) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 319495) (lf 11274616860) (lf 319495) (lf 319495)) (lf 10920688686960707141640) (lf 1728595) (lf 8389615723)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 68725718605853) (lf 3178773)) (node (lf 10330573015638421454856) (lf 136901614297241) (lf 13134568226422340206660) (lf 3342663)) (node (lf 1335331) (lf 44535120453701) (lf 8389501029) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034107016) (lf 12544200349672429731860) (lf 208915598770268)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 139103322218709) (lf 3490077)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 1044961022799544484) (lf 3473749)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 16040706222) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1105999) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 7315628109) (lf 2023603)) (node (node (lf 385055) (lf 13892943916) (lf 385055) (lf 385055)) (lf 11068262641749675245580) (lf 53332287332377) (lf 17249009888)) (node (node (lf 810731505810817156) (lf 15301640271) (lf 810731505810817156) (lf 810731505810817156)) (lf 103916265447589) (lf 53332555800609) (lf 3424565)) (node (lf 10671579287) (lf 1614019) (lf 7047258185) (lf 3457381))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 1712209) (lf 206716307046488)) (node (node (lf 3288604689) (lf 136351522422836) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 14832853203) (lf 3547567)) (node (lf 6715326495144419672198) (lf 100617327796375) (lf 1153045214430625952) (lf 3440961)) (node (lf 6509830173) (lf 117111478853765) (lf 136355079848104) (lf 3506545))) (node (node (node (lf 1368199) (lf 12482723868) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 14698586323) (lf 1007707)) (node (node (lf 10403094675) (lf 12482895930) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 53332555702301) (lf 3277079)) (node (lf 88520954912905) (lf 136901614182553) (lf 13134568224772871192612) (lf 3162443)) (node (lf 11208532131) (lf 44535120437257) (lf 8389500973) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 32438613270563) (lf 121510330785989) (lf 141304224653533)) (node (node (lf 29138736029701) (lf 15302418532) (lf 29138736029701) (lf 29138736029701)) (lf 12148170915) (lf 1135030266232520908) (lf 3227941)) (node (lf 102265185853586) (lf 103916332548268) (lf 196819561496646) (lf 3359067)) (node (lf 55528088969221) (lf 1679555) (lf 202317388120144) (lf 1105948)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 8412490009117514285188) (lf 15906480325) (lf 1859795)) (node (node (lf 1433745) (lf 136350985551916) (lf 1433745) (lf 1433745)) (lf 130303739125925) (lf 66526963769417) (lf 3219847)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 106389051217826615441096736) (lf 3359031)) (node (lf 14966579351) (lf 1613893) (lf 57731139051561) (lf 3408231))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 5436448785) (lf 141303956185273)) (node (node (lf 10805715081) (lf 13087719478) (lf 10805715081) (lf 10805715081)) (lf 3288719405) (lf 14967070875) (lf 3326217)) (node (lf 48929945346069) (lf 9076626847213796245654) (lf 876643) (lf 3547567)) (node (lf 6509830161) (lf 125908377182341) (lf 16040943787) (lf 3539315))) (node (node (node (lf 22541129293829) (lf 647196) (lf 22541129293829) (lf 22541129293829)) (lf 128104447402121) (lf 14698569875) (lf 16980599003)) (node (node (lf 14161240211) (lf 125356808634426) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 68725718556701) (lf 3473689)) (node (lf 828750302635278484) (lf 1531963) (lf 130307497681093) (lf 3342667)) (node (lf 15235080355) (lf 99135754527527676485861384) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318601250) (lf 120960574963860) (lf 1153060609606910172)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 12913153249393756454942) (lf 3375401)) (node (lf 18143888187405) (lf 105015844126878) (lf 1908841) (lf 3277151)) (node (lf 95119098552483) (lf 1925327) (lf 202317119488048) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 16643981319) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546787) (lf 1695823) (lf 2040055)) (node (node (lf 1695903) (lf 12080144436) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 12691900403601361141784) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 136353669906516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 846777897163456660) (lf 141302345490653) (lf 3506487)) (node (lf 2214846489) (lf 46734143692805) (lf 66527500509225) (lf 3539303))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 6510223377) (lf 136905708339384)) (node (node (lf 14027071633) (lf 116560447045686) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 68725987057755) (lf 3260687)) (node (lf 48930482233365) (lf 101717107974297) (lf 15772442787) (lf 3162439)) (node (lf 88521290481808) (lf 1630279) (lf 7315742821) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 15301640220) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123428) (lf 46734814781461) (lf 2072701)) (node (node (lf 29138736029715) (lf 13423370312) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 123709890978005) (lf 3244315)) (node (lf 1269787) (lf 9224227824150620029098) (lf 128108474179749) (lf 3342673)) (node (lf 29139809902627) (lf 1044949476249747652) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 138549740404776) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 135254830104774) (lf 1153060608667254972)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 1008928926708908190) (lf 3522857)) (node (lf 1302559) (lf 2621472) (lf 7047258153) (lf 3408225)) (node (lf 125905692565667) (lf 1053962173398220994) (lf 1007667) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 13422362631) (lf 548869) (lf 548869)) (lf 99517145063557) (lf 5436448781) (lf 2056439)) (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 1108007568218308758) (lf 25636585566)) (node (node (lf 117108257235077) (lf 14228774996) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 53332690018385) (lf 3522861)) (node (lf 10805829783) (lf 581699) (lf 8121032745) (lf 3375461))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 30239724199971) (lf 1695943) (lf 25233924200)) (node (node (lf 2214731785) (lf 116560312827956) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 6107586587) (lf 3449251)) (node (node (lf 12282175639) (lf 136354743648356) (lf 12282175639) (lf 12282175639)) (lf 1396146124410372118) (lf 1013431976714698912) (lf 3350935)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 136355080077512) (lf 3441009))) (node (node (node (lf 581639) (lf 11543085084) (lf 581639) (lf 581639)) (lf 10920940892388331929636) (lf 6107603027) (lf 8389615707)) (node (node (lf 1812111379) (lf 12482797626) (lf 1812111379) (lf 1812111379)) (lf 401449) (lf 53332555767885) (lf 3195157)) (node (lf 10330573015638421438472) (lf 101716973658265) (lf 13134568226422340206628) (lf 3424585)) (node (lf 2617548835) (lf 48933703852103) (lf 7315693645) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 100066832859176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 12544182333624451366932) (lf 141304224768221)) (node (node (lf 15944596496389) (lf 15033172035) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 139103322218701) (lf 3178785)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 1062975421309026468) (lf 3490133)) (node (lf 55528357437477) (lf 876635) (lf 7315726385) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 1695879) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 14027432133) (lf 2056419)) (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786292772) (lf 66526426865737) (lf 3162371)) (node (node (lf 954846693886673028) (lf 15302516836) (lf 954846693886673028) (lf 954846693886673028)) (lf 103916265447573) (lf 53332555735073) (lf 3473717)) (node (lf 12819095707) (lf 1630403) (lf 7047258153) (lf 3506533))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 5436448841) (lf 141303956300009)) (node (node (lf 5436088337) (lf 138550545711156) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 14832853147) (lf 3383707)) (node (lf 1253401) (lf 7010591510958326464662) (lf 827491) (lf 3473729)) (node (lf 2214797329) (lf 125907571875973) (lf 13355992207901063921706) (lf 3539313))) (node (node (node (lf 1630343) (lf 548892) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 14295916691) (lf 1007675)) (node (node (lf 12013707411) (lf 13893058618) (lf 12013707411) (lf 12013707411)) (lf 97318457409704) (lf 68725987057693) (lf 3375385)) (node (lf 101715631349909) (lf 833265998702641304) (lf 13134568226422339960868) (lf 3195211)) (node (lf 11476967587) (lf 99135754527527676485877828) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 117112149942421) (lf 141304224653501)) (node (node (lf 46730922074117) (lf 16643981379) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 1826911) (lf 3260709)) (node (lf 119857371898002) (lf 138551150198956) (lf 196819561496614) (lf 3277149)) (node (lf 55528894341157) (lf 1794253) (lf 202317388120112) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 13758931085) (lf 1859763)) (node (node (lf 1302663) (lf 138550008840236) (lf 1302663) (lf 1302663)) (lf 130303739125901) (lf 53332287234073) (lf 3227907)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 12986944728738600517664) (lf 3408183)) (node (lf 14966841503) (lf 46734412161093) (lf 8121032777) (lf 3424615))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 783718705347707014) (lf 6510223433) (lf 140754200477928)) (node (node (lf 11879456905) (lf 109963377180726) (lf 11879456905) (lf 11879456905)) (lf 3288719401) (lf 9224371956933029675162) (lf 3162383)) (node (lf 18143619768329) (lf 9076653869361651826838) (lf 811043) (lf 3178821)) (node (lf 87046200935750735069642768) (lf 7822338331541218279556) (lf 15772442795) (lf 3252619))) (node (node (node (lf 40133315338245) (lf 1695772) (lf 40133315338245) (lf 40133315338245)) (lf 101716168319113) (lf 1744981) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 136351925076026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 68725718491165) (lf 3490073)) (node (lf 828746454143238280) (lf 67623924883483) (lf 125909316706469) (lf 3178833)) (node (lf 15235113123) (lf 110514274869385) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 7379382255801213173892) (lf 123156577386536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 117112082825364) (lf 1153060609606910140)) (node (node (lf 46732801187861) (lf 13422420040) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 15101321435) (lf 3408169)) (node (lf 10477894764999764770828) (lf 105015575691422) (lf 860261) (lf 3318163)) (node (lf 99517145063587) (lf 1794243) (lf 1657384043480219696) (lf 12080021511)))) (node (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (lf 2751782947) (lf 663631) (lf 16712130743)) (node (node (lf 1695919) (lf 13087703092) (lf 1695919) (lf 1695919)) (lf 8707709974640019669132) (lf 1794139) (lf 3293443)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 141302345490593) (lf 3522871)) (node (lf 53328528793625) (lf 55530236715013) (lf 136904835899593) (lf 3359083))) (node (node (node (lf 1105927) (lf 125354526933016) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 101553310987325458780586000) (lf 140754200363192)) (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (lf 3288703017) (lf 53332555816989) (lf 3326223)) (node (lf 10330320810210796666888) (lf 136901614297269) (lf 1053967672365564066) (lf 3211591)) (node (lf 123156108132504) (lf 12027628456416746422278) (lf 8389501035) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 16643981340) (lf 40133852274697) (lf 40133852274697)) (lf 8560081976655523119240) (lf 51133264076821) (lf 1711436586065690716)) (node (node (lf 46730922074131) (lf 1695811) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 139103322218715) (lf 3277083)) (node (lf 32437673631771) (lf 9224227824150620029082) (lf 130307497435301) (lf 3375445)) (node (lf 55528088969251) (lf 936859236700815496) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 24740957888517) (lf 98967589650476) (lf 24740957888517) (lf 24740957888517)) (lf 129204361715875) (lf 122059885166742) (lf 25636585566)) (node (node (lf 99516071190675) (lf 125357748158536) (lf 99516071190675) (lf 99516071190675)) (lf 1387137825643986964) (lf 1843297) (lf 3195179)) (node (lf 2214846491) (lf 21475229728) (lf 991337) (lf 3440993)) (node (lf 125906229436579) (lf 1679437) (lf 811091) (lf 12482723847))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21944138a4914b721ec5048a598c3a18f252bc3e307c2103c1dd4a558fe221b41078a5314aa15d42cf8a3710f529562b285630756176c43a887d1437135450d4a538c2a185c29d801d01fe035a522ca450996122c50a4a518a361a9c3bf4a218c2a14ec5108476942f0014043808900a6015408c8321043602a40538057004a008c010805114820bfc50b8835105220ac5288a550b4a294a52ac20104c20d24529ca49108129464158829040220d441f85a304c20d24527c841149b0e04525c72d14771a9c3de8a24942f008c01280a70152021c044805300aa046419082ff0436044c05180270042014400f8a171476273e2ba852f139d28ee51d8a49145528ee1318a3b04c129262c58a36948f258c1c04a3b946a0b2c10081f5113e22943fc801d014205640ab81b91152040450d84cb114d28d644387f5147621fa50bc023004a029c05480870112014c02a811906420bfc10d805700a2285c45088ff14520d1c13085750b4228dc4804a178046009405380a9010e0224029805502320c8417f821b00a228d42ba8a17146f0e04399898d0c4d28d6028821b0046009405380a9010e0224029805502320c8417f8a3500ae098451583810e5a1a9c3de8a370c4d2916265848b08d5290e36487c90db529061bc828d0e5628fe3e78702947b0bbc07f8316947724fc51cc0ff02ad285628d89df93be1d824c1c9830f11273e50a854a800b00142978025004e273c05480a7142b28443c44a138d2a1b2408d49cf8aee152a002c0870112014c02a8119064202a4053802500460bfc00249958bb619da37fc2050b46097a17fc37905fe1a664a0872a8d0f04040ab44f98f921bfa1f3c4f9096d0016509826700a6015410d81130152029c02b80230042014400f800507ce21b43f8886f10c621d443c882710ca0eac084820f08ee185430c844f13290f9e1f38835105220ec41f88330fd220ac1d585a3040a15a42b2825f0532185c29d89cf06350f9e50d84b907ce228447d834714150f9e51a86871156229c2d183ab07ce18542b24687868e28521abc6170ac509d64c186e0800b284c043808900a602a4053808b0046008400280030002046c36486cb0d2a1a6437f877304e209d41ab83790e521cac35786a50fb21b840bd84cb09ea1a1a51bca37146a28a251bc57504c215fc5154a35946a22ac102887e946b281c1008892946722b4505891c8de7022400286ff04ea1bca518c8ad140e249a509c08700a600040018a13023528be2bc862691cb239400e4a2d9142283447d4a17942e168c4554a2b869a0d1c4564a299142082447f4a278d1218fa512c57f0c4d288e409890701412886080801c8e0b113c06b45498a5e17242bb82910a921c1450fc7bf0f152326464880100392876370870302f610341484a138112001436486950dfe09d437980a9014e008c0108a13143705ec50cca110dc1285e50385a5124d2856505891b140e21d2509c0a9014e0094010840d05221c0c508c6a5141f1cac1bc4a0d9412282e084815694130d2c1a3887a940f168c1a3820904c10f9e23a847302120eac455427587ce058c13a46f38e9e1b6c0458087000e000c0b3826f07d1046600280030002046411686cd0f421bca502c9cd06f5280e19f8a018c3e18ea4ffc3490b4218fa4fec9c50ef527d608989f5064d27ee0c8816e93f3187431d49f78fb61e8a4fac1410e2b1c543ed86ce93e7023c1f486b913e31f243a749ed93da1c524f7c96d064927b635789eb8e520df24f4c4e508e925be4b7837a93cf1cc43c0c7830f0127962ae847693c70d2c31e49e18a2e1f344efc7cf0ef92776225848293b70b1c1bd49d9834a0df24ebc72f13ab1aa43d485ee93a727143d149d185de040c18b49cf820600724e6c681135726ac3ec47978f7e1e5a38fc6ad0e3d272e0d6837c9393132c0d68516938f06b41bf49c58fb61f624e1c2c7070127061748332937f195c30d49bd8f7e1ef24ddc9750f7126e617782ed003926de0c680d3025926d60d28382936707fc109801c93631f7c38cc7bf0e3126be226861a935b06cc1c049ab8fb61ca24d4c6ad0e25269e225847c934b1c2c3e786d093471aac38849a18202113c23a499d90122374084810501fe007429d8565133a158a4cfc4d50cc5267620a83b6933706ec05049998d5e11143d8c7b10c09265e04780670d6e1f1c358499583b200724c9c7450d7f023c35186be93230794180498f83de0c024c6c6ad0f89262e0f583008ecf252c3e846ab8d561d9a4c4c2d90605261e0d98980930b25fc1be49838f9e1caa4c0c37d0cc625fe395897d8f9e1f324bdc3450c7525e619f863892ef1e1c4bac7db0f2525ce15d8971844a0de44b7c32312db1ca44b5c7db0e29259e245896692d3003400b821492cf18ac4b2c37d12c71ef44b0c7bf0e59257e004808f0d261f2435c495d80121a5e34c869692b71c3c4acc7ab0f19255e16b830292ab1ab439949538f9e1d824a8c4df09ce0ff24a7c00907d21a5c3db8750929b139433a494b8d4e1c324a4c6490cc1251e3308627128b1f343e787ba92871eec4a0c7cf0e1524fe0fb8207003924f646588d511a20e6c23143f987f2007249dc225127315bc3008322926f08ac2b744cd8862133428d4935875611ca499c58b118124c644a892f85860dea496c315062e03fc08281f70039) (q (ReplayFast.packedGroup 6 0x5dc1a38853054e282c47d42a7901223e446e8623148a23f4153892c82ef014425180070002029c0128023004e00842a4804d0fda281c0bb881b0dc61a9c3c58a688a93014408984a3068e282c00080a9014e008c0108549000a21622a4c01f00a2044c251834714161b6c00380010152029c05180250046009c01085488db7238436d4549868e055c07f8159000a214449f801d0a9202840dc885b0916000a2a4c347045e281c12d885d059615244234789891618a2399c68d0cf11bce22584748dc30ddc1af46db94aa168c51644a3800202a405380250046008425146a38d461d52251c00514222122003c0010152029c02b80230042001c00284a2800f02a40538057004a008c0038a1111411abe35787d90d051a961a685a50c7d001650c8176800301540008005108900060298001000a209234ac61508e9000e1c18733131a18a2000c0510226001400183471416000442c44a78152029c1c144a390a6217c183c5a514c1000e0298307003e029c05486e11466015c45087f90002229c1c0872d0d4e1ef444f8025004e283c35287890c4e15d44ce8a691155000605480a70de6001402980870046009c001800102361b2434a86db02ca129c25184688f2727143e5474384c60734132470593ee1e4a370c0570dc228cc45046e180a6001c183ca331055001e0128027000e15d42d185a5124e22b4297854b0f1a1aa4387802500460c2217fc61f0c79001e05480a7004a008c0038a111455001e52c8a111159001602a8113000a015c437801f00a2009c01280a90156014c413800705fe0c1c0538575146d0c1e3f8886d137215d443d8a090b3e055c43c80ff0a5e00742a587890d4a1e942fb85c90b8a0c1a17fc055000a28cc43242999286189a003c01f00a200840138023004a015405380a902260574002805710de014c41380070fe221b4508886513720a6443a81090e0a007417f886303f62904370470386d614960fd831a8533007c0288021004e008c0128055014e02a4089815d000a014c4138007142221943f8886d14360a6443e88630a4a1b8652488788a4b294c10785db0ac50c1e43e825110c50bfe3f8886d07061cac3528703139e0a4443c85bb14a626cc2b1425183f62992045c7cf0dc1001e43d800710ea28344328a59068a022a003c87b000e28241a2886501170bfc433400790f6001c52d8864800f0c1c51484d510ee289c43e4005800a015c029808b010e009401380070006000412888350a4a15d42d18743107d293635287bb0c5114961288053014e295c42080a9149906f6292852d031606f253ac415082619d2539c20114cb0dac18a4a5780a6094452b882b14c30d2452c4a5780a6094405480a7004a008c530863d0686295a530c61f14af0bfc4164a398d1228d630e863684a30944519c0a9014e00940118a1186121c2e508870a85ff0b5c17f47878c4212023a1c52f0a961e1c35787930ae2046c1df86cd0f421d0a2d3c6af0f2615ba153c9b9068e05640ab81b901fe028400e893f045e096c15381d90a76169a518c78d0c4e1aa43e04a2d87d6109421383bb07bd24b61a388f911ba05640ab80ff0212007449f88fb04c22914117892d11f9094612880a9014e293250ec6430ba219824e7c58b0b920e0c4c1c9830a9d26761d58a4103f200744bbc101089e11da14cc0a9014e014c0438025004600840018001053124b60dc80a08de728443b0429987061cac3528703143a1bcc14642518152029c02a80570146009401180270042014400f8251053220242d2881e853315d4089829911ba22844808a2d1372168449688ff0a5e29842a588890f160dac1b286a71206232c3e886e589aa0b463248662853315d451581130b4616944938913115a28cc29785490a9622543c586a70dc6056416882cb05310b46100825b11e2244c0ac815701fe00741178299814206e449184cb02f50946515800502ba044c053805500ae009401180270042014400f82d104a20a6446e88a1145a26e4100899d062a0dac48184d50b8a1b940bd42999456273c47888ad0402099414c8927141623c452b83bd0a5e15dc2b889770a950a664dc8a53062a0a642b149cf94562962168ca2b100a013402787f91012281c5058a5684a3007c02880a300ae044c4e78a2b04a2237445089b9125a0b441898156933b26744504251803e0144010802700ae044c4e78a2b0152009451c8a350a9209445158a59146128e600f80510146015c08989cf14560b4613082a905a1273e515826304ca01340e689cf11ba228451c801c939f28ac53989cf04c60134132815701fe299449f4a73945609941048a59115929c63d587d294df0eac2b24a6d84620bcc19a4a6b85ae0c12534c52f0af2152a533c01d14cb0e341c783e094c7256c2a543378c1a0cda530c5a10a9223fa372c6650dca1e0c3ea42ab8556297e0c480a094bb1aa43874a55884a109c1f14a2989960c1e0bd86e30d4e1c343b183070c0611a24cec8ff1452267418c4a41875628842b24a178f4a284e3e787888de7284c37949cf84ca098c0e68218925b0d1c496411983ee0c52044c2ed062900160ae81130152029c02a805700a6022404380250046009c010801f02320c840028a1710de209c17f88651482218c52a8879139e015443c8023004a029c05480870112014c08c832105fe) (ReplayFast.packedGroup 6 0x1cd438347478f7e1d1a35dc7cf0d751ade3c186b68e971e0c3a540b38f5602ca3a4c7ab0f511b0e3d587988d831eac3a445af8fb616ba254c7db095118163da86048d771ecc30245af8f3e16ba254c76d095102ce36080b28d6f1b0c059408f8d6e023a34fc6bb011d002634f80088d371a6c00446a18d42002255dc59b15752b5e0218ad68a6f0e2c29b4a9d89122a72528c59714a128861c98a20932f01044cb4acb89c62b2a4a8c39312a12b7e30e848094bf113452f4a838bae2a0a153c2f1054d1c0e1768702940f0b7c19249c180ea281a116c04504590e9e1c283a689eb108c27a43a5870a0e92033c04100cd0196020806480c7010403143bf808e0efa21fc41f087d0476021811c8237010c08d46c580922b7a2f1c61f1381110e21486c484a30bb412843b7871a0eda03cc04900f101de0248076884b1094221412d809604b211bc04d046d08e6026823889fb10a427e43b9871a0ee2215c42b0bc5179621585e48a7f0e4c29f43c1871e0f020c8c429032126de02589b6967f10a42128b3e968b14bc2b74b438d9a1af635e808e9683046c49fc009127e1b22386c4d50e1927c616e82db03d225721f4c3e913e21dc2349c69300111c8e39187cf0fb92cfe293890a967b25642a747258e6a1c92390c7db0e410aae05d82aa967718042a34b3982520cca59bc4ef0d5d2cd630083048f631f6c3d84b3384f20d7236ec65906b909ee13d81d88d2f002434b86dc96632c0c496c9c50f711ef63de864312592cbe277847c965b188409583328ec3003c08847138f8a1eec39a87cf0e261d84538ca710605001e00386629657049c23f4b09919e2c22594c82703d620fa374c5910c551a8e1f486a30dd11b9e373808e964f123c24588fc8dcf1adc3e386e6964b08142b4470d81ee1c32295c12509f611fa242c429084a14aa23fc47f0c161212591c6430cc51af63d086bc9643122c249883c963f07ac4494b1d85ae29ea58dc73505ae1c4c18143bb871a0eea37dc3050df6091a22ec5ff08ba152a58cc12109010f761de839507b92c5e0f781e510f12c562c2858710dd2c4e0938158962317ec2314b0f8b32189a386c70d06052c3632187cd8f9a198a585c11309012c2640080a08e1b1c34496c92d0cc52c1e08984ef09012c1610585629607190c341468f8f8e1a3c004473b8f6e1cea580c2a506452bfe241848508a213f257ec34906392bee4ba86f495f30c0c4d1c9a308c92bde31487bb0f9e1d8407b8a7112852bd632484cf0cc51d563aa83e895e70d2431e4af185d60d9418d4aef8d1618ea576c1eb0b1e093a4e0c33f13812bae5438144956f14bc2be8a53156e151a4d2c147134a0c0a574c2d7064d297e27084b6949b0cd419982af14bd1f3652687cc95cf25943144ae588ee186418d4ae38632186423b4a51886e18b452887bc95c31dfc28d4adf80660f6c03b478d8f1a151a56ec5a500ea0f8229bc5350a6e253a56dc5fb08c92b6616b830095af045c08a895e95ab0e6c5344a718c06119252eca2b0df7297437d4007800e11923c6ca710f191b662e286608da71efc36946ad8d5a1b62569c2c3148d2b46395837c8d731ae40474acf8a5e15b2566c34d0c75008e15d802295971844296840f08e52b26396871914f51aa635486fa958f06b4523ca470c591be63df86f8958b083c18d4023948e008a54ec0eb15392b0e127838112c3258437c4ac1886e06cc1ea8381157f25843a34abd886e146a3a8c75107d1285650a8aa6957706cc1638061049e2ae60a386fb0f561b5255bca130ded2ad630886071567049c2414ab1873616342a74aaf891a06cc0a04aad81ee132c5534aab8b92151a554c54b0bfe119a553c489073611aa552c12706652a760d38a9c95470e542354aa18b3e18da54fc491153b01840a34a9b824e0d041994a9981e2119a4a1c9430c512a5e1188330952b0ec42b347538ede1a761f4869d0ea52a4e1108322952318443a64a8f8c5a0504546c7c30daf1e0c36b49518c1e14e44a8867495170ebc2b24a8982822a1e1bc8a8592c21b4a541c36904fa0a7a4cdc1b913352a062cd843707a529fe093833494fb126c3164a7b844a0c8a53cc4950c5529de2ba8a698a5e15124a1c9430605296e3308a5792fe0dea52ac043008a0c9a529c57d044a091a527c5fd1409291616b896e831b186c1b1844d031a05ba520ca251467250c1804a0f89c2283a516c4e508f528ae078830894530334257816e9437168410582608d8b062c05d80a081fb002407e868f0f8e1b1250cc3b108e5283e2268478941b13dc228847c93ef113423949cf83f2158a4dcc5390ac126ce08384768e9b0ea423946918d221d341f4499d85b20c024c6c52f0a8d24fe3e48692925b1efc3e8416d831e05b20e1c583127506fe0df8093038506460c884b509f91f6607884910606180c233478b8c9e0d623b1c5fd0d05029e2fc85fd0a9601564ad8300804716743164021915a07ac49340078fa200163df8762800300840118055014e000400380a9000a21123a7c44509011b8e2fe8662854f09dc15346db87561582353c60f0cf5152629d85628947285c2fb41778e9e0fa202bc5bb00a7190c33040078152029c02980070046009402b883502ee293a153c37106b905de1838a111055001e2518007022602ac05380570146008c0138051003e))) (q (q (ReplayFast.packedGroup 6 0xcd406c811302852f0e0d981a510b52f0645d801b002200643d04461858e06cc2304a4384d62e0c5c088b11486226a5dfc7810a2d2aae1c08961048d290e34488d303660cfc163861f0b061eb44658bb711aa14bc521836b0706220c39581e70b92284c2a34a438a5e0ba419f861f17620c5c0ed80d90072290c1998335055e073411b4a43822604a455788c90da209445098aab11051eb621b85f50f5e1e9c3d686ad148511862308382977b04ac27e847c9777123407584cb08c92ee61578236976f167c31e4bb593560dea230c7310f021cb43a386d308c12ece19f863c97630cfc1748314975f193c5d6c9cd07012ea61638ba8975712ec263875497532e3c4ce4ba794261e942f74ba5940620aa502c64f14092e8e3a387a6970f074430d4b6d80222db25afc01116bd12164898485170d2e8627884f313e506c602e81b1028d2e7e030859b049d2e760a3814100ba2b5a15ec2bd00fa0a425c8c01117212e6e2248464970b006c00c80110f3d1c061108b63064509ae5c2870104d52de60788b5313111c0638088d116f220ba5ccc2bb171f2504395837a96f30b5c5bb884d128206945684b6b919e2daa5b7cb890e5625044c8470185ae2dbc5a9870116ef03c41814b6f85ae20ec41280f706062d4e4a0872b13b509ae1358b5311b12ac62e48ab095830184163859b15812dae2428b6e96cf06cc5bb4b638e321f7c3404b53971e1c643ef8b92968310c44f94a9389de0ef423f43a78852109c23e426b84d621345bc882e84d709ac16f83a710621f9c41c8b67003e193c163837b0e5225ac39089c5140e0c8c1ad8683030a170e064821d16810e9e1d3868905be170c5b5470190b209ce5cb89d8801300243808272874f09ac18f83a716ce12141b58973869e27e2242c6790cfa194c32a85df00210e9e4838857090a242c2468b6284d70e9c426888311a220bc0d280eb12e609ac54943a796a60b7c5cc83a7108d2e665c48b978e522e564e28b9288c306cc2304b938c9e1a025c8c01900361db2521c7470f0211820b2c1651486046a230c48d00c2166c21b8a9f07aa118428d4b8f85be29ea5c6c1b313852e2e0c8848097130aec1bd4b55834e132c2468b5515392e1e33c867d0ca619542ef8b5e96c30b7c5b08a0696c70b7c0d289d90e521cac396873112d6254c369878116c52d9e5b38b859082235c2e1885e96cf2d9c5c1c82f1703193c5bfc2c714092df64e2868096f7006c00c87aa96cf2d9c4268b79834a2dde1638b7587022dce3948b7192d625d40e14b6f8cf219f432986550bbe2db600d801911912d9e16f85c3109221841b58b670d122dae42d81b316d30b1c4b84b678cf219f432986550bbe2d9600d80190f312d8e07581470282016402e8b630996146c235841f070a2d825b1c8e712122d865ad83228e9f13bc3a74a8180c2125c54047ed80361fb25adc22116b52d7e00d80190f512d763af877b08d6146c1ca842d07c92d6e10e8ad696b3079c4c64b55886e2b863698ae096a30b0c2fb497392e6220c2e1882892e70aec4b98b51105d25ce15d81a5092212341c1872d0df225cc46b88d91196234c30e8689154223540f38a529593193c34145c385be0e9e56489d884d703ac0d282bb07061cb43698141028e017402c80410e56254c51f872912d625cc13582e116a909ae46688c7022a0aec07583c315ae257434782210e6e0c8c301846508ce134c26183a70ea2079c13585c3051d2d5e1c18a85028d2a4e1be87290e5a25ac3698141028e0164030805d11b623dc4658a9305be2b5c5aac21d06452d4e414882f05762d4616f8b4f95920dea5a6c07d08721ada4b9c2df034a25ca549c2df15252d2e30884749693239c484881512bd0c9e15c85bf13e5094e10d83270226054c1298154968f1afc3bc4abb85e209e40fa823103b2182419a833102460dc4050806f059a096a52fc01d09321eaa528c2d710260c0c4a0871691eb196c25b48f1916e126c41648ed8cb605ac27b84b691d323a441e849b11f923a624c8495106923961e0847e91c314e430d48dd85f20bdc1fb48b585b60b744ae43e78cb61fd41af4169889a196c0b484dd07cd227e2e28878910f199433084c509ae19143a8486d85ee0d82428c61108ed20ce42281eb10b9204e16b8324900b0b5c19147f582d60fda3f6c0190f6d1f6e1c684788f9f00dc04146eb8d1e257437587510b9e07ca3e4c49715751f1e24a8a508f7f0b7c4b9401d902e00723d9c8230f651eae3f487aa8f53207c3d447a18ffa1e823cfc7f90f3d1ede40988e48f331fb43cc478390361e0a3bbc7f10eed1db63fa876c8e8320243a047b58caa297a1fec80f07f90e3e027838e8783109c1e04727901e1c9a1dfc421070e0efa1fec80507f9006e00d83fc802300441fe401980320ff200ec8e900391ece47a801c8f5720cc00e47a991e200723d0c8b500391e7e44f801c8f33214400e478391da00723bbc86d00391db6443801c8e83237400e472791c200721fbc3f700390e3e1c7801c87230e4400e43ed87da00721c6c38d00390e4e1c9801c8d431c9c35046b58e4e1ad2004c77700111a6e3d0869a8ddf1e8437746f18f6e1bc2376c7b70dd91b2e3db86ca8e7b1edc3a041778f9205da349c7c90d251ce63e487388d8f1f24363408f8f8e023a39ac7c70e791bf639a86fc8e0f) (ReplayFast.packedGroup 6 0x24dc126805d15ae0ca20d1cb9d0346050449b811512ea1a843d1875d087e17c22d3c2c7044a14bc52985a70de91bee0f582d70df5264e500833f115e07ac0d282c70e1628aa3c7c78f0a5e0b1c4c988af13f20cfc462822513eb2dc437a824d027615bc3ce871f0651264e0f5854b12b628aa3c7c52f01d6245447988210f1e22bc0d282c71326280c46249938a5e03ac112899308d6130c2b7879d0f2a1bf45098c67048e15140ef87548f1f07ac5eb477f8ade15b4111877e8a2b132c24680eb0ef61df44ba8953142611ac5dd8be708922efa0d3c9250996069c24680eb13ea24a428a887d0b4a2854481451593ea24a428a88c50c3e249426581a701d615d454e878f17761da45fdc955136908fe297854b047e15ba3c7c52f091a24544798821088a111c2248aa70f361e3c5df854b0a8a07b40ef85c70b7a253a5dfc52f074615b41df873f0d26077c5fd4aa78dae1e040a08b070a2d27d64fa89248a2b249428a892913eb167c2d0890316aa21f228ac0eb124a069c265848d0aea2454410851510fa2a74297822513262eec222860313ea1874112852f090612041de84ef0ae22efc3cd4993844a1d7c3b489750d5a24dc2b881410346045c3bfc993077d145624688230b4a240c1e08437154e1da400286ad0efe050428a8c9d822613bc23f4187830e04b214cc2990605326e1128a7b0ae61b0c38d4c9988e611d464bc03b0771039e02c80e7028d32562fe868099270ba419e83349923188409389dc991f0bcc17a838c991b079c15f85c9156d322e17082e30d251ce61d287390d6532260f38ab6990f0eac2b28c858c2a11da641c5c513ab014c3e9c9d50fa53206369877e98ff25643e986608ecf17140f586610ece0c0263ec2e9067e05140a3811301b20cd460f821b03b609124bcc61f12f12a7e07581a5153d31ee2cf863e98f3167c5d94c77841e211a63ac2130ed931ce30e8bb69767187c5d94c1f867e0ba418c4ba3883e108460f8ba307a526d616389b4930f0bbc17687a8895313244c3416382c612a23e6c48b09921f32638c4ef1605318e06c8c62925b24b43414c6f8302061428b417f82fe0df2173c2e708921aea0bfc17f06b531b616f8c6b822e0c92634c5c511a9319e5098953074607b45544c6585de1eaa631c20f18411d4e24d88fa89b31d4c26c4c6189a2172c32f4c5f85de1e8262ec389070a118a52aca550ff531463ab843e84d730d4434826b0afe314262dcbd90caa17645f64c598586315e615862898ab0b0c4314c53925e218a569c1a515a5314643a8827092618b4627cb950f712d6e1918b5b064931360d7869e989714ec1c94c498a76159a623c05903da093a622c24f038e0932621c7c512aa2e225fdc53117f6171c0bb47558b8e16f42a187550d42112406f84669883245c00d801100321eca61fc1b306f91fb648387ec987b0dac5c4882896f71954329883900222dea0d1c05d0346051a61dc8b50ea130e631487c5186f25544ed4c35986209aa5bdc8390ca619545bd4c3383b6091a618c599185f0b1c616c62718571f14614c95506f5302e605846509b7102426d4c279122083c4904c2598020b7c45944bb8976145a611c04300820512610c31b063a0ba41a94c1f883e17d260ec36b108d291e2cc82c7148d1dbe1c883930c351a7620f84230a311026232840908cd136e34e876f09b5306e35e877509e9306660584f4982f0e241c28466982b1b5c0a34c13856e0dea608c5db0cf5303e349877109e930360ce81850281302e22384a108c9302627f868c980f03c44c444a9888e12ec27884a8927f24fc08e4c0583061a0a601c4230cfd30061c4838b0f612ffe3278bfd89e61a0a5fdc5310a9e0e840bb46a78d4e159a135c26b10d2209c5fccbf317ef06944224bed90e62fb25fac1b317e72e5c1be4bf181e22f425f7c5bb0ce92fb6008801b00321dda5f5c0f113122f765ca870884d709ac5ee49ab93560df25eecb8111b1285621b8a1484d709ac5ee4be989de19fa298c5bd0a62151a5f3c447097611925f2c5f50a161a125f1c5bd0bdd2f862c785ee931b2e242e481e70e56284c4c64bdf9726274e4e985ee97bb2e0446b4bdb80a2051a5ecc6530ba619ea135c26b170223423f6c0110fd9290e5c789908f9306cc1638bae84d709ac5c187c914852f5e2a587910f1e26a435583050c062a625eac67d17a716ec2f74bd1979226225b2c01116c92c7e0f28b1e8f930b1c3e48bd116f223540f58b8f14552f4616380f10b3e2de4465884d034a2a1c54f47c98f922de4458861f0c6d2f2634c837c977b2ef424147c98d1203c41638bc90f92234a5e7c729179b271434247c983660b1c07887c90f5a2f2e46a8aed83d62842551c7290e5627144a086810bfa0c123d6c5750b3e1eb446547c981e20b1c0d98aed091a1f2446a85db14220e0c42681db0e56132c2b4895315452bb64418ab983ca28423e4c48d0366231c3ff82c701e22ae402c87c90bfa0b6c16e869b0d9a0e04394872d138a1b4c3418aaf09e604723e4c0f1058e06cc2468ab900a207ac3e488cb0b1e0c14388870f0d5625643a48aa9072a0f9421685f495732ae45764bc9971e26225e3c52f0afa151a54ec0eb09962a743688953154d290e521826b170222c4501889a978b17642e98b85914a2e120a1c2e9049e09340ed821b0632)) (q (ReplayFast.packedGroup 6 0x1044434834d06920d0c417889b116206cc24b82d707be23445bb87110f02146c265884c87bf1044434834d105e0d2444d814f11a6264c4658497036610dc30e8801109a0f0407489dd02260f7a553c8131135145628a85f484b309642fa4a77870225b440949e793ce0e024c9c41110d2169451a498b886e166c2fa4959835a03dc1c187ad8d320c0a2aec4370ab91e6e1638b8f05ae262a382c1ad10991bee32a84e10cf11a5629785f08c73167c51a463396d6220a208c41111620b1c0a788d3109a06b45ba455d8912146a208c61f082215d431b452d92a61192208c61f082214b228acc290f5d1046163814f11a606cc5ce814f11a606cc208861f058e14541c1872b1282157446a86370b3e232c21b85f48abb1724441836b113621340f580e9061114560a788d3036610442dd861f058e1ffc46388cd0c7219f433b88d10972183c3088655109a123427580eb16aa104c2ae87ad11aa145429785f50a2e10f4279877f154e1e6a2aec9790ac22f2c44d44118c3e1044296c97b105d1046163814f11a606cc5ce85ee85f710dc4c942598e0a15b20a7c689146a1a244fc814f100218cc12c8b710b3e0f04506425991aa096446882fb08220dac653889a8823096446888d5029e16ec44184110f2226a4296889b06920cfc55b88688a5b07bc1808a2b19511046441857514ee0e6c46585a516b221a217dc2fb0aea053c34488cf16d619e444186550ca62db4208852d058606641c1872f0e922f5217dc25911a223540a785bb119e139c26f884d16da175c44182c305f6232c1cd855d0f2229da2aec9a90aba21a41a4834d113620bc07881ef0611157635689a903ce2a7c417834b113603dc18442fb8aea169443481e70a5e1bec6468547105e22c43c880eb067e26a4184889a84b323543198575029e16ec46784e50aba09641a483430b4a226c45882d70a5e25641ca841507721514006800f00761e4417d8695135226bc1808b6d03de175c441495989ca1c3e225847284b31a24272814f0aba19e446a85750b76233c4348259105e0d2c1a2889b116207ac16b83010e1e25642a7839508e611341b685df0bae2db212cc8690d1213940a7855d0cf223542dd825906d60cfc4418ab79162079c15d8ab68abb233c30886550ca611cc20a8b6c84b321a446a889b03d613942ba814f0b76233c1b685df0bae2db4426844d01d211cc1848395167a1c3a0a7c689119e15745eb8cab11a2139433a86110c0e19543298b4b08e618dc31d8b6d061e0ecc20b840f1596053c0de810d06da025405d8017050e0a7412c821699571a245eb855d11aa28e46528ca711360d241b5833f10d2220c64688b0994f329c4348343069a1694458882f11960b5c248839b16ee08fc38887dd0d561a042fd8a98994f15d46534ca9905e0b5c1a288b0994f0b1c653882f0df62132653c1eb01e20c244a5872d136a213237dc34b068a226c45880f7044a1bea652c68913f1328607b8b5396a60c225ebc8cf0cee19f432a865309ce2db22aec6890aba23445eb88690b4228d254ec0f114a1157634488cf12a2139433a86110c0e2a74239855d0c6d2f5e3448bd7105e328444d8ca3869627e2650c6890c3a18ec1a288b1169f0b5c1638b4e97af08ec34488cf12a22f5c0978ca11196167c5508c7b0ac6187c186834e9943068c4264c9f876a00e42b44c81822604fa633c72d06f518e633b867d0ca618e25abc1b3058e01845ab4a9d919e19543298b71152a2db231cc8cf09c22a721abc3490412168431c8afd063219bc1ab45f18b060b1c2f84639869208242d083190c1a18e25f3c34b0c752f5e4678bd70caa194c5b88b6d09ce19f25ebc6790cee137c5b84bcd89ca1a2433c4bbf8c3e0ba419f83170ce218ea560c49715812eee1638b9e973b1f641c1421183fa08441fc4b71919e174c2ec8b6c94a70c6457182ef05da294a599c11315e713bc4724aed8c3211d254ec4e916d9157e23c855f0cf5294e1da838c942b06841be4a018222055a4fac5a515e5264e1bf85f70fb31d24397478f8c3a269a37ac3490c5d1b5e0f883048d670bdc59940ab8366045434986b30dae0e0439687310da61e040a38519015610dc03346d7854a0b2456b46d581ee29421efc61d134e13bc0a08c810a31017641180eb00ba21f42d285a112060f04494849107360f7c30e86d509de1b5c241811313f20d241a188af14a2231236bc44508ce2f343af46d58c3a11f423f8445022627e4233834906861d7c45788c512d6204a1efc05d10fa169448185a112520e6c29785750c6a06941ef82c3112e09cc46c862f115e08fc568462f84020bac1b2831487bf069424880eb07060e8e394872d0e5e25d436987490ada051c1e485f4847f25044a987d880bb03ac2ba805d0c5e18d40d282c70346240c2cf8929047e2bb4457423f834a0b1c29785f1118a068c48180eb07461aa4089813f136a014429787290e561cbc4ba8a130e9215b42fa83bd085a08fc1ca83de8be308942f845a78b4e0e02354c2e9066a086c2f8c3810ade169e361872e87470b1c543405d80ba24a42cf89030347068c39889b4834f14dc2b641a38dae2a7a02ec5410476069c2ba85ab1326231411283c30f1e0e841d1852f09fe03ac48a88f31042069416385a703be150c02e89f50345017616382250d9e1b544b589750d52) (ReplayFast.packedGroup 6 0x76c06c825d16c6094a658c64316f932be2d0863c995b182c23b4cab8c8e198a206c6630cc2103425e875099530c8c11e8300994f190c38b871912fa1f7c33185051605326e32185c5058e296a3b2c5710d861d924bdc61f12f53236184830118ff03b445a4c2996760c02570cae1028d268e07889a30fae1f444d4800514e1268e07886e30cc62ddc2fd89a296ab287c6144b2f938a25d405588d90c8619fc5aa8b2e98531f4402940a783d6153c0538c7e94ef163c53b4a57858e295a5eac1db06112ed62df8bb497970ae419389f3176b191433049e193c2198a542c37d150a05125bac031007209825b4c4370b0217b25b3c5770a8d2d5e0298b4596fa1f2a296c52d0ef92c162d2863c959f187c567863d06862b0443449f1860627c41844a5d94ba2eea571c44b12692b3e05588d90c862b044348ab78b42235434085c5156d2b06163863106f52ade3c98052855f120419a82af032e0dd253bc1eb048d264e2bb8ace8f5b15dc5a246358212083c52946318e52271405588d90be7190c3404543858e2dcc1bd4519899e2c8a230c1db072a2b8c0818109021620bc464884d08c2069405588d90a172614029446183b60e542dd854318922352182c3950a89096629d85650ac617641db414f886e1462055c14f11a60964055830511360d241a58869105e1184560849711a20e545ab844b01b211da182c0ab04b2142c417834d10d20b1c18288b1029e234c58e871b0e92262a285c30511620b5c0a788d303860f7a253c48308fa0654065812c87bf1eb461f4305829e096405588d306860cfc1a28869113620bc24b8b57038703a442640ab8156070c2bb88d483870f7c12c81c310d20d0c458814f11a60d3441781b30692226c46586350ffe231c466830505860b2415c88830bb608142b4839507562344078848d16ea1da43f284a708d50c161ef8259068622c40a788d3069a20bc0d98349113618c431a87ff118e233453b83810226045c394872f12d627143a488050d021a14115864b0c9a13bc55b84810be6185422985bb0ac62c140fc88c88387160c055c259029e234c055889b06920d2c19f8869105e2d9c45840ab81560b1c12c814f11a61ffc46681c3068a20bc4d687290e5e27143a486810d0a17d42fc84f30a15070e3ff88cd11620b5c18281a1036a2da40e187df13261dfe34085f90efd2da61de8c9a860b0b5c5b440ab84b2053c46987ff118e2334434834d068620bc45881b305ae2f54468848d01e22ed4394872b0e5a25ac4ba89c512821b4c402881317960c140a38113038e009423f84ef01552ed60d9838107a60b245da4bd587be09641a188b1029e234c1a6882f036618c42258bd513562f2c3ce871f17af1a14583881297ab112c241878f032a13f409684e1019611d25e5c3bd178f1a042fc856c976b1ffc46388cd16ea1e143d787e50d0a13cc2788b9d0a361a042f6864b081a2e825cecab7171f192c3404b7585ae231c46689a90d5a1c7c402881304522b5c0768305004a051a0e1c7190f2e070a596c47f09062bfc30c819716592dc6164838296db0e043ec85f290032ed434245a793be118a288c64b0b4d129e263893c87a70ae41c04259829e187431e857504b2234c40087ff118e23341e988690b4a16841e088cb11aa14bc21b84a705920ae4288893d0fc61f843c086c30e9215bc2f6821b0b7a17c45d083950736144c4688aa789721c3a49ec6810d0a192c5d04511886e14bc2e383990bda285c2a244a7919610dc2fa87a30f5e1e944e2895512a61a0434283810bf613bc282878f12790f4e25388b1029e187431e88d310020b1c1e988d50b3e0f04465898b0f461ebc4e289550d0a26b42778b2b105d0f4e25388b1029e187431e82590a220f4a2d3c64d13e50f4e163857511a61a1427785a7119610dc4c587af0f4e25543a389ad070220bc0cc812708fe05641de805107a5169e27982c70aea1ffc46683c30a5e142c2fa87a30f5e25d44aa877f036a0e02285c2c7087a142c2d3877e8a230b1c5da44a78c3a18f42ba8511094e169443482250ade1e743cb871f0fbe325453d44a7829e187431e825911a6200446583c1086e264c2538aa70f1e20bc2778b6b83661a144fe851893271e743cb871f0fbe1a0434285fd09de0c94360c11308fd129e46888cb086e14442ba87ff118e233449b856f0436089443485a111aa0e6c2f886810d0a17f42fd864b09de11fc08983250e2e1c6c4b589530d821ca449e83d5098e129c5d045f18fba1f8c3f08a130e961d242a583d50bea076c02882b304b514462fc852f0d0223543f287e10b421c7c36181c310d109660a7861d11a618f44c988b104b214444658497091220bc55388d08a2315d42cf85a511aa21a429782c7044a17c42b7851112ea1e8c2fa4aa7829e112c4ee878f0226049427784fd0d0a13843f284750e3e04245534b59820e11dc01981569327053c30e863d1326234a5a0c4e108e9264e2ba825916822d6427788cb0d0a16943f287e110d225543a482c7132509662ba8801077a0f045aa859f0b4a1e7446a886912aa14bc16383810a2209625acc497091220bc64888d096ab15d440083bd078215b42cf852f11a92d0623f878f024e2344246882e967b0eb44d94ab7887a2d024c9c3810a2217d2208c1eb178d0f7e30e863b029e234c4c988cb086e)))) (q (q (q (ReplayFast.packedGroup 6 0x163c2cd88fe9a3b03a40d28a109a3719dc20c86789a3325044be86e30605345e1758316978313842748bc090db03cc45a4283850621b262fc2ed18bd345629c8a6e90db196443646dd8b661b7258cc4531631344e24c862898ff1af4366811c8b9f190c2e080530cc6173c25e89f2881b25044be8309060231fc20642ad83260cc40ec82ad06e907760f481dd12b91b9e37381b69a231c541924cc5992a0c8a642c1fb041a1eca53dc76314f505160a28715065131f622589a7094e0654673800d0259302e16b83de8ac318542b04b9d8db60eac64246a9867e1aa220fc41f1739293660b8c0a85a70054526416b802605aa167c2cf012a0b4a354c61f0d512f2e1648bca874716041d14c358c3e31f2605c42318150e661c28398977b01146624ba188462e82347c3850d1d09660078258969b08ec61a4abb8c422ef20d5c1ab169929361a08aba8ca3339452642ff86860bfa0b1c65102c505ae32d816a865b18341964ad58af62b52036c5a300d92ace3108ab291db114c476494f8c42253a5c8c88d17212d7e4898b5e896f196425b48c985d623223e7c4170f9d0f0602783c091af02ac46b4a1b83a608da154c583058e091a11cc0691436099415482389a1f041410383189a1b055405a80789a1718242cf8a6e9a1309f41b04d078c1a0d2418c4d05875611da681c5d70ced27b64f688049a03085418d4305860a11ca67fc4dd09c6006a1cfc39f03e2152a67ec0250a9533ee0aa847702ae02d41d58078814f171405344b1889624721f3c197096213f2142c49709122104648891c82d705ac17c8017001a0fec1f3828506c133e6304856299ef0bd43d44cf58b461582679c3ab1373168c4dc4c5b8cfa316c33c4a178ba619da196c619065a121a143ca170bd902de143829c80ef02dc03b826099e3186423e4cef83de17245b34ce187de12ac64c45f18a5e1f842f886c319c133b63c98b92929f114c0948486887310e40da851a881b1704206439987320e7c4a74193866a064c19842fb83660bea675c44f19d2186418c4ce983ee081c1c84ce788ee11d420983b899cb012c0268334952f0bcc54b4ce38b9a014a670c21b0f5901b6036820b04c914b60d684cb0a59337e0d688248387190c2e281c298cb2bf418b81f7040e319208cc2ed0231337632b82eb06ce0d7a66dc20715f93366265884a99af10541dd4cd18586223a5aac5c516aa334266ac47508e6040c1c64cd38b6e0a16156828499a317145b34bfd97fa1ae25b3c52f16cd14b62968516999f1d0c11c4ccd8b9a2202151c2c3105107260da835903920a8c4af4b6583662cd2554c1550062056212ec2f3071d085e0068017042d02de12e80b704c1278607b80e91075215e26789e08b4f254c5098aa88a27215c5b243378b4e144a197c337065d24b649686289983112c2728c989957244c2e985d916bd2cd60308497028d12de32b865b188102260ff808888ab115406684b68c8b0064008810c8b8319142e0866094b7119c2ffc5ff0a8912fe25f84f10a2d1a5e34b8166898b1314655473788e611d41ca80d9166a152a347c68f0e6e0e92466c94500a51ffe05588d714b623442bc80f70a5e1ffc46388cd0c4e1f144d4830903c607c46604af78916132c57b4a5b94b607c40f1852f0156235c3ff88c7119a15e4660c6270f8a2554660837a999706b4664c965145d296e6648a5b0156162c46b4cc999920f0c29780ab11ae1ffc463830106120b6c16e80f30d1e1cdc2c584570156235c31387bb1426152c2a3840b0749332629780ab11ae232c2c88cc91996123c24a88d111a6296c180830901b2189c3dd8a1312fa152c1ca8ccc94b725043dd8a5a94c711d423980d9072a298c1844ccb999202ac46b88cb0b2214bc66587c50f7626a450983010612152c06c80f7072a234466587bb12fa1f144aa8ccd1396234a666c47b0972139437188d8999702ac31688d6999302ac46b88cb0b2230b429780ab11ae16440f881e30ffe231c4668cc18c4e1ee43e2897512aa26a41be819b0352330434f895d116a2b7a660c2a50add31a6300859303d628cc3134bc989ca1bca597c1e303e222d43498adf81c20c0a567c3010c02152a560c1e312b91d5e0f5854e8e6b1cd43ab4a5b8156189c46b46318e5230fa09bc133026e2f2418144618c86296a0e1c57713a502ae0e18631159e22c405588d908c2226c16b8b7719621c22230c0ab11b2330430e8ac110d20d2458288cb142618f46348460838723440e18ac110d202ac46c861d089618f46348b2f0f96014a0e1cacf1162234456088690c6202ac46c834911360b5c22581c314a20c0c089870915be271463843278592172c1934cc793da204a285c5c50a153316110821d12bd232617682ef1191330e253851d08e933063218cbf8fba1a0265ec225065127f634189fd0a2d32ee225861d0f1e2774253819508ea32e625584fc81bf037c0778692996f13044f94cb581b204fa4e9c9d30d0132a616b895513521c7c654837a996718745824ab799621ca2318c82f158221a43188ab688c315d42d088d50a5e2b542a2854708c2234255bc0ab11b2190c5ab8ab7069a02ac46c8c690c7a18242dd85cd0b8a220c46a82010ac531a605588d90b4231a255bc89b069a2b3c45880ab11b2190c1bd837d156e066415982d70c8632c438483010606) (ReplayFast.packedGroup 6 0x2c5c58f886288db185423685668ab3156433a45618756158449a408981123492483c0891a4523e60448cfe8c8b022432248df81122cb2008c08900210066044801885a70224169401b8112006a155c089055519460448650919f022457f48a581122542446c0891335028604480a087670ecc23d48398a9a0e5423d480f83c61baa405c0f1155d200627786848e1711cc01d84748be313842748b5e89d711cc23a8a75192d098e161870b16ed02e605c80bf04c510a61b489e4884f194c32a8b5e883b121427384df16be194c68143f58c3611cc23a803b191d0fce2258b23097224d21f5c3ab08f50e9e4478c1112350d7e27084e90a2504b61788334813f0e6c54c40898112244c1fa8a24813b165c53e40899002245c044842707e6027c04e84290f1e1874483812d069a203c65983770c7632bc31e847f08fa23e4344890f0aea048430c861112160e6c21b84890be22e4c46782870b9222341b4816f06bd0a1e1438ad4825b109c214878f120e200448b8089074e04b41a18cb311f20fac652890a87d716042dd88391002245c21b85ed0f4a284c56a890f0bb60faa1d3c61d0112109c214841d1016022465988f90b0204b440089170d12242c0448cb311f220e41d383eb886e06cc44682c311750e9e21484271002245c41c86890f1e0fcc55d890b0366241c400891701120fcc1f586190c2229cc4528bf1119e0da4275867a825b04b41d348bb9abe0e021d3c61d074d202e30e8089084e10a44fc841d8686358a1fac3f512261ee44b58089084e10a420e8343069222ec45286c1102510761fa8913189e233c3e087490f861e043dd89530f72271404488df1016109c20e84291b02242c3c78cb3120e23e42448581086e17d46a782c905721a043428505127a17ec1cb84629b03200448b83f5194a244a6bfc6890c75353e40083eb096e245c2c084370bea17b428d82c30b7612e444686e186d219ea2dec2c9057216f42e38ba087eb353c45286e11afe0fd4400891701120fcc04f809d07d612dc17583670cf636041008af106ee0d7c066816e9b07009c4cb4d818b761f043a4888d058615fc2f743f59002245c04483f507d60cec1748a731b02233c25b83670cf60c5410485e09b031ee44e283551726233a370cd4f114a1b846bfcc4f119d1b863e28955125e2234400891706ce0fac25b82eb0112027c04e862f04020cec5788a290dc135ee34686769ac306b43e34d4f9af635846a788ba9afb03dc4c44a9b8c420bc454d4d7b920e358445d8d7901e2203c41c4d798f8a26a43dc89c51aef32541814d618f8a25541bd82b9059226a43dc896b15b235844ab4025804a265a2f3c5e706f521ce2dd88cc811302244394d758586070a6b9c2c313a935b61618d6c9003190c40089ab0d0120063218b3f100235ae5a28b22967f190c5ab48018972066446f880b083a2cfc0d08505097a0c9c4004d698c862d126b0c02b11be202c20e837d1026201406281811a9b071c4af4089858e02244898c2b98562c3a26bc5cb09ae199252bc5e10cf521b6436830893cb195c33d49d794ae2c8a407c42708522caa044c0891a5e245a10ac4b9164502266b083eb07e60fd42898689121606b416383830e5e1d2431184270852160c50285ef11ae16ec32b8089111a0da433d878f09d5022604488a5058e290a044cd6107e60fd41f582c70112085448b868906ce144c48588cf0fa706b45d742158b0602241638d6b101e0fcc1fa83eb1936243c10a83650a2622342e689d7136a20e44f1890709aa1f4c33249e382120d2c4f18a5313ca32260ff82130e4f113c1c842159702233a044c7270112245c6b7888c811335ac11d809f042a35a419f82e91762022418b82131a990856393888d058e35ac11d890f0b92085464488ba842b0fd41f585e1013e027419f82e917620c5c01c8215039e073419883750cae0d84514867a929f1f7c5f247279ad2109c2148bb1129e1c9a6a6c2371a9935c6082831c9adf160c15f8d6d8b9a27526b5c61f1ad3150c45d4d67852a0c6a6b2c43713cf279c28d4d619ac22294213842913f20cfc1a5861d1ac711f4096c427013a10a40964d618c460b1c521888d1a5e245c1f58a0506f6235c39584b714263582521ca4f148535861b486770b76176c208890e9abf1f642fa412d88fe114c0964aa58c422a926aec60903b1356e1b383169a9f109c2148d4e9ab3083c5784d57899e2c32101c203006a0a826aac2290d25354e16f83228e4f07ec10687269aa3284c56a4d4f8c42269a518c5791461353619a80cb0e4d352e1b38ba692b707ac208895b133935264aa892e85630ac42f24cef843634e2251c58d086e128a02ac2d719de07bc02a496f843625ba3d3ccef143e1e9c6a3c5771a8b172416185ee974f0d2408c4b67974e2d9a6a1c69912ad35062c78c2e9a7f16ec163858f174e104269ec7091a7725ac4e28813160e1a0a69cc61f068a29fa628cc5d01ca1a4a5f2c72d0f4e2f941c047598eb210fa348c69118a134de16385ee9a6b189c519c2d71465233646686269a67249c2e2892a946328c45b34d318932291a697cab713b534b61638864952b1a2c31b45dd83fa177454a4d2b858e21da694cd1f0b1a21e2691c5d51a45349e47f879b116d34962ef85d70035348e2ee801a96ab21e45aa887c9a43160c2bb88789a3f)) (q (ReplayFast.packedGroup 6 0x5640cc874f0f0f21d448f8e0310b11d3e245878710fa190c26489fd000f1d3c00347878b0e259a359c09b0d5f0bc4310812711be37a409683330782005c0078235039a0dcc0388a0107cf0d9c18a41d381360f9c0e986af0d6622b2357c6af0d670ba405a46af914e12ee2458dc087cf0bf435983e710f6247446b84bb15a10f9e1f388750d5e2c3a1f3c2fd09160f9a035c06b04b91ace04d81d385e202d6310812702ae055405a86508137026c0e986b311ae193c6e1814b10be272c39489c50d0612c427787869b87381448e46b38136074c48e833d10f6370c083810110be1ea40d686b31c1324ac700c64314532d1428c46b3915a036455c889504f20bc432b83690d660d841b98a289b87049c04d81d31b86247259bc40b0d1d074e04d833d03a638040a58e07114e226c3278849139618842258729166e1202703c0d91c0e21a45e881ad1089381e06c8b0f0f8a25544d4898913962132700c09b067a38044538e05824e370a700c127013638046e188749c03074c04d8b0f0d5e370e31089dd08960f04240847508ee12ac1eb84fd0316054a357c7c5135225543dc87211b85074e04d833d03a6219445386af020e0404424879f1c0222bc701cb0f0f7625f428c4e01835a195c17886210896186c29d8cc91155074e0e986af01b2286c4224dff999221e2357c09b03a621d44228621024e112c6ff848110fa13bc32185190d5e1f2a6ffc2f10cae18845c589dd0896013c1e084750902186c23b83a9075a12ac1c9853d17d937f64aa89ca83a7049c04d8b0f0f8a25544e58621161e1ee42c3885903a627726d4c1ad13850d7e1af88589b3b07945cccb9906112ad65c9889a81370cf404d848b115a217c07b8a1b835a0df44c8c7290e562714467c9411aed12ee24588ad103a23bc48884ba8d33190c284c4c91ad512ee32781c983920ce63f28b9283930b644aa89a90e4a072211bc7b90f8a27144aa8683034f14241be409b867a1884093809b0fee228c43288ad0b0e18a43dc87bb0f8625d44a98781109206b426589c9097e146c277848108fe11141de846508c6038c07a8401034d074e1de825a832313c425d409b824e188419e8ad10c521f3457b83e714361a643dc87c510c221141788373013625d44d486570672064410d8237077a15c40e9860106d226444234699824e188446783bd0c521a6450dcaf70b0e21121f3c4571b810646093862108ae2acc55a847f0c321114277819107ce36a419c885f14360d8c6e04bc78c320974559469984b61ee2165c69906f9096e4ba89c5178d07d60fa825b05960b340504189831236741ba4dfb83ee081c00e4df986fa0dec05682b50dcd37de0fb82070f6d031e01582d90c9e1ee43e2872112aa0d6c1be80c706f51f6e1c887da9a9335243e24d6394fa358c1974df5888a17ec5f484869be717e42b74df1899606b44fe85fb1b5137be282837c958f03fc08281090f6e09444478587158d37b629a86bb197d37ae6958a049bd30bc40968bb906651a8e32b86a29bcf2f4446b4ad190be06b426580f715a229c64a0895314e1379613e85b89aaf21646ab891e9baf304c6eb4dd18c9e0b641be8c131ba1370631487b90f8a1c844aa89a91b812b1e15d8ac69bc7181c3994071809201c2514ca290e6537862ed8c4883a70ce40e9835c9b83272c4248dc110b1215e0d688569bbf0aec1c14ddd93961e626edc0ff020a1dba6ecc2d90c9e0df44c4817106b5375e1be8dd5833606a434f4dd383ba21b26e8c17f06f6373e05686e69b9b0da46084dcb95ee37263e68860800706b4161800290db21b4180496392c6272a6e0caf7108a213c3f588551b8221326e3c1ad148d37165c488469b8721d448288e31022234416c864f06fa26744c4835b06f607a40634dc185b2193c0e4c37d133a26241bd81e9039136fe346867c9b7b068428b47cd8c861f326ddc0ff020a1ea26dccd2d06fd1a6634c899c9b2f365c5584db7912a2ae615d8ab8839303940e44db58bae35ea6d9c1f7040e1ea26d8c319040e339a6d7c33f15dd2e2e17a845302522e2c06b4da382320c5c6d183149b5b040c085876e9b57049c6488b59071d36a607b852c818f031c0e44da789d23686008801b1b4136962ea856693670ed44d94da380721ea26d0c0190f5504960aa815b024a01bc0504d9f85720dea351c3690ced06de35181b69b3b02540e04d9b91c20ec20e4c1a1039101c603880a09b330b1c4c54d97986e1e426c5c7491b1536560348aa902ae0aac01c825a84ab049c1a18cb305fe18ec1e08ab308fe186428f8d3904aa05626c9c12711be364631e8d8f8b4a0f020b9c17306b5363638786530caa0ec2267c4cf10bd362e39789da9b132c7c59c87a88ea7124c3a948f989ba23e2549c1131525361e2e985669a9f13a46a74d858b2e162c47f4d8186be21826b1c2330141097617a825c91f3138c47c801100320e3c4d34d5f87621c3a1fac4e508960fd26a7c0190022006c00e4d25906629022cec59d0b2623fa1d8c3b50762348e1fe801900360e3267fc53b0c3533de33c8d1b09c22d7a64bc4e515c531f6065810c965b0eb423d4b1f85e633da58bc17d09f92bfe025804f090529f6025804d065d10361be840d0e55266e2eb8bec92a30b0c4d6491783ca297204fc491013d244e27284ea921f112c63e84829217) (ReplayFast.packedGroup 6 0x2ac06c8ade92cb25943c44c3381ee255a4e1c95513852efe4c28b2296232c443404b59808601141944037806e0ee256fc2eb1ab52b1625c8c6f02352a6e58a8589120129f632086808ab7156c33b4a7b85d626fa514c5db0d45121e17682ef0c321834464838f0c9e121c277892c937725ac4e28a7a9277193c49648178b0e205a46fc21303fe1dda42bc36b1589205e3dc897512d624ea3afc225070225c439682d50df230cc18d472799ce00f423b40fd8056071c07e46e185b60b7407e4687886e172414345b985d20d041ed82ab00d50f6e03a80690092042418c81f704121c9c67340078c42001a04dc65102a9001e04d8341000e01d41ed406b8212055c18c8d0f009607dc674838d08ed001e310809b0682001c155806a8aaf25d44e2856f0bf219fa035c341024e01ac46f8a6d15bd0aae07f811f02ad001e04d80070682187c6c9406d87823242003c007124622a404d885b00da155c40b834112322c9c07b812700ea05640cc8bd111a62a6c155837d0e561cb44a089bd0612189c0ed857504c901b6491809b00da24642abc3410c42049c035844b14da04046d5406d8c521ee44e280f7192a250a003c06d000e110e49586431452217a003c06d000d0eee2e28946800f026c1a08621024e01ac46f8a6d01b20f0403a8189000e122c4538219943621620c4c687020e0e3a003c189114e212445784c90c86001c42b41899b96355a096c91b11562bdc42e406d8c4201b205ec89506d21a8c2eb8cf680db026c2dc807500da0d0409388df14da05641de8557025a086c05e88ad114e14bc2bc848b0ae226ec31240bd81360d0409385b900ea05640968233043601b42a08a6d0aae066446f83bd00d603640268a7d123a217c29784cb017a06241998d890c3200e424084ef0886062c6f882650142028c5ac40bd868201d40938a6d0aae247426581590332036417886571536194415580a3017a1d7c5ac826507ca00e41dd8cd70432104c3704b59903a23bc2ba85710f3a1e544ba879712aa254c3d187df0d021a141bf85fb0c96141c15c84691742102c2f6475f899603646f884ef09021114229839108ca00e43af826512ea15d42b84a7d8a5e15e431389bb0ae104b60968189065d1abe063862880db026c2dc80750682049c0358a6d00da249c42e855711562bdc48d4557824e112c3438daa80db0d0403a812702b2013435781890556155c036868704911abe1a08075024e0564199832f0c322f1c1198481088601b22abc5a3068201d4093815905e2195c54d8651055602f4036826507ca04442ab80d10c350136025804d012e026453e812d06e916e604d834107b70f0446f43b780220eda1ecc27d0a7216e204dc09b0c3e0d1431d868b01362d641ec81938c3e0d141748ce5176604245df8d5b063211ec23a803d089e0e440e6819306620dd40c4809502b60f6c03c43d981362d643578e0317660d140938dc30bc60f640c481589c07026c1e08dc28d5f0d143574deb889a32625acc09b12f62d643454dc59252243440c88eb15a221725acc09b16b237126ebc36910fd374e1be87290e5627144a0876306012d661a28127089638145ac810104920aba6e2c09b1b8a0d1430f8aee8ec3005c3b04dc59b8a026a6e8cb810155372637c824e9b8b187c1a2863d024e1abc0358dc3015603641e083d90c9e05640cc8bd11a5a2eb26e1c61f068a237e09388de9b832c3c43b4c9381fe2b7e082838e95a314643eb81c992aa26a40e44ac793962122063c7c51bfa031a500cdfd0b2626763e28626818f1f144d48849109a213c3f588551312031c4ce46b386ca225a04dc12f01362424473881510ee248c50086b311a62b1c454833d01fe0414084885b003a246458787c50f7625544be8b890dca224412889248d67026c4918a0110ee1acc454833d02122c3c3dc89c50d5e17cc4924a01940237ac4694ac7961e1ee43e2872112aa26a40e48dd0940321dc2c382f10d6622a419e8d5b124a259e32187878c4e1d3e5be87b88d6720544738909161e1f144aa89a910b607266eb8dd305ba2b7a035c621024e237c05a815700d60f0204dc6b30392026c3a78107055f1884093844b178e0abc199474f9c0a0722359c1c901360bc43108127089604b41998de9090207541b984fd0cb6186a284c1ad0977259431342498cae0bc43108127089604b4672876f03aa26fa0e9c5cd0cc907260e986b30392092448e88d71256193c28442498f0e049c31080d90e9e06b46e441c98d66026c0e984bb11ae247443d8621024e237c1e081c905d236ec649833304a2217c10d81d5039a062444a81ad02b20aec02883d907ae0dfc2b2872d124e1be42be81e704910726327887b103a23bc48881c911591d963f286808977188409388df078212ec43a88d10c9e1d9417480ff020a324c19988590f6e07540e68189158e056411b83d907ae28bc2b2891a8ecb381c45344bb824e188446f83c1077a036424584bb05d203fc0828c9306660e3c10d81d5046a07340c4825106ea05640cb83d907ae12042b2844512ce211443c84cb0a5e15e43b2846492cf161c31389670f8a06b44aa8dc48d67026c3598a0112560bc4310812711be04b41998de9078208d41b9807102b2066442f89850a31280635981d301b2026c1788621024e237c09683331bd20f0411a837300e2))) (q (q (ReplayFast.packedGroup 6 0x343c3018119062e036407f846509961e6234dc36712ca06b4426869b0a0a24ea34dc7890f7227143e187810f76254c637808d811a03ee23285fb0d010236062811b0d921b1c07d802d1621021e350869b0d261b3408d808d010e31bc5fe864b17552ab60d68e0494670bf40f8812c8847108c34246ef8f121ee44b5880510261f144aa828905ae08ec2a08a33038e250c50a80f901ca046c0f986ef0d992a6e20f851a83c31c24394895715b20dec07c81e105820ad44af49df912a2bdc42349d78046001c4eb834d13be22643d0884b01561f4c161888114e608041b58c5f020a2bf24efc9d700460d3400388bd13be220430e8cb3195e22dc46081ef0947172416184a31561277e4eb8023069a001c45e8a9b1182212c0d684cb196622dc55689df0ab92c361a6861d08a6048431e8d8f09052a6e65785a10bb6081467c49d7800e22f43fe80231186122c5868899068e1e8442588b1035a132c32789fd09de2c744eb8b1911022a6c5394b1d868e03fc090815700ea239258cc7a1109606b44588b158c9e0b0c5d64b0d800e230c57b884a95370dac6b88c5e94030b0c6b247a1868e0d9c17581191ab6343c07f87a093af07dc10387a08e271f144aa8a150f7227141bd837d056a0b0434f86b90e26131c28285110d051c4e3dd89530f8a26a438980f918a222d40f0830088c3173423048df8b32237a4ddc643163926ce365811a8047008c43b8007129d261e43b894f8a8622fa46fcc430c4d205e30e86f308ee0eac1e0878f0906065465c475f96661a0a39bc4fd11c901e630c844f11be0c62011c02300f221f436fce01108909063e5866282cf38044254023800e059c011807904821b7c225861d0e6e276a36fce0b1131090600380790481031e4798643180101e600380c710ce059c011875f108a01e4432435d86ba1b7c1b040c78046059c063875f8c3a112c57f810906962f9c37984770ce20c744e88317007a0f5e176838c818f059c011861d0896001c063889907ae1cde39486db92d626ec5838cbc87af21240d68db8818f001c0b38023129e031a03cc61d089606b41be87290e5625ac4a0881312ae044c06c848309021bcc23b84ab09fa024c0c5815300660f5c03c45938b3e1b6a063c84b035a22cc42587fb06fa1cac4a088b903921f943c8861d08962f3c277878f16320f0459e87a1018e133c5c980aa899f0bdc4df40c78a7614f44608bc103d615f439b4023818e059c2258023099e21ec43e88650212164a267c023099d14664b589c5064a2ccc58144cf986224ac26789d68047059c063802310f6219428c88448d2b12543144519835a37fc225810908ee0eac58a84ba8047059c06380070046230c456885f035a1464493885f035a1a5446145198896042423b89b30756261c54d851910ae225228cc2bb0f7e1d7c1b388d68047001c0b380c7102e112c44c884b004628044604023821211dc0d689b30756317c45b84950046215c44040c7800e059c22580c70482219c43d887d0a32164e2c98879145e2b4632187c5046e25545868def1259146606c8957108a252c3e885188b2711d423b84b907562c3424a886e84832d3c12043518b26189a120c7fb116622e44628ad11095031e0b38007018e219c43d884505ae06b4573837d092a1cac396886f128226f456c83030c4e076c06c8575190e28bc43c40c7818e001c5b982fd06a206b44f68ca906fa1f14395894115b20084120862686a3001c5b982d7018e349442f40c782ce112c4d9800716e60b5c17e835116de031c0d6837d0e521cac4b5894110260c0c08980d919f5031e42f8847144a176c0638d578d1a1a8a5b9c8c30ff622cc45c884b039f07243e28b0e82cf2dcc003816710ce21d46ab81ad1c062194705834b10ea132c0d68d9309de187458c81cf01560b7c3278e0d10de31cc43c8b930a5e1f743f086bb0d8611144c983bd08f93836327855d1c0f2df43bd41cf85d6073a6e3cb971395073e6ad81cf020a00543bb4d938d0a37f43f2452d899606b44fe85fb0a59355e0b3884497371444340495981ca2e6a3bfc2d712d61ec4402822b0a21059e2a1816688a3382c45741679b262dcc00387fb116622e445e8e0709de13c4279861d1632059c4628ad11b8d059e30e87fd035a059c44c834b058e073c5d780aa839f195c17583671aae0c540e881cf0c360d741b084510dbf063c0b741e9858e13cc1c088bb0e5210dc21e8975138a1dfa0b3c4cb11661fec0d680f717a20b1c4ac8a1107060b6c16e81e90e561a6c04586df02ce05e2705c34b15dd381e0d68bcf858e2c2e5e7838087bb10b41ee496d92da2c2a6c9c5431b25372e6f98680963b32a43b24009819200224a7c2c7163a160c38c894e95df18745774dc791320d2c5774da9877a264a662c44915f11b061de86c096e7001c6e581ad16e621ac3f7886710ea21ec265848b0c521ee43e287c312d627144aa87810702272425f851b09e6107c1528cc496e7372c6e38b731b51381648e88ad1c0703dc6f8cd4306f9376e31389c393861f126e3c007118622f42458dc69b97364c422881710bd370e3068b0a9b5707fc10987a89b2f271464a4b0b85aa18645858324902f205c5874d93800e212a6c4cb93116133c63068cf09a9f13846a74d5785d6195c6ed8d5a99ef079c6cb4cd783520e02296c64f0a5a) (ReplayFast.packedGroup 6 0x71c01580d901c21a4c23a86c9158903e616b862912861ee43e2896b138a25544d48805102629542118a1513960df41bd8ad9018a213c0da82a5038e00ac4af40c78bae355a014c0c501f9001600380011186212c0148004810f1ae434f8b2f10d900a624a88b713961ca4395872d138a25044de86270aea031c06c8303005214043b1402993961cac4a0830305ba0b6c0d68bd106121cb44de808b0e52271445987fb010e13c4279817b02f200a434b40c7889611dc1d58932810f374c3b181db060603646438a2f118100160d68ae7118500060028001010e24740638e0b114d031e0038005117a0b5c000891f0046021c48e834d120a238c408861d195e246c06387290f960dec1be8a15036a329c58085ce818f187448f86430a5e24ea043c91f00ab190c5688629034e198c280850d13562c0a002c02300aa000407c80550002001434c8450800b000402a800505ae001c097861d0382058c32184c916461c4c3e587d70faa25ac4e280c7133225543c08805102629546018af9142a277c0434163800a058c4304005800e231445b84890009070624480230382132459181a78f961f5c4e28955034e2c0a0e0c0f91205058e0d68e0281f31a2c3524005800e008c2648b230f961f4400289c5069a187465788c1116e0e6c231844518e218741a68d9108f9021e07c822680ab000402a8e09035a259202ac8610f9a217a000c9d700aa008c000834d010e02e40b188a706ce0dac42c80ab19a21f4a0b1c85913961ca44b589c51026327434240bf99a22812043c9d700aa0004011834d0d8e229c04389cb0e5225ac4e288130d0a044c277847f0173363c52c408780aa2162040c0750b4a2b741f1840f084a025405f8ccf017101560008023069a275c0408055091207040d68e0303c20d9c1b580ab0c9e1874659863d195e22242ba82c080ab02044eb8023000201541a681ad1c06132c30e8cb302c618f4657836706d615d4055864f010e2224160c8ff04df0b0c136c5c913a5021e26581ad1c1901560118001069a275c040861d196618f4657857500aa214c424885d0d0e307202ac34d0c3a32bc043836910ba01544234087869a04bc04342378b1a172421b8b508103275c0008023069a020424481c1035a380c0f08ba7147a0594659874083c332cc45041c189120d34659885281030004011834d01022e9c51e8165071e1e6429684ef0c3a33c423f847d062a012c6744165820a336a040c9d70002008c1a68081035a132c70181638c3a32cc65788a111562af41cd877b0efa27144a98b108103020442440c98332053a040c9d70002008c1a6812f0102021e055864f01921c24394898906fa03640cc815502262d8c4094081804600041a6861d0c7a363c2ba8caf1966275c3f58855109e214c42e8437073614bc14385bb0b8e279425c80810226204c38d871d0e321b0c3c087df126e10e449e4081890611fc22284ef066d00064eb802300022474040849511f6058c363836710b2234432789cb046e1ca44b58d530436270404341638046000448e8081092a23ec03a89d711c62044453885902c304bc0d689cb13da1ca4395872d043625ac4a089bd10262b644ab8627022603140ed802b038e03642ba81530d26097c36480bb023605f40e040b39a922892043ca2f12350206000891d0c521f144aa89cb10b100064eb8087004604bc0b2836706d6078448888ef103a217c46b8895035a193c16f89cb0e521cbc4b58721138a058c503835b0f162ffc0b0826904da09bc08d86c90d9a05dc34986bd010210cc00082c10165078617e848b090d05961a382fd025e1a6c24586290f721eec4b589530d420c94046811309960d1c51e81190f32081c382408d891618a43dc89c512d62d643e187810f76254c3e2895518ba0232043c087115a25940d68848810f07844eb812f010e122c5194087810e0da43578a32810f021c265816510bd021e25f8087112912fe16b894301f225620f0c9d7025e1bbc0f084cb10910786456848b0c521f0c3c087bb12a61f144aa87b9138a25ac44e87f7192a023615a8323011a06b425f838103c2146a0b2c6290f722714342850512c9023604683248193193c16b896b0e422714409835b17fe1a0c06484a502c91bbe37789d714672ab442f4999888a17ec69d493b85ae266469d42b589e636f20f0c2a5083d021e40e88ef12220b5c38980870e5228540f0408785ae1c4c40e891112d627144098805056a1cac3988a710f0203e404342b586f6285416082b51686046a043c81d11de244411480868e2703946624227810e046c1138b428ddf122c4eb86290f72008c09787130dde24ec4ac84b91bc61ccc30886411a75256624586290f722714211896b100a204c5ac87c30f021eec4a987c512aa31744ac8c6f0236021c36682270d7a277e0da83810162146a49dc48b0c521f144d480f9146629aa389c71313ad1b5e07c86d68e2724ec25c848b0c521ee44e2842312d62d6416b89df0e661c4c3208c009277122c31487b9138a108c4b58b590f76254c62e871313bd1b1e1a38119147a1edc6fb8d708d3704646dd831d062e0bbc6d94487804604bc3c487c512aa2b1c36381130d360d1c08c8705040e121c18b80ff1bb91c1618a831d020a121a363c7890f76254c3dc896b140e0c9435083670e0a2592350c34705aa)) (q (ReplayFast.packedGroup 6 0x254c3e289550f72271441582a301f621043c487c30f021f144aa89df0f76284c4a987b9138a26f43f3883101b2023441f858b08ba14c423183a10d0a110c5d0408d90821e243e2895513b620ac413820901190a8e1b582a306f50236413882b063a0c6c19d82d5011a20b223ec6b50eb9117e4e68c3e88b3216c5e184d5177d016602c814688a3250468c8303098230ea224c25912ad110e15c8be484331a64421411b8236000448c883b10b203a410c443983d22f3a219c72b12820e3a0f4c58303d10f7e39d83a48237000408d883d17860df4394872b138a250464a8b76875f1cac4a08a4f16ed04862eb827d0535046e1d7800103661234078837d07be1ca4395872d0bfa180c16b82db05ba27144a089530da61a0c54c8a2b0242046c55784f3005e24fa212c4c70862146a1f1c3e31735104e49e83e38d0a0ae42818b6c87b70f4c49e43d7868632ca1d7c001104a278450d438f949e0c0a1c4c5390ac50cde2ef867a844b08946894239891a08e449542a990821f34421428b964209be31487c512aa2f0c1be42658d0a09862fd864b149908e631482258f8a255461f41c18bb636fa090c389070a238c54c88308237010c408880b0fcd031624c8b21107501562cf85690ac60ebc625402b8056204c062805481f30eac5728c8908ed02b60838a2081030894154405586f60df440280ad054a3532000c0230002020408d805501f222a202ac11b000202044928007117e008c09080551245048665887090f721f2c4ab862700a603642ba85850af216ec47e8b9d1241046e0008081000e22fc011811b1246048470588a882cb1c8c3c541218046000400388bf0102046c491834d124a246440a88e7121208ec09780e505ae190c40a88e7121208ec2228447089218746578d3b12421c243e58a1d0b821b5c56c880f00a5039632182d70e1a37b45be87090e521f2c56c89570242014c591802b01ca130426886eb0a6e071c30281638e3e201208dc9251232046c593807502c622a41a3885b09aa2efc59181990fae1f440ad8955137a03fc082837b0c4e007415985750e85058e3218b7d0e121f2c4ab845f164504861be8df9030230144d8881282372494088c64301731d3c31440818002008c05c88a90242020205cc0810046058c05c408786f60df46cf80ad0336021a05cc0011246001c45f885b0afe0b5c3138d350f721f144b589551352204c402837b06fa0c0c06281c7054a066c05680f31691020600080070046046c1a680b9010223f42c0811111520e3c0b2823911a60dac490864f04de2242040c34d0101062e3278b93140a1f9416482b912aa26a4392837d060605fc0b341118002001c45f891905fa008c08d834d10b61b547018113033205545548b0d0221046e0008919000e008c491811b115222fc1a381c111a60b7c1ed818b04c20cdc1b5889104ca248432781a70a5e15e431387b90f8a1eec39087b112aa284c3c5845906f60a2c2a24337868e046419b426580ea0b7c1a3820913820f5c13243db8382234c59381a683830d1c0e0425996fa1c220c5c575189e189a08dc0011246062c00388bf05ae2464011811b1242216c07b830312821eec517411b80ea22fc16b82fd12322054484812f0b46216c07b86d51c060c0c089819903361c244a5815312d61cb4402837b04360acc152825f1baa082c36581110186046a0c5c007000222fc16b8919102a24240978b270c521ee44b5818a84730d342d0820904b208e400e82ef01fe0c62130c20700d2099413083d7856625ba0b2c34d174e05921c7c34d1a960d9c0b2c165066f28f400e42c18586281211cc5a1069a08e2113c5391b0d07061b382eb023228f4687801c834f313c314418b9026201431487c512aa0dec1be8943054a02b40c0816781ee1b9a014c44d168100162eb836904fa2a0c14d82cd010500060008023000a03e401441618412294a07cc109089611dc23a841309da12ac0d381c105da33c4113838e805300a4011800500ab0d345774029800a00a44578055115900a60008007000a008c0b3844301f201d40148e0111e620840b040f98052380407c8495120500a622b812f0051059e0b388c4800b00040118163000901ae08483db00d6113c0ca4005800a000401181218212112c23b847509c204840c581a7038218341768cf115fe0e34113cb3d078107061a383db00d5069e0098b1c8317062c27e4195863208246d84121868e04240ad8155009201a41ed812107ad00160118001000a22b43fc8849035a0df4396844b137a1a544508b3d145e22ac1d58935144233d42708bc4800b0004011800502c70d3407ec0b908961874659878f13ba32bc0ca84fd07de138464c400581fa0014000812f02c623bc40e881f10be06b44e589ed0e521cac4b589411026044c225845715b2255c0e380d901c203cc23a869309c21b243b5811b093a05f41e1873682c7000422580fd000a115c0978495005206b44e589ed0e561cb40228941137a2b644ab862703b6071c06c80e101e615d423a84e102c6236c6438a2f11d5058e4e5872912d6204c0898023025e0584349804900ea1b244728b17023500a616b87eb109e289452087b90f8a25ac4d48805102600a44ab40fd800a0004003812f089603e4477881d10be06b44f689cb0e5225ac40987310f021cac4a08ad912ae) (ReplayFast.packedGroup 6 0x22bc32188a3113a1fdc3c2877d12aa25f41bd83270cbd10f6457882b099206cc2ae843d114218e445542a988a604a424042398002023415480a9047110f632185c50d021e4c32f40a98c8612a2046c001011a117405484db091215342f182c3034a0df439489c5069217ac1b3843c8bd706941be872b147e1ca44e2843d0cae0bac56f83151bf60824066892106c21724133828e8bc7224437a827311a515364c381a50a9a173e2c2836711a6193c0d2887705762eb22c2c33f05d2187c1ab8bb10072043c00b80cb0bc62ee419a454d867e0ba430f887711220dac5328357184e00e408780cb066a086c695858f155514de64a8b5a8a6317245b3451b93b2216a26dc0a9124602340008b210c521f144aa89d90911131e4918001164212fe31484a38f8a25544ec449d89b62b6a244c0a910b510f65c988d28153117404680a9093a04ce1b3813281a3104c0d9896510bd02a624e808d08ba02a4068841381d6132c07d89ca81a304cc06886570366123416183810826140421e84b90cf616ec5b644138366123406c872d0da61cc43c0842518461ca44e284230cae03ec25c867b0b76213c20944398366123439686d30282045c3988781084a1ca44e284230e56254c0a2865701f612e433d85bb182e0f8a15ac42316b614342fe8bfc81a32b7c1a4865703660b0c06882b5097219ec2dd84a3056a12340d983810e621e04212872d0da6308c39489c5084625ac2a1886b0d020f8c2fe8c6a856b12340d983810e621e04212872d0da6308c39489c5084625ac28082b50a8621ac3408b9b0bfa1222068c48d03660b0c1c0872d0da6308c39489c508462b7c1a483570872219a054c49d011a117405480d1098e12fa0d8c1b303620b1454344c78c9e06cc1648bac897f02ac25c86570cf616ec0d982c9094710f45b640d1811a117424e80a901a22fd405584cb0366123425184bf0996150c42544bf908a1bd442344a385d6187c19f8bb1094631dc42282c707021cb436986f90282044c19a821b048e163c42e40d1811a117424e80a90366123406c80d107021ca4395872d12d6271450986d318462e4c2118357098e132c25c81b30156195c33d85bb10963254192811707c60e2c4428d59097d034606c80d1099614b2280c2c9087a279a251c503108d02a6054813397ea02aa068cba706922bf418b820704020bbc3b640a9836612340998531083e128c06880b101522b82251c7f30dea0b1c3f7441f89e60ad44fe877d0323254c56d40d1826614c41758657094606445d383490dea0c5401c876d019a034430e8cdd06c2334c53d4191891a14040d9848d0d3a064428d82c710d60ae42ae841f0fca1f743568953028e360c23544a3891a140418b83490366123434e81910a3603ec163886310d6215c25145018ef61df44e28500894721e421284a281f71ca439589c512a603ea0a2c043008201140a2453185d6036418b834901d614b61638844848b0b1c4334133836612341c087290e561cb4398896b138a254c36986f90f020ad428d843d091a308c21182eb01f6036407580ef06ae0c5c62e83491096211428681330d7108862118b9a81f7123407d41338442091409983288a1b322c5ad427585d20cec18b4179870609d40bc45058cf2195c319450385d20cec539449d893a217c265808d01d624440d9848d0a061f943ee87e312aa1ab44a9878107020f4c0a3846b056a277c2ae82c71b05140e24e885f09960234075848d09da1cac280c95301f513b64ec885e893b02340d98789093a1ee43e289c512aa13b421184cb098e213c1ed44ed836612343c487c30f021ee44e284230f76254c3e2895518ba146c21883da897f0e142a688ea893b123440e8c23151a1e22243c2c10155117608d88a9011a11744328487109207843c28955158d078626580eb0366123415a851b084a2af40f0843d11420d0c2d28899093a1b3c5ed8b5c894717ac1c083d307b60b244f987dd142614c224ec8a3113a1fdc4b589c51b2e2e6c244c22b0645121e08d88a9011a118e0d9848d115a344c3e187810f8a25543dc89c5114622743fb842507b70e0416483da88bb023408d88a9054706cc45187f7087109ae66f896483d318845c5408d800220f404684cb1049023608d808d000220f441581e90912187441a89f5104e09ac41f82a3090e0e5c5d88367104a371c05543978886209a151c2a30c3a27d4231882684d7209c22e8c7283d3046c0468001107a20ac3f38831106e09ac06c81e9104e0d2441281ad0a5a13cc6598835157a1dec3c2877d138a25544a9838107a611ac1648397173507a6135811b03d20232243c58f058e000441e80390a8614bc5b3882d0b9220a40fd87ab104a032c0d686a883d3000408d882b03d2121c245c3671ba107a6000883d0fce20dc1888825035a07a4296426b82360234000883d105609ac41f848b104e0d2424e836b1052128c6598834893b0d24632448b88c60a8e1b382a3172e02aa231c44306af0ba419f831684d7046c0468001105609ac1ab882684d7046c0468001107a20ac32e823b08c60dac1b381bf104a20a413581ad0ce2280431c883488c7118c243cbb10885118e10981ff0f560bbc18b845d867e110e2a1882c811b000441e882b0d1a21043c48b210f721f144e289550546023425c8a7d0cf1023642087890f76))))) (q (q (q (ReplayFast.packedGroup 6 0x2dda15bc02f11690a8e438886b0fde190c00f84ff104e0d1443380e50d021f943ee89a912fa255c22d8662853721c443587ef0c860d2c41382778d0206463f287dd12aa25f43218c6106f6367c1be8663176a0b240ce8cb680bb017426d86431a5e1a043ee897d133e2112054cad910260df44ab802b830200aa046c2eb0a99017630f808d00ba1fbc435887110fa190c0c88865039a2edc4378cbf0922268c26880f1047e0e7405441918c8609dc5ab40a992fa2ed4228405d811a187c697805d115e03c40548bb71206068c43040a9815224a202ecbb300ba2182046c61f011a064414d882710ca21f431e859f0782211407b82a283170b640c542a38c86135468c87dd17d22caa14dc08d0c3e34bc42182c7140a02ac17880b508ae049c3b08de8832306440e6c87d0363190c44f8b56832302346978843115e24a40f58ba901560bc407d80b4828b1eb457d8a7681f70364054c1eb16a502360468c1f01f631e410780a910fa21bc43182770b0235ca054c08d183e03ec10981ff05d2187c0548d2f0f662e0408f8de9015503ee0468c1f03b62d5404682e9016a0a2a046c2e9028a023463c890310de0b1c2c18a05015627542a685cd1111023615b8d2105d20a2c08280ff1a72064449487b3058e02340e68a05112e03ec5d8419183222ec40e68c9b0f05064616381c31702275405585cd06ca224a0a2c2e907860a6c15181451a72209a0a2c2e907860f040548589028a17e40c881b085470f0c14d82a3056f21f4150884485470ba40548bb30aea086c1e183c1058e0dec39481910aad0a863218b45133d02a642182c70b062e0441780a913a90a6e30f81548517210c64d883e80ef2dd403b42778c860ba444f85cd10c6153442280ab19da267a135c5ff08d1094651e8024848b18746574243943a174411ec7d1143e2b5211ccd450b9235443d241fb8c3e09520aac5ab0c79048e10681fb0f5101c6446815502b6048c03842198c3e32ba0f0c2e90c42049c05a81e114da324a103c5c917bd080e2be808c83c30ba43108127016a2acc0268a6d020a03fc1c841cb86d609446dd831683631a143f086c319de15ba0c8c4ef1655051616386810fba1f844a986c30e9217d405a8d391566036410d84450ae60f141e3846682670e1c1c5856c81f70d9405540a98a9a1734414408d83ce14c2041c3670d650096012820103ee081c3b6402590c608340fd8776803f007c012887708ae046c4548001107a020c0548925011a076c07d828b124503ee1a483e7090d020e00f8001107a020c263885a8107115c08d801f1152009443b8001107a178c42d402588ae046c00f88a9000220f4041802511220aec07d89231642315a07dc01f000220f422b811b1152020c0128891047602a449283670156216c5e185cf0f7e22fa054c01f015103460d786b8804b0dac0124083803e020c61889228107007c22b811b1152020c0ed8bb1129d02a600084591079024e0ff85488107115c00f8001107a0234012c4591249007e22b811b0002007c4158463003e115c08d80a9000220ac041884910ca12340d988a3113a1fdc07584cb03c2107c3be81910049020e00f845702360004151882a80b3140c10182a10536043c20d808304ee0334049837719b9007e02c801f01a1037e5c988d680b3000400f826b1081007e00f8349028a01642098844804b381c0d9848d0a0203ec1e9855d084a0f6c3f286ad004a051a02cc14504320164209813280b3051402c87c90155016602c8145091a02a40ed82eb063603640d880df087230fa06fc145003e02a40ed82eb0636036419f834901be336407d40df848a26b202cc145091a06cc00f833f043202a40ed882111e624544628059047202ac32784c9047a036418d824308b6037c4e689ac81bf0b7c32782b7058a1ae424480df03961aea121c61d0366145c277896d171908f60d9848d036211744d68243047a051c38a8d528473086400f8145067e23140d9848d11e6245405481db05d60c6c06c81b108ba30fa0dfc82d0692150c41341458002007c1a4833f072d007e21e80ab003e00045fa8827104a272c0d684cb08a61cc200fc2190952104c00f81338266218200fc43d095213c405584130152076c18a831d05de212c42781b3091a051402c869d01b206c410c80a90002115c0df810f169a007c25c8b610472305438e44f1843202a40ed800108ae307c06c8c3f01f612e40df8b4c895310f405582190152076c0008843095220b416f84f106d620a441282bb035a25c2278c2df10621f9c327831505de0bb43d58825003e272c394896b0e4227141918a0706b62ffc2e144a980020864421843d0156193c05481db1762273461e443d843202a40ed800107ce181442143e785d60f9a10cc6430952197410c4239848603ec4d640a988ae046c0468239087a02a42f5834909e1181620988608bd7115c0468aef047115361b2820f062914de0218c7e88a732cc3c0855d106902a622b80a908a513c611c811b011a10f419f84db90fa0ad62a188c480b306cc246877b0f0a25ac4e289550d5a26b402c82b4899331b44d88bfe88bb1234394872d08ba1b4c02c44898e2e1b4402c8b60856b0b1415b82b480b303bc02c445d938a25ac29b4453811a08660008218887b22bc2648643000220ac0d9848d13fa13c4279868b087a) (q (ReplayFast.packedGroup 6 0x206427f818a84ab09540c88beb115d095600f84ff0322208448a818b115d08f60458355047a24a440c88eb121a22ac12a80f10c861a043f287dd12aa25f468c837b04e20df212ac643121a2064012801f09fe20fc34087e50fba255438f897d06f60df44cf82c905721b9c0c0881303f62302121c5450bde17b41d082c90d2106764b5825b0d820c92068c19d01a108f60c8882111e624544578861047303dc04387690fca1a042fe85fb0c961934181894b0e5a0dec1be82c90572066c4f983a109a611a2043c9551352021a0c8c5c5167d022e11c8025011602ac11e8929121a23ac40c8191172508f6055864f17261f943ee895512fa276436c88608473009404580ab004a2e4c3ee897d047a0c1c11c423d92521b9442e423997261f8436187dd12fa193c012801f0a5e1eb417380450472240c37288528473193c5c987dd12fa08e43f086c31326108450987e50e3e255456a85c50c3a09544308a0506fa231415c819b140e26cc6ea42398db2210a045c3070dea022c48188ff1aea2222045c08b10c22174121884681171604045892902f735b4449408b80ba225c321899f0b8a08f202ec58104710096012808b00ba007c22b817b10ca0a5413180ab17ee2fc2131c08b08ae007c02e802502f6219414a80f10d1228a44228863034a0b0c13183830c020f1430f8aa110de12441d1429588ae05ec43288710fde1a2427f882712f6219c0c580ab1452211443180f71a8624ba0bdc6890c721a2414a817b01550a5632b836718b619dc68d84df0ba62fb20bdca050586218c1b5817a804b022c00f805d004a0a54432838712961cb4203c9d910890f1e087838b908a218c48582c31a390e1e3448c07145602ac087890a85470b7c32789d90e5225ac4e287b1140e044c6fa4295803e0174344808b052a02ac5fc8024852b195c08783670cee19e468d84df07b50096045801f00ba209c43887ef09fe009405582950316219214ac01f00ba1a2465140258d1225ec4338845004a219416b80f70606252c3968c53021f195c1b486a30716175c33c84df17d90096344865706960d9c1f38a3d0cf219dc68d802509be0a241ed408b803e0174344808b0c72043c1518294821f017400f8295025e115c6e886890cae0e1c33c86771a36137c1e3841f05d60f6c2eb801900220d740878d66852b017400f868901160a545508c7b0c3e110c1a5842508250a5602e801f1ba234843448295080e263421c88471a7e1a8a21cc1eb1941106e0f280f71731101e344883f057b25ec2a188c080cb079c15d858f0b922e24395872d0e5e28fc37c8749057a0a4412785f700fe101c032847d087d0a563448657070e19e433b8d1b09be0f1c20f82eb07b6175c6d0801906960d7414a83e687b717842d983b6878f16ec14482bb0bc216cc1db88ab03ce163c5b343b785d60d841ae800d002e0334680438786ce0da44558d2d040621fa045c3c70546022a0d1c689070e068c5bc80aa834728a40d18917108d0e1e52e81a31065022e1e3801f00ba022c05283db1141029634480a50a860b1c50288b7015625e419f8657083508762ec8b90814b1a2424580a51ba105ee2ed820f0716265445285670ca619541db40a58cae19dc33c8d1b0ba6137c0d1851281170e1c45082c711fe201c46d8d1f078e007c02e868909fe10e445b837b0e521cac396872f12d61c844e2808b0df21d2462380a50156193c16f8c6d1aa6281c341835b043a04542528c0e814b0b1c40388db11ee13fc32b83670cf219dc42984b90b76069407585f702f60294203850d0eb110e600f805d07a31a2450143879a3e0f1c0a18387034621721c5c4e70bbe19f21c3c39b00c21244163837b17461cb43a383d1070e0e2a0a1c3db0286068c42543db834621220a1cd1f067e187c0308491058e050a1e5c4df1b410f1e00f805d0d120f1c1ed83cb12f610962a1801f0d1213fc45c87fb031602ac42580f71452367444043cb803e20d4221861f0b360b1c41b88310fce1a2427f818b01560bc41e585bb0bde10943d743cb8cae166c163883710621f9c22b88a50cea186c41284b9088a27840e487690f5e119423483cb0be90f6e34483db12f6349c1ed8d1f0d1225ec163843906f61cac4a08ad912ae03dc4194439918207ac1cd8c3717521e440558757156216ec351888087b7347c34487e7106220dc41a883f16522ea405583db0f2210960e4882487b70e6c3ab8ab10b761a8c41443c780ba0f1c1ed8443003e150c344889917020d2c5f380ab0c7e181c20dc3e706ce156a1edc3c7003e017420d83da883f21fc1aa86570d46141468d85d709be2e1220dc5ab144e0d2c209c54311310f6e00f882b106a20fc5c186890cae0d9c33b86791a36137c6d08cf70bae20a21e3c01f00ba1a244bd8ba4878b04bc17e8972875f0834578439d833a31321cbc58f09220e6c5dd85a70ded0e2e163837b0e5a1be42c78c470e8e1ca44b5849100c20e6c1ea843b149e2d6a0a1cc670da61be40a1438596b21fea14dc1831b9d029e1c288eb0b1e029a02ec05d053621f42a188c5067e0d14457884305470b1c1d7837a853701743218d2f0fde21ac438829b10ca0a8c193c0f10d021f943ee8955135225f468c837b06fa301c138cc6109820ae40ce832705921ae427c82c3179605dc3e587d70a6a16bc4d4827105b6) (ReplayFast.packedGroup 6 0x62c11d892f07aa21220c5c18b14960782128c37b06fa276c16482b910e21fbc434817f8dce0a6c32782d90d061c8c0bf41e1808214b41bd418b8082023e012885e80830afc012804104a2023c395872d128226f451288d703c235f4456408f84a201041bd818b0afe189c3dc87c5138a26a404786270f7227141618271084a140c55a44259726220a0c5c27100820dec1618251003e13fc01288d7103a244444a8503031622b2128c2bf008210941288a4b06f5094613882c704a22f744344251858e0b0c434886304a235f46964251867a0ba41b5825114c91096012887b008208fa15fc02510820afc5128c4f105d107e341829b86fa0a6c1bd42bf80822092101c2bf04050fd631083f4883707f46f042658c860992156c2f30559105e2bb8b66800b0fc4002406b868e01aa1ecc00b1b290f561b3842487430d1c34d41f5802a07d210cc345043104861b4812085570cf4155438f868e343a154c59f0ac10a1624a8284847314ec2ee422d8c420aa2062c4ff018904962728d4e81eb0f0c6944037882e00da071c37b06fa0b2415c86e703061a12020c04104e2009400f80e301ea15fc11c40f5804a15fc42040e3804a15fc2c1887a80c721042cc8826808309c41168041004a007c11c86270f721f144e2895513520dec1be82c305920ae40cc819b00c6023e07b8d7680c70acc31387b9138a108c3e1874b0f76284c1a0823b0cae0adc212889d0fee1fe443f808f0d720a9c358812501b203d407180710d26018c450848f071e22ac608820509ce137c0908b84871f14cc1cd85450bd20f52092c657054e1fe431387bb1426254c3dc89c506820bc41c784e709be2e1413e812506c203341ae438f8cae3044455867b0fee227421185bb173609ae26983a104d50ade1b38dd684730d0432b88ef103a24441c7869b115a03dc15b8895054e179411c89271822176c27384df07b22d7a1c7c36706d222b444a80f7056f24bc1618432839f225420f88ac808309c40e78657004a106c1c786270f721f143dd89c512aa26a437e895308460dec1be8041058e0ae443588631baa109469680f7010e0adc18188790c06304425c8468884b0cf412883e6871f0bc443d8895058e0dec3958941083e22b407b838e883f0cf40e5441b839e0094161841b06f61cb44de8627067a28f41f3887b1b56080c49341cf804a0d9c1b4841b112a218c43f888b110a1fcc0e7441b804a0b0c1bd872d137a189c43d841b115908b620f8827004a210431387c512aa20dc3f3831f003e13fc1bd837d05860b2415c819b10521a7c11685031055107e0128c2f10810f2e16e83028083010402287ef058e166412643c989723042116c7e7106e1af43ba86f1106203dc31387b90f8a1eec4d4895306060adc30182db08d208b426184f50aad0f162f785f5080a10fa1d1c4e707950ade43682b706050a862fd82a08263099434040d186fa367c068813119160c921c3c4930c521eec4a987b912ea25ac2bf80b9127217f42fd822b04520c9456b811701de0a86204851082830694075814081531ee43e2896b12aa26a40544167803e13fc2bf86270f721f144e2895513521a04342837b06fa17f40c182c90572059c181427184e20094495891510420a84247886105cf15fc31387b90f8a096c4aa83bf06fa367c39e8dd48543009449589151042007c27f86290f721f144e2895506f60df46cf82c910c2066c35e877501720a1e342864d09e909de321874e835f06bc5b842718c860094150885f12ce2d1433089cd0bcd07861a381e084cb192c32685fb0939098e2bf878684c32e4c434423f9702235a11ec62114fd0396321819116fe21e2045c2c308c101761a18218804b009402e85a1003e28e404540ab869a289a045c0ab00ba00942d082ff011603c4072813701e2007c27f8957153a1c24388894b138a2df4355872d0d0a0df40d2813904c104de321844881cb231445c87fb116608f2055c08b004a08ec00f84ff01560d341a188430fce20c441b882d0c8603942228d690c3a2c8c22d82548157017412280248117009402e85a1003e28e4045409f8d1227fa045c02500ba022c30e8caf069222743fb88a3115e190c13b408b804a01742d0826314b1017602e801f0116009404f88ff0b4a28e204fc05d013e22ac1e288c105ae007c045865d09fe02ac24880f1153a2ddc09b87090e2226944e28b7d0d56069413240ab80ba007c0458689004a0c9c41f409f803e09c4045405d803e022c02e8025013e02ac11f80f1147215d42d288b705ae255c38489c51002067211fc68905ce1a9447b880711b608e442940ab8746007a04fc01f011601741e183c1070e0f14055861d013d02ae1cd823f0fba1b443ca868917260a1c055409f873608fc38b80f112ae204c38881130d56120c222809e850f03c4248857b10961e9c4c981a51102051c35183c90b760a1a1e2c01f01160e8e3448025068627e21c3c01f0d1200941738327869a27e2173c7e7106220dc11c8824854706940758a8884e31a24012834913f1017604582710a5e007c34480250c3a28e44fc85a51b1e0d241a188991142017417380ab05462122173cdd7083d0a562d28a2684e3007c0458689004a27e4131c34d069220aa12acd3d12ad08f632183268117022c00f823d0156193c12a88ab04c609646034263921a))) (q (q (ReplayFast.packedGroup 6 0x9c41d8841104a187c321865d0516160c1638d6d1052083c0468c1f105e042c0818b93175e1eac3f287dd0fc214ec156872512fa1b0c10d856f0c0205cc3314035808e01142b84027804e00d4057808f026203c4424408f811e02be01a81a5015e124c57340af806a03ac01380af1322276401a40af804a22b203dc8ad1b6e21ea01dc1a5136a31541c1402784e200d401384930c521ee43e2896b12aa01ec01d813101b204ec13a8385004e00d424986290f7202bc138803b00f604c406c87c512aa04ec13a817701de2714211896b01a205020bbc8c70c9e30920a0c2751b1104ee4978c1c807702bc0138035092618a43dc89c500760982098c035092618a43dd8953182e00d424986290f72271421187bb12a6007c27f82710cba04c2057c27106ce0bac0138035092618a43dd89530f8a25543dc89c5003e13fc01d807b084606bc42280af0676212c24986290f7225ac5ac89c5084625d41c3857f026502be18b80d9109e099405c40a38b6e075c29f407b804e00d424986290f76254c0758c170f8a1ab40d28c2312aa0f4c3dc89c5084606bc05c8685181a0a82013c025004e217a02dc20115e1009e01a802700b309cc46b4027806a03ac0d280a3004a230c01d887b12222074138812f08ae195c1b3805b092201ec3f287dd0fc22554356871f14261b0c0d7838107a60acc161889504022bc401381170d7e1d141df8993124e30442ed8058804f2404477881d064a04fc194860105c20b8c028821b04be1bfc2ba89270ada0efc39f8693004e33f203dc0350922069405180251186007c27f803b10f62444477881d04e204bc34086850bfa17e4325864d015e0c941918117022a04ec114822b09ea1dcc3b8877512ba05dc35e807b086a0b240d786b70e6102be1b3865709fe115c38b871b12d6284c3a4872907020acc16188950402107457880af0cda0162057c91111de19ec60885bb124e15dc121405b806a03ac0d2891111de207413880af05920ae4161889503021f943ee87e10d5a1c7c4a986c30282051c08b81150d721afc3a2805b132e0efc013899308d60f24493405b91de20742c0805b1aaa24e20c0c01f09fe00d434086850bfa19340c08117183506066888140815f00d407581a5003e13fc1518381022e1ca439589c512a61a0434285fb0c96193460c840907d1028e01a802504e200ec43d885f034a140c44a82c307021ca44e2833b05d22e4c34288d709de0d9c1168da2807730c401d80250083150c461403b806a0b1c01d849318ad00ee163803b140a235a01dc025103e007c1388035015e0dcc1b880a10146217c1b386570b06207c17481a500822f3c33d84ef09ce137c1168b5f02de36ac14183f9044e00ec18d40a381462444477881d09fe249c42f8583006a0b1c0d2818107021ca4397825b0e920efc39a83c4815f09c41b3802519ba0574057418181d6163c248839b153e0e5c36881df03da254c509846714b6111c3aa41798022006c3b740af84e2195c01a82c70b06217c0d2804101d619ec25c817880830b1c2dd85ef17f61eba01ac025006a010405740f7938a108c4b58b5906f60df416480f70dcd059e31387b9138a2ad2057c85f144a313c4264041806a009442f8a4b004a00d442f857f0082007c0128271006a059c42f8a250f7225ac4228183125e0a6c1c78849102613fc05782c9057228943dc89c50fd621540c089c5050d02be00f8025006a217c51287b90f821d244e2897509fe02bc1c04183806a20920c0c1850d09059e1638035004a30ac42f40f7830230142fe8324808300d4020884a806b00d40c180f70e521cb44b589c5137a2d642118629091e0b9a07bc1e1006a03dc138837b05860c74110818b02ce226a18ec035057f2e54135c7b914490886417886911060d1c100836b14e60c7408288c883c330c401a4183806a03dc0208a25189e22c201ac0f711ae2e5c0f0802504e224c41bd837d006a22b41b5818283c308fc07bc0f70e5a26f451280f70e5625040208025118630cc0128041118609c445683670a86060a07bc22106f60df40cd803503c20ae416480f70082007c27f84230d0a1a042fe864d06061c244b584f514aa2d1a01ac19b05720b2407b8041003e13fc01288c3103a24444ab86bf0e121de44e2826a800b2a0c01a800484430104138802506f60df415982c905720b1c161819b056e060c11081e104e20ae4164801f057e0e842bf842309fe189c3dc896b16b20a1a1c7c2eb068e0e3c3178a3d02321db21d0c7a111310afe21182c705720b2400f84ff0fde0a1e35f877904d70a1c3404221804a09c415b81830cae007c3f388311056209c41482eb04020c6c09080d90746304433d883f0b7628bc2c587b90f7627144a98a1304d608820c1c87b10820e8445640418082060c39689bd004a06de512885e831715fc46b41838316060c020801f09fe00941bd82c9057205fc2bf8025003e13fc020818303160dec16482b902ce05fe1be88d7103a24440bf418b8306062c020801f09fe09c4012885f036e078651d87de836f0dec16182b908461094281889b0fee193c20f41838082009442f8a4b03c102be21186810bea17bc09986850c96193420280af030606da0f0c04103c2009442f857f02cf189c3dc89c5084625d43408167008a37ca14dc369108d078613882bf0082) (ReplayFast.packedGroup 6 0x290c44b813b09ba138c25b814518810136003803300ae00ac0558d2f009a0104433414591c21754227821108d904ee4d082f10282052c0a2842b056216d409d8332829726841788141028a18540a585d51bc9052e22683b108f6041c1c882390035051623985530c35050630886590cb60ec423940ab90ca150c44c804d8c3e0d145db806c8057015c01980010056013449480ab10f20d3407d411f89ca112c27540ab80660134000802b12521a2415e404d8056001c019805701560004026834d01f62084479891510c2021c3ce87e513261a14087c3bd09de1e3a07dc68909ca0a5408f8d7e80e313943448029145a2d2c53a899b12990136003803300ae02ac015804d000213fc3d3807110e21fbc435887d10c61a2408788d717261f944aa808704a101c63d381eb058e150c5d48417118a220446b85bb0d121a8a026c0010c3e25ec1a2804d0d12055443e81eb058e2ea40a288d904360bc407d833106e201c2015c0070066015c05586430282064440c88eb121a052c46081370d021f944aa89a90e3e0df456c802b1025052e0fd8000828305040a54161808223020a5cd2f10f10506003803300ae06c401180aa82771854308818c815722ac0008191115e1a2427280ab069a0a54566811f8c16181c27540ab832222bc000868912f6104c43240798d1218744fc8bc90296277202bc03300f20004012811f117a04ec02b891f0282168405541418a8621d202bc0250c8626ec43a834d0b4232bc0458681111e1f74102897d00ae33e209dc025023e22f4000891b0322247c344879b064e21d208fc0250002187c1a28d7f123e190c08f891b04322dfc43a411f804a0d1430f80011afe064448f402383d6008a03cc00700d7009c4534033800e00cc413806b1086047c2d08025107601e430e8a390c6e32ec1e08ae3075613a4270866d1372368208fc00700d6210c0198827105620fc012883b023e01e4416844b0c3a32ec1de89930f3a1e5c38f87df17ad047e012883b01c301e407040f386d220ba070c44b1792187451c8d8f094d01e630f83431afe03f2035c033104e20ac012883b032220fc2d082ff105a010630e86430896010469d84b904810106321844b0de6036412a4033905634bc4218443004a20ec019883d00d60b1c02084e909c2368441285d30a7206b41c1872f0e92164c6cc8834808301ac019883d004a20ec16385831b16262c02085ee80d720fc11d8b29006620f4012883710621f9c297857d104a07243c8879d0f5e10442a5840b035a0b1c3d68a111b32087c07080f30d1d00ce30f802510761a2427286370aea00cc5c0882f05e2195c33a85510bb2174c4d78da08067009441d868909ca20fc11d8b29006614bc53186110cea16ec208895b0f2220bc4aa89a90e0e0da4184882510520aec148817506f1010641a85bb0551008e321858f0ece1714300878d00a5001e003802310820cf40208a0880cb163c0f385c913062e22023c0890cf500ce33c867d0c222dec20a847280470cfc1a581be800f009c0238023123a207c084800109fe001c49584e510be268423a861919d60c640e5887b1b56225449382bb0b1e0dec0b98064800f011c0138023123a042440f800710f605840c88926800f011c0138023123a042400388c3103e326c4938a530c6a36ac44a844f13422e2423b84b90e521cac1d5897d0dc61462011c047023e008c019800102120504411887d19d604ec035403380020424321803302762d1403c413b995e0824683407982121fc403c863508ea218c25c81d280d711d409d815b0a462f9c352860d00d504ee03a806919cd00ce084864303221a0443c881b0fba33ac4be847508ee12e433285cd1126080418c8d0705da0bbc31d80330f05008e023811f000e08ec09d80230212050415a41738b92079c395872d0e5e284c37c87490a9e093c1e685f6828335fc30589e88067148c019815a8277011c08f80070276190c2a182c70b061ff44e98635199904ee00381318a860b1c0e188c0823f009c0238007013621d43638245123615dc0c8891f06ce0dac46b888f19a2081a04dc5431179011e0038027107621042218827008e210c65280fc808f110c4138191048a20fa003c027008e026c003891d0b7221ea003c09b008e009c08f80070b7221f41e88192800f187c48f8d7f000d047e17480270136011c0478875043203c60c8891a8137011c013883b1082209c04d884307a203f204dc61f104e32bc0c8883e808f0ba417e8027008e03c404d891d125604240e7831915be235c32782bb000213944d08dab124e15f4136409b81e2011c01382e90c3e339411d80011afe247c08489e3063224a40aa8071012a026c08f8c850406225a078c027008e20ec42080f11085041608581030f5503c61e8883d05d2187c67282c7089620940d68baf105e0f9c56f80ef937e195c057c1d11b59023e08480b4811b112c3934047808e08ec1748027011a182c30f891d0b060b1c0848c83063211dc49382131b560eac08f8d0d05550236023865d04760ba40138ce5011a023c18b831903fe083c109836f1bd2047c3b7838d10a21eda047c027008e02346b7823f047634841638c83124e224c1b28356811b00041748109020a03fc3db891d058e070c6b78bb31236223c2cf81ff0a7602341e082ad046a2a942958374808f)) (q (ReplayFast.packedGroup 6 0x7d20fdc689122507d60308bc307062b0c39681eb10661b4c49080e916c903c60358025123621d442c81eb01e107b60c0885e80af015c0f2c92b0c862734276800683bf117c49141cb8cb223820b1c9d11b4504de0b18144825725040e5405d83ce04aa02bc057026e01742d0818b8c3a2a5202ec05d026e015c003887d0316235c327890300c2249424b81b310460df454287290226074e4e28af30d05062e43e8925120604bc0c58025123e32ec1de8164831700940ef891e826f017402b8007025e009c48f81370b420bfc0e9413780ba21f409b82b4828305540c5413780ba009c48f80570c3e2e0446b82f10782112c506814109c6310425b88e080bb04dc02e8057000e04bc0f0c1e103c70f0465d41e1878204a630f844b15fe27743c78abb025212ac259870f0e160e346478cfe83bf187c2258aff05e20f0440b89dd0f1e2aec06584ab0cb61c3c385861b0a760e320eec65b076104de02b805d026e168417f8007025e074e1e0844b0c3a1e3c6618a34839f06940748bd0828305042258a0d11c2357a0c6c6430d021f944aa837d034a21220c5c72913b104de00386431a5e1a043f28955080d017602b8007031a0094408890511c6062c02e80d1917a190c34081370fca03b44aa871f01a1062e012818a839732340ee80dd13e106360c685a1004e298445341bf82fe064e013809a831b009c0c5cd2f10e905fe013887481e3009c16389b511f625845cf405780ae03c4494817f000d06164308181834a03a46f8417f904223cc48a8861034a03a4043837d0fca233c395417b925207ac0038079858e34744304057800e03c417e8079025e112c30e80410322230402b887906862bbc4fc83c113ba1e3c094851d0de61c2c086405781e2064448688eb1032015c42e4089878202220bbc3950e1d058e0f181f103de0694074837d0e5625044be830300a6170426282dd0dd505160d280e915460df2078c079000e04bc07888af028a058a0aac9c512d6193c3af8a06828b1874225892905d20cfc07b8bb313f215d443081a502aa21f40ca8d8f0216040c3c787b309de14745d381f704621c3c01b83b90d0a10543f287e112aa1d241bf8d450566225c04181450539055619f823b02a905d6642889682570aec56140f180f2001c09781911156206c225861d02ea21e41a48aef14b227e42ba8d8f13ba1e3c078812b0a3a1c3c0b8817b152e08c40fa86f506ea02543624175800e05d446088ff000e018440d885d1a3e06944da82c70e521cb456185190da61be40ed808b05be093444988d7064232d4578417591fe018430e82e9067e2ecc2ba885d034a26d4163872d15861b4c37c81db049a307c10d80d919020cd20b8c70b19a905961638a81157e26b20b1c3c101e105160eb82ac81ef187c6d740f18c3a243a044c44b0f1e338455d4079804a0136078891e80570ae41ce4007800e00ac4568841009a01e40a280f7000213940c189a10f52058c43d881f03b602b449381ef112a022446b84ff122220744778b93140a1f9416482b912aa021c0bf4089800213940c189a10f52244440e88ef0852217c2dd80890a5e15dc043844d0f220c120b1c8ad004207941d5841b112905160bb8078815b0eac2d18a6f015a321a03cc02b1082001c4568001009a051403c84e5027605d429d816310f6060446b81650c9e0b644618b9310be1f944aa89a90e4a0df41ad817112ad060601581451082013400388ad000201e4272890112222074477814b112a0b0c03688c3148a0dec394896b10261cbc3a489c50b02096c34086850bea15ac2fd8185085e10ec3bf4163805621040268007115a00040a2807909ca03dc0f28895029608fa03cc02b1256058c46b8079097233b459140798056001c456892b00f2058c420804d028a04ec0ba853b02ca230c22b813701b212c423a4165800e00ac45688d705b203dc0ed8b1f04620764133816482c700ac495864302c612e46b54163828a00ac4958643000e22b407b81db108201340ba853b05ee0604461808b112a09e40ec86810436058c3f2418180562104026814502ea01e449582d3011622520bac13b13421ea20a2c0f70056210400388ad00020134488881d11de249c0f78895028a13940ba885f0852235c043833882eb177c2eb8deb16bd052e32b8dcc81ef001c01588ad0296230c420800109fe244440e8ad90e12252c4e2872d06f6367c1be80f70592066c143414b82ea06040a5802b1082013400084e503060d04157802b1082013400084e51342060c1a0824882cb05945c94181805621040268007115a00040ba84e5134221ec0a581830f5206041d5841b08f6225406c8d9c8303052c015887b058e276c4aa81808307041c59641818f5e1e743c8887b124e163c2d4852f132617d41ee854a82770ed409d417582ea05de015892b009a01e40a283ab0b4635a40458053112a16ec5924145805605120bac02b1256190c00388ad0296230c12c8ad882970134015806d108105164958d33167d04ee083847a80f300ac4958007115a244440e88ef10f6217c02bc64303921d9201ec03d071901360158033804e2472015c033005601341a68244809b00cc02b802b0002013405583c100f102ae27286891542182c49a404d800e00cc02b802b0156013443e82b51046000430f83450c7a0b1c50288d705e2) (ReplayFast.packedGroup 6 0x2414408805d800e30dc3eb87e500a62c8c5da85cb00ae1364250868280af2ed44da84c50e5604ac3a8403b80ae002402e809f015622ac003812f0aee038400388651702235c1b482b7109235143ec803a813f015c02e809f06ce0dac46b8b8118aa281202ec05700ba0296457818d000d026e457819111550176004805d0756026c1868313195a2eda04dc59f1a16321c1878bb680bb017446b8007013609cc430409b800e2e5c4ec819110b9020e144836e80bb020c02e885d1aea2182041c365000e069402c80830a16224a02cc009060e0b0c1c1872f0e921cac4be8ce3125221f42c78d4480af016446b806b00ae0dac01380be80af0024035802700ae31e445e8543060e21d202bc05911ae001c02b864f004e276448f891b0e5601864be86d880b301641b3806a80bf212402ec365108d016602b8007034a009c48f8ab706f9015e01388588013002402c88ad00ae235c00381cf10bd015e02b809b00ba002402c8007025e195c02f8061018e2252030c009000e04bc02b805900ba026c02f865700c21ccc2708cab1af501860048059115a001c49381ef028a217a02fc657089613945e4867b08e61c2c20a8cc1195623b4086405d800e002402e88d70c9e077c02e88d70c9e026c2258057000e002402c881f025e13945e4870b10be04344ec80cb03a61ca202ec0091202001c02b885f034a016445680e900ba248c24b8c3f0e5a1b4c0a3805f0e621e0439489c506d2225432b8911103a23bc0528a01099a1a3427984b917de0f8a02ec0070012015c42f81a506d2225404d844b00b2207c09784e517921c2c08680cb11ca0b0c2778b0a80b3002440f8057000e016405d805d01ea02dc4618061124e217c10480d70282235a06bc65705d61ccc18d85f108e2089a030c009000e018446b827310bd018607a805d0176016402b80090cae217c030889504021ccc57880050be10186004890100b203c4491405d801202ec02c8923000e06cc4808911103a23bc02b812f10f6026c02e806111ae217c4ec872d01f61b4c44a8c6316690186225865705d61ccc2f881cb0c420d4c4e88dab06290176004892710be001c09780570012016405d809b124606cc43d890100c2165402e8895021e235c327844b092e244447789d9150a1ca4396811312d61c844e286d30df22cd407380d901b630840ed812304962b0c17780d7054a0b140ae8b6101fa14da087c657018f1ccc06385f081f7272c3948721138a043c39686d312d61cc432784970366018415d8b3501ce06ac57580db16c203ea087c64f02be03f6279876306b503ee29b811d04d21b241ac82e50d2503d60048059003e2472078c9cb0e5e1d2411b405980ae002440f8007025e02ec013891d096213940b8847300b22f646c6853b07620fd427b87b5136e239202cc007001202ec02b8027123a12c442f84e508e6330420a867b0cae016205dc00900ae217c1b388d704e6001a052c0a5124502de174833b02c5026e019800980ae001c09780090136038407e834303c502be45f818110b5029621b8b6a813f0d2404f80fa8137002402b8007013607ec01288a70302216204dc00900ae0d2404d809f04120f9c46b80271232371c42c409b8012001c04d8229014a235c32780271236204447189190366125c2c684370d021f8c3f087810e92053c5b485bd0be9029637a802712362464447858d19a2172417d409b80120d246528056811316cc1b0400980ae001c09780090112009c04d88748113002402b8007025e022404dc1e10d1228e4272870f1b1a1562044c00900ae001c0448207047d0256013811a8113001c02b8009011208a40138919058e166c05b40898c3a35fc052833f01350026004800700ae02240138875108a21bc43b84970366187407a843713b22dac396873109de1d1c3c089a7157a0ef425c8177079d02260978689012a00940448874812b18746bf86890442009443a4089823e0252004c00700ae022405788d7001202ec07888a111fe23f40f582188013347c05d800911fa371c429400980c22f0c09782c707021cb436986f90012125c0b28c35077a32ea004c2c700c22f0c1c0872d0df209340228ac303b624844738173112200241b58bb1117d02be05780bb042603c65e182c707021cc43c080f1092e0594087814e81e307d445440af8cae187409782eb0176112c53d8aff01e202bc39340f186ce2ec40f140bb9a3e08a401382c7123202de0d984371175022630e8057000e04bc3448d7f0112235c078834f063e050c04ac44b1792330427284eb0e1611cc1f88acb082a00dc207867d021a06f41b68017042e025405d80b68287087c11481a3028503c630e8d7f0d120cfc078822188962f2466084e508e60c3c20a867c81e3009c68f8229117a246c40888e300130b7c3278701058e01841bd87290e5a1cbc0b9896b0e421be43a48a070f160d6c6238c4517c60022044c689025e088404480f08453009c47d42218d12195c1b38bcd0cf2346c33b802709be1fb42eb83da8237046c453421f914e073c42c421983660b2a038cbd105960364038890a8427228447f8853042307ac0a2411f8d12195c08f4207804a21d4453811b0d1228a442c888f034a03a455c4203858607bc68e41fb8c3a01ac08d80251afe0d0c45e40898cae112c0fd89f901120d3a0fac0f5058e)))) (q (q (q (ReplayFast.packedGroup 6 0x10632b83670cf500ee00e81e480670eac2d182090aca321c304860f00f10096019801d8012001c097801d0b4a18744fa8025089628d402080e100762b8c40b84e909c219b4679864480770024003812f003a00941eb804101c232ec1de861d13ea014c02a803b187e302c39480e912ea264c42e403b800e0024097801d0c3a27d401283d70082038465d83bd0076014a02ac007001204bc00e802507ae01040708cbb077a230406888be80a7228c3fb889d115622a40d9857700b90106004801d0b4a009451a861d160a014c571805500ae010434583ab09ba138c2908c4107ca33cc2d8825714dd015e00e861d001227d40524055804a112c0048053075611dc06c8ae3097200741eb861d13ea001c46288991a321cac4ec884a80a7002400e80250c3a0f5c4fa800700ae015402980410309014e0c888ae804b007430e800913ea169401280271472046a012c01d0c3a00244fa800700d60094482881111c602ac48f403b801200ec02980af000d015e49481611155015646281911181008e0748956803b0024003812f0046015c02c861d0896007465d83bd00aa21dc0388c73102e0d3c2258aff108a371c46b865705d629ec03cc53b1b5901c60d9886b0fde21c443c8d2100bb264c12d87970e521e8c3ef81af07a624f421885c70bd901560048007025e015c02c801d19760ef44a78055069e31cc02e40558012015c02c861d08962bfc011807118e618e45718817062219b4081805480e3001c02b8059003a04bc65d894f077a017669082c7135a096c394401d80b2112c00480230c3a015c01d8007003a21dc0d9807100f2167c31c8ae30252205c27484e10cda199c64f805d17d901e6003812f012a2fcc46b40718c3a280c19f8bb105d20d5c4e8807102161dda00ec0590896187400480570046001c097801d0b3e18e45718129102e2ecc27484e10cda199c64f864500bb0974470401d800e015c01180590c3a00ec097801d00ba01e404ac44b05e226fc1788657012a14fc00b800f03ae0434014835c812b0bc41fd85b706ba0d8406681e8803b00ec01180590c3a112c57f8057000e0cfc5d882e906ae2744085801d01de01e63e488d680e3112c0e8861b0ca619543338a91003500760038bc31a5600740e884cf00c32ebc46b405d813e001a02cc057037e025401d8007025e161202bc02300760024003868900a605fc31c81931406009c035891b03d60b1c68e885880a713945e686110ca61954018c70b08e60ea46914023804600240188053115e001c43e88610422015c49440318046014c4578025123e001c43e8009025e00c40bd4053800e008c43e861d00a6249407b88c5004a30fc48f872908961b6a029c023001200ec0038027123e029c26d886117620cfc0d289d100b205d2011c00700a6008c02e88710fde21ac05f88648047008c02b800880bb001c0118bc300a6190c030805d1092216c42788550fd620cc206405d812a112c700805c80c324846e288aa80bb20544738909115207240f5857d0a5e01e202bc68b0c71014e01180f700a6112c30e80570dbe21da02bc0071786015c030884a80af001c5e1837d1c021ca436d88be80a7001c0118643004a117c48c40238012001c097805300ae008c018c44b0b3e31cc31c83ab15c60d3c23b851d0a4208b41f280310219008e02b845700a6026c01181cc80af014c035802510ea00944718811120a13fc321805c80a7002401d8053014e015c03840a78c3a112c57f859f18e618e457180f90a3a23e41888d1480c31b6c4f54057801231e40724053804e002443a82c70a86070c45e8c791235008e27f8007014e008c0308819186e1f5c3f28053176a2c8c2e5805709b212845814071826206c201dc009000e04bc01d80710c3a02ec2d282ff13ea28d401386690cde19c408d82a90de61c3c2258cbb01b20eb41de80c70366036c6f3810d002e0be406680cb0c36120429f83fb0b6e13f40cb836281b722ac068c57704b618c2063c8a9117e248406d857704b61c2205dc00900e200ec07380270236034403880e70176001c0638bf511ad031e00383691a4203c4063838a81e322ac15b89510fb2351205dc00900e2039c013803b01762464068c0d10c71039e038836711ae00ec0038bc306d62e0458a886281b7255c06bc0e910b5034633786710551031e1b480c6817700ec0038877013f248445481eb1a56347442d407994c61f5c10a4071807600243458639001201c42d2803b031501c600380790076001c3458bc30136280c1be8729138a17cc26d403b8012027c3448639013e001c09780bb01c202ec04f8689000e00ec06888d717022fdc03840d186d20f1c063c90b058e347414d87a710b902ee04f803b004a001c48d87a710b2223c0e7836911ad027e05d86430012027c0638b4507e5031e06380bb807602ec00483d7118a061400340c78012027c05d83d7007606440b040618c86300c48680610fb902ee00480bb0b3e027c01d80c710fa0b1c00483ab000e21844da8d1d0e5e076c2c1874917a615a2063c09f001202ec6b483f28177001c01d8079817624a443e81eb00f102ee00380bb10e21fbc43580bf90f204dc42240bb814e008c40c890d186e1f5c02985cb00ae217204fc025123e00ec01288e3120a204400384ff0012027c43a80ab87ae034204fc64311c6) (ReplayFast.packedGroup 6 0x7020a7c83d004e246406b88a90412249411383ab11d209ba0a4c89115a6216a018c125006103c630481d5066101b6078806c81af007406b40cf945e17240f787c50f7626a450980ce81af248c0a3800101ae20f20a3cd79144901ce08486f28017002c039403d801600f2019c00b0065051600581788287002c0aa40ad801602b20a0c00b02e103e600580f8827b002c675413980161f6a09bc00b191d04d60058a528263002c3fa412b80162372091c00b0719038600583928153002c53340a780160e42050c00b07d9026600588e4812f002c510404f80160282025c00b007e1eac1f683f707f200040278122807f002c1f683f707f204bc01f87b3003a012c5af403f8016009c3db803f0f3e0e4466a84b90f32024632181a5130100fe17e80270f6e04bc01f406586ce02ba027c4ff024a0382025c013097e002c32e80270f6e0e341fc8d810e1d00fe005838d0722043423b401380161eac1c683910926297c05387b68017001c095800b00261fe43148803101a00fc05440138122026404b8013009e012c23f806509de002c095831f125a0ddc321864f104633745844129841e14e46d24117822e067c547404985ae0a6200ac0a90c4d002e0058823009e012c2bf8627026a11fa005c129144a1f144d4812b00160124404849b0fd200545e440498016325c40d8049144a002c3dd8a130f8a26a43dc89c50261005606c8109002904c6272812b0132025c048804f009611fc5e4870f09de03641ca8ac90a5e2c242a285bb008200564ab87f88017005400580130002297a024c575009e01241f083ab0b16206a095c099012e0244027804b025604c209ac4ef166104c601389dd144504ae31087fc8253005400580130247009c3db411f8afe251a08ec1070765046e0738626821f1f143dd89a91426263c0f785c9167503f625c8d6081cf1eec4be87c512aa039a039c44d08de01ca07dcb1b0f8903de5ec83b5141e004203dc6270f821d243dd897d0b9a2ed44a386650bee191c287807a81eb241c62440738c2a113c039839080570df4015837a81bb03741e540f180ea0d043108127192229b40c4815681df289400340e789ae02f2072cbb5098a135c4f98bcb19ad032e0a480cb030d038e30a853d006103861fe801b002200641c6839108e501ae01484750c1601aa06fc2ed0a49036e32c81dc81a31cec3ad40cf86120c0406c86011071031e013883a817f13846d3401d8c46007205ec4c506f60df40cd8bca8177352431640b789361ba2029c0cd019e014a057c6570cf102ae32c835c814f139423940a58376000204fc09f027204f4528409f998e0df409a8d42813717541c4409585ea2ce2044c205044d020657a897f139501ee20184d880f307c45604073920e159a038c9850cc101ae1fe801902f1019625a89fa80c3196404440538cb23422026c7b9138a300a00fc027000e013400f891b1022241427f858b0c4e1ee43e289c512aa038a026c0271076014c02688751236238c408890500c2223c03288a7000e162c043899c80cb0dac363406180ba246a02ac2c31859014e00380270077350448d401f8002007c41d40218c86162c1dd400985d20cf45524007804a002400e8053124e0eac01088c3000e00ec02a84e10be21394655822719e62f0c0ed887b06fa1cb437c808080ab0094004801d00a62b8c4934053803a00ec012805500a613a42f884e5084e01746da889480a700ec0128055003a0024029870f0752109c3994053807601540128009003a014c33d80211186001c02e88950bae177c5af885f034a0df439489c509ee1a042bb85fd03390176161837b0e5e1d246a34055803a01544568021118607b40034055803a001c012803b06ce235c327805509ca077a02ac01d0042230c01d836711ae0b7c3278007004a115c40f8055124630fc258872908ea05c44b58721138a0c4c1858a071aa61e2c34181130436099c27781d90c12120202ac025003a0084461803b06ce235c16f864f10be001c22b881f13b21ca44b58721138a281c6a9878b0d06044c10d84b104ce13bc5e481711b8612041898d5c804300740108025007600241d58055112a0174456800710be05140ed8ae3044e17c202ec5db06d6083c11385f10d4d015600e8007001200ec0128021192e248c0d9828900ba22b402a84e10be2217c65580e919e601ea02ec01d00760094010845705d2015427485f1084e12c431088e080ab00240128ae30043007442f801d124e001c0d2802100aa22b40748bd111ae00ec32b8025003a001c34682030179016631089be80ab00ec012801d0d1a015444a836b090a13a42f884271a05015600e8923004a001c02a80b712a221ec397858f00af1d246a24055803a00ec02b8007034a0d9c03040218012007401d802500a6139400381a5124e207c0978055115a03a41018bd1112a235c178836908520a9c20e85d70bbe2d7c226802902d21c2c08680a108aa0334220851f06c20a5c149814501820084039887a80ab00ec00e805500af0b1c161887b0a06225202ac01d124e002401d802500a6139400381a507021cbc3a48055112a0dac281867b10f616ec5f04055800e069400e83810e5628fc39489c5001200ec012805309ca037c49385c905120d9c05b887b03ce0194147839504ce11cc22683b680a71394308874d084d)) (q (ReplayFast.packedGroup 6 0x2743e289a902b2058615b8023053504c607680fb10520ed4226812b000e18a432187b9138a058444180db0c3614ec0988be911e905860198881000e03b431487b9138a25ac5038b07159104ae095815991060536327874f013b027400340fb8de60364084887f0066220400380ed0b2e03ec31540ed81da0534003844b093620a423a80331102001c06c8109009221fa0a6c597000d03b600384950972055444b8597000e1ef431340e3807219e205ac2f319fd00ce0038c310065023e2f084150e1d00ce003808f112600cc44287f3145e1f14056c087108d023e0038541015a20a401987f30afe28943dc87c512ea27144aa89a90d0217f46f9802b06020c0c37681c701da07ca016c301159e30a416d82dd005a2cda02fc1a7000d00ce0198889004e223c43f8007011e20a424d84bf108d00ce013888f10fe02d4414805f0066218c071814d000e12640a8c15508960502071c87f004e223c05a805f01c620a4174800702a212640aa803115c61c3c2258621075211d430d830f0a7a295a0a8c027111e02d4414887f02a2017a078c2231b95038e447803310c6001c41482e9108e0694093815906320f9c085803f148e001c24c81550062112c310861b01e2038c0b681730f690566414888f05d2001c0ac849902aa00c42258621170e05020acc88f105205460198863029b211c0d28a47000d04b60ff8c74824f113c08183191a0a25a208cc1550de5032624c84be814b14ec0e440339052029460e81a5000e0ba40198cc91125017e0038027111e0f0c43f82e9110a225c09380a50232017c01980c8823321fc013888f024e0dbc052c33b0232029413a412790c634bc44b40c981c2224a05ac08f10fd02b60048862814b2744085876c812b174c10e406f89c227da036c70b18fa11d2034c5d90ba6006201ec1cb02aa00f423d40098682002403480b5029a188405240098012049c1a0832b07b22f1a034c009024e0d040ac8aa900ea01bc5e3823d0466013c0cb83c116550026310812706822a9430c8009178e1204554816102ee358a004c06d001215040dc4009800e188c00481d107820a14034400980da0d04552861700122f1c056812c80d3049c004806d06820cbc55282d50c42025453681d1078215fc53c832d0f8613bc3c0806903a62162034c9c910921e64034894301b203240a841d7810e1f120eac7c5135225543dc87211bb1074e4b18a7883a3009c03688fa839f1ffc426417582ee05d402741cd889e029a0e5c155134103de08580f6815b082c056415b80ea056a050c103021602820e4c5a314dd070e514814b038330240aa41bf802e0502052cb13024e0294328402d805e00b4184418d82aa19d203dc4bd031900960128cd1111e01ec230891e80f701ec1b3802519a22814468407b800e0094668857f111e204447181bf123e01ec31341bf800e0094668857f014600e433c86770ba606fc42c81ad146d01ee073807b146d06fe0b881570fd9028e48d802500ba223a012c0250b76007448e80a3123e0dac33e86770ca619543f6815710b206ee2bf85088147216400e891d004a204447185cb144a1f143dd895512fa02f2012c0070afe0094466891e804b00941b586770072246c2c5836b004a19dc33e86530caa1fb40ab850910b10096012891f06d6177c2eb87ed0caa19e40b88859014615d428480068147009448f85df0bae1fb432a885906d619e40b885db1236332c51a891c804b009448e80a311a2192408f4117804a06c448e40258c460092051c007022e06c41758365123e06ec32a89950cf212bc25683610146186a08bc621117a001c1b286071022238c2a1857f036221d448f81bb04021b1c4ca8679093e2bc441d891b097205c442c80d9145e06b406281170f721f0c52489c50f020ae454d41bd961e001a0ddc365123e195c48f86771a36175c3f641b9825e007a0d8c64304c506ae0b88157030d019e22681651269013639c8066802b013400a40e1809a0382015c04d0055039e02680e680f7013403d40e5809a039205ec04d0179021e026808683470134288419f809a07220cec04d0731064e0268bbc831b01344f9418b809a2b5a0c4c59710dd00e600380390cae009c0c2c2bf11a100e60c486530caa0ec43078567007206140c5801a807319543298611007200442748478830b06140c5c4e91b19061632a8653030906263358d8c830f006400d80110095061600c804a8303112c64c417f82aa19e2070c5c501c105ee0aa88588003149c00041798a5200020bbc1bb000105d60dc800082e713dc000417189be00020b4c5230001059626e800082c71484000416189f600020afc51d00010576271800082af139c000415589ca0002018c6110ca61954018404d800e05542fc804d144905562bf815512ea09aa0aac4210ad9025e1d58096829f042c1d7408f85d20cf40474149928e17f414c412584fa175414f411b94962762068c401074a034421f40018002216c00e89231212239c40a811b003a15fc49140e18b16189c4a387bb0bf2284c4be85450a8e199426b8887005e13541ef40ad8b462a2a054c3ab00ea02b40fc820b12ee02a206bc53b01c10006003800101ae1f144aa851b1079035e6e08001107a2f0c06b8cc91241035e41e80271232188c06b88a9124a053c0928ae311fa23a42cb814906d6) (ReplayFast.packedGroup 6 0x42c01f8104816f0b0c633801d1476217a056c0ad016d037e06f80fb063505be091835e81f703ec0e64097882a10642394023812e008a05fc0bf004501ee03d802280b7016c011416d866e008a0b5c1c3004504960928022829f053c011416185123342005c00b0045014e0298022808f011c01140f381e6008a06fc0df0045022604480228137026c0114005800a008a0a5c14b0045056e5148022828b10a401141218242008a09fc503004504d66ac802282630a24167412d851205aa094ca83004502161448084824f09f401141238bae008a088c369004503f61b2802281f7083401140f9859a008a07bc201004503d6104813481e714f413d40e38a7a08bc13f81d88153168c05440c7961e067c3e2402d8f8a1eec4d48a13005902960918476809303640244097841e04241d5809710a204a465680a50acd02fe084836b0e0600f418d408f811e20aa04bc615167a025a05cc025114d02de07a8022816b0dac0114063841e008a02cc06300b2001c31487c51bfa2092031c00700c6210c02c811080c7018c320800700b202e2031c0c702aa01640038063107e02d44158629017e008c0a580b6817f001c02c8c58816b031c0aa8059000e02d402080f6816b031c0aa8063107e016400385d30bb2061c05a88350b2e18943e2895500c620fc07185db017d038e06380ed06d602fe4978022816f20940ea882e80c7001c02c80c70a5e15e431287b90f761f044e28a130e922e4c6a2882f0046018c03d40658362001a02cc059016d018e1b3836910561e9c0114059800e15fc31180c70c82190c3278843105e189c3e0874900b220fc03181c300460b0c2f785bb01f203b202cc065105a001c2bf86270f821d243dd8a130c86210c327882f0bf2190431180c71a8a008c1b4807b1812016435186790b6202fa03dc15501da0cdc2dd85d7030e15141ca806e80cb001c019c57f0c4e00cc3dc406380ca001c063882700c600e407d84950a862e042258835105a20bc49a82f10c42238405f4063904e0b1c003862300c61f9c4188843161e233451b87c50f76172c2df81b5034225544be8c1300f62c8a032c00700ca210c32180b9000e031c24a857f106a35b41d585a300460814439856880cb001c3118c09018e01940798495089620d449a80bf0ce633ca032c0e300ca02fa079c0f3104903de0d3882e81e7001c07e882b0c5203dc0ea80f3004503f60d6836b06ce008c58a882e81f7209c61c800681f32094003857f01f2008c1b58369105620bc0ea862681f302cc00340f78c521f144aa82c312a2271c41240ed82aa19ea062c599000d02d62268934815b07f401140a59a0a0fac30c844f089a10640a240a1840a008a04ec2c30b2e30b204ac8ab0b222282047c12f003a22b424c84930936229c450808f02aa2b8c45580950c4e1ee44ba80a11b520272050c01d115a18840198898813b0554225806d13b9023e0478848812b00742c588ac811f0074456849b1142124c453809515c6023c4554095915e12e4048408f915e0074456849b113a0382043c6a30045016617880c508960162032c653142d018631080b4809b195c01c88d4806715fc4e2896b04c617f412d832515261a12011c007144a008c13b88968047009c447809d1106195c003862300660134098887f056e0184011867b17b202542ec808f02d603dc444812d0eda0f9c052835280470184414809d110604c443f82eb004600cc0038623097213840aa84e90cda06cc5c887c711120eac679822706a6049c0964061813a220c098887f05d60adc32b800702120c6c42381ff025a00f422781ad0abe12e43e380f91111013600388850fe6224c51787c5010e211c04e888305d6223c01180650cda018404785e1082a0ffc33785bb006622040038893145e1eec50987c50d5a25542c58885015a0f4c0768863071e20a40d7852f0a8e15140ed802f009a0c6c06c80a1027e07140c540ed800e224c4e18a2e815b0694414810908f501860328023000e224c51787c5013a220c44287f300c2021e056887e80c30fec336866f05d61b74030818f010e06fc0b74087889e05ba032c007112628bc3e28023013a220c31188850fe6211c043887f03820102011c09d1106195c00388850fe6211c0118677056e019444981d7145d019604e88830cae008c0c68007108e06b433a84b90f8e222427084e9172233cc431857f1bb5008e42380331102001c44287f302b6222407685970c5a1f144d480650046021c414889301f6138404a4065813a220c4238657000e21fc15b806501fa05fa0adc5bb013a220c4238657000e22143f9815b012a224c51787c5010e21fc15b82eb1a362e442d980ab02060c6c0ed8a3082b70fbc1fd84e1089a24d42f041598afe001a0a6c109068e056a098c0331102001c44287f3025715fc00a40b784c6001a04ec2bf000d023e0198881000e03ec414809d112602dc3e289a90256220c0b08657011e19ea095c09d01f620a40198881000e224c05b87b90786050a04ec70f0066001c07d80ed0762027444b86290f722714321844d078619fc5c984ef1106053447a409d8256181c07d88290066220404e87c50f8226a43a481311106058433d85bb07862da40b987b5029b26dc04c413181f60534414412b889a0ed407d8829006622040958131112e00e430d85550cf6))) (q (q (ReplayFast.packedGroup 6 0x1c3a027c657005e021c37d8123030d01060128007125e1cb44de804102120164007803e808300941b382eb011a0c6a01fcd850c59006e00c801b007e010402b8007004a16e406480588083006400d803f004a01040038579145e1f144aa8007097630fc0cc814d00b1010601f80251182015c02781ad068e042403a8adf14162354089837d05be27ba01fc0070afe009401f804106ce02d416088d48083009402b8041004a042402c81a500a101060aa815115da07dc18d403f80ae001c2c586270f8a255449780070b16189c3e2895502aa02d400b810913b2016200dc019000e00fc517801b00820162027c04f00b101063e2895513b2015a01fc8790036016402080530f821d2443c803f004a001c01880ed0b3216ec69b4053837a21e201fc01b00b2001c1b380b500ae00fc0d28ddf0e5a26f41a88b8111a9006e012801b02aa01ca00dc00700ae020c2844019800e006c00c8c2f10f901060d98d31000d006600c80070036189c3dc89c5004a014c1a3810917262364175804080a7006c02880b71085014625d80068033006c01280070976006402b401b800e162c4944019833206940a688428023059408480110036006405380a4808b031c0034043969601aa020c13d032900ee04a8066801f126c0074039800e046c02b403380ca24a2017c4e902d900ae021804515d21fea012c027000900862c382bb146d007e2c5810f0c4d003618486e10601001608b80050e5a26f40774005800a05841bd4005800e247c01d8033001a21d401088d11022044402b8041003e229c363813f01ee016c02c88bd004a00140d2891b0fda29242c58a2f093e02c42f487b90f7625ac4e28a130d022e3c2fe85f906460c942a38545022a071c017819d01a1007e02b802111a2247c088803b001a21d432b80070c46007c48d83a7014200e40d580f901121f3c092401f85fa238c40885410056007a020c02111a2247c088803b0cae01ea01dc00700ae013c00f803b138e1cb44de8729138a00cc31485070d0900ce019816100a2001c3118c09006600ec01088d100a6229c0068875123e0acc07b81211236001c0d5858b145e01043e085bb0e9217b2029c0330076007c48d88e310220bf402b802b815a001c51787c51352255401580dd00f20c22028c0330076007c003891b05660084468891f014602e40b08a2f0f8a26a40288053035605ec09080ad17a9014e019891f02c200844688111015d0146019803b003e013e112800680770acc0068875123e008446880070c46058401cc15b029602840908c09035500ce0ac8514804b08240a5800503550036003803b018a001c4718811001a229c31387c5033e015a006c91f0042234401280070c46302400688df05d60d9c0a581ab02e2049c055400d804a001c3118c09123e00844688367001a052c09a80530355003648f802111a2009400386231812015c061800d058e0d9c062823b0cae04c409680690cf606ac0ab815f02d2058c29c8085007203fc066803303b60f9c11683528073030c163802111a20bac48f8367018a0c6c68b81db0066034c06a8a7b0c420b1c06280070476188c1a9837b02a61cb40288dc880670bac1b3865711c633741b0826705022e24395872d147e1be4146824f048e01f403f80510182013c0be8373032622f2010c0070c460d54040401788ea2bb406f4013889a059423a400f8026240c00784b90122015a007c0131206008409787530896190c007808f0302050402b81a500e212ec2dd85750125003e097808b0ea604bc007808f00ae00840c0803303fe1bcc251812f161e189c4378575067608c403b400f8026240c01987530896003c47f853b00c211cc05d80db11960b644c48299129625042ba87d10f76252458785bb139e21ba007c2fd0066003c00b812f00421d4c2a083b9021a11ea019c12f0c421d4c225814100da0f044ee4013804204bc3a9844b093205540c086f30e1611cc01c8033116e188409b80611b36004c0b984548117027c47840218ea6112c24c815d00420264239840f0002022c31083c1134d008624c812f09de1d4c22580cb11fe057401089031b0a025c31387b9138a2b2446581450082033c047402189321d4c22580cb004223fa065c15d143102ee0748056815b03ac07488a68117032c37940838af2161c43c4081830a2472033c01d115900fe081803f10d20d9c43e808b01f900fe2bf803f00ce02ec05a4067807e015c3f7886b10fa039c314403f80ae009c43a803f035a126424a882710de04242258d051bfd00fe0138875007e21f40aa8057089601cc413849b034a21bc49a8dfe807f015c040835500ae1974041802710ea21ac0828109007e209c24d886f01c20eac03380ac820b015c01388750de612e416887d1137a189c0c4844b10d60f0c68280e181c221e2081c01d10f503ee26b80bc816f069402b407b82ae05b202bc0b710ba01ec00e885f01f615e402b87c081f700740db407b80f6218405b885d0b8a009c42c801d10be01ec43080b710ba28943dd897d0a5e15e45098545072a190c553865e80f7007442f8a250f722714081811101f6195c01388590f76284c00e885f016e21742978579181201ea081cb93109902de081884d003a217c05b802710b205ac0d888608207007415f885e81f70444013808702de02ba01fc1090206) (ReplayFast.packedGroup 5 0x15c3e2895512fa004c06c857f00920a6426b87b912ea180401a88b30179004e44e87f701f622ba006cc31007a04642bf86270f7625f4006887d042a1bca006c01900261bcc006801580122312006c57f0019004e2bf86270f7225ac18f803b0056004c4798014802715fc31387c5135200ec56c81db0f721eec4be8215003225ac18f802b05ae00942bf803d0026268400d847b15da04e400b80e302ea094c079809d006d00ee44e87f7007622ba019c347006500f600381bb00ad00ee0738056807315fc2e68148806f228446d8015116d000e06b8002806703d400140238046000a018c063000500be0a58002805b24d400140258152000a005c00b0005007e04d8002803704ec00140178762000a008c5630005003631389450429000e00681910005003e0ae8010801b00cc32e8003804a003c0018929115e00e44218007104223cc00b8015118a115c006800910f9003600386270f76284c3e289a9007207ac634819f001a0e7c01640178b16001a001c00f002e015c003800300760094311801b003e30240aa80290cae0444029802f1bd6061a014c167000d007e00386270f8a25543dc89c50052226c56484bb139613bc0cc815502f1006e02a80068007001c31180250036007c47f849500be235460480290006015a00fc01b004a001c3118a2f003e302401880298222013a00dc007004a05546c286270036007c01b8057007e195c0144037804a00e402c81cb02aa012c083811d08f62bb401e8043006e04a4018c03f00ad006e0038d850c4e1f144aa8025007201640e58155103223ac00a8c4f1182235402682f1125e04440148053005e012c0838042802f001c0078025002e0554018801b008200e402c81cb0306012c05980298222011c01480d9028d014614c85fd04c5010600d8007004a00c40aa88ab0b16189c3dd8a1300ba04440a28053005e16ec0c3806f072a29a200dc00700360afc46a401b800e162c31387b9138a006a01fc1d50ffd006e5c981cf1135005e00b80198072016200bc017001e22ac42e88eb1032001c0228879001204ac4604017800e28bc3e289551396015a007c057003600640038041007e30e401f8051016a001c2ce8025001e016408480170a120552028c8df000d00fe012800700a224bc39689bd007e05546c2862d001e01cc02c403f80a224bc39689bd0e520094003803f001e125402c88cb10de16e40a188b6807f00fc0034051800e361428480071b0a02d4012805100a6061c0178613017e016400784a30c59014e329812301d90146012815507de37aa020c01b0032009400386230cae0d9c020814f005e0ee40278c0902aa)) (q (ReplayFast.packedGroup 3 0xca000c00d01b2015c001858700020a6458786010f7225d401a81330089000601e800b02aa1fdc44e80030b0e015c58780090f721f040108975138a1d240cc819b03520b1c01e80f10bea17bc21684050002068c5f4400b8fee227400182c70b0e015c4578b0f146e1ee43e287bb033625d44e2895512fa03c40724003801a03642bf8051000615fc0598009807a055401780288007006400680570afe28943e287bb12aa25f400980490006005443e40038032003402b80d9144a1f144d489550f7625f4009830903b615fc14c85fd0202041c001801d0072346408f800b097216ec01680110b5a002451287bb001a) (ReplayFast.packedGroup 1 0x138005000e02cc00c80010006042401e801d004600c437985ad003e003a001c0190212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h78 h107 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨Z267,Z4000,Z267,Z267⟩,Z1064,(R (R u107 Z2219 107) u108 108),(R (R u63 (R (R (R Z3233 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z470,Z4111,Z470,Z470⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2436,Z3524⟩,⟨(R u7 Z710 7),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u56 (R u51 Z2653 51) 56),Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,(R u37 (R u7 Z1971 7) 37),(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4022,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1128,(R u37 Z2278 37),Z3327⟩,⟨⟨(R u107 Z523 107),Z4147,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1355,Z2475,Z3589⟩,⟨(R u32 Z768 32),Z1729,Z2688,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z974,Z2055,Z3105⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,(R u32 Z1196 32),Z2335,Z3395⟩,⟨(R Z569 u28 28),Z1428,Z2541,Z3645⟩,⟨(R (R Z808 u78 78) u96 96),(R Z1814 u115 115),Z2758,Z3862⟩⟩,⟨⟨⟨Z161,(R Z3978 u78 78),Z161,Z161⟩,Z1020,Z2135,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4084,Z446,Z446⟩,(R u57 Z1250 57),Z2361,Z3452⟩,⟨Z605,Z1498,(R Z2588 u122 122),Z3708⟩,⟨Z869,(R Z1868 u108 108),(R Z2802 u120 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,Z2234,Z3302⟩,⟨⟨Z482,Z4118,Z482,Z482⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2442,Z3563⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1677 1) 37),(R u51 Z2657 51),Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3941,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u51 Z932 51),(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4027,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2299,Z3335⟩,⟨⟨(R u107 Z535 107),Z4156,(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2484 u108 108),Z3614⟩,⟨(R u32 Z772 32),Z1749,(R (R Z2695 u115 115) u120 120),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3962 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 (R u32 Z1202 32) 56),Z2341,Z3424⟩,⟨Z573,Z1435,Z2564,Z3656⟩,⟨(R u1 Z817 1),Z1825,(R u56 Z2766 56),Z3868⟩⟩,⟨⟨⟨Z181,Z3983,Z181,Z181⟩,Z1025,(R Z2142 u58 58),Z3188⟩,⟨⟨Z452,Z4090,Z452,Z452⟩,(R u121 Z1265 121),Z2372,Z3475⟩,⟨Z641,Z1535,(R Z2593 u122 122),Z3715⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1102 u30 30),Z2238,Z3318⟩,⟨⟨(R Z491 u78 78),Z4126,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1328,Z2453,Z3569⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1703 65) 101),Z2661,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u56 Z2025 56),Z3085⟩,⟨⟨(R u7 Z344 7),Z4034,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u101 Z2313 101),Z3351⟩,⟨Z547,Z1389,(R u57 Z2493 57),Z3618⟩,⟨Z776,Z1755,(R u101 Z2732 101),Z3833⟩⟩,⟨⟨⟨Z141,(R Z3967 u78 78),Z141,Z141⟩,Z997,(R u121 (R u107 Z2102 107) 121),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z422 65),Z4056,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1232 u96 96) u120 120),Z2346,Z3433⟩,⟨Z593,(R Z1442 u96 96),Z2568,Z3665⟩,⟨(R u65 Z847 65),Z1842,Z2771,Z3876⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,(R Z1044 u5 5),Z2161,Z3200⟩,⟨⟨Z456,Z4098,Z456,Z456⟩,(R u121 Z1274 121),(R u63 Z2385 63),Z3501⟩,⟨Z653,Z1590,(R (R u51 Z2618 51) u59 59),Z3752⟩,⟨Z884,(R u101 Z1892 101),(R u56 (R Z2882 u55 55) 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,Z915,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z328 71),Z4017,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1117,Z2242,Z3322⟩,⟨⟨Z514,Z4133,Z514,Z514⟩,(R Z1338 u122 122),(R Z2460 u64 64),Z3575⟩,⟨Z758,Z1724,(R u56 Z2665 56),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z969 u115 115),Z2029,(R Z3100 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4039,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 (R u32 Z1191 32) 56),Z2329,Z3384⟩,⟨Z553,Z1393,(R u121 Z2519 121),Z3633⟩,⟨Z791,Z1761,Z2748,Z3858⟩⟩,⟨⟨⟨Z155,(R Z3971 u78 78),Z155,Z155⟩,Z1011,Z2119,(R u121 Z3149 121)⟩,⟨⟨Z440,Z4063,Z440,Z440⟩,(R u57 Z1242 57),Z2351,Z3439⟩,⟨(R Z597 u108 108),(R (R Z1469 u30 30) u31 31),Z2579,Z3690⟩,⟨Z859,Z1854,Z2796,Z3880⟩⟩,⟨⟨⟨Z190,Z3993,Z190,Z190⟩,Z1054,(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R u121 Z1280 121),Z2412,Z3510⟩,⟨(R Z675 u30 30),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u51 Z2649 51),Z3757⟩,⟨Z894,(R u101 Z1899 101),(R u57 Z2923 57),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3913,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4001,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1067,(R (R u107 Z2220 107) u108 108),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z476,Z4112,Z476,Z476⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2437,Z3528⟩,⟨(R u7 Z714 7),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u56 (R u51 Z2654 51) 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u51 Z924 51),(R u37 (R u7 Z1973 7) 37),Z3052⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,(R u7 Z1132 7),(R u37 Z2285 37),Z3328⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2477,Z3591⟩,⟨Z769,Z1732,Z2689,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,(R Z2061 u120 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z387,Z4047,Z387,Z387⟩,(R u56 (R u32 Z1197 32) 56),Z2336,Z3397⟩,⟨(R Z570 u28 28),Z1429,Z2560,Z3647⟩,⟨(R (R Z810 u78 78) u96 96),Z1818,Z2760,Z3863⟩⟩,⟨⟨⟨Z162,Z3980,Z162,Z162⟩,Z1021,(R Z2138 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z447,Z4085,Z447,Z447⟩,(R u57 Z1251 57),Z2366,Z3454⟩,⟨Z609,Z1499,(R Z2589 u122 122),Z3710⟩,⟨Z873,(R Z1869 u108 108),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z306 7),Z4006,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1080,Z2235,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,Z1320,Z2444,Z3564⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1678 1) 37),(R u56 Z2658 56),Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u51 Z935 51),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R u7 Z341 7),Z4028,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u101 Z2304 101),Z3337⟩,⟨⟨(R u107 Z538 107),Z4165,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1378,(R Z2486 u108 108),Z3615⟩,⟨Z773,Z1752,(R (R Z2696 u115 115) u120 120),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3963 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z994 u28 28),(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1209,Z2342,Z3425⟩,⟨Z575,Z1436,(R Z2565 u58 58),Z3658⟩,⟨(R u1 Z821 1),Z1829,(R u56 Z2767 56),Z3873⟩⟩,⟨⟨⟨Z182,Z3985,Z182,Z182⟩,Z1027,(R Z2143 u58 58),Z3192⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,(R u121 Z1268 121),(R Z2377 u78 78),Z3488⟩,⟨Z644,Z1544,(R u51 Z2610 51),Z3726⟩,⟨Z879,(R u101 Z1889 101),(R u56 Z2878 56),(R Z3897 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z320 71),Z4011,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1106,Z2239,Z3319⟩,⟨⟨Z493,Z4127,Z493,Z493⟩,Z1331,(R Z2456 u64 64),Z3570⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),Z2662,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z2026,Z3087⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,Z1182,(R u101 Z2316 101),Z3352⟩,⟨Z548,Z1390,(R u57 Z2497 57),Z3619⟩,⟨(R u32 Z777 32),Z1756,(R u101 Z2736 101),Z3835⟩⟩,⟨⟨⟨Z152,(R Z3968 u78 78),Z152,Z152⟩,Z1004,(R u121 (R u107 Z2106 107) 121),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4058,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1234 u96 96) u120 120),Z2347,Z3434⟩,⟨(R Z594 u108 108),(R Z1445 u96 96),Z2570,Z3666⟩,⟨(R u65 Z849 65),Z1843,Z2784,Z3877⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,(R Z1046 u5 5),(R (R Z2164 u108 108) u122 122),Z3204⟩,⟨⟨Z457,Z4099,Z457,Z457⟩,(R u121 Z1276 121),(R u63 Z2392 63),Z3503⟩,⟨Z656,Z1591,(R (R (R u51 Z2619 51) u55 55) u59 59),Z3753⟩,⟨Z887,(R u101 Z1895 101),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3928,(R u65 Z33 65),(R u65 Z33 65)⟩,Z917,(R u101 Z1940 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,Z2243,Z3323⟩,⟨⟨(R Z515 u43 43),Z4134,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1339 u122 122),(R Z2461 u64 64),Z3577⟩,⟨(R u32 Z761 32),Z1726,(R u56 Z2666 56),Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u56 Z2030 56),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4040,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1193 32),Z2330,Z3385⟩,⟨Z555,Z1422,(R u121 Z2523 121),Z3635⟩,⟨Z802,Z1763,Z2753,Z3859⟩⟩,⟨⟨⟨Z156,(R Z3973 u78 78),Z156,Z156⟩,Z1017,Z2124,(R u121 Z3150 121)⟩,⟨⟨Z441,Z4079,Z441,Z441⟩,(R u57 Z1244 57),Z2353,Z3443⟩,⟨(R Z598 u108 108),(R (R Z1470 u30 30) u31 31),Z2580,Z3691⟩,⟨Z864,Z1860,Z2797,Z3881⟩⟩,⟨⟨⟨Z258,Z3996,Z258,Z258⟩,Z1056,(R (R Z2169 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z461,Z4105,Z461,Z461⟩,Z1282,(R u107 Z2415 107),Z3512⟩,⟨(R Z678 u30 30),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u51 Z2650 51),Z3758⟩,⟨Z895,(R u101 Z1901 101),(R u57 Z2924 57),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3914,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4003,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1072 u69 69),(R (R u107 Z2221 107) u108 108),(R (R u63 (R (R (R Z3236 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R (R Z1312 u28 28) u58 58),Z2439,Z3530⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R u51 Z2655 51),Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u51 Z926 51),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4024,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1135 7),(R u37 Z2291 37),Z3331⟩,⟨⟨(R u107 Z526 107),Z4151,(R u107 Z526 107),(R u107 Z526 107)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2482 u108 108),Z3596⟩,⟨(R u32 Z770 32),Z1734,Z2693,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3960 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z991 u28 28),Z2064,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1199 32),Z2339,Z3412⟩,⟨(R Z571 u28 28),Z1430,(R Z2562 u58 58),Z3651⟩,⟨Z811,Z1819,(R u56 Z2764 56),Z3864⟩⟩,⟨⟨⟨Z163,Z3981,Z163,Z163⟩,Z1022,(R Z2140 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,(R u57 Z1253 57),Z2367,Z3456⟩,⟨(R Z621 u5 5),Z1531,(R Z2591 u122 122),Z3712⟩,⟨Z875,(R Z1870 u108 108),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z314 7),Z4007,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1097 u30 30),Z2236,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z487 u78 78),Z4120,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1325,Z2448,Z3566⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2659 56),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z938,Z2011,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4031,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R u101 Z2307 101),Z3339⟩,⟨Z540,Z1381,(R Z2487 u108 108),Z3616⟩,⟨(R u32 Z774 32),Z1753,(R (R Z2698 u115 115) u120 120),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3964 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z995 u28 28),(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,Z2344,Z3427⟩,⟨Z583,Z1440,(R Z2566 u58 58),Z3661⟩,⟨(R u65 Z840 65),Z1831,(R u56 Z2768 56),Z3874⟩⟩,⟨⟨⟨Z183,Z3986,Z183,Z183⟩,Z1028,Z2148,Z3198⟩,⟨⟨Z454,Z4092,Z454,Z454⟩,(R u121 Z1270 121),(R Z2379 u78 78),Z3491⟩,⟨(R (R Z646 u69 69) u78 78),(R (R Z1547 u78 78) u96 96),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3733⟩,⟨Z880,(R u101 Z1890 101),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3898 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z913,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z321 71),Z4014,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1109,Z2240,Z3320⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R Z1336 u122 122),Z2457,Z3572⟩,⟨(R u71 Z749 71),Z1712,Z2663,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3948,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R u56 Z2027 56),Z3096⟩,⟨⟨(R u71 Z365 71),Z4037,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 Z1184 32),(R u101 Z2317 101),Z3359⟩,⟨Z550,Z1391,(R u57 (R u51 Z2499 51) 57),Z3620⟩,⟨(R u32 Z778 32),Z1758,(R u101 Z2742 101),Z3841⟩⟩,⟨⟨⟨Z153,(R Z3969 u78 78),Z153,Z153⟩,Z1006,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z431 65),Z4059,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,Z2348,Z3436⟩,⟨(R Z595 u108 108),Z1447,Z2573,Z3670⟩,⟨(R u65 Z853 65),Z1844,Z2786,Z3878⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,(R Z1049 u5 5),(R (R Z2166 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨⟨Z458,Z4100,Z458,Z458⟩,(R u121 Z1277 121),(R Z2404 u43 43),Z3508⟩,⟨Z663,(R (R Z1603 u96 96) u127 127),Z2647,Z3754⟩,⟨Z891,(R u101 Z1896 101),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z919,Z1958,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u71 Z331 71),Z4020,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R Z2247 u43 43),Z3324⟩,⟨⟨(R Z519 u43 43),Z4137,(R Z519 u43 43),(R Z519 u43 43)⟩,(R Z1340 u122 122),Z2464,Z3578⟩,⟨(R u32 Z764 32),Z1727,Z2667,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R u56 Z2031 56),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u71 Z369 71),Z4041,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,Z2332,Z3386⟩,⟨Z559,Z1423,(R u121 Z2532 121),Z3642⟩,⟨(R (R Z805 u78 78) u96 96),Z1765,(R u56 Z2754 56),Z3860⟩⟩,⟨⟨⟨Z158,(R Z3974 u78 78),Z158,Z158⟩,Z1018,Z2126,Z3158⟩,⟨⟨Z443,Z4080,Z443,Z443⟩,(R u57 Z1245 57),Z2356,Z3445⟩,⟨Z599,Z1495,Z2583,Z3696⟩,⟨Z866,(R Z1865 u108 108),Z2798,Z3882⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,Z1058,(R (R u107 Z2217 107) u108 108),(R Z3210 u122 122)⟩,⟨⟨Z462,Z4107,Z462,Z462⟩,Z1288,(R Z2432 u127 127),Z3515⟩,⟨Z705,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u51 Z2651 51),Z3759⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,(R u37 Z1909 37),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1075 u69 69),(R u107 Z2222 107),(R u63 (R (R (R Z3237 u31 31) u55 55) u59 59) 63)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R (R Z1313 u30 30) u58 58),Z2440,Z3534⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),(R u51 Z2656 51),Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4025,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R u37 Z2294 37),Z3333⟩,⟨⟨(R u107 Z529 107),Z4155,(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R Z1365 u28 28) u59 59),(R Z2483 u108 108),Z3613⟩,⟨Z771,Z1735,(R (R Z2694 u115 115) u120 120),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3961 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z992 u28 28),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z392 1),Z4051,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2340,Z3413⟩,⟨(R Z572 u28 28),Z1434,(R Z2563 u58 58),Z3654⟩,⟨(R u1 Z814 1),Z1823,(R u56 Z2765 56),Z3866⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,Z1023,(R Z2141 u58 58),Z3187⟩,⟨⟨Z451,Z4089,Z451,Z451⟩,(R u57 Z1254 57),Z2369,Z3469⟩,⟨(R Z625 u5 5),Z1533,(R Z2592 u122 122),Z3713⟩,⟨Z877,(R u37 Z1885 37),(R u56 Z2872 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1098 u30 30),Z2237,Z3317⟩,⟨⟨(R Z488 u78 78),Z4121,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1326,Z2450,Z3568⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2660 56),Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,(R u56 Z2023 56),Z3083⟩,⟨⟨(R u7 Z343 7),Z4032,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R u101 Z2311 101),Z3341⟩,⟨Z546,Z1388,(R u57 (R u51 Z2490 51) 57),Z3617⟩,⟨(R u32 Z775 32),Z1754,(R Z2722 u55 55),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3966 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z996 u28 28),(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z421 65),Z4055,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1230 u96 96) u120 120),Z2345,Z3432⟩,⟨Z584,(R Z1441 u96 96),(R Z2567 u58 58),Z3663⟩,⟨(R u65 Z843 65),Z1839,Z2770,Z3875⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z1032,Z2152,Z3199⟩,⟨⟨Z455,Z4097,Z455,Z455⟩,(R u121 Z1271 121),Z2382,Z3493⟩,⟨(R (R Z647 u69 69) u78 78),(R (R Z1550 u78 78) u96 96),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3746⟩,⟨Z882,(R u101 Z1891 101),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,Z914,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z327 71),Z4015,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1112,Z2241,Z3321⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,(R Z1337 u122 122),(R Z2458 u64 64),Z3574⟩,⟨(R u71 Z751 71),Z1723,(R u56 Z2664 56),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z966 u115 115),(R u56 Z2028 56),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4038,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1187 32),Z2325,Z3382⟩,⟨Z551,Z1392,(R u57 (R u51 Z2503 51) 57),Z3632⟩,⟨Z780,Z1760,(R u101 Z2745 101),Z3854⟩⟩,⟨⟨⟨Z154,(R Z3970 u78 78),Z154,Z154⟩,Z1010,Z2117,(R u121 Z3138 121)⟩,⟨⟨Z436,Z4062,Z436,Z436⟩,(R u57 Z1239 57),Z2349,Z3437⟩,⟨(R Z596 u108 108),Z1467,Z2577,Z3689⟩,⟨(R u65 Z856 65),Z1848,Z2788,Z3879⟩⟩,⟨⟨⟨Z189,Z3992,Z189,Z189⟩,Z1051,(R (R Z2167 u108 108) u122 122),(R Z3206 u122 122)⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R u121 Z1279 121),(R u107 Z2409 107),Z3509⟩,⟨(R Z673 u30 30),(R (R Z1604 u96 96) u127 127),(R u56 (R u51 Z2648 51) 56),Z3756⟩,⟨Z892,(R u101 Z1898 101),(R (R u56 Z2885 56) u64 64),Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,(R u51 Z921 51),(R u37 (R u7 Z1962 7) 37),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z332 71),Z4021,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1127,Z2276,Z3325⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,Z1341,Z2471,Z3579⟩,⟨Z765,Z1728,Z2687,Z3801⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z973,Z2033,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4043,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u56 Z1195 56),Z2333,Z3390⟩,⟨(R Z567 u28 28),Z1424,(R Z2537 u115 115),Z3644⟩,⟨(R (R Z807 u78 78) u96 96),(R Z1787 u43 43),(R u56 Z2755 56),Z3861⟩⟩,⟨⟨⟨Z159,(R Z3977 u78 78),Z159,Z159⟩,Z1019,Z2130,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z444,Z4082,Z444,Z444⟩,(R u57 Z1248 57),Z2358,Z3446⟩,⟨Z602,Z1496,Z2586,Z3707⟩,⟨Z868,(R Z1866 u108 108),Z2799,Z3883⟩⟩,⟨⟨⟨Z264,Z3999,Z264,Z264⟩,Z1062,(R (R u107 Z2218 107) u108 108),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R (R Z1309 u28 28) u30 30),Z2435,Z3519⟩,⟨(R u7 Z707 7),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u56 (R u51 Z2652 51) 56),Z3760⟩,⟨Z899,Z1905,(R u57 Z2926 57),Z3907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
