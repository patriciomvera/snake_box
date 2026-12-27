import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 14027432133) (lf 132507057627309)) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 5973385241) (lf 7852564533)) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (lf 3557187619) (lf 6510338139) (lf 3244301)) (node (node (lf 2214846491) (lf 16107823216) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 1062977070777794724) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 7583965261) (lf 140203907735787)) (node (node (lf 10805715081) (lf 13892780056) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 1794139) (lf 70926889607261)) (node (node (lf 83573018345606) (lf 138550545711156) (lf 83573018345606) (lf 83573018345606)) (lf 12148056213) (lf 70925010329693) (lf 3522841)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 1144019321196232862) (lf 62129454227497) (lf 3342667))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 385063) (lf 5704933395) (lf 111225898279995991998988336)) (node (node (lf 1220629) (lf 13892812828) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 68725718605909) (lf 14093889002893577273406)) (node (node (lf 119307817394313) (lf 1572943) (lf 119307817394313) (lf 119307817394313)) (lf 3825541145) (lf 123709890961617) (lf 3424553)) (node (lf 123705863954589) (lf 55530505150469) (lf 16040960235) (lf 3490135))) (node (node (node (lf 1155085) (lf 12482723847) (lf 1155085) (lf 1155085)) (lf 128104984289445) (lf 121510330671253) (lf 1085497268139327664)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 123709890977949) (lf 3285391)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 12550840477) (lf 59930162520101) (lf 3391797)) (node (lf 6644097059) (lf 1695949) (lf 62129722466349) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 6510288981) (lf 16712016089)) (node (node (lf 7822230220957683957892) (lf 139649520484396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417811) (lf 69825498701855) (lf 3260687)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 1612349146718289958) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 6510223377) (lf 1080995317913600174)) (node (node (lf 14027071633) (lf 131951596797976) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 6376087635) (lf 14020102025499227553884)) (node (node (lf 18143619768341) (lf 13087752250) (lf 18143619768341) (lf 18143619768341)) (lf 4228325399) (lf 53332555735073) (lf 3440925)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115624206496) (lf 132506789388457) (lf 3539277))) (node (node (node (lf 22541666164741) (lf 3211649) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 48933972369429) (lf 132507192107217)) (node (node (lf 29139004465171) (lf 131951865233436) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 68725987057749) (lf 17114587327)) (node (node (lf 972861642219094152) (lf 15302393956) (lf 972861642219094152) (lf 972861642219094152)) (lf 11585104751532957909034) (lf 1013431976714764496) (lf 3309867)) (node (lf 106113677893785) (lf 125908377182341) (lf 1941613) (lf 3277149))) (node (node (node (lf 42334217805837) (lf 1105987) (lf 42334217805837) (lf 42334217805837)) (lf 1044931881915957412) (lf 120960574849172) (lf 958515)) (node (node (lf 117108257235091) (lf 16644374568) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 139103322218709) (lf 3375365)) (node (node (lf 18143888236565) (lf 2031811) (lf 18143888236565) (lf 18143888236565)) (lf 16980074653) (lf 107598382910851810972958756) (lf 3522869)) (node (lf 11476983971) (lf 1925327) (lf 68726792233005) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 663631) (lf 7584211051)) (node (node (lf 1140957193) (lf 92369177608216) (lf 1140957193) (lf 1140957193)) (lf 59926403964965) (lf 136904298930389) (lf 8389615707)) (node (node (lf 1677910035) (lf 13087703092) (lf 1677910035) (lf 1677910035)) (lf 31339638579221) (lf 105785658228184424664121374) (lf 3391763)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 1908841) (lf 3424585))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 132506252353741) (lf 70926084202605)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 104576584825608357357961242) (lf 16980476124)) (node (node (lf 84626873552489231146975240) (lf 123157785346106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4228177943) (lf 106390194929471084095471648) (lf 3473695)) (node (node (lf 53328528793625) (lf 139654083887216) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 131957033566376) (lf 3424597))) (node (node (node (lf 1677860873) (lf 10469212167) (lf 1677860873) (lf 1677860873)) (lf 89464347790445215167578120) (lf 102762089264516544363790356) (lf 132507057856689)) (node (node (lf 29139004497941) (lf 94569274638376) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 68725987057693) (lf 70927023841377)) (node (node (lf 32437673631771) (lf 17047224446) (lf 32437673631771) (lf 32437673631771)) (lf 12819325099) (lf 1013431976446263456) (lf 3506477)) (node (lf 123705863905425) (lf 1477237858288402500) (lf 68726792478821) (lf 3342687))) (node (node (node (lf 918828892453707908) (lf 1695879) (lf 918828892453707908) (lf 918828892453707908)) (lf 1400875) (lf 188022797303890) (lf 811091)) (node (node (lf 99516339658901) (lf 102266124582956) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 139103053717709) (lf 3457285)) (node (node (lf 10478164980977407000588) (lf 17047249022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953428125) (lf 130307766132933) (lf 3473719)) (node (lf 29139809902627) (lf 1679437) (lf 132507057873069) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 1827023) (lf 69826572574767)) (node (node (lf 5435957257) (lf 12886147096) (lf 5435957257) (lf 5435957257)) (lf 15906218155) (lf 136354476007636) (lf 8523833403)) (node (node (lf 2080563219) (lf 123157382692916) (lf 2080563219) (lf 2080563219)) (lf 11363716797751741530132) (lf 1144037465621381278) (lf 3375385)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 925801) (lf 3195211))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 3154452519) (lf 1008921229322190992) (lf 70926084202545)) (node (node (lf 10134659219) (lf 12886179868) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 1810525) (lf 70927023595583)) (node (node (lf 84628054252200188107194376) (lf 138550948364346) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973103722518) (lf 123710025212113) (lf 3391779)) (node (lf 53328528744465) (lf 5167947781) (lf 7315742763) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 11543085063) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 102762974726248130400518164) (lf 1085498367919587504)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 62125695639569) (lf 68725718491165) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953542829) (lf 6778806307) (lf 3522863)) (node (lf 1335331) (lf 647245) (lf 62129722662989) (lf 3473761))) (node (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831894059) (lf 188022797254678) (lf 8389566565)) (node (node (lf 117110136316053) (lf 11543371820) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 9298167940976811278492) (lf 3547567)) (node (node (lf 14832345237) (lf 15034081376) (lf 14832345237) (lf 14832345237)) (lf 16980025501) (lf 129757943210148) (lf 3391803)) (node (lf 55528894275619) (lf 6241755205) (lf 132507057823949) (lf 3359083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 14832771277) (lf 139104127590605)) (node (node (lf 1302663) (lf 2031623) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 794713) (lf 7852433461)) (node (node (lf 6641530511650192507012) (lf 131952938975276) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 69825498701915) (lf 3162383)) (node (node (lf 2214846487) (lf 2031695) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 7449944103) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 6376104027) (lf 114852675792889672658419804)) (node (node (lf 86871620378758) (lf 139650057355316) (lf 86871620378758) (lf 86871620378758)) (lf 12148048020) (lf 53332690051105) (lf 3244315)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 12953575601) (lf 7047258153) (lf 3440973))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 745555) (lf 111225898279995991730552880)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 51133398294557) (lf 14093889002892771967038)) (node (node (lf 720660063086346376) (lf 1695936) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339638497305) (lf 123709890961569) (lf 3457321)) (node (lf 106113677910169) (lf 55531042021381) (lf 15906726059) (lf 3539287))) (node (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (lf 128104447385737) (lf 120960776315076) (lf 1007733)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 139103053766869) (lf 3293443)) (node (node (lf 981871590655615122) (lf 16107044931) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980074677) (lf 59930162274341) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 68726792429645) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 1695919) (lf 17046683655) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 53332287332377) (lf 16712007896)) (node (node (lf 7822230220957885309060) (lf 102266661453876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 8523604059) (lf 3293455)) (node (node (lf 4228112411) (lf 17046683727) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 196819561496614) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 7583965201) (lf 1144046262788145326)) (node (node (lf 14027202705) (lf 16644243480) (lf 14027202705) (lf 14027202705)) (lf 3154468903) (lf 8255168603) (lf 14020088513050675347548)) (node (node (lf 13745439023113) (lf 12482895930) (lf 13745439023113) (lf 13745439023113)) (lf 3825524759) (lf 106390194929471084095537232) (lf 3490077)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 565315) (lf 136904835899561) (lf 3178833))) (node (node (node (lf 1677795333) (lf 3244417) (lf 1677795333) (lf 1677795333)) (lf 22542605918217) (lf 51132995624981) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 16644276252) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 53332555767837) (lf 140203773386943)) (node (node (lf 972865490711134344) (lf 16107700336) (lf 972865490711134344) (lf 972865490711134344)) (lf 11585104751532957909018) (lf 8302034753247350751392) (lf 3391789)) (node (lf 123705863938201) (lf 954875284410613892) (lf 62129722712165) (lf 3211615))) (node (node (node (lf 9887797121270329483268) (lf 1597575) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044928033423917192) (lf 990910679573102740) (lf 1007715)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 123709890928797) (lf 3391749)) (node (node (lf 51129237069845) (lf 16912449603) (lf 51129237069845) (lf 51129237069845)) (lf 12953493677) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 93469629776035) (lf 1925315) (lf 110016382146554406048989228) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 778319) (lf 69826572574827)) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (lf 59926672416781) (lf 123709622493337) (lf 8389615675)) (node (node (lf 2080579607) (lf 12080242740) (lf 2080579607) (lf 2080579607)) (lf 31339638464533) (lf 140202833862875) (lf 3424531)) (node (node (lf 6375858207) (lf 131955623329876) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 7584161893) (lf 3457353))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 14967087323) (lf 2089087)) (node (node (lf 84628054252200188107210772) (lf 125356808634426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396149973103820838) (lf 106390194929471083827036192) (lf 3178785)) (node (node (lf 18143888220177) (lf 16913465468) (lf 18143888220177) (lf 18143888220177)) (lf 1613893) (lf 136355549880488) (lf 3473749))) (node (node (node (lf 2751602697) (lf 10470088732) (lf 2751602697) (lf 2751602697)) (lf 89464347826474012186542088) (lf 102762974726248130400632852) (lf 132507057660081)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 26941055115281) (lf 68725718556749) (lf 70927023743073)) (node (node (lf 32437539397651) (lf 1695811) (lf 32437539397651) (lf 32437539397651)) (lf 12819325083) (lf 1013430876934635680) (lf 3522861)) (node (lf 123708011454617) (lf 1477237858288304136) (lf 59930565189677) (lf 3375457))) (node (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 32438747504683) (lf 1540282755513466902) (lf 811059)) (node (node (lf 117108525703317) (lf 12886310956) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 139103053717661) (lf 3482023)) (node (node (lf 10478164982626875768844) (lf 14227767375) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16980123821) (lf 128108474179749) (lf 3506487)) (node (lf 55528088969251) (lf 5436448837) (lf 139104127639781) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 1958095) (lf 8523735147)) (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 11879686309) (lf 123159866671256) (lf 8255266875)) (node (node (lf 188435) (lf 125356405981236) (lf 188435) (lf 188435)) (lf 93091568007182266614972436) (lf 1144036915530023070) (lf 3408153)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 7584161833) (lf 3244363))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 3154452519) (lf 1080978823360118928) (lf 111225898279995991999184976)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 119307280507017) (lf 139650460008506) (lf 119307280507017) (lf 119307280507017)) (lf 1396149972701069334) (lf 123710025212065) (lf 3178789)) (node (lf 10625473221738958618640) (lf 6778691653) (lf 8255299691) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 11543830572) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289447) (lf 121510599237829) (lf 8892402629997261095088)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 11215841098488869093392) (lf 105180088500219139439820828) (lf 3195139)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 12953542813) (lf 876643) (lf 3178801)) (node (lf 2617548835) (lf 745551) (lf 62129722662957) (lf 3490145))) (node (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 1777753) (lf 8389566549)) (node (node (lf 99516339626117) (lf 13892943916) (lf 99516339626117) (lf 99516339626117)) (lf 8855234388183685070992) (lf 9298154428528259072156) (lf 3178761)) (node (node (lf 14832345229) (lf 15301640271) (lf 14832345229) (lf 14832345229)) (lf 16979959965) (lf 1062977070777794724) (lf 3440955)) (node (lf 29140078370853) (lf 7315497029) (lf 132507057823917) (lf 3391851))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 15906513101) (lf 139104127590573)) (node (node (lf 1433735) (lf 2031751) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 6510288921) (lf 2089209)) (node (node (lf 7822122132367603810436) (lf 16644407340) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 483379) (lf 8523620447) (lf 3211535)) (node (node (lf 4228128799) (lf 2031823) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 7449894951) (lf 3547567))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905424130181) (lf 62127843418129) (lf 140203907735727)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 6241869907) (lf 14020102025499227619436)) (node (node (lf 86871553228934) (lf 12886425658) (lf 86871553228934) (lf 86871553228934)) (lf 3825623079) (lf 70925010329681) (lf 3375389)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 12953575585) (lf 7584161833) (lf 3457357))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 92370185240710) (lf 679955) (lf 111225898279994892218925104)) (node (node (lf 29138736029715) (lf 123155772080156) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 7969714099905612644488) (lf 14228652116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 123709890896033) (lf 3506473)) (node (lf 123708011454623) (lf 97926681115943859833552900) (lf 16040943787) (lf 3359067))) (node (node (node (lf 24740957888517) (lf 1572871) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289417) (lf 120960776315028) (lf 958563)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 121510733455517) (lf 3326211)) (node (node (lf 981886983952629915) (lf 16107724912) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550774941) (lf 107598678076773038304280644) (lf 3473717)) (node (lf 11208532131) (lf 1925325) (lf 68726792429613) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055131685) (lf 5973385241) (lf 8523849851)) (node (node (lf 1237015) (lf 12886376500) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 6376087583) (lf 3326223)) (node (node (lf 6375596059) (lf 17047347326) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 196819964198950) (lf 3375433))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 62128917192721) (lf 1144045712696787118)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243499) (lf 6376087579) (lf 14020102025498824900700)) (node (node (lf 31337759301653) (lf 13893058618) (lf 31337759301653) (lf 31337759301653)) (lf 4228276247) (lf 106389051217826615441096736) (lf 3522845)) (node (node (lf 18144022470681) (lf 16644964464) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 2751537157) (lf 10200743943) (lf 2751537157) (lf 2751537157)) (lf 26940786647049) (lf 51132995510293) (lf 132507192074417)) (node (node (lf 46732801122323) (lf 138548935098396) (lf 46732801122323) (lf 46732801122323)) (lf 26941189365801) (lf 68725987057741) (lf 140203706269886)) (node (node (lf 972865490711117960) (lf 2031808) (lf 972865490711117960) (lf 972865490711117960)) (lf 11585104751532957843482) (lf 1013431976714764448) (lf 3440941)) (node (lf 123708011454621) (lf 1026932878448541828) (lf 68727060930667) (lf 3277151))) (node (node (node (lf 918820095555379332) (lf 1695751) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915957384) (lf 5973368855) (lf 1007699)) (node (node (lf 117110136283283) (lf 139649252048936) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 139103322218701) (lf 3416479)) (node (node (lf 51129505521685) (lf 16913031292) (lf 51129505521685) (lf 51129505521685)) (lf 12953493661) (lf 107598678076771388835266596) (lf 3408183)) (node (lf 1351717) (lf 1925339) (lf 132507057873125) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3506545) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 909391) (lf 8523751535)) (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292772) (lf 136903762026649) (lf 8523833451)) (node (node (lf 2080579607) (lf 13893009460) (lf 2080579607) (lf 2080579607)) (lf 11363446580124630417428) (lf 140202833862815) (lf 3522835)) (node (node (lf 86441664369572614550798358) (lf 16644735060) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405471) (lf 860261) (lf 3490121))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (lf 2751782947) (lf 132506252353681) (lf 62129856946225)) (node (node (lf 5570256915) (lf 98966515908636) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 14832853147) (lf 70927023726687)) (node (node (lf 84628054252196339615170568) (lf 131953878499386) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396149973103820822) (lf 106390194929469984315408416) (lf 3277089)) (node (node (lf 53328528777241) (lf 17047683198) (lf 53328528777241) (lf 53328528777241)) (lf 5704884293) (lf 1925227) (lf 3490133))) (node (node (node (lf 2751668233) (lf 11274616839) (lf 2751668233) (lf 2751668233)) (lf 89464347826477860678582280) (lf 102762974708232082422267924) (lf 132506789224625)) (node (node (lf 29138736029701) (lf 102265856147496) (lf 29138736029701) (lf 29138736029701)) (lf 62125695672361) (lf 51132995575837) (lf 70926889525345)) (node (node (lf 50031738724379) (lf 1695939) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 827491) (lf 3359023)) (node (lf 123708011454609) (lf 1477237858288402440) (lf 68726792478765) (lf 3408225))) (node (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (lf 32438613270563) (lf 188022394601494) (lf 679987)) (node (node (lf 99516071190661) (lf 11543273516) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 139103053652125) (lf 3514795)) (node (node (lf 10537361557) (lf 14228774996) (lf 10537361557) (lf 10537361557)) (lf 16980123805) (lf 130307497435301) (lf 3522871)) (node (lf 29140078338083) (lf 6241787981) (lf 130307900350637) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 1712209) (lf 8523735087)) (node (node (lf 5436219409) (lf 13087473688) (lf 5436219409) (lf 5436219409)) (lf 15906218149) (lf 136354006204568) (lf 8255135803)) (node (node (lf 253975) (lf 131953475846196) (lf 253975) (lf 253975)) (lf 11363716796102272647188) (lf 1843297) (lf 3473689)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 1144019871287689390) (lf 860201) (lf 3260747))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 335911) (lf 696403) (lf 111225898279995991999184944)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 68725987057755) (lf 14093889002893577404510)) (node (node (lf 88520954912905) (lf 1572931) (lf 88520954912905) (lf 88520954912905)) (lf 3825639465) (lf 123710025179345) (lf 3375401)) (node (lf 10625756950164884652048) (lf 5704818693) (lf 7449960491) (lf 3424599))) (node (node (node (lf 684626317392527492) (lf 12080021511) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447402121) (lf 121510599237781) (lf 1085498367919390896)) (node (node (lf 46731190509573) (lf 11274936360) (lf 46731190509573) (lf 46731190509573)) (lf 11216124826914795126800) (lf 123709890978005) (lf 3227907)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 16980123835) (lf 811043) (lf 3309873)) (node (lf 2885984291) (lf 876623) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 6510288981) (lf 8389566517)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (lf 434227) (lf 9298167940976408625308) (lf 3211529)) (node (node (lf 8117288054694580748428) (lf 15302516836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135009372759752860) (lf 127558718357668) (lf 3506491)) (node (lf 24741763391493) (lf 7315628109) (lf 139104396091597) (lf 3441003))))) (node (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 14832738501) (lf 130307497500845)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 729113) (lf 2081016)) (node (node (lf 7822230220957885309074) (lf 138550008840236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 417827) (lf 6510338079) (lf 3244303)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 8523341883) (lf 196819964199010) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 7584096337) (lf 140203773485231)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 6241869851) (lf 14020102025499227619420)) (node (node (lf 1253401) (lf 12482797626) (lf 1253401) (lf 1253401)) (lf 4228325415) (lf 70925010313305) (lf 3391773)) (node (node (lf 14966841503) (lf 16644866148) (lf 14966841503) (lf 14966841503)) (lf 12953460897) (lf 136905372803301) (lf 3490125))) (node (node (node (lf 1140924421) (lf 3539327) (lf 1140924421) (lf 1140924421)) (lf 95668720124038) (lf 1744981) (lf 132507192107241)) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 53332555767885) (lf 17114718399)) (node (node (lf 972865490711134356) (lf 15033958496) (lf 972865490711134356) (lf 972865490711134356)) (lf 11584834533905444192282) (lf 123709622460577) (lf 3522857)) (node (lf 88521223381137) (lf 125908377247941) (lf 130857723322538) (lf 3391835))) (node (node (node (lf 42333143932933) (lf 1572999) (lf 42333143932933) (lf 42333143932933)) (lf 792726454291169416) (lf 118761551593620) (lf 958547)) (node (node (lf 99516071190675) (lf 131952670539816) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 123709890928845) (lf 3350935)) (node (node (lf 1286173) (lf 2031683) (lf 1286173) (lf 1286173)) (lf 16980074669) (lf 107598678076773038304280612) (lf 3506485)) (node (lf 11476967587) (lf 1794255) (lf 59930162339885) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 88255274378863047984037892) (lf 14832738445) (lf 1957999)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (lf 59926672416811) (lf 6510288921) (lf 8389615723)) (node (node (lf 1677910035) (lf 12080144436) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 8523603999) (lf 3490065)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 8523341855) (lf 196819964149798) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (lf 8412490009117514285188) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 6107586587) (lf 16980484317)) (node (node (lf 31337759301641) (lf 116560715481146) (lf 31337759301641) (lf 31337759301641)) (lf 3422871575) (lf 106390194929471084095537184) (lf 3440927)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 811075) (lf 136355549880548) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582308) (lf 102762974726248130400632900) (lf 132507057856721)) (node (node (lf 15944596496389) (lf 139648446742556) (lf 15944596496389) (lf 15944596496389)) (lf 62125695688749) (lf 53332555702301) (lf 70927023841393)) (node (node (lf 1269787) (lf 16913006716) (lf 1269787) (lf 1269787)) (lf 11585104749883086422042) (lf 1013431976714698912) (lf 3457325)) (node (lf 106113677861009) (lf 5973254153) (lf 62129722712109) (lf 3318163))) (node (node (node (lf 918828891648401540) (lf 1105999) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915941000) (lf 6376022039) (lf 1007667)) (node (node (lf 86321931657349) (lf 98967589650476) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833297) (lf 139103322218653) (lf 3449251)) (node (node (lf 10478164982626875818004) (lf 17046683715) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16980123829) (lf 107598678076773038304034852) (lf 3424567)) (node (lf 24741763391523) (lf 1053962173398220994) (lf 139104396091627) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 1712335) (lf 7584210991)) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 136904298930329) (lf 8523833435)) (node (node (lf 204823) (lf 116560312827956) (lf 204823) (lf 204823)) (lf 11363716797751741530148) (lf 1008928926708908190) (lf 3178773)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 140200686117051) (lf 7047258153) (lf 3539273))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 2751782947) (lf 1080987069898670284) (lf 70926084202577)) (node (node (lf 82814444134824463330082835) (lf 102265050841116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91277957943850287122169894) (lf 122060556427418) (lf 70927023726655)) (node (node (lf 84628054252200188107210760) (lf 16644522042) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674166186006) (lf 123710025212121) (lf 3359011)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 6778626117) (lf 7449976939) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89464347826477860678565896) (lf 102762974726246480931749908) (lf 1085498367919587536)) (node (node (lf 46730922074117) (lf 12886278184) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 68725718556701) (lf 1729453183866896480)) (node (node (lf 32437673615379) (lf 14227767363) (lf 32437673615379) (lf 32437673615379)) (lf 12953542837) (lf 7181475939) (lf 3457327)) (node (lf 8264866511433774596240) (lf 12101532535098593280008) (lf 68727060930661) (lf 3440993))) (node (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 58827831877675) (lf 188022797303830) (lf 13651140117477859147826)) (node (node (lf 117108257235077) (lf 13087637548) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607889) (lf 9298167940976811344028) (lf 3522821)) (node (node (lf 121506572181645) (lf 15033172047) (lf 121506572181645) (lf 121506572181645)) (lf 16980025517) (lf 129757943210180) (lf 3359035)) (node (lf 55528357404707) (lf 7315529805) (lf 139104396091621) (lf 3539303)))) (node (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 6510223437) (lf 110621361578709332567638062)) (node (node (lf 82209907429036952849055752) (lf 10201194520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218125) (lf 136354476007576) (lf 2072701)) (node (node (lf 87421443301523) (lf 16644472884) (lf 87421443301523) (lf 87421443301523)) (lf 11363716797751741415444) (lf 53332690051153) (lf 3490073)) (node (node (lf 10671579287) (lf 16644833376) (lf 10671579287) (lf 10671579287)) (lf 1144019871287689374) (lf 7584161893) (lf 3293515))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 319523) (lf 6107603027) (lf 111225344864161882050265136)) (node (node (lf 84672462880915) (lf 10469629980) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 53332555816989) (lf 14093889002893577404478)) (node (node (lf 119307280490633) (lf 1597632) (lf 119307280490633) (lf 119307280490633)) (lf 3825639449) (lf 123710025179297) (lf 3408169)) (node (lf 10625756950164884619280) (lf 6778560517) (lf 109412288176133265261609002) (lf 3473751))) (node (node (node (lf 756683911430455428) (lf 12080701492) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121808009) (lf 119311307415701) (lf 1085498367650955440)) (node (node (lf 46732801187861) (lf 13892911144) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 139103322218715) (lf 3252619)) (node (node (lf 102814874558611) (lf 15301640259) (lf 102814874558611) (lf 102814874558611)) (lf 12550840493) (lf 1876069) (lf 3375413)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 68727060930605) (lf 3539297))) (node (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 729173) (lf 7852564565)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 1826911) (lf 3227913)) (node (node (lf 1302559) (lf 16107044943) (lf 1302559) (lf 1302559)) (lf 1135012671294636188) (lf 129757741613220) (lf 3522875)) (node (lf 55528357437477) (lf 100344827939109294114897932) (lf 139104396091565) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e325a5c117036a11cc52cc52f0f7b29643de482f8bfa1ac2376c4270dda20ba09ec0a1004e04f402e4b4993be20b25a3c9df0e792d1618c8b439406114a5a0c5ad0d152cfe3498b3d89a21a9a3d0c7a107bd2a7e3348a9e82630c643b081309677080c2d08256949b15542cb8ae1149a159a3b5c83d0ed60cda3e4c6830f912ce617e8336966f10a41ea4b358cf219bc33986ab16671f9c2b34b31887a11fc1dd845514c21592597c599077a2cb42c58587047e18444e64b2d8ab615744e64b2b8cf613242294b298cda114a593c2fd15ad2c96089810f0e012c8e1018b2185fa0c6a58fc4c913452b961dd8ae494bf19d4229474394be1d0a58ec67b0d562c6e55184529633080c4d54b118b5a16ac58889b0962f1a9458aca210c892c4e08b83349623175c4d549bf8b5615f216dc2db137e01e2587c7e70ac929ae0da85348fcf29ac3f34a0b891e282a579c48f15e51c8633c85d70d491be637c8720961b0dcc4a847058e0a01e2585c31513821e3a584c76102712c1e2aa8586960b275c18e4b0387020ea2379c6f30e851d06413874096030dbc4a84a0b884e14d23cdc79b07bd1ebe50587ae949b1f8c39f48198aaa10f422a8a4d10321eb257fc3d1089e147c2384819907a2062291c52302652bf61dd859f0add2bee06f8af589962bd257cc909041216442aa856a95eb122457a4af78776295a57ac3bb08a12bce0da805502711f2606c84548f3b0f1c2bf46e18f920a261ef86e10f3907a615e81e905112bc62bc89aa8e3f1f7438f46ef8ec61d9437786f310661f9c577c6ab0cd6159a576cad1044a09ac2bc857d081200ac1e54aeb8b4a109c1ea4ae9847a0cca545c6930d9e0e1c54586a495cf1644572c5550ac90bae03f82eb07420ea2571c5670cd61a92538c67914e12b862cb823d049d2b7e11e859d04a52b76271846895b713a4248846a95b31854282864308e2202c3dcc83d0f712b5e33e831682c712d40b14ad5839e0bc41d447818e1220143c047178b56089413540e38006038c36c88290e2d2b4e1e3846295a308941e4857c940b28143bb4acf85c60232566c5ed0aed2b2e07b846685cb0bdc172808c814f029c15d808c95931854563c5050d852b162aa856695870cd4199811b048208fc3804ac1885a191255fc68d0d492af617f831d157727a43524ab9904e20ca55bc43d08e52ad61e9809907a12ace2aa858895631a641a44aaf8cde1b02556c56b1557275c18b4aa9923e080c4d34aa78392072c4a34aa5858a0aec1364aa390661ec641387b095230b9c5484aa1870e0cd254fc66f0d4d2a76179826e95370b0c13647998c2a18ea395c79907bd1bd637a872a9533088c1914a97929217dc4a54a95846607aa549c38712a12a461088266872b03cc279846487270e4c1ca4a8f8a0a1b02531c17506a91bb63768a62951b12b4253853095171b04544c83b105928e617981e584da079413747ed94721fb2542c49515092a1e5018454950b03cc0a44a838d0619f44cb4a8194060c7253fc91f0d062652539ca73122e19fc48d4a7d8c0a15e2393c8310e4d29ee2fb857894f3172425c86b094ef102420386b094eb125c3454a738d021a0c4c84a718d1a17943524a6f93c2162a536c6930d4d29ae409883494d30b9c10d826e94cf074c24b814a94cb275c2b54a638faa14d21cac395011929863f388130f65297e37987648e5b1be4396474f90261d3a3a5c74b10192976170808c94b720343f1c8310fc5296637787d694af10f422a4a5589ae1aaa3a5c8310e951d363a6876294a703b405f474d904e1d32528ca5105ce0ba44a54a5191e60bcc4814a4f85ce086c133495992b2005a526c43d0cfe19da525c87512ea02323f2c8270fc924a64948863002d29264a481d31335291e07c846a948b074c2a94a4385e61962520c2f304d928fe179865e947b16ac3454a3b93ba1cf251cc83d101528de1c386c0946b04cc519c76b107a1c62518c07907be1c144158798945f0fb427c4a2d892213ac2324a29892228a2515ca270d1528a627484648fb71f743ed4a278ae6119a512c52f144720bc41887d49443278c4064a1f9076202a3f8c8270fe11dd637c8774943b16ac2bc483b907a20ea50dc7f1104e210250cc6150c79285e282852e942b21043b7c8270edd284e4208a11904e1ef2507c665047a16223b4c6f90ed1283609a87618ec2282e418871a941317243524a078cee1a9c40c8a05907a20b2501c7b50ecd2806074846493ff135c35349fd903219da4fdc2f303860ea24fcc5890ce60cda386c4b90d451b9e03c86e70e1927de268852e93eb07ec18b49f384120c5a4f8c1e9048d27be2d385fb0af127b6101831693d70bfc355831913d3271c41947b58dea1ed24f3c1d1092e15424f2c2ff0631278e418882e93c31f844efc83d0fd9277641e876a845f001c008822e93b705cc0b7806502a60544380c00300f21b6c415870480d705cc0b7806b02a61c0436fc0030dbb1b7c36e49d98ace275e3b289d590261f9a4e9c2fd063127460868334939f20c43d749cd80060f7c36e88250f35272e27486b093930fb427d49c78dde1d8a4e2c6930d49270e21a82f50cbd27064188760937f1c0c414875a937b24cc49789bb8776113a1f5c3eb002d116608b848508e91146228866708b126e612086170b11108e21184cf0a69) (ReplayFast.packedGroup 6 0x1fac2b54bdd83fe159a5edc5c10c512f663dc871897af296c31e4bd585aa23ca5e9c699151d2f4634c8bc8979f1af45e6ca1308e12f2e15d8628898f12ec26387a09793185435f4bc7847a165c5e14523822e10f4245875f0ece1ee438f87b50a452f163c8880e978715542c545239742148c2294bc18d0a24ea374c00b0dd124fe005893e977f20a418d45038a0614245184bb580aa2ed20f1c2750aba078a5dec04904a52eee34288ce97731a144844bb785a6018c14b46eb877a1baa5dac5a504ad23de00588f69767004c3e74bb18882114a5d7c68512452eb61ba88b497570de445c4ba9802a004c00587f8957b1d1c3cb49fd8d360d224b8c68301b20c624b6c5db15f925a63c9871c92cb168c4fe49618b7a000e001895d8e9209ea4acc277139923de00980150f0d08e61c38305068208e44f846e9802a004c494423984720cca0fec0dd00ca0ef402681fd0dd108e611c88f692ab1a144a8419f8706067a49fc01500261fea488c2730e0123de11a8b2491b704d451989f0917b249444ec93910f30dbc48548758ee61f0423a487185aa19123a0c741101d21ae2be857910a710241e5483d80fa0bea04fc0630852027a0cfc30504720cca05ec19f017a0492418c95b12ee21dc380482b85fa207c18c882993821db2180c30106061b7a413c40d081211a2411c125028520864588203118d207e17e8334903b0bf4199473b805e01b2107c8250dbe1cec3cd85e3041d206e3498abc802f220400b481190f220423ffc8890ffd1ff642787fc8ff722143fd47f990ce1fe23f9c85f0fe5204e43a89588fbb214c3ee47cf90fa1f3a3e3c88d0f8d1f1642b87c48f0f216c3c343ef90e20fba15ec04305791e0e438878287df21ac1f74015802a0fba005c00b07dd004e00983ee802f259400b481192ba005a3ffc96d002d1ff644e80168ff725a400b47f9927e005a3f9c911002d1f7645e80168f9f258400b47c792e2005a3e2c8db002d1e1e47b80168f07255400b43b18762005a372c7830dc90f7e3e783de80f31f3c03c40038f9e000a395c82b0e551b6e41586da8f0b20ac3c346f790521bda15bc785056d02de3c280b6804b1e1401247478f0a1d1a3a9c7850ea51e7e413879e8e0f209c3834791904e1e423acc8310eb11ce641887388e6f20c439b470f90621c3a381c8310e051ba641886e88ef320c43bc47158fba1c5204fc7dd013d1f063ee87c08f2b1f743ca472f90261cba388c8130e211bae40986ea8f53204c40847a790261fca3c9c8130f251d5e41e8756896320f42584713907a1c4a0f1c83d03c519de40f86768f4b208433b47a3904619da3cfc81d0ced1d6640d86768b7f1ff42df47578ff216fa3aac7ff0b7d1ce63fd85be89631f1425847378f8e12c21ffc7a307fd1cc63d483fe8e5f1e941ff47158f4e0ffa1efc79f07bd0ade3ac82b68e271d5415b47118eae0ada0f1c73703c51c3e39c81e2832b1cbc0ca470b8e62065205bc715016d1c1e38980b68e071c4405b409f8e1e027a03cc70b00f11bde38180788de31c1c03c40258dee0092375c6f100491ba637580248dc71ba401240038dc6000a372c6e500052cbe1da8b2e974f120c2384ad98da62b6257cc68115f12c9601d8b24903319fc40c4aed80162bb2175c07d05d52cb61d78b2c966319fc59846ef8cf21bba573c68115cd2af633e8abc974312045d04afd8cfe2bf2564c6d315912e9633c89f2974719f45ac4aa18cfa29b24f2c67d13c927c61828aa08c3f105430f4511882614421e2c3ab0789015e01c8056885f104421740a78836029a1e5c3b10795017e01f805e80bb00fc02e443b882e10ea21cc417087110de20b8436824b010409241238082048a15ec2bd13e118a620d8628848f010c12343cd87620f32315c41b0c55146e20c851a8a2f106428b451988321462316c41b0c590916021824482430104090413d807e04f25d0c43d173f045c23947098e1201e25aec4d716b92e761198b9b822e0cda36dc6db000527f61dd83d28eff1e143bf477786961d7c391c83d0eed1b7641986aa8db319cc2b3440f8006083c36c88290e750bbe41e89fc85bf0bbc16f808c873f09fc0f5415982b2000c36e8722873b0e7c043839c805b016c5b1814d081e00b40384a5f94be0c62084c00d0082001401f810902852c6e58d86a69733100c206865c972f143c2858a308e671ccc03c41bb80f206ec399c70310521cca5cac60f0cb12e4e03f807d07412d7633e80df16b92e4620c84170aa12e3e11e86150b192e361c389b097171a343534805821a01140a2478185a20b641c8c3910f0201e2384c8050e112e262e486a2970f080c4804b85870e24c25c1c2fd15d12e064988b7f8a0a24ea5bec68d05fa2d725bdc07d03aa0d641754b798d1a1b025bbc16709f52dd618d87438e86093a5b9c3b30b0115ee10f857a96e310f42294b6f8c1e197a3b1c68d0ec52db61c08ae896d72cd4377831696d308240fd88e496cf1a4c1a44b6585fa27d252ec2f114b92d8e02d80ac93930f944e44b61887a11d25afc5e50bbe269227ec4270c8913de27e83e309ed2d763b1831895730bcc1d447638ec62ae43534b5b844a15e25acc2ff06392d5e221850108e12d5634686d10d81209641486d900051e26412878896a7045c09a46ff904a1bfa5a8c599169f0f442388b4d8f72)) (q (ReplayFast.packedGroup 6 0x154c34586b108c628a4202857119052d2e2ca8b4a993703644154b4b8aaa10f4374847f16960eec25c8c598aca2e7e530844e969711fc21e86e90aaa0eec59885650fc21fa43dc879508ea11c41e883d309fe10740958549092e225a585c7eb0e8e2ed2543c0d9150d06760ce851a95b71ecc4ea87930f5a277c3dc85550aca11c42c38ab50b6e18745cb4ad98b5a24d2494c3f714612276177875e90c710f422386e908fe26f2374c9370dd2225c44e8ad88dd3218c3748adb12161a0c49780f701d224a256dc8630dd203d40738928913b32a45a5893710c61ba444e890b0cfa1a0449c89330b4e17dc56d8b0b045a0dcc4924b0b913a242c340857912652b6e1e480310b01227643186e901da04044944863926e22743748863127219ec33e8679125e242c49980f90b4e225c56ccc591269218e4318adb125d218e5858935113a16440088b4b11aa1ba43338863173e242c3408933194a1ac423084e9193615fc4988ca311e20b542418ad8994b227448586811266002400886e90d5e15c42318495194a040a5cfcb0b126a1ba407c8c59112d2c2e44e85a7161624ca44ec925173e225c658892f0cf61a0c44e4cb1926e32be24a868a995b11cc5ec813298b32d2c46a86690cca1a1449d8341022e166c11e8615066e321c2c44b9f973e2d2c46a8341022e31625cfc93708f61a2a5a5c937173e16ac5a54b9f973e2d2a64dc92d09c6326a5cfcca90d1611ec34286e90182124422f849515a224c42be88970446085408b8b9f121624a43e1833f01d61be445b8cab836a04ca374c6e9195324bc33d893915b71a0c56d4ca78f821fd256cc4270d0a2b6449d46e98dd22d2e499867912722c2e3408adb993a242a374c9371696242c33e893915b60ecc37484e31452119423d8b0b17da24d2585c9310cce109c5a887458d0a2e02374cb4b121619f449c86e9126e19a43328861125628a44988b0b0af216442d385ab126a235435884f3116e24941b9833d047a23c40fd82d5049e1cf43a289dd13be2ba419b8a0f1372063c30a8391036e014c04f4b0b926e2d2c5858ada994b0dd44924b0b8ae6242c33e89390dd21a2c22d86b095b72d2c485867d127224dc3348adb15ba24c4374857f0aee07b42d385ab126a235423484f3116e119c23d8495112e0d0c02a80d116162baa651c21704520faa374c92d0be6180c3744c598cd2199c11e8c5896972d2c1914ca193be162a5a5cb4b06da249264cc93108f632625a5cc9d127222dc49b8ca11946119c23d8495112e24c426886670d0a24ec5c086d11695328e49884d10cce15cc342868b090624ec5c084950da22d2c44b4ca1892228aa64fc5730d1532761b78924993713c43744b9f8cce2e045cf4c99970214ba53dc5a914f5325e3548a210c8132563cf883299271a04106831a99232c4c62b8ba0959f0bd45674c8f80961c02319c3bb0cfe15542468b3114ae1eb43d989df0f26161c31983d097df2f5c2b24a878cfe0d0c1018bef0ce619c4543831a97df19fc1018bee991b13ac645c0f308c9322611e8ae90b1a321e3d38770990b118c2328c8380660f32620c5d31881320622184451399143623a8477088a1b7c2864283850607aa286c79b0a1a1bc208cca310f36141c36f8119156d31fe0ff82d50bb6293263ec30706121b6a3c2c7850df929662458a59174131ee1b688b698f31af450fca1f0c7531de55f8a210c7931d62a6855309fe10742388b4d07a931ce4fa81fb0eca1bcc56f4c7198c61794637c9d5106a1a92636c5050d7931ae3528a210c7531a635289e9062d319e4f48aa098cb126c3454c638bca2f72630c7af0269317e2b28671089d31762ef82d5162d316e246843d022e316643a833698af1f043b94c5591fe0dc44624c53916a0dc44774a578902295a628c48116e1313e0a881ad02dd31361c3830517a628545894c4b89162caa624c305070e2ba450a8bd0988f0e141c186f0988b20cc3d88450988720cc3d8844e986725dc6194c418aae2f7261fc30d08821d624ffc69313fd30f62ab856498470c140898c22987719c42c54c398f36156436f4bfb8e5630545fd8a30986f17544784801870e1afa3aec75d05b917ae2f583df100130d621f844e986721dc4ad8a30986306c408981368dc3184c35f44db8dc2136a617c36d06d622ca616c4d30bba1a8a615c97b12be21ec5184c2980a204e2613c66d0d361a7460387a0984b0ac419b4c23870a0cd2610c989002a002c00987fe8c0b30743024c1f85a6095a60ec5f70c062ece4c080150016004c00b4605934a25f42fe801500162eca2ffc5ff0c09306e48185f71201306646485f7118d305e17f8970982b0e3c1c68704982706dc29a4c11849e006c12a4c0f91fe089c4cd4c0d860a2ffa5d5c36f1755302e1fa83f308a1181630289a4981310442098532980f114c1fc8454980b0eb41d58454980710fc25184528e6706140c386c0837b1ccc0de4c01882a104c35e4bff875a0ebc1774bfd8d320e245fdc6190d7d2fde46f8bf697f3210c3d3858697ef002c00a80130f892fd627f8bf38c2a1af22e5c5cb0aae159a5f8ca1f0c792fbe2b587eb0fd21da43da831b0cea1f225f6c5f70d612fae3b286f317692ea64a18ba897d318143584b8783f62e1a5f3c03b007204d25f2c7a70ec92f8e2aa85970acd2f863f1878e97bf) (ReplayFast.packedGroup 6 0xef422a4d4d822e121c6a484750cea19c419b8d4b990e162a6a4c7c30f7e1dd43d383370ce6162a6a3cc7d0e0932f63cc89390d1a1acc3a2811712622e045478847108a1dd43e08cbc9a8b0cdc6a1c67508e935062e881f3139934fe08b8b6097e32fc435f4d3d907e1f8c2b24bef8bae2fba69dc1351a73031c06b86da9a6f030c36f4d35979218545f84d3383460e82677ca8917911d1644b874519de23525f0c56517c20f4268fc69116ae347c35341198f72277c3c989d5023133be3428cee99c71e6449c85ad0b56338c49a4d31846634be0f6826899df33bc34585ad126a24ec6778d0915b31e6449c86cf15b21a2a677c93b0f3224e424b8495126224bc3688cee9a5b1e6449c893b0d1a1afc3458d2b8b5a185449a4d298d221a9a693c6a70d4a0ff425e879a9a4b1fbc4e7844e9a4708f42c54745912e1d144924d21887a120c41688330f72277c3d8847516ae162c227811b1a3b0ef467ac3b5165933a6416867119412d362d3868a90c7185467a47458b3a1e6449c8d1d0e8a24bc431893119d21d14497868512761674690859d1a3a1d1449788630d0a24c43cc893912762e0434686d109061ba423383b3169a06ac5124b4d829a051c022810d07a62d3423b48638492074c34586851276218c25c84dd1a420534233802b00be01f4052851b0aa134863cc89390d1a08f437480c101f2242c19e82fd06321d7c4e389dd13be20cc574858d0d6e1a9a431c23d0dd2154c2328463018203e407b840112160f3419e82fd0b4e0c6449a875f0c2a277c2c647459a3a167411e8799127210f423f87451262074c43184b909ae31d42a688b7008a053453380e51a33069409248638d1611fc21e879912721ba443189330b4e24d4342893b0d1a1b3c30a8bcf0b1a13fc3f787f50aa2273c3ca841d08a633c4060804502991d1623f843d0b3a08f43cc89390dd214742648863126634643a24d1d88f6125c4988495125e10f43cc89390b3a08f42648863126634643748745889e0ed41d98d1d0f7e1d1268ec9310b3a08f43cc89390dd22184493892b0f261e9c2c5858d0cd6156c68e89350b4e1a142bb893b1702172436884710d46347e4f187ba9a3b1b542138aeb0c2e014c68d8ceb99d614aa68dc5070a0228c268cc43d0f5a1ee43a2c74508e1218e2af855510c6162c68bc7a70f6534562688b149a270b5458a4d118e0a1bc436d8301018a0c6259dc5d704062cec39f89c10fc61b6418b4d0f8bae080c5624d0d8f2633c258acb150d5904661dd85950aaa2b942b58b57156a161c2c585e30ba208340fc82b30231297e06c8d0d107220cc3b487b114bd343606c8a9f0d4e25c43368b42950f0eec5434d0b8d9e2afa684c5910f3224e437485ab19e624ca683c59b0c2e190a682c5cd0d1e1a9230cc6190c2628c2512ca250d4d340e51186a69a0300ac01a826a99ff16ac10f826899fb109c2cc810a93ef06d44fb4cfb8f3224e42ef836b11e133e62eb859f162d33de35e8a89157d2f16029842b19e22f143214cf59792286c2c64cf38bae2c1c5a48abe99e316641ea4cef887a24c426486e912762e0434686a7105a1ee45d34ced8d46288c2954ceb8f7a11c2674c4b909a2119407988b699cf164c5834ce581f2089c1914b078c2a2c1a671c5d7126533862d3857c99bf03e41914cdd8b16336e653847699b31e8c17787690f5a20b418e84570ac61aaa66bc4270a651e663cc8924946b28d440f4cd5979219ac2c34cb78ee61dbc3e08841196d32ce659857699a7052c0a680b90249334607c8464999f0ecc2bb46978d2a1a5a666c43d08e1332e1e8858713be1e32664c10d02951a5e34b8a30998f0edc2b24cc588e2330e3388586998303dc233802b029132fe08b8cbd890a2c4c33a8472997719c42b64cb98aaa277c2c342bb8b4e15dc20086610cae0aec3164af381a22bca5f1c20317c532de239866d151d32d62bb857914ee32ce01a83ca849716542aa824a96970bf406c852312e127b621385a50c8522f617e89ec90f31fb42c3424b8f761efc3f187930f4e15ac1e9824b0b151e665a58591117a24c4342893b17021e6443c88d50b5616b449989350aaa1b4c30a8483196332c42c348799696164445e8931047a21e449985a7126a120c36986150b1a32c63fa87f10f822104238866d18d921e611e8b4b0b2222f449886e90aaa120c2c587f70fea1da43e084710cea0dbc4f6890a8f3322f43428b8112762d2c498879911aa0cf443c47998b2216ac2d68933126a155430a84830b0e1fd43f887c1108211dc1948ac882171b4c3cc4107820e001c0854ca9866e28cc09a4b4b86de242c45e89310d0a1a2c5c08375116e2d2c06f80d1125e125444b4b4b88f61ba45a58897092a24bc652c4cb15b52d2e17e833f022e0c64651847695b710f42298471137b273c3dd48bd994a24cc2ca86851276329449988bd125e10f449286e910c2249c495847f16960eec2e486b106e612e447889bd0bce2b6a652c8bd125e2494374836f06ea0dcc48588b711e2037c65285910b4e16ac49a88d505aa07ec17e823d067a2dd2652c8bd125e11fc492836f121610f4345849705fa225c19f811712e211d4651c7c10ecd22f649284910d3e13a445e8ca3112e0cfc17e86e90d161ac42318a290b920ecc2b880c1063224cc3b289d515cd328e274849103a6))) (q (q (ReplayFast.packedGroup 6 0x358e2eb8d631af1360e33e86791235360619f89229aff0e1c5e84d7d88ca118c07683b09af70cfc48c4d798cf2175c6ba4d77982a1c1428486c09aeb15542c985669ae709b46b8c1e5048d35be28287b910762adc1948a8e93ff19ec4ff4d6d822e0e1c6968a15151d359e5a486a29acb0cfc48a4d61867e24726afc6610cbe0b142e0862c9aa7278c5384d2b8c2a20b44ef8d2a9a5b0c141c3833a9a5715542c985889a53243419f889882730354025813884f31e6c13c86f09a23017c0a54d09828e009c0a546d98db20c7267dc8d706862262671c33d11ad32f626b8c50950f12342d18a869963268c4d086cf1339326613480a304d531ee06f80d1114531862688a24967b1a3459e4c398fe221043fa87c108e219b435e4c3789061414658866b0ce22f3a3bbc2ff0d261ddc56b41c7930a17cc301893e82b7039405f814302b6071c04645fd930a17f42f7893e817702ec25b4b458d062d125e0c381103d2e6e2ab8c3897032ccc5384b79898a34a20ccc14d0332052256cc46508c603041d98a65063d2aee0648318953b07e436f493781921b6a46ac2030add218617982688f33047c0a14745843e15e204cc09701321912376c01d07891ba609489368c8330ec2384529999e0f42094cbc10e8a04a419f890b124a14a409486ed064e354c46a8a9d0fde19042c885ab1a562acc4994641953a1f54376838115b21e6449c868d0d661ba432086a510661ec43a28129067e242c492879912721a2c1d4836d035622dc63d892f0922326426889308c831d14094833f121624943208a6910c12a76376838115b21d14094833f121624943cc89390dd2278c54e8abf0c8229a61d4813d06451bb656c879912721a346a988d515761bb456c879912721ba45348b7910c22afa56cc74502520cfc48589251aa623543cc893915b21b4423d8931092224bc63d8b7f937a34fa376cd2b0dda2a2435f4b798e8a04a419f890b124a049c3cc89390dd229a455f85c919f6190449a8661014a2b16191802700b929a63cc89390d661d14094833f121624946a988d5105a20cc41d87b116f234b453486b316fd2aee3a28129067e242c2948924953b1e6449c868d0e8a04a419f890b124a354c46a86e9139e278c37688610d4a2b643688a699262124463d892e90c31d14094833f121624946a988d519f6190454e89348c83354c46a87991272088c10d8d64825304a4492412b87960f9415d4129978204a40228d5311aa1e6449c812b121614a432087ad105a1bb43458a6904de23c4111893318f629c449786d1092224c2376c79912721a346a988d50dd216b467189350d9e1a92320cd5311aa2f044ef86410b5a16ac49a8ce7126519063dc89dd178204ac48585291aa6235409480450e8a1a2c136847b0466045c6a245299aa623543cc89390dd20b2c17989350d9e33ec30a859918ed04ae5e08129008a354c46a87450f3224e437482fd0a520bcc173893511e21b3c2ef86ed157e20b441c89dd0ed20c6418b812b03da0cdc119826a8a53190429488f08c8304a40228d5311aa1bb413682330c811bb617e879912722f043468d5311aa1ba42d685ab19c624d449986cf15762e92320c2fd025201146a988d50e8a1e6449c826f03da2c9c3af89dd173514a617e8129008a1d143748371116e034418c875f0eca27744ea8b9d1aa62354374826d19fe099c2c88ce3126607b45624129924a1e6449c81290a52357c49845298252354c46a8799127214a42d689350d9e2f02094cbc11aa623540948ce30a5224c46b3879912721a3435987450dd22184493892b1702045c65e838f071a190438c87d3105a04dc4fb86a7037222dc25e84cd06e230dc51846418f7211da294c7450d1611ec248892f022e31820d8c7b91a7d04a609489310f3224e4374868d0d4a20e437c8745022e3424345847b092204d46b0892e82531e6449c86e90d1a1a9441c86f91aa623543a2851d1ace30c4094893505e6045c65e8137070206ac1d441299ace1e6449c86e90d1a1a9441c8769105a27743a28861124e24ac0d886ed037206d445b836d06e2242c47882fd06320c5c06a812903ea207c1c68d108363359c3cc89390dd21a3435288350f5220e437c81b10e8a2184493892b097a13342948117026d14a60dc85290c3219026b0c0d91ac2242a69ac5931a6935ae134826d1ad300a402e4d67890a1d126b2c8f10bca24ca6b1c7e7157d06c60d88745022e12044928c61941a242c6b08c6118f735843a2879912721ba462884d718f535863a280d318f52836240811705fa03645068970836306c4342893b125e24c42488d610d1634266a988d50b5a342449a4d619aa623543428ad9127506c63cc89391abe1a1428e8745022e06c43cc89390dd22184493892b12762e0465e82a70d1a121423b87c30f76284437c89e3108204dc3538c6d037212f4266861b1461357e3688bc083631d1424381b105fa242c33a87450226357c09b87190f7211cc2878bc09abf1d140d68c9198f624920d8c7450226357c38c8d611ac604d409b80c1036206b40c38931116e3244516892e9ac7121c3a24d61871e2f026afc745022627743dc8b130326357624384769ab71f2c2884d5988020f32114c2ed0bf615dc2bc8661045210041e54d578766118a6aac5910d15354e11e8745068235462ce8d4c9a9f) (ReplayFast.packedGroup 6 0xe743498233050604a231bc5d70b2a19e42aa856517c21f843f287b9198620cc23a86370cda1a926acc6850922354445780f91b3d35461a08c11847a3542315c9e70022124434288cf061e356431588af0206034460884669bbf08f4476462b85fa124434288cf131a37a42338465145237844db867d1bd628f4476833d1bbe27d42d385730ae2242413f85c703d60b143154deb8d0a37ac51e88ec9bd71d7c4ee82fd047a0cf419b810d12a2074c0a34de9892203046f48c1108c5379e029804d0e01304634282fd0922262c445896f0d1616442d385ab0ae226c447689cb047a0cf44db867d1bce0c6426284d90ebe1d944ee89df0de62ba419b858d0b16063c08d86170c2228c459682d9182137a60608685092212e427489b70d16379e33e82fd0b22169c2d589b111da08f419e83190ebe271c4ef88330b1a162c33586ab1bcb18c43534d59861e279c00884911b3e040c34289ab002212445f488ed12a21a2c0e985ad1ab213742738de30876154428d81a5034e299c13283a89bc701f402d8125029535662318d590aa5378626e84e70029328634083bf041a15aa00dc1ab024e011404a814b024a05fc37886ff00ae0efc00d856a93cf124434288cf1316222c4b787c7015e279c4d58ca112460bf43408d9f0b2a030407488af022e36046a68ddb090e0c64120823f036606b43b386f10e3e1b7c025813499431a143e3849101da367a5f4c23d0b2e155417e833d04061a0418b8a2799421d7a4f3cdd90d0a23b43e3849112a2279c19e868b124603b4513832293cf1a14476823d13ce030407680e9124622bc17e8117066e1db44e08315063207ec33e890917d226da4f3c68511da08f4248846509ba16746a688af03a605340a3805f023e029428d89e697d313a45f440a18142017a6efc9f5062e24240f68ddd8bea15e26edc48702661c6438d87b9138211d433383189bb316ac248868a9baf049c2d58ad10b3237566a682331931374e4c6801500261f1a6e8c5c90bbe15e410f89089b9f100421d431f8aaa16542b34315862a19a418f4dcd8b32330e3dc89df198611d26e4c3bb08a9371e5098c6c9af3278c3514d5f8686247a52dc37311f9042e2ed8d5714b6042a64ccc9900ba09aa6abc6810412176c6ba4d53867e247a66ec33f0682234a583c8e5067a246a096c1050d0a34a44a8894b10a62524096812f9786251a096c5990c2a2c1c3f787f50fc6278c3ca87c1025a251466e84911aae04ba66ec4b909d2253c34685d70cf21b3c351412f890e15542cc8ccb07a61074097847708ea13fc33385490aca13a42eb894e825b121c33f83bb02592f0e2cc86150da630da429c5ab147a088c54c8b950afa15e422f8852972b00cc2be4b5581a62bd2567c1ed1af12a265448bd0958b354c41f475784ee1d5a52bc7b908e124a62148532873b16545e1432582020c8a17ac42907ad0486195858a820b371c2d68685172a0bd4694894310ce2b3c0bf8105046604840f682130442088c44c85ad0d1625444a485550b2a00f423d8117048208fc1928327127a25043fc80af02ea251424889470a0a11dc6d687c30f761efc508861b0efe1f8c3c9884116aa253c1b18bab02521a641a5815505c615a455a892907a10b8e1db83bf139905d62aa8595077619fc69f8db30ad504162d68dc71a522e5417a868b0d0a0414090822302ea22620e0c3bb0cfe15aa0bac47b12a225242ca855502ea162c4a287f509221f044a385050353045c23b4175877619fc2ca85551abd0486562826a820b16b46e38d29172a0b8c345847b0d0a091c12c801100120c8c09080c11132254466e8c65020a25141bc8361038205d421e894f073a19ec0d484ff08e21eec4e78a5707660eec2be894899bb11ec248845f128e15f428289490b2a155408b8cdc9abf162c096c7ef0fea273c3e08a57025a2d825cac5ad0d16371c3428dc90922357c20e8431172a34a41118a990afa00cc1e54d5f8cc2357c32f4b958b5a1a2c6e4849108f6371c4a28949077619fc2ca855517c2332c2e48b949b9716542aa8be09b9316b43428d689b8f16b434282f30d1607946b4cd690cb2197c20284391b8b01fc6e24d699abe19846e3807f058a35a26e3c62d07ca10e46e2c0a51ae5370e19f88ac9abf1704324862d1abe01fc6b4caa51ad209a26e0c68d0da21af24e1c6590cbe1014054843883cb0bcc0f2826904da00a402e807f138610d431685c10cc107961798d5f0a8e10d41d482c3048e002402e81e49b7f0c9c2c54dbd8fc21f943dc883308ee1aac29086a49b7727842c3470f860a155411f827503ee162c38787ee9b7311d46dbc7c10f4916fe30882770b7d36d621e84d701a62c726d9c7c10fd1352e6a5833a9b63176c1048b051ae936be06986329b5b045c66d85869b57123c511c4270daa288a62fc6ab10661ec43f28c5e9b53082418e4da790f218ea6d2c67f15c9368633c84c91b422b926d1c4ff0a6136863f386a89b3f119c2328407079936760068005001e1fe2511c1b509a214d451186a89b3715ac0608d9983da0c8a6cbc6a50cda11d26cac5d718de35e26c9c269005209b26c8c21d04dd1ab661d84748d531ab433186a89b1f1a4c58e4d8d844a09ba69ac68d0bae34d26c5c38717a5362633c85d718ed358e33c8d629b0f13444474b1b8cf62c6a6c2c04504dd)) (q (ReplayFast.packedGroup 6 0x22bc4d5859512760c14279856301fe03ac4918d810f8e35340ec89510466090464c8a2b15221166484820908b128ae132813d00ba2e4c1d445638d0a006c141862b115e26ac2ca8d9f06461a246c08dd489e71a1400d828309e6158a393c36d12a1158e4a8837106da08c2279c1ed060a1a1400d82830c5622bc4d581d90426084449189090d0213cc2b1462b892a03cc6cf45639246360418b8829162513ce3428923050626ac340830500360e0c4a884591b3e11ec24a8491115e268c2b18375022e355c2ed89b70d2636f222cc9230d0216542aa898b111625bc06080f3063a22bc3af87670eca045c6c084870f721c7c4ea8135063e328402882dd8ba6179c286428385ba0a0c00d868508b207b411184f3136e1a142d5862b0d0a248c33e85ab1ba20bf408b8d81090e2b5c6ec875f138e268c3dc88330daa365a279c4f308d215d4358445985ba0a0c2d5868506461164315ccaf115d11663428d811bad0b76141801b0d0a03fc07980eb115e1f1c6c082151bad0a0e00d86851316222c4b789b10506030407f80f301d6248c45781050f8e0bf408b81d9042a29ec4db84870cfa0c644158ddb0ebe1d9c0c289dd0f721c7c19b8475026a09042228051191d0a0e00d8a2d0d0a18aa00dc68508b2248c17e88cf0506268c00d88af022e36040da80d11bb5006e00d82dd092a28f46cf40919b0230ea00dc2dd0d0a116449182fd0506268c06080910c56006c6c08951115e125407487c70d1616442d589ab0906109c340831d0ebe1d9c3b289df0f2a27541ce83d51aae08cc0228a911211006e34288cf0506116449182dd018202444d1862b0492262c44583150ebe1d9c3b289df0e3e1e543ed89d5187622bc24a80e90d1616442d589ab0906109c2aa868115b235d42c383d5137212e4318801b0a6918ae2b1895081230b74342828312a202442b1c9b105e628aa048c68508b202446c088af092a248c16e85631212082439345638d0a11640488d81115e03a43e38495124625440f682dd05fa0a0c4d18483084e166431585630e4f28f44d545638d0a166414189a3090615542c587ef0fea278c3ca875b0766158c23184b90cb60dcc4db465b8daa1aa2315c68505ce08cc193826703d60114138827d07aa24ec3c683730e462d9c4db409183da030416e82490d0a116449182fd119e0a0c4d1898b111625bc39383190ebe1d9c3b289df0e3e1bd43ca87db13aa18ac4d585550412242432d8c3b115e12540748463097235544d88593084e120c4dc8cf107a2161c00d83b70c2205cc29680911a3535562aa85ad05d209a411985950b1530ee08b8485195528ae2d6868b092a35a232dc6850506268c16e80c108b2248c17e8727063218ac3b387950ebe277c1d989ab0aaa0f342418595081210043ad85871362183c2d682e90cb51d6e213859907a11c9e3428681135618ae2d5857d08be1a2a16ec68505ba26dc22c892311da0cf451189510d1618ac1b989088c57164419e823d05fa07ec31589ab0b4e26c416a824f0e7a1cfc4ef89c10b16199418b462b8b220cf411e85550d02289c45e42dd8d0a116449188ed067a288c11e82fd119e0a0c4d1898b111619f4268862b0e4e1d7c3b289c713ba1bcc419881d066e047416e81fb0eb60e443498aa10d561b542f2876b8d1626c42d389aa8eb708f4166859d049d0b763428459124623b419e823d0e4e1d7c4ee862b119e0a0c4d1895109a2288c484835905ba067c49d47278d0a233c14189a308b2248c47689510cfa0cf4511823d05fa0c6406080d1115e120c2ce871b021a051c0a481cf00bd1c6e19b8d490ee211d43d38c3a85bb0cf417e898b11161d7c3b289c713ba1bcc419881d066e047437b83910eb62a8436a868b13620b742c885a71632093a315c685119e0a0c4d18459124623b4268833d144608f40db862b0ece1d9437a86f30e3603040b980930122355412a471b8d0a116449188ed067a0bf411e862b0ebe277419b8117115e04340478a2300be0522315c08f0d0a233c14189a308b2248c476867d067a288c11e82fd063203040688467115e0ecc02f84830b3a052455a810d0ed61e3222cc68508b22c044db44598d0a233c14189a30c56242438d83230e4e11642f285df135626c411185a711da288c34544598e4e1a144678283134618ac484871b064607b426884591356088c4768a2b1447125460888ae88b31a1433c8a230766119c23d8495115e0c7c08b87e11b7a1ee433684589447288c6acc69302520d5c4a847278d0a233c14189a30c56242438d83230e4e22bc24a84671bd217946ac4de98d0a233c14189a30c56242438d83230e4e22bc24a8467076607b4268895106ae24ec3498a231ab3327c4d54a238aaa19e42b689e78fce1aaa393c127090a0d044768223020a2d7c51189b08e37030407680f90f8e22bc0ec8117090a18dc1a088ed020a26c42ef8a228c6f06d4268898b111625bc09987190e362774393817300c625441ab893b060a276c1c183348c571a141b5895085071a144f3862b12461a141418219064603e44578dd91aa223b2141c4910d0a26ac6ac88ed050626dc27486b108c610241e642838d0a12445a089b104260c8c07c88af022e26344c5888b12de121c33c81d90922175c31b83b3076e0efc23184b91bc216d464084750f761efc4f187a70d56) (ReplayFast.packedGroup 6 0x266409582590646030413588ed047a16441b2c5550cfe10f423f83bb0b1609f668b845484d7164451e85ad135626c42aa8b310bb6175c4848377136d0966095868a844f11fc21e867f0aaa16541dd856b0fc21fa43dc87950f6a11d41e98455043b043402280c1029104ae34288af003226643448497134604ac19180c101e203d409f88cf10d626ac57a87ad13be08746ef839c843b214c13589ab02b708cc1ce412b8d0a22bc24b89a30d1211ec0508019133210f40f6815b025623b411189ab0aaa16541dd856b0fc21fa43dc87950f6a2bfa095c1ed0d0a00644cc823d0b3a04ac4d5855507760d92095c6850b3a08f424b89a30d1200644cc898b111608ac1138909043a26dc2648d2104b217242ef8577025626c212ccd590d5508763428b0082b707b434280191332199433f867b135626dc1118227196a23b448485f7047a16744d8858b05aa04ee3fb811f8e8e093a050c685115e00644cc827d08f61a2424b89a3023e248c4a880a10cf60dbc4db40a18d0a18ac47689510b3a1dac09d86850032266421e836d06de0d5c46789b71276132c595869315b61eb43d98b1b163a149405087930b9214a44d5413b8d0a167411e81ed003226644c5888b12de0dbc1b6835706d626dc467893b1212132434980cb0f9634844d886ab0b9217944d5822b025615da08fc47b0d121dac0f68685092e268c00c8999087a22344c6898b111625bc17e8683067a08744a888ed1356089410a821f0f8e24240578259023e016c09f825f028204ec05f83a9029e0e041c9893b02b6037c07088cf06ea26dc264869306961dfc3db87c30f46113c5ab8cf482b71a0c18e875f0ece1c8c3da834b068e11546138275077a1b9208fc6850032266434182fd087a22344c6826d05c20bc404681c3023e056c0a188cf018225a212cc68303da096412382c30752072446780df12d3132c5a1831c8ed71a1400c89990ed623b43158923043a26ac204c57d0af210241e580090e2f016438b82b984de0ae4123421d8d0610f42aa8595043918ae34280191332214c4d5867f077618aa3b5c6850032266421e833d124625441918357018203c41b7836b1276233c4db890908b31a4c26b8b1d0b921794578427d8d0a22bc00c8999087a09f4476833d1246254423f845906460d5c06080f106de0dac49d88cf136e242434984d7163a17942ef876a88b31a1413e88ed0b3a00644cc847f067a248c21e81ed100626ac33f855507761162401c1ed0d0a254400c89991316222c4b7836b043208ac48487c7015e0db41b78357119e26dc49d87cb169a26c23e5c693060a19ec26b823d087a177c58e86ab01ba20b441c87b913be078c3a984750b1a1b6c5db811d0c2e1c12380c2ef0fc10a0e110832284fb1a1413e892305061a2a315c2830d0a00644cc847f087a18ac19180c101ea11543d680a110d626aa315c1ed044626ac2aa859508b302843f0856a85071a1400c899908fe10f42c885ab135619fc2aa83bb01421eb43f08d9b08a909f63428019133210f4341801b08fe166434585ab1356155410ec3bb01421eb43f08455062615aa050c7b913be11d4195839c80372d044d840198d0a006c14180a111da00646c088af0123125422c40198d0a028447682831246087413e89ab003600644c5888b12de024423d8689092a124445789a30b2a353408b8233048208fc13580450ac618ac38c813518620314380462b93ba1ee440f847708ea064c3154563885206e41ea8969026d024634280a111da09f44d5828312461a0400d801908b222bc08b8563018203f4467880313ba1ee440f81171316222c4b78595090e3534120823f08ee11d40c98443088a1b6c3e587050a2210a4028809112d20f52401c9230e4f0bf43af83188ac71a1400d80a111da11644578467076600ac2b1462b888a1c022b1c68504fa26ac2ca8d4d047e08cc2438117014223b41418923043a006c00c898b111625bc13582670b5a26c42798af905ce2542279c7e10fd21ee46e6879508ea18441e884211901116600380f700b233040ccc19902490286342827d13560a0c49186810aaa006c11e8597067a080c51180a1115e03dc23383b306cb15ac3f082dd93be0e72050c685050602844914283843a0c9400d421d80361a1401a803108ce1254457821d044223b41a08a22843b1a1400d80350062119c24a88af04fa26ac24889a303da360451188ed043a0b74484427d80361a141e4827d044a08ac01888ed1246119c19e8a2284fb006c1e486850afa16ac34488ed08ce040407b8923115e028619e8c1080371a1400d827d11da08f4141892305fa0cf45118c110b3a22bc0798c8d1346120c38d810d150a02840a342838d0a1c9c00d427d80361a1414189ab0c5622bc279827d03da11646cf849113460d94484836105bb1a142ca8d811a9a08fc12089230d020bf424381171316222c4b782dd018a035436d8803062e1a042ca875f0eca330c4ea831f1aae174c30f42dd8d02121c2ca855506361d7c3b387650f721c7c4ea8133063e32840dc82dc88b309f40f684f30d0a006c141862b115e045c4d580c101fe03ac4918d810f8e0bf4340831b03ce1d7c53189dd178109f6279868500360a0c31588af135616542b180ff01d6248c6c087c705fa35340ec8233048207ac13e845889e71a1400d82830c56)))) (q (q (q (ReplayFast.packedGroup 6 0x2cbe332858a96572abc5744abd867a155417e823d066e1dc43d38abc944f165c2aa823d144e16ea591c4cb01be10f423e8b44963f125c5a04b1989c61ac2588c05b02852ab616c8aac9523168454842bb8bf20aea024c33d0091158e028856293df0cfc4f748098cfa2022401c33f10052c363408be28c570cf431545bb8d0216ea580c4c90cf61b4434686a7105a2bfe3dc8af9887a14145d344f38b3213ca578cc0117f52bae33d8cd895cb0eac59742598b3a096256cc67b18bd2af62ce8d22955b16945e24a918cfa2cea024c2fd18e500e601c80488ac7123c2b142e387560b8a531c4871b59297e23e8d6e946b16546d04619882a1862516c33f146928ae33c8cf89447104c68d4a0d8cf6297a4f7c683193525be2098b9692d319e4638493f8d9e31da281c4130a0524ee3678d8891ef19e46ca4175890e05d245ec5931b5d222e34c8d6c9013166c68748038d062d2a3f6c3ad190118ce2cc8632813f06dc04f47cb8d9e358a3c7c67d1b511e063678d348ed70b44683473b867e283231bc47f1a7d18ae34088bc8bff19e463145bb867a2c8a294c67b1859078e18581e288b316546d2412d824e04b218dc493191909ae6af88e8849b30bc62941e58be630720e5c5ff183506c647d88f682bf261449f411988161cea050c2bf058e171a00cc68500322664050811901b2093449141198d0a072c4768951003226640508481024e10f408c8d81020a09ac4d841198d0a25440e588ed023200644cc80a10902045c093843d02be08fc0d8892306da233c580836b04d626dc48489b1003618dc2d681e5134506c624082fd0d060c6c0d8875e82bf1a1408c80191332028408b815f124625441ab893b060a316a135c36f06d60db41ab89b71212233c49d85df09ae363a126c68512a2028400c899901a60db446741cb9aa20282024c04f0092351a0afc2fd0d0603645df833682571dd43d141198d0a254434280a1003226642408119124607b419180c1160226dc095843d06ae0dac1b6893b12121164467412b8d0a046449181ed0032266405085910d120c8c060826b11da08f41a08d4c82330284342801913320cfc0af8c1111da04642d5812a82bf02843428019133207b408c83b30afa04ae1dd89aa8233120421e8b7f0f910286342812b12460464476815f014207b410181fb135627bc48440a18d0a0464476859d02be18bc342811911da08f400c89990256248c34182fd014210f44c5888b03960c5c3af876513ba277c3798ae9066e094c153811d012e1b9c404824d0ab6187c2c6424d93be0bbc2c485bb0c3d072e342811911da08f400c89990256248c34182fd0142093c39f89c1062d057e342811911da26c42cd823d0032266409589230d060bf405088af1316222c4b781cb08f6125c4d184270e36043408e811b049a18ac12c831b008a030406f815f02850936342847b023223b42cd80a1047a04ac49182fd115e1c6c08d811d092e268c00c89990d06262c445896f040607c410089ab0dbe1b9412641cb8d0a26c408c88ed0256248c05088af003226640e58b190d0a0464476812b124600644cc88af0142072c100888b12de11fc2cd823d05fa1c6c08d81f10dbe1b9408e86831316093429489a2849b11fc2cd823d087a09343c6878f0f72277c4e78b570b1a2cbc30884c7089d093621381ed0b361d6c57583b300a609342bf86f10b92185c31f87ed0b1914a63428019133211fc050811911da08f4095892305fa1c6c08688af087a14a40a3814b008a009c02f807d014a31d42a884b30a3514a60e98950839711fc2cd823d05fa1c6c08d811d021a1a0c4c5888b12de14a44d1862b03960c6a315c59b047a1d7c3b289dd13be1bcc574858b049e094c3c0855d05b2013436f8c468a5311fc2cd823d05fa1c6c08d810d0d06109c12c804502920304315831a84b32b7c55e83d482bf233c0e48950823314a434288af0032266409589230d060bf4050898b111625bc23f8119135610240f68225042a1f1c057815f136e29d44d18cb50c0617dc2f989b11ba6128418b875f0ece277c3ca82588c571d7c3b387b913be1e545ab8259965e1d6a0afc685023226ac00c88af0a52102411282150f8e07b44cc847f0256248c050843d164e1d7c3b389c70f6a1ee44198475021a09641d985770b92057c53a89a282bf1a1400c89990d0610f42648b2b0d56030406f8693017e233c0af812884b3006434288af0a5204644d5840903da04ac49180a1164e1d9c3da899908fe1a0c21e8259163e113a12cc685115e14a453a41cb8182037c0a381cb119d0466342801913320eec2ca85550a5222bc09589230d060bf4050898b111625bc3458497134604644db8259121208245564119877611fc341843d0992113c3d681190f6514a634288af0032266409589230d06262c445896f0b221a242d585ad135626c423f8555044e0eec104820d03f2242412c89b716222b945988be10fc213cc066842b13be047436f89b90de109663428b0c82571a144578019133204ac29481ed04b223b451e822713550966342852903da09642c8812b115e00644cc847f044e200c4d5452984b216440958685115e00644cc843d0646030407888cf04d623b411e85291356169c4d8847f160226dc33d84d708a61eb43d889df1066162c2c6866b1bca2c72294c6850032) (ReplayFast.packedGroup 6 0x2402595c9dd10762caa700c22b04321f126decdbd132937fe6cf803508cd37f6104831495ef19fc57b4981930211ca6fdc03f029137e607b87fa8f071a04337866b0f0537de0f6822699b70e742418cda9beb0d9c4774df3978623226f8cbc312052aee13881ea897712ec1818aba985b13446164def8aaa37b62cb85fe9bd71e7c3bd4de9888a02c423a4de583b6162a13ec43d077609f46734de18b5616b44cd8ce7133919de67387a70ced329634180df1949377e5e189929bb32f0c48e4dd7842608844084dd5842608843fc4dd381ea0c8a6e8c44714fd092e33f824a973f15541dd8b9f0ad536f633f89a69937156c30d87591935092e1dd824a8bd7347c2388ceb0f76109c20f89e30d4e1aa434785ea9b5f2f8c297852b0e6636b604d81ba9b53132c06f8b709b4b03bc3f94929836e24a225dcb43147d0f8629783e109761caa6d0c5051999366e01d8b60947f28fc18b40298052017a5d3c43d108a1f045d34a258d1a134433e8a2492eb19f44ba4d97842608843fd4d95864608846cf4d8f87a62ad402b4d89883a31aa6c0c90706e2233252ec00b002a29726b7c41d07a12b2e1e48aca9adb0d6c3744d6580b2367a599cb330d49341e02280c1028532de0e781c30119320e0a68c1388ce00ac6cf4601920a18042f8815e970f17e42f6815e89eb13d41e54a7d844a08543fd4607843e29f22fac6070bea057a52ec0130ff928766218b8a9287250c41c4a098be615fa4ecc9d70ad926262788978930b0fe41e8497d9a5e0c5a4bcc0130016005440843c787920f1c1f78013002a0ec24baccd9062d254e22c8a61011513be4c784ef1185250e3b489f481171234045492d89d214ca48acb69170e2342460c5710d6102060408a5c917b02046f0400b8102002a009c08100250056040801485bf020416f42e581020b921c9c08107250236040808c914320cc504478393b20c5a3b1c02b0799195e231803308c9182627184f102bd14ce231846514ee320a20dc9d50ac910663b4897081570294055826c882f1d8c18b43e98b42159a1f0c52f07ea14ca045c3bb0f91020604089848113141465b408192860f8400c80810112022c6b640898836262400c8081082e1064450808912fa2f0c4bc8d07118222f44e5897487cf1f8c6ab40899aca195c20d898907ce02242d58a1d0d16048c3588b5b0aee0dbc1ba878308b6059408380be87c33594496841b1312195c00c80810c5e0fa41f083730c1216ac345836f070e24546b788a1182627bc3b78975108212444a94d6f8cae16ac00c808114ea35b65e189789acb106c1ae89889827245417e8d6516252b262cc8487022e330a4a9cac912f110b62168c1290db031406a86e4883726144a186570102105c20c80190d1a1b3c30a841b12f2022c4508487022e3734416886d12ea124434585490b5612e44be85d70cf21a8a436c9430cae006420d89790116228424380810c2a045c6e6882d0e321664367868d12a621b421e86370a522f3c3df8a110f4e210467385870b1a2f244be855b04820c9c429896f122a014406c81349ad3339c4f08458941b132450649ef822e27ba46fc7cb0031195e32b88de9a43017413346578cae2612613c5dd09b21aa2551c5df0d4928fe6138314930319b45f948fb8cf60eec2eb844f15461a8a32bc01912863544450808b12f2106e5e180808117125c04540819302261420d84170102250c32b85ad11be35a44be88fb131208f451f82dd0ebd23ee4c089850836105c04089430cae16b446f8d6912fa197417688fb0aaa164469085fe9ad326140408981082e106c2d386569ac707ec18a4d5f88d215cc01a83cc9a7f08f419c4c2f8a0a11da5c8c23f0db528fe1b7862b122926361828c2e810302044c2408b83a62e42040ca3f13020f9c1f4808112fa181459d8685131a169c3458d3f12ea2c044bc8a75011534fe24a808b9aa22282040ca3f0b9226041f483e10abe34fc306808b01010be63f1845881171644045836f1285022e48a8d23161902062af83e907c2183447d81ff049217240458081082e106c32f82cb05f229341b78914949b1a0419e8a4c9a7f34fc51f4d5984060cf41294a6f8aaa29bc22c4d55867a2e0a69fc5c91a7e351e58687eb0ed218aa69fc91506d6250a51fca3f11bd21862d4822310c128fe51f89809a471554690c7e113be348a51fcd21082e106c51f894296cb0cf45b24d358612043c19b4d218b5a261268dc3491a2f1de43b64d0f84062aac5864d07839a13bc2a74a1d842a287267cc67b0cf22642640cc8112952f5e5eb8d7499eb21045e44cd98eca271c4ea883315c5326e41f86be98c7318c64d89b0996b1d840994c9b8d3e1b546584c8d867a2432640c6cf12a131de4d389ad0bae26ca3cec2170c0e1e72547c68d151d31d617e8b1298e7251c4a58c7197862542631c6d11961317e4eb831498b716942d189a498a7175c2b74c3180a62cda617c387066530b633e89c113c62a7c18c4a2f87ca28ba613c0db0601051602f8144983b1d8418a4c1b81b2114a5ebc61517ad304632f84050cb12fee17f878e97c71b0415a86bc978b06e40278136900f01e44034bc18bca2b661dd8ad896cf17941048b66977f17b42bc4b9788c215da5b3c6930cfa2e8c4f486aa9697135c21e847f16352d0e10081f10dbd2cee2fc85ed1841)) (q (ReplayFast.packedGroup 6 0x96067802497af19e45eb4b9f85aa2e7a512c6d114492e6e34a8c9a84fb19fc13e46c38b2a2e6a2e7c2250d8516fe2e785be8c3311f46d441e783ce1862561cdaf158500961df802499e712f468f4bd78b3233ca5cfc59717ad09f623f827c973719fc5cf4ae38cf22b8a50ac38714290ebe1d78b9a994b11f46524cd98cf23362687c6811a1d29be2ca8a6e8b7f1a6c2df410b8b26042a702c67f1c092ace2cb8ab29b531a0c6d44b3d8da22cf2526c2031499314e33c8c5298371a0c60d4da58d0638a2547c6d1151d2c460e78b1098c703c46d2498989d2262259dc69f18c5102e2fb8b3a805f102c0174e2b8ce2115a6fac3631be938a6066830386060c6269ecbc90aaa34f257bc5ab04462bb464c4a0388fe19fc4e98a0315ed389e17e89709c4b11fc57b4e238b4e17dc2bc8577006a0f2c276882e85770f9415d4e21892e2d3270dc05504a934064f4831497bf197c33085ef0c590096032820b009600945ef4cf58fe233d2637c59f18dd0ae615c8d00972b088c2d58e1b172a0c8a70fc8331c3b1f9422c4e1b844638562d5886a9c27338c64688d29c17016c0a647178b5217dc7058a770e2d382e2d485f70aed36960728da498df19ec1dd85d718de314a704c59d11d1381e21e847f08e10d962ca8364927718542c9893a9c03177c6d0c615127d329e23f8b61194e16325ebc1ff0bb62f5a6ccc2231c0136562aa859717b9352618286e8955f284c5574d238bf6198220bc3bb082e1a8a674cb6117b204d266ac2210426005a594c6631651327e160862c99270ac42c44c738b3e15925becbc319f6252c5adc1051299200e1f08899128e200c4a24b2f88820bba595c76916410ff61fc83fd0ad10f864a883e1128d1b0e00486c2953f18544ef883b19a926ee2ca85550eb236e43f781209287039c191471796b60f2a361c5ab0e2d101e5d289e914e10f862038163129a12541f0469781f217ae19182231b29101e4a284071c2513d60868d2c882f20cc3f287b11976113a203c945080e058c4a6847b082e24345d584cb087a368442987bb1292273c33f89ba882f141420b8ca51171105e34182fd06d2249434c8c73087a18bc2d68da10f761d642aa8949152e2d6c5f684f50aed101e0b1894d07c32d0463943c381c20f0c1f08a0308a10f860708c9283cf105420986c282c7058c4a341978cfa105a0b1c163129e1b4434b88d707c2065c48680f908ce0ecc20389490cf2165c2aa81e7151e20fc3f18d990ad5079e4a7868d070e24941af81e6880f03e44a786d108ce119420384b9047a2b2c19182190ff21414241859d0bd61904547832908ee1eec3df89e30f4e2cbc5c54641908a190442145eb8a0a12e407c823d129e17ac1c3892506c213e425a80bf021a352423b45eb8a0a1b445478b2b108e20b43ba8a9f15d1079e4b488f2832f235c11e8163129e1a5c1f08ce305fa19f40f384670766065c2f541e7929e1b4407981e709a222e22f5c505129e19f434686d1127a250423284b912860a2c241859d171633a42f541e78cfa03045be41638d2e25341f08163121a03e423381e7045b37fc19141e7993e0c8a0b1c697129a235c0b180c1144e2524704894b152e169c5cb8bec82c7235c1f08697129a381c1c3892507020bf4671830f08ce0ecc0b189490d02065e10185970aaa348c2b5416388ca138c2788ba911ae08f41ca8acb0be631cc241859d0b4e1c6c1b38579021a08b40f3801106aa058c03e81970289381e67188d70a0a08f45c18dad8ee21dcc320c7a70f8215be241859d0c8115a62b486650add2f4e4b5868d17fd235634088d48e4f19f44d9469791ae251434b8387124a2f4c3688727129d2f4e34b8387124a2514703894517a6253c264868d0d2e0e341c788651282049c17e8ce316ba141423e8dad0fa61ee46d04943929e23cc4a186a69c0f38544864bd38d2e0e1c492894511ae1c9e1b1890d191a0bf41b48b2311711a5e4a28697129e1b447034697928a235c4a683e10d2e1b4c393890d17a62eaa393c47d11ae0bf4671868317061db44e089cf1b5222e41bd8e0a8d2f253446b83e10d2e1c9c4868e0917a725144a5868b0b4e2524241867f17a538263178c728e4f141434b894501be1a0c67188d716561c9a34bc6971756243234bcce3128a235c23e8e088c33186434b86be9c331e4455a4bb18d0603345d84a158d32263450a86c0956708f45594e17847a2632702c2051c09384610c822b0ff52626271898887c3297c4a383e108f6235c4a288b9129a1414708890d17a6199411e859d1b42333e653858a97a7385c21e84cb17a61b4c368894b129e36843dd824b139e252454b844f0b4e333a5e9c5051c0e2e9c4a78bd306c6249270bc387124a38561b18e139602253a708cca51289383606f89d29b5f00ec01e833887c30f8452fc495129900be01783cc87c3251c0b3847b024e0f84671894110ca2514486850506f2253c368868d0992297c5d387d31b5d0f8646b816708f6049c4a0893d10ca2514706894f0da20f847034e0d824e3834707c379121938364a28865127a25040b3847b07c238226d6c52f1b5a14aa705c9f511e50f861c6838f0a0a08f42ce8da10f7e1ee43c987a70fa630c42c681bb182a1adc30d83e09c132e0c62b8da09c0f14145d38a8e88371ecc335841a9c0b0f0c2b54e038776) (ReplayFast.packedGroup 6 0x2c0400c41fd85b20b4451840f5929203d475184971bee0c8a07acea30182252434289510d8209f44a540e7888e1a144a8849710ca250449e8e21129618545ca859908fe235c11e858d194e1fdc3f787f5021a046c3bf89cf0f82381c2858743018203c407380f511721fe40ec89cb129e0d8c1bb892511e60e1c182869903fa0d2436f82770f3613542f083b500d2302c38a49cb8d1a32045a547438646051c0a4822b03a2017a360cb1f11ae15ee11e83648adb125c2bd882d13be1b0441987e501f20c8c23381ed07661d0c4a485550ad91d0e07c868512a215ec41a87a919ca388454c88f31296320446b859905aa2862360c67b0cf225144a4801901f2125454c8b4d11ae252c2cd8615141d15ee2bd867b0cf225144a4868501f212542328b4d09723204354457b8af60064359868d0da232043558947163e388425c849711ae252411e8a6f19a225122bdcabf12a915d62ef86a8882f07ec17e833d047a1d0c56b437f87160d2c0c686c086a319ec2f28416857f184471f429d85fe27ca14dcb5b19f50a162458a0c846316ac2bd416386a20afc142412f929a006411889491baa00c40b1812f01d203cc3fc821706fd04be14d8163129e1b3c3468dd5121a19f41188949025e235c06081ed10ca250449e889919f60c543af8765138e20ec3798833176a2f5455f8b8b1a0a0b6416888b90bba18d42628a310d7e064c35e4163853604bc46b8dd5121a03040f68163113233ec18a89f90ebd058e3598231129204bc24a8163139615d4748429b929604bc74b82311292375401880e901e61fe473a821707c238c41bf4231825e375446b890d04230304513412f83da04bc10a8949042208c44a685ad0d0a12444a58951125a1f2c4a74231928e08c474c83e0846304bc10a8949002237544868e9912a22df4647894c842325346ea890d025e084465780c103da004411883150eca275447982151292355c4a58c8f1d4108c66578d28825f375401887f901d234a401887f901d6375448680c103da0c543b289c713aa20cc4a6812f129e0dfc10f829b053a2524118894b0bae3a7c2cf8ae28463375448680c103da0c543af89df0b5a19643078e7a825f25340608dd5121a07b418a875f13ba00c43fc80e9113204bc1b3892505fe25541c38b12825f25340608dd5121a07b418a876900621fe407588b9046216ac5cb894b14161ac42ba8463092204bc00c4a0b89d2282c00c4b978bee2e5c3584ea787120d2415786be9d4b2c7c751c68507c13a864a384911681323e4aa88991baa2434340803103da1fe40ec80c116421d7c3b389dd0f721c7c17e80c110ca250449e84850a0a045c63a8473066e04cc09a82b1071e11140dc8c8e97ab00c40f680f301d622643fc8bb5042e2f5274fc6cf00313a766ab8e9b93c2339a4fcc019022e27e274cc685129937566ea80f91d2f235c74acd5111313a4e1f183ed0c1937560768dd494c329847124e9189d2118a4fcc9df13ba18542cd823d13f1282e35983e1113212e43ef89470da606d45054d238b52348a15cc02b057106660cc81489bf701046fd4e8f8fce15a2746c2230b5209ba403c191103d095e101825683cf108421581e68c3f1054403861e9d170eb423a45f98bf21982662c7c30fee331216ec2dd0f193a2608b8dda9d0f19f434089a89d0b175c4c84e838b72077c1558002996b32d44e94e8181a2274a73fc5d71b5539f655089e913c939ee2aa85950b0d39e6198839c9cef0eac3ad4d278f361a446934e758d660062739c5e51ce3082418f4e6f8cf2179434983050b2a155419a876d0ef21f8c4f1875906920d2c2b286ab016a129413b827505c539b62aa8a629cc7398c4e94a9d841a2a72735c11714591ebe3d78c3a997b034c33d8cbc913b082457e460592f217bc4ce41e583ca18142f789a48c531a4c44e45c583221442160c5c5058218a20f7c1ef046e078a734c4cb02dd2f662408d9b17b22f9a733c1931ccd26f671289bd1c0d078669c8c7d03c21d62733c185031e32b2732c0d91c4e1204731c1171969398621e8cac8f5f1ebc628411f8b2e37bc0ff811f0fd517d62fa890483c3078419b4e5f980e28c272ecc010d1a261a72dc3af0ad50c2e18582751561350661a83af0ad635042b24cb3996615e244ec2ff113a279272cc20706290c0636f830103ea2b5a61ac4c11869395e00680050ff939561998335048208fc5924e538ce615b250bc485142d2abe08b84850a0a2aba049c09302e5340633e8b3d01a23402728c68d0e4134f608b882a997f164c69e4aaf81122c4c5578cbe9c9f321c6734e4d860a2c4a584c0d11611392e3458e4988b615da723c8e3092224b2584cb090629391608080ed0ff5390e25e8b818bd217543d047ab84122e02217c6f70f5610ba720c32308be15f271fc55b0b0d350e08b89dd0f72350a71ec0d11055350e6a18b129afb195c6be4e3b8f72143271cc10101da005a71bc4a3088611c25c0c6790bca2e026fcc0e91bf128061e48a010ff50f261e480f708d538d630a85990b0d38ce17f86e89c6313a45f645cd8c2a1a344ef87f11016210431e864317e617342ee842b12dd38be31588291aa938b624b83e0825715540958ae89c5338841164daf951e14143204da981ea08ac1914d1f807a162a606c5e30ac9249e49386991819326e1b483671165))) (q (q (ReplayFast.packedGroup 6 0x1d6418e8ca103da1bf40f5861b0ba209c439c46dd85fa1a342aa868b0b2209242c3861b158e111422182e314320824106820f0dfa1fb43f284d90db92b1e2aa868b0b22161c34689bb0eb2120c3dd8de108f2074c27f86b50a9a12e450346fd888a110c3f682e3181911b617e8555023a046c19589d30ebe1d9c3b289dd13be0bbc3ca89d50b0e11b42218ca10c362b0c1718ab488df0bf42aa839d1a961fbc3fa87f102361f8c3ac879510823284236844308de1b6c36286fd0c360b8c6c74a658b2208cc121825d1a9632dc664497d93260bcc2d68b1f12fa304432f843900fe02ac02d8d7093c30e744f0831e92fb2c7c4c7860f0d0a265c4cc86d1158e20fc4f189990a0a1b4434685ad0d1611ec61b8bcf0b2a199c4c88abf05761724659458f94ca264c3428b4105e616b458f899908f6263c282835d125e1a64557836f060a183c48b86c5108e211442187690f821e9c23884770cce19c42c78233065625f2557cc111386197c1d48b9308712a5e5fc86c494cb1254342868b1682006c04885910b5625fc43f8697125a367c4d285330aaa24744ce80c101d213c427182fd0906141400b8bb303b216d452b83731205295e340820914320c741db83bf0ebe1fb452b41dd9d4e007c558834b0d7e16f40ee80b30005076e753801f070e27c44c68ab10d7e02c40ed896094b303b42f54a2996921aaa506c2fd062d280e71788a693f3354c4c0c1171c790fbe1f780150016004c1d8846292eb1ee441d89808f0719e44ba87830ce62cca4fbc05313e70b6412a48798c2a24fc31e866510f11c5e3458717100313a4357c6af0d611c5e34287168d5f15c435784628e2f25444a386b9978600ca2c1c6991001158e0fd824e843b1a4c17741b98da2101a097c051037204da019c12f00662262097c94b1d4a0872019c033121a0bf44a5821d0b5a1a2c23d812d022e04bc4a2868301b2158c4a7843d00321a346dc855513f225222b1c9450066243410e894b0e2e280c4a4412f822e00cc48682fd129608742d6868b08f61244342894712a2141423b87c30f76284437c877513c6210463a89f1066e0e341c78925025e253c1b488b906c3034461d412f90ca250449e8dc1025e160c30d84bd099a158c5184033929608742d6868b08f600cc07388531132041400c8323129207b408b8175128a12444a38505185e1f0c3dc87750fa627c4492836106c622e44a786d113ed087646b894b0d721a2c2d3894901f6235c48682030d0216747098d51047a2f1c44c821d0fed0656283815108ee28440ca46b98d121ae24aac59d073a2d1c12946b98d72235a3d7c68113e5087617e87690eea1d1c5908337043a094a2f4c9e30d561d642f48b2c8ec3167470d46b98d163a543428e2c88bf167411e82fd062e1d7c3b289dd13be1bcc57483370b162b7c1c7838d023615746f3412f8cfa1b445c540f58aaa165c6dd8b0c806700cc07a868507c203fe096889881eb252c07a89490b4e03fc345812f1292117c4aa40ff80663a8c01980f51292252c2d38c6481eb00cc4a380c101ea24340738899091e1d8408b894501fe22e461d87190f7230bc00c40f58d021a140198947018225441f08899090e274c08b875f0f7230ba019c0c1129600cc4a480f501ce2c7c4868a2711ad03d644c812d0d7203d44a280330f5e252235cc0f5128a00cc4a4890d0182280a07ac94b092203d2019c94b006625142488b4c820f1ee424381171a861ae423b40339296147406088651282111c21e847f0066214c58f8105121a22640838683022e059c17e873b13a6398c4f780510ebe399c4ee8c25037900ce46b803301f7039c74a403391ae252c23f843d088e169c01980c110ca250449e890d0d06338c17e859d047a1c6c08e8e750032388c435894f057607b43468cb316422dd42fd85ed0ebe1d9c4798ba905de1ed416682d30942156c72f4033929600c401980fb19c225224fcc853121a389c401cca30c6d03ee07d8803121903ee4a580fb128e27e44a2849101ee03d24fcc0fb128e03044a589f90406235c58f8105140527e606082fd13f2253c33c8a0b863a1d9c3da8e2493f303ec4a38033006203044a589f91416243417e8a0d128a155451483bb0b2a2862514c90d0412080c47988d706f62c7c0834a198d02299418e4a0d892213a432b4a0b806200cc4fc8803820225143d7c0c10ec3039c44c829b9c4a1eb40f0c7b90c6d03ee0198031018207844a789f90536039c08080fb1132251445c867f099604b43d7429b8a3a3a8c0f0894f121a00c401989f90a3a0a6c07e88028537243434080c112960a6c505876113a5282e486894b053622640608c3b117127e64a58949152e169c2c041e18182252c0f08945020203f407b890d1172226414d867d13a61d9c38f8c3a92ab33844a541e183c2243428e844710071a1440141e192aa039c44c812d10ca250449e86d1099219ec3468505087a2abc08b8a5917420e3c1c681b90f861eec3828775139e312c06b81e0825b04b41a088d693970d8445c4743836a289238acc950d5515b658786a281eb2d0474b40e781ce251407c84951d4603d4714894a81eb03d438a894881eb3a8c07a894f01ce251467288f30bbe15b238acea301ea253c07389450bae15b2360c02b033103d6073894501f21a1451483e081cf3a8c07380f485a3) (ReplayFast.packedGroup 6 0x1f7437487ff0f0e132c349804317820bec1d387cf0b4e050c190886a8f8f003c002800d05fa0c143f9857b86ae1ba2084c07b010a020c525800f000a003401b8811021207241d387dd0996010c59187f2808700dc03d80430872003c002800d102212242ce835706de0dac37487ff0f0e19ec3498bc10af6005c21386d518b915ee002800f001a1f3c44280850b4e198432f86850bda18b2084c00f000a003401b881100f602140418a4b0912221408487f306de0b443ff410980f602140418a4b001e0034002803f008210f40a180c1006e20441878b45021213241ba87fe89e70014007800d09e500de442800f000a00342bd84970ffa13cc442800f001a00142bd84970ffa01ec04280830922292c21e847b033200dc3f9833f0d0603645bf808b0f9e16ac31b886b0f8607b4595457b902606644428043001e0014006868b0b561f3c1e6857b0d0a24b43e387ff08c6339c2eb86790d1a1b3c25c8d669027003c0068005110a010401f8d9d14ce1ff4279cd510f89101616a8416842316c4345419997aa2202021c19909e608442e48885008600fc0078005001a2204202847b092e124472b881310ce215c01b885f01b22dfc712887d0c0616ac444826d00321b3c2cc82cb10f1219e00784f3110a125c5fc440581060f8c2798211080a10342a48c4b0a35216e0078005001a213e5e187c998961f1a20dc3bb0cfe122436a84c911f6106c2274211842213ce442800f000a003440881990d0a22045e1888c8423084442b8199110213cc442849109ce0f8c04186850a36118c200854889e722140078005001a204c21e857b08f6125c72b803710be03645bf8e250f9221f41d985ab0aed00de4338117110a010c01f886910de00dc4298a4f10fa216c0ba83bb0bb6082c0fb84f308b115ee007800d000a204c442803f0082219c533868b1cae16ac43e863301b2034c6124211801e001400687f9189606644408d51109e2234442803f001e0014020800d14ce2f0c4084199910a0214041807b007e00344338a4110ae15ec525821110be3544427849501f20662108c8671482215c0068885007e302c65784950b4e0664108887c9817219c5208c0b10ad15ee4428c4b10ce31946318a410af6215a632c0c110ce290442b800f17f222344338a4110ae0034442800f000a00fc0208a671bf6204423d8af90496318e15d887c98971a144424c258fba0db442f4c0b801e2fe66a88e5697ab003c002800d0ff2290644285ad008600fc5204bcd8f5e275c6ab4bb585e616a43304bb38856190a5d4c1c9007e003c0208c6302852e5e33e891e972b22a46a888e683bb1c8c41d876913ca077418b4b7d834a17fa5bdc1a30bfd2d265bc8d05184e27045a44aa38d262a8a5adc2c70c592d2625d879a968f177c68541db8d32076a599c4c914d92c3e2ef8d129613125429946af8d5e1a2a577c9c710662b8e6858018958f0bfc18b4ac58062050a54bc0591b1929de17f834e94c3123c02a8b0890e3177c4384a378d3228da2b9c113035a04ca01ac32308ce00d42b98d9e92db29844b64a658bbe36aa502c34b140a1a92522c6a71c861a924e1c141154a270a50dc6790bae31ca4f3c1b5161125f63f189e315dd0c0e0628302922b167c488c033129922f617f869905dd1d360fd82d5063a1d3414b480189a21b542ba439f8cf20e7c6f74479952e1b143388bcc88df1a641a58ab102a2054c488431b80360c6c05088e108de26442d38a750d0a00644c782bb047a141465986410bee2a3c4cb446f91c211bc48b8bc70fde1f8c23c46dd86de265a2ffcd091a2111e61b5836f11fa37bc4cb446f9c5e2382236c6d1158a2a3a050c4950d16169c36080f9014111866f6839f8bca279a050c49500321a2c2d386dd0d82118423180e901ee03042c88685100215541cf87f311a62f1c3f787f50fc61f04236897d1242074c45e85ff11de2dec17685f100be0ea45338359014234ca236c1d912262174274837309e2138c48c88ef002a120c28281ff0b6a30bc5ab84710236199c171856a873f155417e839f12fa0dcc27884e3144e215446e8e4717ee1f1446884830a0a16d40ec8a56873f12e449684e709ba0e7c51388ea873f1a3434082fd0aaa38bc42a88dd11b22fdc3e285b503b211bc119846d14361eec1cf87ef1432161c1db83bf0fda11e21cfc1ed073e245223cc68d140e1ad423c4a1b8d021f8c3ac8ca10df92006472891b160e08f46aa82fd0eda1dc44e087a70b16199418c446181ee03041e6846114ee1004522897d1352231c4cd8d83100125f64be88eb144e24824beca1b12fa289c4584a1b9232234c5e38a1b151d25f633c8e2f1002238a360cd9f08ce001c360431b8636264a400ca8f107e278c59e431b8d0a26c424a88e706361a2c2d8823d06de24746aa87391002267239cc5051b590c6e34289b1092a239c4d7868b0b6208f439c88c9063636bc4ce4739959626c4473887f12fe258c39c84670ae60c8c48e867d067a355422f876d03f6278c4818b3d133a074c5bd805f02991ce606080f9123a19f419e8d551052274a36ec0f30392320a2c7c0f9028d006e2c7897d092a1a1400d82490d1602442c885ad0b561a5c6cf8881135e258c4bf887f134a155448e8d83018203cc074868d05fa232400b81d914ca11bc236882b0dba1fdc3f787690fc6)) (q (ReplayFast.packedGroup 6 0x20740c0876513aa0a5433e8947031239cc4cd418983122e0c4714189933e0bf419a881d0302271c419875f107608cc08682950d3e16ac00c8685031232c434582f304da0aec58988a5195e04fc5888141196610e41d485ed16b6197a0c4c2950d1a19f435f8abf0c1e17242ef8a43133906064cf8233052a19f434f87af15ae27d44cd81ed11c616ac4a3801904d21a1434682f3196226742ef8cef157d038e4a380e3126223fc3b689c113c6060417e82950cfa0c644cf835b118a3834068831b1149060614a867d0bbe342c42f40e3852a23fc17e867d0eda270418c80c113ea238c56b81f5040e07b43d7899b0ee61c7c4f1877912ee256c43b869306920d2c148827701661a9435586e50972129c0b587a102b2134c0bf81890302263c07189470102216c4ce88678d9e217e00c899e90b716a4232847b1b0a04da42bc67d1389206633e8a548fbb0a543458685003216b459d8bd713391f3e1dd881888df1bbc18e43e188de00443e788a50fba238c6eb832310ae267434285ad0d1604fc51c83e090af1f3c452846f00221f744718dd7064603e406080091c2a263c14a899b0bae15542c98b308fbb11bc3e788a50fba215c4c780f90646086442d485790ae251a408c2950cf6204242bc29508de19ec3ee859b06d623fc2ef82d51b421e1a408c47b16e11f763e788a510221f744c74811801203e424a83230432367a3eec99d00120a5443b895b12ee111c3ee899b0b4e086443547dd88fe19ec11e859d0aaa2f1c1258a6f06ca0eec3f785e31bd2273c3f18e051a8111be3e788a508de250c6e9881088df11bc4cd829510ae1f7242dc2951336215e0f688de8fbb11bc4cd829510ae17943ee88fe90af16542aa82950cf207b42b389e10fc2277c2c3860f0f9e22944ce823d11c61a142d683e106ae0bcc557446f83da1f3c452829510ee256c4bb855f0446303c471823d0d0a00641f0868d06ae0db409488c5060a0e1c427899d0636169c05082bb0cf610f426b868b196611ec2e486ab163a20b441c80dd0e46078c3a98bb708dd213e346859b0bbe0b5430a86cf17e1204e1a08e168ff3135c5e047cf852a1f3c4cd8d5111c6251c1b588ff06ae04a4093887712ee045c3c387f9070e26740828e6e8ff3185414a86cf0bae251c33c83571a1604a4416883b0b051f761b589468f9f214c6a888e2852b0a544a3474d96162bf214ac9a1052a0dbc48c4295852a267a2b1c30b08dd0f9e16a8562852b0f9c4d08019128e263c14a899b0d060d7409482ff06e60dd447f88c50412037c5054295928e0a5423cc35d0dd10a564c78295128e11e4452838713dd11e64c7874d05fe12e4341887712ee11e418e840906e623fa3a6c0df06ea231223cc47f087a1a6417f86830ebe1d9c3dc82ef0f6a381c2278bb10a163472204c1ed03f6238c2d58408852b251c341887712b60d7409482ff0d622fb41b983750b92267447f88c501be11e42d588e303f60b543a6831d00d2018c3af87650f721d3c14a827304ee25bc703447986ba04a435885f30c0625e41ba88c517da267434c82ff0d060e1c34586150b3211ec23c84ff096e053c1a5877b138e28443f88e0d16c21f26195858c87cf268400c894707ce26243e486af114a0dcc47f835d02520bfc187887712b625dc1ba8bed1af6121c462899d070e045c068859918ea39ac38d88db0eda06cc11f804b0ef211ba357c4950d5d1f261f3898913362c244a3837311fe0d74094830f114a35ec340829d0ebe2774302c11713e10f9e1f386b10be6266c1f283ed0c0a251c1b98e9d11fd0f9e4a3837311fe0dd4462887712b625dc3e788a5092a32bc2c883e711c60cf40fd823d08be19942c587f70eea0d744c6812887cf1f245a08de107ce266a3e7c2fd0b6a0c3c43b895b12ee03446bd8d51090e045c4718ddb03661f244cd8681041216542aa87af105635340128a190ebe0e3411f83b71c751f262f985ab1c950f9e4ce83e70fdd1f1e0fd82d517d6358a3e2c8331a161e1e34289a28e872d846d984588e6f1a04738432d888e0cb424a811711511cce34c83890c3a11e2356c7370f7515b60288b36865b264c086811711520ec4660832d06620ca465785ab134a367c34b839d018224743fb86810ed20c62284c67d167913ce3dc89df0d59106e1788b6287d714143a143b1935a0c6c4544005800a35f21c9c005196d0206002808085f700141d842e5800a0faa16fc00505bd029e00280a6833300141724109800a0e4a046c0050119021600c89ac81071a144d6407b867a274a021ce851325010628487330a5d00fe0688caa806f13fc362400f89ae19ec06f800f063a1d9c4e387b51066005e59486aa801f19bc33a8b1c801b132436a867b0b3e0eec2eb841b0cda19c42b64005801e001400680371022005c4278198802f003c006800500f61ffc0428017008622143e2803f00821fe427987fd092a32bc2d3814906de1f3c0608a270fe501ee006800f000a010c03d87c5010604246a887fc8213003c0068005006e20442828885007e010424a8a85029605243ee81ab01f228943f94085801e0034002803710b62042041c00f001a00143e4407b801e0014006803709062042021cd9d0f8e003c006800509e61ff403d80850106292c3e280371022221401f80410b3a1224084833d0fe62ea41ab836f06d6) (q (ReplayFast.packedGroup 6 0x106653a801a87c318ac5f28ab282db05b444f803f1306006c2478413082a1a144c58dc1108a1f040d4416d913e05b401f867d1306104c23d849112e60364703894115b61f0c26b8769117e27946b6416d9306227c209841502da1a2c2d585911cda25ea0b6c89f1aa2237201fc03f02da121c44f416d930605b453a816d007e11ec4c383e108fe25ca1f0c4e91d222304299416d807e120c00d403f807e25cc209838912f605b444f8ccd05fa10643e14389882a10442aa85950776332a0b6c03f12e605b446e8413199a1f0c14ac769052907f62aa859503f90a564c189730d0616ac2e7886b05fa07b418b416d8826105466687bf02931e9c2ce8107847a163201fc9830032261c0b682950036260c35986d3029225fc1c48495113e0dd408b8107117e1c6401f438993062d0446e823d06ba24ac39c898c85b30e1c23c42959306104c20a8491003225041ae892b0d320e1c36288470eea355414a416d9306261c0b6801b0032260c248841312820d744958a15047a0a5646e868b0b5624b20b6c9870a3a05b43e9883b05b21acc14a42d98032260a0b6c98705b205b417f86e906ba250216cc75f1076260c4c3851d0d0a006414ac14918020d7414a416d8826104429584b91812260c0b6897b05b222fc0da86af113d05b63408389117e05b418c43898d020da4495829d06f623e216cc37512810a5634c892a83fb10542c341dd98e200ca0a4c01b12a21ae44a641198d7e1af41c6896e803707744ce8149133e169c00d811911c6354465788a48293006c237811911c6266c0fe899f07c22464101823d157a04346a88955114a011424a814883fb1f14060899b0232289c47141dd852a219c0ee87c483d3175c2d082030f0507764a381dd104e24c20eec2950cfa0464471897712b621dc34982ff03ba1d7c3b289c70e4620ec3d488331a0a1a9c35285dd133e169434289a30c2a2ff45f9837f094607f45d98c3283bb0464471829508de19f456381f113ca007c4bb895b10ee166c1c481dd0192203441f899f0d0a268c30a8bfd17a20e2c41882d91765077633e89e31691006e00d885b1261006e4cf898f03d207744a382950d3e32c4349846f00360a2c1f0891905fe2d7462a41e980360a2c0f487c5131e11bc14a867b1c1a1d9c3da80df09ae0464471899f10221a2c2d38a27133511be08c88e3133e0f8419e891887872cd4237411982320e2600d828b03d331544a34119933e006c4a382e7052a04644cd81e9003233fc4ce868d04661664367886306b22e1208cc68507c2246417e829502320e2434f89a30d1a0f0c65885ad195e263c06f87ce8787046414a868d07c224641e1899d0b5a32bc4c7878781be2d2a1e1cbd70529046608c88a50f0e35ea1c4c99f08f61a2c3ee85ab133508c61dd84570ce2286a08cc11903bb1a144cf4119823207744cd81e98036087c2fd85a90af107763c389190232268c3e588c5052a216c498869300360a2c4ad88770cf20c141c3899f0b5a1a2c0ee847b131e102426b8e0d08820f0c3af89c713ba1c8c419881d06923a0c40c41dd995e2604452411993460a5442d893100360a2c34f895b10ee26746588787123204641c381dc82330a543e588c510b624c433e801b128e0b9c550885716f2309c6828e510b92266c10f885f07160e24619808f133e08c42d58cff023237740f4485f85fe1a4c5e888470ed21dfc4f2816b0695077617f867d0d2620b40ee883890b7251c413c35900351f2e00d8371128d07a60f482a08037006c3e2c9190f0f0f844cf401793c6273c26b80168c170c1410e4425839e382a0c0c67d1ce5038e2aa8701063d006e47f801b01c606044cf429183920ea20c0c2950cfa0a444718b650eca27544a381810b4e37bc4cd4181852a0a44471833d03020bf4657868b131e11ec21e8409118a0d6c49883870f0d102606f84d716890a460c083810b5a1a2c4a382f313f62b541d489c3011906061c082950cfa229419f81810b4e0a4400c8947070e0bcc498868b07520d6c23d81ab118a03447314291914a0cfc14a867d11c607ec5b287650de6238c452818980aa2b7a0c0c99b05fa229419f8295174a1d944ea85e504120a5433e831e81c70bf414a88ff0cfa26742ef80e3114a0cfc4cf818113362e944e387c48303229419f82950bbe0bf433e818115de2b5a0c0c8a5067e0a542ef82fd0cfa07b40fd88e30b560064685882d107227743b48971131e2b445ce8c9881c7267c14a88ff0cfa038c4718b65138e20cc14a88ff133a177c33e8ae281c70a5447f899d0bbe006c17e867d0d3e25dc43b89470312266c00c85ab070e1a3468586cf071e0e34498882d107220cc41d87690c2a2fcc28580e315ae0c640f6820703ea03040c0898f087a03343cf8b2d1062134c16b8425192d060624a857908ca209c305835b145d038e00c8295133a177c33e8d0b105a18544ef83270b32163200dc29511fe19f4071899f003626742ef81808313082414a899d0f961e1a0c0c0190d1a342c3678cee8037267c19e88e3067e22944a382950c5e16b4179801b195e1a2c23d81810312266c34282bb196617242f6800f118a07241ad83a916b62aba0c4c947067e22944cf833d11c616b46578181087a1a2c23d82fd052a19f42f2800f118a0d6c49886931375060610484091335038e47f82fd01c6) (ReplayFast.packedGroup 6 0x16442d685a711c226442aa8513125e1a641b5836f06da23f44cb88c303fe25a46f685e508c21f843f589d5098a13644ef8753176e0e742c3823b0d6e186c35a831b107a228c0a88115035a1c2a199c23d060a0d040c48a3b0665144e1ab89168113245c0448357125d022648b862f01120e0418d88a3022e24c4345868513320c144a088e105e6041432c865f13e2172420e876d0ef21a6423d887306d60dbc1b6834b069223f44cb88c302a6055413a827710a6264467c85550b2a0b8c5f040899262245c345847b0d0a26643178357125e0e1c18d88a3022e250447082f3020a0ea432f89f106de144c49680889283245c317868513320e1c18d88a3047a255444586d10db924c648b8685133218bc498894111c20d5c49783870636251a4aac419128f354445149418d1611ec34289990c5e0bcc1d4836f06ae06ac4cb892f070e0c6c4518105022e27c43b9876f0e3e210409b8a8f008a07140ea8aa5011924c630789170d161a144cc862f07022d6c18d85c11146045c6a888e105e6041433088530936264421a85550b2a04242c3892f0fee1dd44f8492d8da2265a495c69313d52466268819681530b9c32f8c11087202a41ac82ea9227029400d48ff8d260e7a47dc153018605ba0fec0d103f923e63c4879a8e77109c3ca87c119e211d423b804b088a141c2a7c6df0de1148e34182ff06321d7c4ee8c230a462c4c2a7873b070606f604a81bc91c710f423f845291bf213444d845e807f00fc6934563807e158a46ec03f1489117e01f845e8dfb00fc37e45e9807e17a243ec03f10f9236e01f8b80918b00fc4e6442f807e10ba460c03f1cb5229601f8e54875f00fc1d741bb807e06ea01cc03f00710b6e01f82da84f300fc13c42e3807e0b8a263c03f098d227e01f8d768fdb00fc3f6450d807e14321c8c03f0721222601f8c46837b00fc0de4885807e305241ec03f1461136e01f84da87bf00fc1ef4289807e0a22395c03f0e551e8601f87a08dcf00fc3734709807e1c22382c03f0e0901e601f80788def00fc37b479b807e1e6a378c03f0de108e601f8238841f00fc10747c7807e2cb23e2c03f15c919ce01f8b248c8700fc561446f807e276a20ac4310a7d104e602843d180e25ba1eeca3b03110f6e01f82ff0ed21dfc18e834b06920c2c103815502a625621ecc98d066e045c44b432f810e20f2081c167020507f61a187c6829319cc197858a81eb18bc48840778c2e0b3c321403f807e260a039c1c5011900fe03989730826105423f8e07007e1efc0a488dc807f00fc489807312e6214c2374073910a261c07a898300e601d6368801880e7260c01f891301ea0f741ed83d900ee01d40398413082a00642418c39186e07f42ce8888845b03e424a822c81eb22144c387c512f6260c0d488a5113e16444bf85d7110a261c07a8018913f00fc4898b4111ba227c45fc0f90d81227e6a8889e914b1a2c4c1489d83a6051a3e2c89d12fe1f144c1489d930606a45a689828f9710c424b85408f8b22744428415035228f446e823d0b1a1fc442087cb1cba1f123e5c8850f96261a44ec89d0b3e25ea44ec59b130623740d48a3c911b2f0c00c488991ba214c6154885807e244c1b78940910300fc52b487d8cf2350222fc33d08bd1bf633c86fc8b9b1b3c2e64879861e27e243bc6cf10f106560d7819490df0d0c53048698d262812433c67d161d217e34c8ea686ff1a641bf44618cf2118242dc33f1cc520c619f8cb4904f19e44be48118d9e2f5a2b6c48f0ad91f761a18af286c30cfc1b0431b824e0c6a2a9c5a513ed04be247812e8aa3176c44e454f867e399220dc1cf0835153633e8ac6853b1a0414e454b867e31d22a4c33f1c4d14763678e5089df0a5427744998a3a12620ebc51d03ad13e628e84f8893f147424f449b8a3a126a21cc51d087110de28e84368a2f147428b45198a3a146227bc51d09ed006e2a8801a8a8f152c00d45458a9e006a2a1c54d003515062a4801a8a7f154c00d41d183a2006a0eac1d5003507160e2801a89c3138400d44df89be006a26ec4dd003514f62a1801a83a7074c00d453b8a7e006a29cc53d003514de2a2801a8a2b150400d45138a8e006a219c433003510d621a801a89db14ec00d44eb8a72006a274c5150035139e289801a886310c400d449789ce006a249c4ed00351246275801a882314dc00d43898926006a14ac4e90035073624b801a8353124400d416d839a006a083c485035103d6209841508221a343678c78807f25044c187c502da03d44bd803f13060cf446e810712fe339c3f787f10fc621046ab88f906e6261c3678e5c82db05b401f40f5807e03d40b6c33f113d03d64a0803f01ea0cf446e40f59306104c2d58a75003603d44c3868b092a25cc6528375117d03d6342898b14ea006c20984151b82211465787c11c0e25ca01fc9830826105401f816d01ea23741c4897b0b5629d4342801b131637046578295108d0e2601f8983082a10442aa838912fe175c2c98da70f971b3c3e2c68513150e264c1816d01ea2374083cb1f003616b46578483071225ca07ac03f0cfa10544a0810712f607f407a82030fee17943b488f9158e128e1ac86e8820f260c0b684a3131600fc2ce84150f8a210c3d381068f8b1a7c20984151b82397400d86cf092e2d344bf44a38d0a260a237c38912f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c65e88b306b623c460b824c83e73544058c9050032227448280b1125a224c20c86b311e607cc5028df083e723f4265847d11a2240433f81f28997132c52bc3751165227644989050162295c481841911a222744794a57920a2ee44498905039a24b447e841911a223cc0e9868b0b22185411e8ca70b1a27ce08687f50bfe052c3e080a513e6381a527c55f0b6102c64498905149e02c4483841911a223d442c859b11e6074c00c8a55847a1732527c905016218bc484cdf1003102c648288930162241c49688fd039a132423d89030cf6106446888f510b208f42ce81f3144e0ecc1de83b5148220b452785a70d0a24243468b890aed293e3688bb894831ee44ef84f316ae162c08d87c6944f167411e843d089e1eb43d987b913be13cc3c98b570b16046c1e883d30aba156c20f804d118907ce21e89011c0634945e340b192062414483892d11fa224c20c88d1047a23d442c868b0b4e006423f890104960d9453782271c0e2d8400f80b10bc617440f9850b118924b6449841911a2241424a892d1482240c2d389010d8208b40608a2711dd22761ae889d11e1292e27185329483224c5258907148223ca0d8c5f30ae206c427184629483241420c88d10d0a24241b788ef149e0a5449886af1481293e3178df0949718bc449892d120a106446888f30d0a242411e8df10d0a24242c888f510b2218e0e985cd8c2a1b3c346858d10c60e041c683a905961732496ccaf120919de4f4865a883324145dc8905083216ac48085550b5a240c2c8861511e637c40e98a4b11fa380c33f8677120e175c34686cf125a32fc1658b028cef19fc2aa835d11e20c1434c843d0ced292e0e689011022241c3d2c2950a651066482841914961a14484868b11e612546f8835d11fa10f450288f115f2240418286990f82155433f87a4949724144838419003232bc58088fc883310644824a459202241444988f306ba0dd447888b3177203443408387067e34f2520c9010b922c343f587690c56240244ec685060a049c124862f12121a641c388f30636028421e847f113a241c50289010cfe04aa502c5f70b4e0aec659489d8c5e0e1c479831b08fe10f434c83050cf604ac48085a70d1607343688d8b0a0a2e9a095c9bb02551c561c4889c8ac71b3c50244af80ca018c1828562894f0e1c2bd43f98cf21dec39187e5105a15941fc86aa894b12941a584a7095e1c52252c77b0e461e7c41684a50d551d5630d82770eaa1dfc55847f98b2a1fe251dcb590dd128e6695851c80e7289403983a8946316543d54a2f84122862512c1d50751287e17f80d11cb2158a422c6150d8a211442187c10f4e11c43388e34942b146c00d4a0b8a7a0ea21f5c48507d528165448aa293f3197c33085c116b527de24085e51b6927d61b789b293e713fc00d49c5891a1fe20e8c3ed0a2d05de34089c4805b074402d80ad029a00b40bb853e93d7301c60189e18e56356a1a6c15502a220f21a3c3470cde0d324edc05b03a2052a4e6c0591b21272e4678b011199271617f8db0805b00b429f49c3876e179c5f049b583a60e240a641c18aaa16540e049a393562f0c4d249a19be6233a4cfc99306ca26924cecdf91329266e57d88cc9037247c37489b318ee206a4ccc0df12d9263e2358dcf014a05324c1cb430de111ce222811b08e514be4c181bb0a5d262e64883571395260e4c1852e93130d8c64e49878d1a1a644a783571271260e04d852a837b074c1d44135826606f409a498185121f323c1c0c10f1d13f62f2878285631b5427e409586620ac406889d30ece1c7c2b98135106202541c846ef8dde18aa4bfc20517791e0e104878292fb080c0ff892306d624224bdc04f13e525e600380ed079a11a2217c191056610ba4bbc0191369250641688330f721e443d88b6119e2238c0868d068047008c010831492630a54358492d8cf22fba1eec92d132502264a283dd132a02244c9893111fa0d5c1b7892f132e25044ca868513320e1c4274089928a0c3c044479980be1e621eec3dd132925ce04788a49233150c201801a8dbb124c35843dd923225141ee86dc92b7185450f8bd092b310ac31f43dd932224c447e899307ba2664367895b125e256441689df19cd256e1ab894492b333e4551495581020ea24a3c15302aa23124a0c85311c124c61b58944925b265448cc0b512890226044899485bf0b7c32e46b7838a075404643dd8d0a265205ac0890d0a266431780b506360e041ee88e105fa0e1c19e892f06b60d6446188fd03f61adc1d4835d03a6265c385c6d112311ade05a862f06361a144cc8387125e0d6447e83dd11c2167404482cb082e0d744cb43dd8c5e0c6c1c082f30b5a2b544fd83a90d1610640468141154a08ee60884390cbd02d605a823b128e238211dc38101121a144cc82f30b5a0ea434581ab08f6228c1c3892f06b60d744618a8318f6216a05ac23b11c216b434583dd11860d6c05a892e8a27275c0c040b58d0a266434c808905fe230c23d8105114621cc4ab854b022e350c3b687730ebe1de43e0837506e20d241a5847708ea265c47e8275016a12bc28789e501aa05621eec23b11c216b4345847b020a228c0448c7b0a96045c3b987c108ea199c415423b9146022411d899104060d0c1ee8d548477169c345849b12a9022634289990c5e21cc4ab89170112) (ReplayFast.packedGroup 6 0x10e2067c0c7123a1a14491890d121e21742d38205067211ec20982f3094622540828117185e1f0c37c8775025e27c4374835b116a06d461d8137019e01141368233060d128e10286851246031c48e85050576169c6578917140a32cc70389210b921eec34686d1099219ec6bc4413840a1a1449180c7123a169c3578895195e281448b8b0112410ce60638b4d12390816063891d0b4e1a2c3428923018e24740e681a9112a245c6a8811711a6041431b87c3125a1dd44f8890a818f0ce4342892310ba173444a84131236128c6c1820508f606a448b8ce7018e1fba209c5cd112a0ce42098917035228f435744138b9a225434289230c2a104c49086cf0c6e2844420858312f5104e2e688950d5e173444a848d0b321a144918615121e21742d58637022e1eec3df8a11194e273c3c987a7108208cc11f8241121238d415f8aed1932242c332866b042a0e1c3f986c5015e142c20987c515691abe6a888d28b9b166434289230c2a243419c890f10ba20440e681d30d1616ac469823d022617343fa89210f821abc48b8ca71c0e043427f814b122617fa357c2950d5d0ce63428bc312450c1e19c8307066d25ee3748637125b24343dd89cf1212248465e835b116924261ae890c8e77034c71240d799d614ac3338d02818f0eec21e89cf0fc638942278c351436035c06384d3075d15b63ca856d1a9a045c11f82410e750ac62eb82b085db0bb405848f989e220ba251c4a3121920460e6812a8947128c0d48917039a2254490863301a62eb2251c55f040a2eba17cc3590161081648d862f04090bd603e81c316f904ae17c8019121a2d04469812b12420b6417a412b923624345e387ef0fc6360c6f7812b061302c41c384a285f3246c48e8019040b2434102881112410bd648d890d040a18bc5a083730636234c05881ff044d081648d891d1bb223e467387a50fde0be448b412b80321554346812b123a38d43678cf4825715543458591121e21743178b410636234c1dd847f087a089c5e3812b040a1fbc18482f4920f176c1b3c367016100e637c8775178a00e2183cc7d110900e611e83371a7e0c1c1c6838f110a00e469d44138a1e12042098d390e09241636d888492031b4c63642f5939e1f8c17a46bf91a6354444a438b8bae19e434982490aaa164c4808721105a20d44ef883b0f52006430a86bf17fa347c1c581f292070dc405849018032158e1c3856291e7231c46588f31756233447ec811003123ce46588c711e6006247cc5db11e923ce45a88f3119a339c3f787e31aae23d61b980b091e722d447a859311e523d63678bba91e7175c42b88330fca23cc6ab80b091e72eec14585d710ae20d43d4882d10761c8c17f8851049223c61bf8bfd0c2a07ca477c35906e624e21d5c3ab11f20f1204dc05107aa026c09b44ab8f72110c17784ab08e1234636f811d0de1045623884770886045441e48b38ba6179c395489d888210fc4624893856a324a1edc6990efe0f6c06d88598d320d2c18589468db31da43f186d8872b0b5c560436986d20dd44a2436986ea0da2135c30f04d622aa1bccd5311550da67078369061e34a452f839486d302c442c837506f224341b4892505fe224c01981a90e2e2f344a4489386ea253242cc375129a1f7644680328e870bfc5e6471d891e22aa386c42b0c891bf62688a6a8ce715944eb89d28a8319c437e44cb9bea383464d4419931e14fa1fdc3e31abd076e0ed854c87af207c0868b1085eb303443e41f38c7a07cc31d424d86122cba100c3fb07ee0f5a0f9c09d05b506c66138b79097634143cd41138b362e3a058c2011206044c48381b10162049c482824d11de07cc468810511e600643688c4d0af5093626589050402240c0898907036202c4093810511e6006436883eb189a35b445942018c5e06c44848904839708f459c411391e6072c52b80b101a206c40da811312021a04242885a822724140d880b106ea22cc0da81130b560064345847b06de23bc08b80d105b228b2089c11303970dbc477411386ea22cc4688113016203440d888f50fba1c6438e89dd0de61e4c247805505fa0d042af859d047a355456f8ca90ec20a9c0f681f1040219cc4bd82f503962dca089c2fd016203441a081b1120a23d442c85910b4e08f44818055091e1f7465487190e3a044c08789dd0de6355456f897b0ec20a9c4c141b1920a093448388f3016206c423d81a911fa10f420c86b106de12e44778b7f183510662e48905036206a447e847b0162045c6a886370e8623443e1890110a61da42a488ee836306c4126890711e602c4093836f148a23ba0d8c8f3120a09344838019083202c41ae836f11e223bc1c389ef11fa06c43454419849a241c47980b112620d7447e88f106de0e1c4f788ee8363180c0d8424d920a09343458591083202c40f988d10b56240433c85d70aaa006434686cf0c2a339c6d38a630fde107427f89e30e1a1502126c24d099707cc468424d883224141268599035223f421e847b0162216400c88530d1a1b3c30a88ef022e2f3c6e68ca705fa036419f850f0e3209042048134849b106448085d7049911f65bf808a849b24140d488fd087a23cc058863312a6034c1264419920624140f988d10b5a1064482868b035223f431b80b0883324142d688f30d1606a447e80b1024e04143e187bb0ed2)) (q (ReplayFast.packedGroup 6 0x26bc26b8b67134a2dfc1b9432d90de030a186c0c301b20c3c43f88c906b61ba46b08522818725ec19686e906ae247417e80c3115212541ac835d147a02c44d78e87134a1b040c0820901822c12061c019065a1ba41ad88c912f60d5c48e80d11ac20d741ac89af016219f41f589d303521d9451e89d50302269205bc30d02a6030c22280b70f8611d2196c32d00310dc644481950de10cb61b888c9060a25ec196887f070e1a641d8831b089214cc48e8607162634b41198af7090e269433c8923035229644dd823f0aaa16542f58cd51c7207ac1b5827101620d242f280250eaa0fe43f64607870e1db43b8876f0ef21e9c42080cf151e09c40d48a59147a17ac66a89a5073a2a5471c453381a20cfc33e882a88930cb44d7836f123a35842a58a3301a20d8441582950352181c299437192f60cb41b682d1123a0cfc00c838713e21db43b789c110820dc41ba89ae86e327940608a8f10e10b461ad86e905a20ec43428b8c85a30d6c3748375135e0db448e8371016222a417e844905a20732224c6930cfa28f434589a516be164410483bb0aaa038c384844908962f024e1c1cd122f006c2a1840308750d7e1af80b0913b252c35dc6bb010a22741b98afb1349227657f87ac8ac322742b088188d7726b40e6868b0b22245c4d28373147a1eb4473801913ba1ee44ef823d1c0e355435d858c922f0734345859103a6037c1dd8e25137a11fc3d984ff0f2635bc00d4373935a252c4e189af10de22a430c81cd147a239c19e88e7135a037c4a589c3135e0dcc0588d630ebe277400c8e17122d270e26b80df0d06238a44ec7b110661eb40fc820d0d061a4c17f881905de17442f1889c930721bc4a548d38f6e21d63b4854890df26b423c830f05fe00646b0838710e91e8e02a804887b726b4019868112c621fc2e985e50bce26bc1ae86e905fe0dd446487a3070e0f6a3d1c5c9135a00cc2f289af06ba1ba434c82ff04121a0418785550f4610f41c3897b076224c46b088d2900f06d4437428184860a040f54099907a026467846e183f2083400142b385660ad440e44678326201a17dc2fb08cd1a5634a86e0926b251c1a74917935e0d7449a40b9829602e40a648af86d602c244bc089122d1d761c983a880f301e43ae41b193c606c2000c0010fd9220620f89c28003000406d8880912b36dc238437786ee02c20ebc07f010e075a0c8c19111551c3616b870c8323064444c47cf8aa2275c14e4191915e06a44518983114e0dd41b7835d06e6223c44a8897016231ec34181910d6212e424988e30f6e32cc3b485ab16b207ec44841919306229c1ae889706de225445781a911460dd44478c7b06e602c423d87cf1152180c2f98a5d09421a0c21e81910ebe1eb45ac807b08aa07b444883b3137d06462cc82ff0d0610f442687b913be11d408d87c508aa1edc3d987b10ed21e4c5ac83d1040e10843dc8723087a213444d8e07026e11d40c889e1070e21624c1c8f5115e06a43e788a911460dbc44a83750412223c63d896c915f1f3c454837506de0d741b9888f112a225c17e80b10d0a1a2c4578591070e18544c18177114e28f4448833d1911260e0608c7b052a11923e7c983115e2264455836f112a0d7444b82ff0d320dd44478a0308f606a44518c7b140a1f3c4534a0396821a2c44885a7070e280a50dc76d138238324f7c5a91965260e3598745803222aa384c2ff145d17ee2fd80b08c0f181c05881270b561a0c1b4868b003211ec1c38709118631ec4ab88730a9639ac3b681b313821de450f470983521c246f985f71c922fb2384c1a908f603440da87088c0f16ac3034735935216ac4754709867e141408b885b0cce32b2154c645055218ea376c5a90e8906fe3848735037d0f561ea86ed07a125ee05a899292cb168c4d34875887a045c589848110e924b61c3846c92471a3436881b50a0a121463049218d1a0c141c389f11a2e0d2a48fc6790d1a1794355470b85fa1c2a489c4c9032d243e2ef8c688b4b16944c94217842e02c233bc5df0cee2c9a485cc670a99242634289a691a70d840688c1c916b3544475413b85aa07ec089823d027521c60d4849108c90a4617987f3115a111c42e85050d66381c3dd87bf0fc61e9c43889a910a6173c05582bb194a0f2c18388cd159a197c5ad829090e30e7469881c090bb16b4408cbc3135d1fce2238505024e2e8424d87bf147a2d043d389a919ce26ba357c2ff1645173616a8e008b7f087c05843398da216b41798339112a214c4538595186e128e30784138cbe304418343398a0a16b408282f30d1a1b44359867d05fa02a445382bb060e198432f85c90c1e33da183cdc5087102a62d686d10d6616542038c370162183c05442dd8bbe21c451086a8840b039c44c41378ab616fa095c0ab123d033e18283871561031e16e89648157033c44a80c7123a02ac2d686ae819f031c48e80ab0b5a234c3428923019e246c408812b092a11ec48b824b15f102ae067891b0aaa16543428923018e247448680ab112a20440958caf08f6245c28283bb087a2be45a787bf049610743d388d30b0e0bcc5b740ab818e247448680cf1236165409380ab1aa2234c5a082f3020a06a46a68917046634bc0ba40ab818e24743428923121a033c48d85550b2a14146a8811714c6234c66d860f05e608cc32f8c110156) (ReplayFast.packedGroup 6 0x80c0bf831b100e08b218dc62f120600ca116c62f006623d4466417f950e080c12488b506d2201c1af40a18c5e00cc05085a70d0a18bc657897b0d16281423d81cd00320aec65985ed045a0c6c0cc817f06a223ac443896b1842167411e85050942381c3df87930f4e30c42c6858b0c3a186c33286e7107a131c1da8a2686a302842d3868b039a32bc00c862f160225ea18dc0a10b4e32bc34282bb1966006434581cd140a18bc4bd831b087201fc03e875d0a320e841ad835309ee12dc580840a86371a1405085a70d16073415d822d195e32cc2f6822900322814317897b0bd2197c0d581c90c1e2d6c64f89cb063602ac1ab86e916021a64475823d070e141432086c486370c3c06f832d06aa053c73487290f621862116c2f3060e17a432f839302822a92050c6850c5e02842d6803316820bcc11681cd0eba0e4c1798d730bd2016c21c83e516b63042116c0a11682073417985ad045a0ea40a08aa5082508b60508b41039a0bcc2d682c7082506e604e80aa814306e437480a110de13ec342862f045a26ac4d4838716020c6a116c1b90dd2028443784fb0d0a18bc11680ab013a16541a888eb136e147c1c3831a86a318bc2f28019070e1b4451a831a845b06e437480a110de13ec3178e870d6a08b44818351003112261dd84890c190d461c386d106362ccc41c88330ed21ec43158afb116108b6104862f0d2600641c386d10636132424483508373028443784fb0d0a18bc1ad82f9045a25ec1ab81b9015626ac47689b712fa195446741b986ae02ac17e8b69037226a458386d1122506e60dc88eb11621956244800f8bca003a0dcc2fd067a18ac3b387b50372266a116c86f05f2028424a8caf0032164411686c10156030417e8e8716d20c743af876517a6275432a85550ace179435acbe911d5195643d845f11c9028643781270caa028400c838706ba04a232ac86f09f61a14317897b0caa26ac472823d0e721ad4473c36f01551ad634289ab0a0a0cf4652898d118e0d6c09446558c5e21bc4bd84fb0d0a16541b780ab0d6a16544768505044e32945b48903116113ee3178033039a049c34281d30d1619540de83810142239c21a8b93003614fc1ad835d0966272427d8b5b1731239e0e6868b0caa06f40e988710bfe049443ec00700be02e2438c07d16f519560e981990caa0bd400d486f8c5e00ca3cec5550da228c23c0c61b19891bb60688c2c8b6f15542cb8d1f073a161c11b85b70fd91b0e2d385ad11c91ad610182268d5b3544453451f83fe089a1e8c6df1111089e0e087e90f2a1f843dc83bb044e11fc21e8e07039a0f4428f86c288fb121c21e847c8c1b037c10f421d876a0ef452087ad105a114c10e86aa8c0f224445885f1822e14ca2f4c9f90751175606188e684ff09fc2e345a38b522efa229c4410196114a2b5cd8711590d966a888ac86bf3544447424b8cf215aa04ec6850139031e2d183bb047a2f1c53783650fde031c12585e31bd2273c3f1804d10f9027645780330baa25441bb894f0bae19e43178c810d1a24f41028561122a0d7c30a86e90b062a4c18288470f0232fc4ad8775013a0efc45245d5915e25440198377129218bc4a7835f19021ba42b08c4910a6235a2b0c12d040908be1178942889326b44d7836f006502c637680b085172734058402d851600b21b4c28b06d110be47780b085bf0b7c058432f85160cba0b1c28b02c50fe61458e92845f0a2c117437d9a4602c21bdcddd01610dce3ce80b0845308a405842eb85d602c2038c28b00e109fe13f80b0853f0a7c0584299853202c21b5c28b0c190d661bd80b085cf0b9c058406f851601ba150c2a101610a1e1458286865b0a2c1be430d8be202c2174c2e90161086e10d80b08107264c4d7802101062c044d8421d8baa08742c5855d0f8e251c28086ad16ad08763f787f50bd21f045ab4021935a1a144d6803313260084454857b0186239c1a08117136227c43b689cf197a0db44644021935a00cc21e89b10d1a19ec06188e712c621fc0e681d306d61a2c058859106da232411e84d706ae1ba423f8305070e087416887ad105a238c22786ab018200841da85d5028e2164086877b142211d2168c7b913be381c35a858c843b135c346867b16361a9c50e8b9b004220b41da872310b1013e0278c1e8293311435540c3935a00ae4a580c3005622a416888c9113a24740a4836f135d0526061802b11520b44464889d123a1a7c26b867b029207343428a3d1362269421e847f130e0eec2aa844f0f5a0d5c6a482ee8293030c33d802b05a2232426b88a9113a24744298483134a10f42aa83bb0b2a113c3d683570f72277c374847502920872015c02b123a0c3442989a4861b00ac48e80c306da2324069844710fe157c33f8555061a26bc26b832d090210f4628899f137a0eec2ca87ad0f662cc43dc89df0f26178c23a8587156a10bc1e8432d861a26bc2af802b123a030c1b688c916aa1ecc4ea845916be22ba186c02b06de2472015c30d00562692186c0c3061a234c1b9402b80561ba4061830d091a03641dd835d135e135c22887b313aa0d640c080b08057030c186848d01b2111c4b1887f065a02c4528802b134a0eec10f8983135d087e341869309ae11443db87b10ed220cc2b08b58805716ac10f826f10d600ac4df432d861a030c24680d9065a))) (q (q (ReplayFast.packedGroup 6 0x11fc44d884d020a10f423f867b13be0b44279858b0b1a287455f811d0ab6187426988331c3220f2082c67b0ebe1eb45b2844f0156135c1b6888e818f11fc44d884d018d02d6317803301520284000801906722d040d4897b087a02d444782f306da02ac0b683a907020d6c374831b08f604142d686850bd2107421885390a2a04544538cb30bda297425b814f03421ddc1d081ed058609a208ac67b077617946e540b58c5e00cc05480010142006419c8b41035225ec23d81050d1a02d4055809d10a61fe445340b588f60bf420440a98032000405a817501560fac0008019016a04cc317803302ea02ac0eb85550da228c417c86e9022a0bfc05088b1020a02a208ac2ff0b2a123c1a182031a1e34042a685d10bc6214445d875f0ece14143dc87950e6604520ebc62f0066000400c81330aaa02d43688175015628c448141758c5e00cc1b68001016a05d426881330b2a006436880a1186e183c0eb835f116216b420941d7800202d40ba84d10c5e00cc05082f303130d7c4584175800204cc04e85e50c5e00cc33c8019016a1b4434686a3106620dc3f287db1bde05d40d581b503120bcc0eb418987520e0423641758032000405a86d1142d04ce00c8001016a1b44346862f006604cc361817506da06240da84d1091e045c50b87bd185d05d609986c30032000405a86d10d1a18bc01980ab03ca05d41f58189891e22c408b82f3082630bc3078dc682eb18bc01980b500320004368835b189a1ba2099c055000202d4317803301421ab4099817509a20d7c1b680ab0cfa012208acc31022905d609980b5014218bc01985a70d16126c00c800102ea02ac1b6835f1c820d040f68291047a062439e89dd06ae0f62148c669124505d6368833f03f60bf40cb41338c5e00cc2d3859d0032000405a86d105da17ec32c860f186d02d63178033014204cc05a81a90d16169c0ba86ad0d8505d63178033026602d434281a90d16169c0ce8491092e137425c85911682006400080a10cf21554148809d02ea02ac0f282f90dd20d442f1835306be080c0688b59143218a43af83bf13be16da1a9c3090c0d0d4633c8d0f1256034445842918aaa19e434685e5073e247c5fb8855105a20cc2da8487022e1ee44ef87e5073a11dc23a8565047e142c22282e2833b118c32b83cd07c610c43e5819d0a7d04ce0008133052217940f0c45903c21f82045c5e5077619ec06c82090536022c33a867113b21e3a14dc2090bca1edc3d9876913aa394c3c7429182660eec2af862f00661234000867b00321a7c050809d02ea0c6c05582f901b21ba471287ad0f6e1ee45e987691b362e8c60b821f020a2082099c13304db200c2a441e58142041466e417f81b20cfc2914133826618bc01980ab014205fc1b6835e82ff18bc019817f06da231a0bfc85303ad04ce0bf848d088e000400c868d0d0a09b40f2813284db0004342848d088e006434680a10d5a079615d8cb30b9236d20bfc0a10b4e16b40bf86ad11c905fe2d68591091a00043178033077605fc54380d911b221540f2831b05f222c410f86e883cb03642aa83bb0412179450c867512a505fe1dd85ad0b22123400080190d1a18bc01980ab013a179422c87e90f2a27140bf81d786da22c20bfc05507a505d63178033013a0be471980aa800302840ba8b41000204e61b288ea800318bc01981750272157c00080a103221e940bf897a82eb04e4000862f006602840d4897b02ea07940eb819083cb22b40ebc0d3053505d63178033000204e40ba80a1000206443178033035225ec09c817f86de11f405541758c5e06a44bd80a1115a233423e836d015504e6000862f0066028434281390b4e1a2c0d4897b140a22b41b288eb0c6e214c3e18875015504e63178033000202844d48375118e1ab4099c62f0066028445388e50d8604145a082f308f606a44bd81170c6e034c3e18ce90df20114099826d1ae606ac01cc2c307510006317803301420064000813912f600e40ba88a709160dd446381b501a605fc4728105022e1414730417f800204e401c81750c5e00cc05088a706ea0d4c46341758d0a281201cc62f006604e44bd8019014222b4443896b0916045c2828291156e23ac3e18341007104e6317803300020064050868502ea22b44d4888712d6169c24282bb022e0d944758c2f020a214c17983070f8602ac2f486f90eea207c0d5812f02662ce44428139018a2e420bac0010142075c0ba817f0d16169c356417f8002075c0ba862f00660dd4050817f11ea1ac42fb8c1906a2229a0bfc00103ae05d431780a109c6116c0f2817e86a723d41a8c36f015607ec403417f8d1215dc356417591ca1b0c5f685f71c95000600c817f000205d41a8862f006602d40eb8485022e30bc3e186f906ea22c41b088e683af18bc01980a10d0a16b4179837511f20c1c2f481d717bd0d4631780330aaa00040bf801911d616b417985050b2a128c5314175800205fc00c81750fe623aa0bac62f00660004473862f006623d41048174800305fc00c862f006602844568891020a00045a0422d853a1ba2000c50508f615540508375111e23d4426835d06de1ba40558699060a1654340829d112a1c3c44087690f0200020bfc0190c5e00cc050817f115a23d40ff836f01561a0446f417f8c5e00cc0bf80ab01420dbc1b2417f8142) (ReplayFast.packedGroup 6 0x146c38d84b3021a14fc0a580a50bfd039e4bb80370d9e024434680350c2a039c000868b0b62292421e847f179e13fc4e181dd80b602e46f140e7806a11fc07340e986da0452073c9770c2a1b3c3468035000216640ee84b909ae045455380e7147a14fc2a1841d09fe0bd428d8c7907c6177c21d82f905d5039e01a81dd09ae045455384b912ee039c4868865127a166430a86cf0cf61a3421e80e9179e235c27f85ab07ea36242a341dd8b3225dc30a86cf006a19ec346844703ba24f443280e7121a0bf407488d70b56173c1fa886b0d4607b42df882d121e330c1948a9e81d318543678aad01d107764bb86cf006a19ec346811909fe2fcc41f89e30d4d04660e980011386006c03e80a519a5044e6b6811481d310f430a86cf0cf61a3417e81130fde1fc44f18759108214a42ad8118812300d401b8b0112ed00de01a8977006e02440748bc30002112405586bb02770dd408a40e983ba024601b803512ee024449e886501ce24444a4890d0d061a2c2cc86150b56235c646811305fa117c64487f703f62a4c3b484cb1249024601b8035000225dc0e9809101860d743748699070e11fc42284ff13862e4c56a409183a6000447a80e90276049405c809110f904ee04381a3065e01ca074c1d30bfe052c048c07f014601cc1ae8b92806f00d44bb8001135e253c4d485990c2a0ef40e9868b147a079439a403581d2125401a821101d2125401b8091024e25dc16c83cd0d16164419e83b102750f360748495006e092404882d9079a0ef6000881112ed0ec630a88f506d308f41f3873d0e7e277c4e08a0f16c90b664a787171291084601b80e90abe125412481978002084209dc00112960ec416c89ae81d302444bb8997006e00042d28945112e264c47a833d027500de04889770002175401b8997128a23845e181cd147a264467387ef0fc60ef447a4037800217540488977092a00dc4a78717178612543d24037832e00042ea803711ea0d7437480e9092a00042ea897717860f32074c495000228f436087a5018205dc4d1403792ee02440cb849500021754475861506d210bc34c8387195e28f439a86c110ba339c07481d30fe2378c420803713850da600085d5195e3a7439a4197892a00d2048c9770002024424a8ddf039902464bb819706d202444a283eb0922322a1f5c97701ce2434367868d07d625242eb851d105a20e4419883513be20ec3b487e50f5218ac073890d10ca18542aa859317e62f246ab88930327064c0f943eb92ee039c486867d10ca24f4367868d07d6235c2d586150b320fd46858c6b105a10ac21089df10760afc08c43f58b92177c2df857887d7039c646897701ce243408a8865127a1b3c1c5c1b10fde044a048c977032e0da4367868d0002074c01a867d07160f340488a3d1b3e03a46f189c309fe2fcc41f89e30d4e12e42318dcf0a7d0e2e1f58197006a25dc1b486cf11c228f44c8838b0aaa1ba451882f887d7065c0e9897706d209241e6895710e61a2c2c88a54879b1a2c0e980010b622b2c1e680e907d6052c092807d05ea270a1f5c05f00fa029429f801b09ba146a1e6c1d3136a119402f84dd00fa029450a40358d1602ac44b80f900690da600081270baa264c4a583b1195e074c1c0859107520e1c16586e905f20d5c20b80aa832f25dc000812700ea0f341ec85d512960ec41b483870dd20be41ab80ab05fa0cf40fd819687b32f0c4bb43cd92ee00046ef43bd8002264c44b8a3d1aae26421b4c4b909a2322c08a435f85f21ba21a9c8350f5233f2079c0f302290d462ee84cd0cb50d1e48181148673060c40f431b859e0b5c14688890e0a05441a342bb86d2045215cc49102290ace33e82ff0d26243a0c3cced0a6a061c0dd42a78cfa135c06f83c28523120c3ad41b18cfa27040d8416d82da0452114c8ad1c9a24e208ac11511950676159863d054a0a9c40e41899c6e136c1fa8984822b000434289a11172067446680011192045446184ef03520d74231868b08ca04a4498836f018223d42b880ab02ee231a08ac685119e22e400088c90c2a0454458859b031207340e981e5847a329c4f9811283af19e43678b9e833b000434288cf0312268408a88b1047a22e400088c90b3622ec4288862831304540c4417593aa154208ac8b9022a231c00088c911e622dc17c85db0032339c3f787e30e6e262c05541158002045434289a1026716ac51e81a9137e21ac00482b8822b088c05585ab10a21a14467811502521a2c09981cd0352223c0bf88c2826700046f9411591720d74466822301560bf42df81ed0002232434686cf0bbe19f44878d0b067e20b4447883b17e614140e68a3c820b0bf420340c783fe179441340b5886217e2057c0d909ae234c22840a9870e1ba2050c6e711b5000600c80a10152000405786d1016a22442ce8c370c361874241850511362134346869f0c5e00cc11e8641151e362c1c7812906b615ac06b841f085220f467983570cfa1afa057c0a9014202d4448800100321a3434280af114606a434585a7114e06742aa8be9097202ac230809c815f02a405080b511221a1444d884d00020064346862f0066111c33d859d018e229c2d38229057608f465985c90bda2974250810507660ed41de857d03da117c055822b04321ff4057836d0f8e223c2c584d71451041611e859d087a)) (q (ReplayFast.packedGroup 6 0x1f740d440ff80321ae4102890d01f6251401981a9052a1c5c4a4868101fe164c2aa846308ca24c41d980c10b9219ca102c01901f6251401982050e2e2f0c0d442059292081400c803319ce0d8c3fb89250eea158430240ff806a03fa28dcd570576317a28cc9750e31144e2c6850d89fe13e630784ee81f700d444c80fb04da243204cc291076a026207dc205013a00cc07d894903c3176c0f040fb90a603ec46b42df861a0b7a196c4df0cb90266154809882cf059c27c417d82ce0cb2038c16700e101b60b3806c82cb059c0b2411582fa0452270c4e1022905ee0bd811481df03bc08a40fd81fa04520bcc179022907260e4811481cb039408a40eb81d60452078c0f1022905760ae811482c3058408a43a18d660e8227dc6b30d0d13de359862c89e71acc28d44ef8d9a25da274c4e912ed139e313897687370e6c4bb4399873225da1cbc39712ed1396364897689c718944bb44df8c4225da26dc6c712ed132e365897689933a2c28644c78906289a25bcc0513d504d65f3813486d30cf41b444a58d221292251c69b0ea9126e33f8c58892b082437043c38d020f0a118c67b04610d66341835886531b3c19441118b36173205bc111016d005e33d8016890312046da4493867e3a021adc69b06b5124633e89d28337066c43842b18b3e0ac21edc5db07b5122e0618b9488fb1a0c706447994b625121dec3430779072e19e81ca86fb0ba41be446d8002180217ac30f05e911860008b86816317ec058445b800217f222bc09d06cd11464bd8944806b1a1401a402b800200aa096c12d129911262f985c688630e2452342af855e2582217c883000221fa205c4e712ed101e455800111510fde4b3800112c50fd606d80c911890db60b7817300ca251a151c305070e20cc3bd88af06da247c067811509b20a8a01dc03b007a2ce21f9c2bd05410fae1f983f70ad10f6633e869305fe2ffa01bc9a70d0a00da1e6c90912ed0aee06880d905750ef60688d62876304ac6a989d285ef066417b879886eb13742324367915e25321adc5d30ead0d36708834c86b3286c4c6434d83d61fea194c68d0cfa07ec487431998b600044b2429b89ca045213ec9310c0617cc13e41db85fa076c4f2427b892e2b4a116c55d1bc901d61a4834b04f6055403a421f86521532057c303062a022e06a8300808308242898b26801f0004007875f0082037c08a894d12060d6c11640418f5a3892007c0010776020c4d9888312ce003c25c84e1022a037c020894d05f21ba423f821e8083037c33c85e50412010414d876508ae275465d400f8002022c45587b9015e1ba407a81d3001e07061ad8114801f000404189b3001e13fc703400f8a8611ec00782f8815f00044a682ff0002020c4d98679015e0a7418c80df068d02be000808313660eec0e08209015d0cbe33c84d30bc61aaa057c7670f6a19e4481811509ae037c197408b8776000404189b3011612344a680af068d07063b289d50381020e04184df01ea0dbc000834d11ea2fb41ba811514fe269c09589950412037c71287b70ed20d7451d434d8106137c5f6834d0712292a1a6c0f501060d741ba81151262172426f836f11ea00045f68191134e04ac37480d10d0208245ac876513aa1cda17ac0011aa509d613a82771189020e000894d0002020c2c885fd05ea0bcc330843102be24c42ca8359134d0bd60008e0901070dd408a82f5069a020a1acc5ef07ca27ba1a6c5ef1262000423f8994865f10f422b4083810611e2194c75f0e46033a041c36f05ea17bc4988001132a04ac53f80df0106269c47a832916b207b40fd8a7b11d10ca62f786b109721d9c3da8b7081070bd42f7893111ea04ac17f8001132a037c104808285eb00040af8493105d0bae2ab85d30acd0b661a4834b04e60d32151c27710b109f614a838907dd089e4748211800217520f2c8d711d2027400085d506de23ac1ab86e900321acc36780351122121c30a8563022e160c3338a1308e904660cc81bc81431a4c3bd883306920d2c355827302aa054405040e79b320c8a007c209001d020e1dd8681063a28643b386710f6a3722020c0df1bf900d64bb8035006e0104000894b010602ac44e811506ea26bc073868b0002252c2ea867f12060f6c5b2876513aa0eec57340e796020732041c001008200d422380830d3e112203ac3df0e910106020812700ea25dc01a80370082039c374811906b2045406f827c8233155433f8d570fc210f445e40e7808225dc01a80370cfe0d1448383671d3635d41048989015501d6055836f040901064bb8bc3006e00040e6868b149e25dc01a8037008202ac073894f00ea0be437482ff0d320734345859103a625ac443867f00020b9c17583a90612155430a89c31b020eec27f81a701be1b140468a19108e20fc151820d03f21dfc3f18c3f019e11642dc800281cf25dc01b851d1066175c01b8e1d00690246553811480eb25dc0e6868b0b2200dc01a8041015608241134041813a176c6b44037806a111c0008977006e0734716804117860dbc0414041806e38b40e6847b006a25dc00081270156024443f889d0a0a045457c87b914221f4c4208375135e1a3403a84c917c601042974091806e0f640e64037806a111c00080370d3e024407385d50186020c4a580ab03a61a2c2c882fd023208f419e847f05ea) (ReplayFast.packedGroup 6 0xa20bdc17b0a7d0bee2658544823313bc274811885c30b844d342e58a8a002432e42e185ca000404e82e113522d7c4d2859910ee0062172c001013a0b844d48b5f134a25244af887b059e0b5c1ab89330d2600d445380190b32121c2b186cf070e256c1828665108a1084251896e85c30dbc4a4425f83a6016c14183a905e60204170826504be13a42778bdb0af10a3e20f828e853f23144a3869d0695098e1c188891a6e11ba112c9ad0443167c4d341eb83520dd20cdc035136505ee004801b0cba12cc27984ca8213002432c402d837a05f408484350059004e1c382d8801f05f40388109086a106a005c4e909dd0026000894d001204ac0078001001611844d3846d06ae03a437481eb074a05ea004c083000226cc0058461134e19e423680090b9212e4104859516d5003e04180010016118423684b9129a004c02c400b800213744ca8009001617ec4d380f5001e021e457812a80170fb4041840d06d6002c07a4031823a2782005c001010626cc00484b908c212cc26e84e1132a088409580310026021c005819a844319ec06f89d304371d9c3da88e283d7020c00089b30d26259c00485c9097218bc33c85550b2a0e7c35588e9105a0bcc00589dd0752101c1828381050600944b9417b89da113c35b40138026002c074817b0966066a0bdc0130016079425c80830449002e457840d01060bcc07481eb16ee05ec2f6800a83d7020c1f683f903d60882009c30f001210342e484b9000218bc10d889709ba004c346888308c2101c4d3815f08da19e42aa85950b6a0d5c35586e9105a20cc1c3830513ba1c8c3f28335061612942b2810f05c5089600089b300021a3423089a7073e11b210dc5c901060004317821b08c21584270421b8002086c2ca89a68437086c2e484b9010600044d989a70d1a2b6210dc62f091a101a00ac389117d004e04180011365002e26e838901f2002c00a801305f500c6000894d000210342e0815f09ba022427084b3010600c41b5864b0c8e0894455819b03d6086a112c5c9010600044d983570dd21a4c240403180020d9a004c0310c8e192c2088083081a170411281eb04d20b14000815f09ba091c004845710d60daa12ec2c509ed089601886490c9617043238411081a020c0008379129a06f40af84e104ba106c02d829f04de0dac112807084bb04ac000888312ce020c4d982c703a61924084808d034e006c23d838902fa17ec3748995134e084e1dd860c825b0b1c27b8d7300b60a0a018c001025a0de42088083081a00c44a682f3037a17244d9815f02562e5c17e84dd09c2265406f82130d1a206441c88330ed21f9418e8459134e16a454b81ed10d5084e0418397050605f421a829f083504b6041840d082200c40f5812d042603d4457836b044316a410dccdf152e21aa109c083081a104401881eb025a0ba4328836b1b5215f466f83ca83d7088c1b5821a825b00c4208840d010604b417981eb0a6e197c2d4856a83d70bcc04183a9115e0dac2d4822310c201741618009048d021e00084ef07320a0c35b8435093a006a039c4dd02bd00c6208840d010600041f6830d0062021c1bc812d05e603a40388b7700e614f428a8a0b08ba197c191826309f602b4141407388220004043812d05e60de401885c3061a103415c8a5900e20b94109805d03d60a04327825d00e61adc056801b034e0232043c40d07da17b418682210ca2193c04380f502f7020c074803907122dda043c411081a12e4041800101ea06f40e9808707122ddc0bd8b6300b20a0e1cd83990119021e0e9801b005a069c0434221882217b418683ed081a12e4041800101ea0bcc0de81d30cbe10d428a8109007205f40bc81470346021e046839900b326cc4d3812b123e1f9c0c0403981d222fc5bb40318002253401c865107da10442068083000200c40b681d316ee0de408082828063002420883a9010e091c11080590062099c0d18ac484430fb4208840d01060004110408787da104420680830002021c161803104430de40748221064a2dda018c00700b2099c01888228073002420880f505e6197c6c985370072091a096c12d1131017632f826f086a0172227c4e309dd1046000894d000223a404185a5081a074c19e812b08ae03a40cd84b3082211845bb858f045e34620cdc1d3081a020c0cd846116ee0e2407c8c828337020c00089b306ae1ba434981d311d2172425c84dd132a19ec355882d106627743d8844f0036194c21a83a90bfe066c086808d073208f4696444f810600044d9867b0942220c23d8453087a238c305844f01ba0ed43e345a5800216941a088e88b4b00044554571800203a44a6456b86d622ba2b0c9b3080e1a34240452f93661ba420386d111150bae4ca86e90d5e04aa147c5e7099e01a41db872e808f0e1c34c875f0ece1d9439189d5019e0d2c18582eb04e6054c0a8815505c615a42f3828f118214bc023809e8ab70bf418e45518412037c5408af48a730dbc095452f8e0a20f44598c3c806700cc4a6452984062aac46a452390721da4249429b84061bba019c035113200cc6a888d681f70a6c23240338066252407d8a3c832703cc15c846a81ff1854416883513be20ec3d489b917e6064c5e44033806603fc47e894e8a3f121c5a940c78972031a1b1caa31002262a102c9dd0f72351207dc0fb128a)))) (q (q (q (ReplayFast.packedGroup 6 0x179408b812709de19e424380bd038a1adc0ea80a7058a138c2d78d6a817b13bc1ab86e90d260ea417982f1018602f41f28bca817b13bc307843b0a8a12e43558dcd1059011627780190cf204ac6a982fd01a2124c05e875f0eca05f44ee89d505ce2ce41d4823303561adc09884e3008a030c567826681a719e406984d7091a0eec0a44123807201cc0578033003205b41d482e701d204ac6a983cc817b19e4249875f13ba0bf44418345022e21e416f8336807301cc057802b0066001400c88ab03a60ea417382f30bca030c09180bd06ae1ba40c68995071203e448c854306ea00e20c6c6930cf210f426b86ab105a155430540bd8bca13bc095817d05fa08241608d570b260d543f582a7017a1da44ca87830e29048e06181d3110600ac0e080e90dd204ac1128123132a0e2415c85428247082434985e50cf20632039c0af005600cc00280191106259c33c8381072e0e6c14186e90102023c0ea8693060a048c08b8213039a22bc2f289f7132a066419d8233049e12e424b80a10d5601cc3f2882d0b6a1c8c16c85550b2a331a127c545086602944bc824e84a3006c52c80a5049f365c13341998d261db43b7877901420d2426c819884270d1c074812b1aa6152c414829c839b17c4095412380660e5c374869305060754057802b003219e4455824f03ba0e244ca843d0776048c0e684d702560c442f288ae824700ac21e8033072e1ba418286930cf20d1c07485e50256082407140058426049c057803309d20204205802b0246139412883a902da1adc0ea84ed0a7600646a988af06ae179437481650d2612044ca8a531b2e049c002865704863482128c02b006602bc10984e5003213a40408251073e1a4c1e789f7132a102c1a28165024e048c0be8a530752365c29d85951a9a08cc133813d18250f3e01980e902560f36020802a873f045c44186790dd20d5c09582fd0f5e1d7c4ee8b13066e070416fc487012909460158033042613fc33c88af068e04ac249875f0f72045c6ae4213815e00cc27484e512aa074c3a241cd83ba0e240e6899512ce220c109424f83aa11ec0ee8744845f1a4c4e0877913c627941a586ab02d60d1a0ccc27705b104961cd8199024905ee24b8414824b074c1cd81250505025e01d881d049e094c1c28096824b10d40bd40af803226cc16f80af005619e4441896711d20d0408b855518fe37bc11e85970fc21fac4ee8747066e25fc3378c7d12d2212436b40c787020e5c6a48b12815f0b7c00c89b3015e22ac1c4803303a600ac47481ff073e04ac2c780f9045e0c640a68045018e1cfc092823d04a104960e982cb07520e6c09240c78bca07fc3f180c70ad20ecc218439f805617941cf42df803226cc22b812b11d22aa4441802b067a18ac3af876513ba277c37982df0bae155411e8e2f0b2e072c57088931ab2063c04bc09700f10b7e474845705be04aa1cfc8e905bf351c01540af815e00644748dbd1366265416f84d7006600ac22b81ff0bca0c641ab86e90d261aac41987e5077615a216fc4d711d204ac55480df005618ac125c7670eca1ed44ea824a85370a6c44e84068537080c2d085d7054d08c640c88330f621f9411840af806603a414d8329006600ac0958681041200644748967110626cc0c988ab04d60b7c18c84fd0dae212c057876513aa37ba0c9c2b902da0e2407981930a7e26d4200876285bf0b5402a8a90853700cc0748329005604ac53982fd053623a44d98995067a17940158319073d0a6e000812b065200cc015829b11d6265c4d7833d03821f3c374429b80561794095800105fa29cc019803703821ba416f895711c2114419e8b6505360b54294875f0ece1d9454887b90f2a27541e78c4103110b7e34985e5000208241e688550baa06364b6847f031a31bc3e780e1019a130426983af05bd0f362f282fd067a0e7e1dd852886530d1c019417f81b22f640bf431198861aaa184c7c30db21eea170c20913310b7e1dd843d1662126c2b283110d421c020c6c43d08fe0632125c02b0cfe0c641dd8e2b049506362f283bb178219ac24d414f89be13a427582de8147064445640918586023201bc02b0632167c2ea402b8056269a016c389005900ae01b83cd00560b8448d80a31d0e000401a80910a46229a01bc3cd129200ac170891b014626a44d38309006a17c4453402f89d20492015c2e1123600ac19f8037114d00ae01780a313520f34346839f029e269c000802b012220b441d86151201053e1708329123500be1e6839f005e229c0a782b9081a0b8448d833f01463a1c04888390ed2274c06089a7035211920a7c2e1123600bc453839f079a0cfc17e899112e2271c419840d01230b8448d80a313523a1c4d28b5f1a1500be1e682e11236028c4d4839f1d0e00bc5838949134e00ac0e08563126500be04883cd014626a44a481c112660634079838905721c54235810d005e24840a78114831b25240e08933132210341e6838705c2246c17e80a313520e7c743895f10f626945af86cf05662afc5458869040e07d441c84ad031a1da46d2815886530bf405189a911ca0ca44d2840d8002269a1fcca8d02b10e7e1a38948861b0a0c1d440a3861a028c4d3430d806e229c4d382e112360c341368990864b135403483b5180e10843d883fe861b06a43d240a3800222344d240298146) (ReplayFast.packedGroup 6 0xa0c02d80ef0b220e641cd83810d26134433c811f0ba2178c0a084910a9a03040f6882301e2004412341418aaa0bf43af876513ba1c8c4ea881d0696328411f8946823f0bf4495822f01821db44e88b10801b0144019835f008a0014015800d0c5e0fdc217848881ef0dbc01940f185ce099c02d828307520e4c0a084e305920a6432e843908022e642354073847a155417e85a104061a042dd8b750ebe1d944ef89d5156618d41f44045808a014403940d3806601441a340c7936600044d740af816612c2006c00d0ba9021600380f7104501460158005006603c402880af018e034c04282d5047a1d141a0811f0089034e2ea857b01d21d1400c80d2824704dc3f882be81a706d42c985db0aaa259c44189b30cf21b5440084d10d260c144168839106a23dc4ef872d0f5207dc10589b911f60e5413186db10d2054438240c7815e01440788033000a00ac3178001080e26cc0638def0fc21fac3a3818113ba165c0ff862f085e0fdc1a0823d009e34d44bf81c10dd207bc36f81c4818f00cc028857b00a20004015800500661554078862f080e02bc4d981e505e603a40698995018e13440da85e50cf21a4c35588390e5a23ec41688330fca20d421783f702ee1654012831f051e15940fb83b30322048c3078b9902fe0fb40b3417f805618bc1fb842f000226cc26885e50cf21a4c355882d036a20e439688fb0b2a15540128835051e20cc3f2831f03ee048c30788370fb60dac32e841d02fe1bf2091c9df0e460c142aa835b0b120c9c14f40c780a2000401580050c5e03c420380af136600cc07480d3132a031c1f283ed02ce048a063c051000200ac002862f01e2101c05789b30066079417980e90aaa19e426885e50d261aac41689dd01a6265441987e50b2a15941d981910376183c5cc815f0966031c27741c5860a222445241bb8b2a32e20c8c49f08c505de247800481a7179434980d2815f00cc1b7805181e200ac0958051015e006412489b304d6179417e8d0e815f014409580f10066001401581cd02ee02bc000812b0b2e1a042aa88a907ee10bc1de81b501a21d7c3b387650dea27546208bdd0b92179c1ae86b10dd212e40f7836c82ef165c12482090d02220c455826b077a1d7c3b289dd0de627540278c411aae38bc1f081cb056a063c30f4051805603c40288019008304ac4d98379008104c609589b306f22c9a028c0f1000a00ac0e6801900a21754095820906f2146c45540518256082434085550c5e00041fb840706f21c742ca8025057606d417e87af13ce20c43af805113ba277c73c88a481e300ac019800501e204c40bb8019136603a40c0c35703761ba20bbc02b000a00cc078813102ee175421385930bb615541ab86e9060a03a40cd86790daa1a4c40084d111ee2c5c6358a07105a20d400c81f704160a3430883ad0e460a3c441893482ef000407483571366134437486790bca1a4c35588330fca0c7c22c81ed19be0222098c03306de03c601580f1026204ac01a86811366058e0c88180826300ac078812b006602bc095842f06ba1ba417f8681067a38bc1f080491a1e0ad41c280530ba6187a078c12b000a00ac0988d570fca20cc07888010336058c019812b026203c40158d570fca203c3f487950fd61da43f082090d020d7437482fd141a05dc09b80c101be032400c802b0b2615544ef8d1f0bb600144b38427038a0b2c322848302fd071631785af0056164c2aa8005038a0a44255870f05c507164ca847b1aca37fc13740f1805600cc00281cd033a00d46ab87e90f2a1f9440780f11cee164c2aa87e113be347c0e240f1839211ec078805b05060ea416582650d16075615889b2839b04ec0194163803223a2098c02b025608243408033000a0fdc2178227042217542ca82fd038a15444ca8131136617940c084d10fc21f941e187b910660304355866d0d261ba41cb89fb15aa023427184ef09fe1b0423d8470826300ac0958681000a0bf401982f3038a15444ca820906ba23e437481cd063e17240988b190d6201f40e78ad500b6057c26f818308ba208c2e3801102c507360158681000a0bf401981c50aa226542ca82090aaa1f843f5872313be1da43d7855b0182036c06481cd08f60e7425588810e1e0c9c462827513f9073601982f3000a1094525845b026107162ca8681027626cc0e085e50302010437487e10fca1a4c41988570d56149c0bf41bb89a223fa0cec03511d106463f5818d8ed22d920c1c1cf03b903c60e4847b029a0304078812b02ee044a0bfc9df073a1ee4391855511020c14255832b064e11d423b866d088a14941a48be1077e09d20bac069083e0ffa0a4c62f005608944d984270cf23452098c6b109e2182421c832c81df2a6c6b940e581de03943fd4123893e3212053c2fd033a06ec0c28183066900160158033000a020c05380c306de04c447a835d0dd200646a98122826300cc0538005005606441ae813b0dd2074c47a80350a7204c44ca8389052a150c274895503ba0a0a098c2090d02020c06180df16b205d43b240a7806600141b780a682471d0c09540bd8dd204ac0bf8994814f001400c80a7010600ac47489ad025602be16a85db1499029e002807391ea00ca002c005008b00644d9403983aa0e240ee4005815e00cc0158005003201cc01c8123022e01140158033115e)) (q (ReplayFast.packedGroup 6 0x25c1ce8d4b0fde04343ac81470a8207646fc4097860a090411f80750fda37aa035c3891909016601585950aaa0c14002868d0cf2005439189df05de2ac41ce8587088a110c2de8241047e0abc24a82e301b62862028c015009e0844457812b115600ac33c8015000a0d1c17c80a910f1013e2ea8211010626ca022c8f5136500862318401190900560158015000a013c0eb802100a2005402782d5005607fc12485db008a00d40cb80a303520d043a68088809f001401980150056013c02c867900c30d5c2b186e880b3013c0f280050066008400a802b00a200d405185550b2601640d48a590bd61e94080835706421ffc3748ce7022e0c141c387f71a961dfc1198abb019d016601580150042013c0288035014607840444051800a2f0c00a404f825600ac1048681000a00542ed8e9b1ae9011609580450056005401082fd179a00b619f8035014500860278015000a00ac0eb8015000a013c367868d005619e431782251106259c01985db004203a41ab8abf0dd220b44198387060a1c8c41d87e510d20d24185869506fe217c0a9815503ce0b8c515828d18a50086028804f11d2005400286cf005600b431782250066176c095802104120bf41c48cd90f1e03046b289b480a3013c00a80050d9e1a3401586790d3e18bc112888312ce00cc2ed842700a204ac074836306ae0524416883518d61ba416b8723051e184c182801280a3005421380050d9e1a3401586790bb608243d582fd157e336451586710aae156441688330f1e0b3c16b883b0fca227c2b483b7077e140c39586db097a02ba027c02d1366005431782251106259c00280330056176c1b7812b008a1a0410482fd0276013c455837901a20c5c184876513aa159c3388487022e11d2027c29500660bf431781d307120d7429f85430dd213fc027831d0182263a027c3870d321d7c3b2872310761d3c2578a370d8a18e414b4045802a109c002802b021604aa016c995008a220c4b3802c808b26cc02280f70255011600a802b132a26cc17081cc806f251c1a5402d800a1a3400a802b0d9e1c84416883b0cf2155447b893b179209340fb820b05ae2412010c015000a1b3c015812b06f2041200ac015005a011401b8021018626b40d48196804b19e426c83b71d1e1aaa00ac04f0056011433c8555002a16540128005005a10bc1fb80f50d1a17941ab86e9060a0e1c15184a30fca1e7c18f81f70a81013e2b8802c802b03d400088ab005a00dc000804f002a2652027c02d01d20114002802b0bca135c70f891e808f09d40674045922200b4020c36f018d00de01b80c7122200b4002802b06ae24b4374403792220dbc016c12b006e01140168211005637bc3f58769006a0ef4203402d808a04ac016802b0d02058a016c02b006e011411389ad0d3e2444020802b0256001434682fd008e2654179869f005a001434f84d100b1011e2f280df103227a43c74045806e00ac0958681000a0114000821107b600d420383bd0eca27546ca4045818e24441ae86e9000a0e1c4d6812b05fe1a640158555010600dc1048681085e0fdc2ca80470ab6036c02285e70ba621643bd879f0e1e1fb2022c0050d3200ac2aa84a3063e1f843f28723069621640b583b702e900de015812b04121a041fb80051222011402885e500c2000401a840706862d943af876513ba1bcc4ea8037009e23541df823902250186030812b00a200ac022824912222654035819304d6179468782ff022501ae0158681000a1b44538818d107101860958051000a1a3401585e5008a1a04217891103821ba418c83bb11aa1f843f587e50ed220cc5fd832f0d560334070844b09820ebc45e4051922204ec06340458256244410885d5008a031c028816d00c226541e682b906f20e24079817b08d61d8c0a64061800a24440958045018e1a3401585e504220bf40e086e900560eec09582090d0200142aa80590b2a038c225870880a304ac02280c7000a1e74015404582762442002c05108ae0012006c08f05050016095800d01a60114002802b00c2080c40340619cfe034433c821107621d9c38f8360802303f43fd400d801a04ac0698011005601142eb80050daa134435488330fca2022008c12b067a04ac028803306be0c64028802b0c561d94379875f13ba080c0cf823d012d0036069812b0e8a0034019804500a200140158011033a0144019835f05fe00d4022869300660144173800509a200ac2eb865b106e1f6c41a87a9105a1c8c36a869f110608840ea8427055218ec3078061075213bc0d58da280c30e04141834b011e054416d40118422175411383f7085e265417682f90dd200440d581cf0726070c1d284e309de13fc11d859100c2172432e843907c6145a030c5550d26134433c86ab107220cc41b872d0fca1f6c65085650ace0edc0f681f900c20c4c0358429090614b2030c4d10d2619e4355882d13be24ac060815b01e1004617c86e90d260bf41768995085e0fdc268867907520e04141808f00b603bc2c885550022047c2e485d10bc60504392875f0fc2328403080c1029a2c4423d810d1376352c11f854080c30c740f681f904ce251c15e817100c20a820a0c6930e46277c1a5815502a220f4120839c823f1a4c33c86ab094a20b441987230fca0d2c1a485650ace054c0a883b7153a09e2008c2ed0752) (ReplayFast.packedGroup 6 0x26cc09589ad11560bd45cb8549164e0ec41ee81ed0182063407d812f82ee03c402140118d2600ec09589ad11560bd45cb828507ba004409789c710661a9435385c90972196423484df01f603c2097c69302562e5c4b38883164e0ec4181820703ea21b418088dd105a20e44ee86f9038a045c097412d80760bcc096841309c60e4a096c03b05e60ea420984df0259059e0b380588057030c01d802b03560bcc3308403060d07560fd845e839b177c6354011818200440e48097138e228402c40618cf601820e4c3b11155071e2e28b60808f0e1c23f843d01be11f4415875f0ece046c39187b51a9e011a05dc4ff017501ae03586dc801f0bcc05a81bd029a003a0ddc467070a0ce466b419d837206720b4c69305fe1b542688b3f0362242c73e882d0faa007c0f880c90e4610b429a86df02d206bc1a7834b055a1bc20dcc40b09ba150a01dc03b018503ee24f80fa8007097c00141ab97da000a0cfc27b0005067613e8002832f11240014193869a000a0c8cbb5000504ce0998002831b168c00140e781ce000a05ac0b50005060654c800282ff16fc001417788c2000a0b5c5f50005001600283d4816302c40014167842e000a0b1ca3d0005056e53e800282ab00141d54151800a103a0a6ca97000505266d4800282833a34001411f86fa000a087c37b0005042e5df8002820b280400140ff8792000a07ece11000503de435800281eb282400140f1878e000a071c8610005034e1b98002818f071c00140af90a6000a054c5f30005025e10a8002812708ac00140798432000a039c005078901ae301800280cf15dc00140598af2000a028c57f0005010e2c08002807b17ec001403b8b52000a015c5f7000500961118002802b12e453640058abe000e01e812b006600540218035004a23d40288005067a000c01582030e16031c45680d100e50096019801511ea00ac1088593000a000c369855500a2005402c802500761a3428485d701fd0166108800500061b4c02884850a0a0d8408b8518808700f4095801500660114002805100061b44284882d107601646c586e88077220c01a884c804b066c4564003802a000c012803b08f2265a01dc025000600544ca809d015600140198451000221cc01580430d9e00ec17c892f0b3e0bfc42b882d106a1c8c41d87a911e100ee0018025132a114400286cf0076228c00a809d015600ac1a181e88077000c01280351329009600a802b004a00ec04e80ab00ce01ac051834301b218cc108406b802a00ec04e80ab000a00cc015868d00d608442eb834701be135c118406b802a00ec04e80ab00660004012802b06860a6c1a34067806a00ee0198015008a005422b812b1106259c01580050d1a00ec17e805101be135c1dd85550b2a2bac50c843f088207e410680670ba2083a033ce1f1031016600a82f90065014600a83288077005422b812b006600ac33f8aa905f21ba41a380df09ae092c5ac4025804a00d400a803305f21ba44b3801508ae04ac01988f513660d1c015867f01be11f426b875f12561c8c2e885e30075009600a8033068e005401982f90dd200ac33f802509ae00f409580df13ca24ac3af85d10bc61c8c1ec803a807b00cc00a88ae804b00ac00a80a3004a305c3b387b50e7500ee17f80050d3200541c38359019e0aac01d4025825602741bb89b28043183c27f82e4800700cc00a8347005600f400a8003006a01141c488af0256074c315875f0e46277417e833d000a1a34340896715520c64010802509722dac2e882f90dd20e1c10f898d033e00ee0ef8074804b00ac315875f10761c8c4ee82fd000a1a3400a854309fe0be43748387043e26340cf86c503be16f403a40218bc60092001c015010e000c00a8346800700ac01e820306320014001868d0cf2005401083f7085e101c1a180d100aa0c543af87670eca1c8c37a86f313aa095c12982a505f21ba401d84d9098a155418f8237194217444a383df12ba29da01dcc4f00f206cc0494021805600f41018003000a175c3678cd90c55000e00a8045037200540228001007606a40018020807723d44d740038146034401e8319068600ac34080050b760bf43af87650ed2277439189d50076014437489270056080c34085cb000a1a641a18015070e27c44c680cf033e043c11a800300ea17641e083fd07d6019c398404f8236234201ec03d11ae00f40ce803d1122005447a88eb009e23a445781a901560164010c2b902da008429f405980561a04002849313d2147201ec03d006a2534027862f007a00d41128389002a001401581930d2e23d463b8967110626cc09582fd0cf21a34367851d105a20cc391883b0fca01443748387019e2ff4434869502a6055424a881b004a159c06d83ae80a3005417c403d809e005401e8033115e04ac47a8dc3002a0be4374800500560e1c7278228807b013c00a80050056175c3678033115e04ac028837905f204a417e88570b26185451c893b105a20d401e82a50e4620ec3d4837f03e50046075801080a3005402780050d9e00ac28e882d10721da417c812b13ba00ec41d8723000a00ac33c80150dd2249c0ed404f844e08444a685d5009e084402883f7085e00ac00a8347115e0be4374830502560ba40e983a9070200141c4817b0d1a19e42aa859500b21f844168ca100d612e435585d10bc6))) (q (q (ReplayFast.packedGroup 6 0x39620a8c38502a1015e37b86f10df6015c678878d0f7205a4307863909de0a5c27f81f508e61b7a0b4c5990f9237320a9c2cf0c2e18fa002c1210ece1df43fa859902460bfc00280eb0cc619946df82d8800b120c213859902a61e3467880050f0a015a0a9c7b91482090411f832b099103ae06d80ea824316640918483084e1e543e08cf105222d5c00e805702aa1bec37f85e11112054437b82cf04e6185c1208713101618fa07dc483097e133c290879b0f1200143c680778f72277c23884770ce20482028c35d0dd223d42cc8123090604ec17f8127084e259c441802b00a21dcc3fa877d102a1d9c03b86650cce161c30784ef09fe14b42388b51036e1efc01180731a1901de09182ff12ce220c4e9831701b603240fa86df0db60c6c03b81b70a5a13fc28084ef07ea183c2f0863e80ef22240a8864280a326541ae86e911ea1664091848311d204ec093842712ce220c37a87950f8233c41488b57003a0ecc0aa83f100d201cc0db852d02e613fc06084ef15ba031c0af805100ce139c130875c80e7015c37f888902a21bc432182cf04e6185c12087110ee100ae2418967110612fc26785210f361e24002878d0f2e1ee43b484710cce28fc4e981f507e90036474801f09f604ec095801106ba1ba417f88f5007e16644b38883001a120c01584470c3212643d987b10f6a060c3d487d7050603ec039402b86ba1ba447a85990246120c474813b024e109c4b38883132a054c3e987d70fb21ee43c887a916ae33c41488077003a05542f083950055054e47a85990246120c09384270c5e022c40a807701f601cc1c0839b0506020402d81cf010a05440a9852b14460fc421b80710159054608e819480e71664213881500ee048c039860f09de13fc2958cd7097e133c0d7883c80e720543be87f50246161c2c6863b0cd60c9c2f082d8801b007c27d813b00220d7437488f5007e04ac0a886650cce29fc6e8848305fe109c2cc896700e61f4c3eb89dd0f72277c3c8847108ea161c2c58cf1052213fc28383310c1e0074277800d0c8501ce2cc812311d2049c21389671106022c3b987f50376161c4dc858b0c1e08cc0b484ff09de0e6c14180730102016c6fc809704cd05a6675892902a712fc267883c82a3120c00f813b025600441ae86e905fe23d401f81270b320bac223812302a21f4c3ef87d70f721da43c88b5713a60c5c14880c101b607b41d9815515ba03d41f8815e82a30bfc213859912ce220c0458773102a1d9c0dd807713a60c5c06d80c903ea1b7c37880fb872a29e4216408b8b32048c21387950f8233c41488b57003a05542678423085a06bc02b86fb0dfe1bdc44482cf04e6185c03b8241056e205a00fc03f0022109c2cc812b09f626cc36a808b09a2007c400886701f5007e00f833d011626cc36a872705f21ba459f80fb905a20cc41a883713be1e443d887a90fb6120c26886d5024e109c2cc88830a6a14ac21681af0c3233c41488501057e00740aa80570bba1bec15486f6811726cc1a385df0daa1c9c213859903821ba45518693105a20dc0e68b170f721f6c30b861105ae120c09389671106061c25e84cd107a288c08e8476803f26cc04584d10daa1c9c213859912ce220c07d801f1002177c33b882d107220dc58a820703ea27743b487db059e0b5c4e980c90db61c140d784670a6103ee4d986d50e4e109c4b38883047a06c43b6873f101a072c6aa85530ed6063c1c8848302d1007e268896711060be43748b3f121639f4416801f0192277c1168150814f0e0c30b8c8881170bf44d986d50e4e049c213859912ce220c1a385df03821ba45518693056620b441c8835106e2c5c10381f513ba1c8c3b487a90fb60b5c14689d314ee0d2405980a703160fe201fc12b115600fc47a813b057606d41bc82fd1d1100fe00889b30daa04ac38e88ab084e0de401f86ed0faa1bf201fc37900221c74455859912ce220c1a3856d136604ac36a87271156259c44188370ece0d4468281c90606022c01f40eb840e2d62039c38107ae0a0a015c0570df61bfc37b811d06e1004609584fb002226b41ae86e905fe06ac47a802b11d2382419e823d00e6198c332866714fe182426f819704e203ac1c08d1b1aa903ae24184ef09fe333c238407385fe03ec5b2401189f6220c4b389b3025626b45cb8011025a0bf44748e09067a08f407584d100e607ec5b28049082e1d7c3b389c7009a014c16689dd0dea20cc0e58ae9031e0e44378869303c61b7c355815301920a4c0b8407389f604ac4d68011025a23a4704833d05fa01cc07dc0fb0ebd01ce4d684fb136604ac5cb8011025a23a470480eb067a0bf44b388830976124418b847d03e20be437480fb090601ca07dc9dd16da03ea039c6930192036c26882fd0f1a20b4355807300a622246aa876d0ef20d24083c2af191101ce06d80c90dca1e2c100807307a503ee11e87b913be144c2b740eb847a259c4418347038207ec5b28049082e1ba43af804d00a60b340f189dd009e072a008c12b11561c744d98b97002203440da885a802322ac4d98b9702560d1c00887a311d100464d9812b09f626b41a388ab05ea2e5c01d82f303821ba4349801103ae1d7c4e387b9106603ec07580bc81f722ac2e486ab0a42041a075c2f30cb2064426f805902b603ac07d815f01e2100c23441d78076) (ReplayFast.packedGroup 6 0x1d643d387a9174611540f687c502361c0c0ab800b046609042c28267107a0b2c4ac400b8676329c1c0860f0016255201fc1c71999008e23f843d024e030407080cd028604345b08db90f761efc2ae89e30f26209435586fb089a363a00ac1d3007d004609d87271366259c441802b11d2382411e834716ca07ec20b80490ebe0b4c166804d13ba072c6aa818f0722078c027400d915604ac00a812b1156004406882fd06f200342cc800912ce220c0028117090e3534120823f0046376c0d681b30dce1c143e8804313660d7449886e9018e02dc09184a10db61e842888207009601941dc84770f721b8a021c0d1172e124c29985df0ebe271c04a892b0f7204dc26284d913c211da011c487022e23d40228727092614cc3af83810f7237342868476802304ac4558011002b09b44ca4011800a04ec4d9812b00120704374872705fa0de400685991156259c4418447022e121c6a68241068e177c0918011039220ac6ed8767030a010a008cd4d047e121c34980d5018a004436f87190f1a20b435581890f861dd404d81c4801b04ac4d688ab05ea003400a812b000a020c39389b309261d7c4ee80091106121c0114015825626b445582f5038202f400481c10dd204ac00289ad0106003439388ab05ea045c6a88487002a07244158767070a0e0c021c71f02690056474803b1156045c4d68083136604ac17a89671106035406280110ebe20b4098830103da07d4425810b10da1b5c09788570942236a008c9dd0f720814611847508ee08fc221851110da1f42006c9ad115602c46a888e880130014028812b001a18542cc801506d2001402881d3025600240068015002226cc03586150c5e23a41ae86e90d320e1c021899514fe037c02380630876245c27f86c5107e14fc4e784b911c5018e17880531449011e06f83870d32166430a82fd12ce220c23d843d108a048c285804700b61d7c3d680eb16b2301c0fa8859118a251c3bd811b0e0d016e4ef816880a701fc03e83a0808f10f406f82fd168a1354023404380d6074c1c48295007210ec29f40118256166430a812711061a345cb86cf168e177c0e6882d127e10ac210883b059e2f241c781bf00221e1c4ca401191061b3c3468b47105a20ec5e48885071e185435e88390e5a20cc17e89670712004425c849709ba057c2da8af1095212b43cf816f0aba036c49b40158012259c44188f513661b3c00a801d867a0e2a00ac8f513661b3c39382fd002a265426b8b8b105a20ec17c8d7f0dd10056474817f05ce23d44d986cf0d1a18544b3838905f21ba41c38583108e20fc3ba877f13c6033c6828d0b002a309c13885c901fe041415081d901a601d4036824109ea276a006c005025601440048967110626b40418727003a00340ea88e8803b00244d6808313661c9c4b38883003a23a4704833d06be0bf470b83870eda27043bc8491158e033c06d80c903e2041a004c13b13661c9c00483470ac6044a004c05303a626b41a3806311d200ec17981bd029a02d407783cb00b601bc00480e502f204fc04b854304d2069c048400985e606f4077805b016a07040e9804302b601a408a800909c204240c8815f0c4614541d081a3028d01a60d08161011a05dc1638a428087010c134800902ee0b0c08a815d0741018e09d872716ca1d7c4ee81c1067a385c374405382761c9c4d981d3071203cc15c837501fe018c367859900a5018e0e989ad0a8614fc2798435034e06944fd814480a322ac095800500a226cc041813b135a0d7430a85990dd20e1c03186650a96321c2c34063870e21e202bc61509262b243af405380220d1a028cb9702560de4455896711060144249875f0ece1c7c3dc80d1022e121c43c851f040a11d42b9800f071a012c11f84450a9d01465cb812b06f222ac1a389671106045c24381c10dd20e1c49089f1105602cc3b6877301aa1de43e0830b08ea11dc221850f02b100fe1c480f30572106201bc389033900ae0e9803b01862ae400fc2f3003d008e5cb869f022e21e459c817d068a025200fc283086a064432f800905f50076176803d0076047c1a3817f051602d421a826900da0fca008c6150d1a177c0e68d0b083a20b42a3883b17e9003e0d98c28801b020c01d800e800b004444189670256109c00f88f506ba1ba4002848303f60bfc2cc833d047a096405383e70e360134029873d03de013a002c01f09f604ec095801106ba1ba417f803f11d200342418005088e2c8c30c8ca509321eb427f818313be0a0c27c8168800b0d7437488f50b32048c24188e90276109c4b38883132a008c07d8005011e06dc141801d0a5a01dc3e9401d85ae166409182ff084e13fc28084ef0c1e00743fa877d102a1d9c2c3858d0c7e1994335855d064e17840758036803b06dc03182d7084e166437a8795013e05cc148801d062605542f082970e9618fa002c599084e048c07d848302a2049c3178121000a1fd440a875107e201a42f0843702a600ac1dc805707360a0c040805b039e02b4042807080571784148879102e9008e4ca835d0dd223d42cc8123090604ec17f8127084e259c441802b02e201443e987df0fae1ee43b4872d0ea61e445ab8cf105220ecc011807302aa0b5c03181b707e2178414b817303da030407a8add02bd05c6241815105fe0e04141808f02421dcc3b3864301b6)) (q (ReplayFast.packedGroup 6 0x28443f88e0700421632005c003000a001c317802b000200d40e9800b012603f4190800e800f00140038019002327d40004007800600d4000800308ae049c074888312ce0d5c26886e90d26120c0a88007135a109c2ef86d51002166416e80d7106620d441b81230a021e443d487db0132022a003c00300020d5c374845712ce220c07480050c5e04b40068e09047a001c1ee80f9064601e404980fd00220e041cd828309b60e8c1d2808f002a04340a180bf014a059432f84b507f5004600180050c5e04b4122800108ae003c1c981c3074e138c16484ef03a20a1a007c2f70751001e11e84830d260c14268867b087a08742634003800a00440028019000222ac0018d5103c9000e00389ad0b32259c44188ab000600140078001004a0d5c45786e90bbe1a4c08b8481132a0c8c009838105060e8c1d284e5011e0054119825104ce11740528544802b0c1419d8d4b0cca0662009c001004a0c8c722810101da001400984ef081613a404083a90d6e13b429d8281033e0fba009c001004a0b040c982430d6e2f6c1d4825b00b1001e4558005001e18bc0038d51044d003e002800f00230064000801103ca35444554011800202bc4fa400f8022000c26880130b361b5400740138022354420340118002079400180af115e22ac53285d50076000400282f3082605040128323027a136c1d4400b837a0464325864d00b100260e9800101f2337c1c489b5012600a402f80a50752139400d40078002009401d82f3028229a41d2801e800b001400380110335001e003800500020c3c004823d0016028c043834105aa1d8439e89dd102615ea005c61500021b4c005801186de0002005c59b047a26cc456809d0682015416a82550e8227b2004c00106de001400081e5015e26ca003c00500820002002c007000a000422b8001094e213a002c007049200140008009006a074c1ab89ad047a1ba40058093064203f417b81bd00a621f402f847b0712050c1ee810d16c2315c696400b800e08f40048003000216743468cdf07ba19ec26b801101822d2c00588e280230c8c000400b85a21eb2004c0070002101c00483570015001e0008007006a00340f2802519be0d9c0308994800f000c002868d0002001c36781e5004a0d5c09986e91106259c1828d7f0b32211c41f88430efe278c3d480cf184e22bc2ef82770e1a004a003c005000217540f280250076063407182f30282097402e8007004e039a002c0050da200041ab86e9047a14143208d8a801f109c16e800880170d0411e86e910260e1c3b6877106661de437980cf051a1d82002c6d10016000c2688005001b00040f280250076052407b80f90301002e368800309a2002c002c009000a15d2005c001042217540f2869f00020d5c07182330a5d00264578000800703a4000c00300020062002c5df06a5000600080350005000600180ab000a000430a80090016028c33e8b47022220b441c88910ed204cc0b181ed08f6016c593400b800602ac002800b005a004400080030156002400286150016003409d81fd05760054470885511b2123423e82fd0ebe1d9c3b289dd0e461c7c007835d02520e1c45284af040e012c3754015800602ac004800500021854005800d057604cc0b181ed08f60c543af81171b9900460008003000a1854005800d027601ac0d4829512620d74054812907de1a641c381eb0cae040c24380bb108900361b28003015623ac099816303da370c23d81a91506265c08b80d91b9a1d7c590400b801200042cc8003000a02ac346867d0d9e177c5a38da1105a20e4165883b0ed22f241c0849302da0ea2004c0010006001405588f500122a0c1a38c7b001a002c05188a311221a3436784d70d4e20e43b4807a801b05fc099400b8002000c0558009068e23d45418056801300040018005015606a40b183470012028c44d884d11221b3c00e4009800600140d4834702c623d400080ab027219f402b4001800600042454005800600045e1848a80070034004812b12ce220c00282fd001600442cc80150006265453f80df087a11fc00b89b306ba1ba409180230ebe1eb418e80eb11c6301c0fa84c30512251c46287cd023600fc38187ba804711fc2cc8123004610f406f87b913be05a45b08e070c1e185c08e832b09fe13bc25b858b05061edc2ae808f0ed203ac0274023887a037c17e847d168a1d7c26184d50f72260401f401788fe10f42ef84d7002e0c9458e8adb0f761a3c348803116c1000e00a80110b3218bc0e98389006e26cc20288e9000600e40a580b9005e245a00ac01100160bf447a89b30e4e00544ca80df09ae10f423f88e308121eb43d889df02d220cc17c86e90d2627fc3188b1c802b23d439380110b3218bc17e81d3088e0e240dc816b002a092419e823d0b66059c4ce806701e2043c0f683170ebe1d944ee86f303962014129401583a623a401c82e7061900460058967110600ac4d688e91c12020c19e823d13661c9c00a83dd00222d9420b80490ebe0b4c166804d13ba277c0e5858b0aba013a00ac0df09ae086c23e4011807a074c1c48125037205ec0af84df09de09fc0a7810480170bf40e98967110604ec4d98727002218bc2cc83470bbe00544ca843d08fe1014474800303821ba4349812300462c7426084d305121f3401f87c30f761efc3b48775139e) (q (ReplayFast.packedGroup 2 0x2c4d685990bbe048c004808909ae19ec23f843d0d56005c188882d1282037406583b50e460bbc21582d90aba0f42004c0070002000c00280f903020022005c0010006001c01a83570dd20c140088967110603a400281d308ae18bc015800d0012382411e808909ae19ec005838105060e8c04784350142) (ReplayFast.packedGroup 0 0xcc00080050006115c003803503a603a4441896706ae004437483050d26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h36 h43 h51 h60 h92 h94 h100 h122 h123 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z878,(R u101 Z1932 101),Z2795⟩,⟨⟨(R u71 Z322 71),Z3932,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1062,(R u43 Z2227 43),(R u57 Z2955 57)⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,(R u57 Z1244 57),(R u43 Z2383 43),Z3375⟩,⟨⟨(R u7 Z707 7),Z4125,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1553,(R Z2593 u122 122),Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,Z904,(R u36 Z2023 36),Z2834⟩,⟨⟨(R u71 Z365 71),Z3950,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,Z2276,Z3161⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4032,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u94 Z1331 94),Z2438,Z3439⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1605 u91 91),Z2660,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u51 (R u27 Z935 27) 51),(R u57 Z2074 57),Z2883⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,(R u71 Z1171 71),Z2335,(R Z3234 u59 59)⟩,⟨⟨Z590,(R Z4068 u32 32),Z590,Z590⟩,(R u27 Z1402 27),Z2472,Z3510⟩,⟨Z788,Z1731,(R u101 Z2729 101),Z3722⟩⟩,⟨⟨⟨Z247,Z3907,Z247,Z247⟩,Z1009,Z2161,(R Z2911 u128 128)⟩,⟨⟨Z460,Z3990,Z460,Z460⟩,Z1213,Z2359,Z3324⟩,⟨⟨Z632,Z4092,Z632,Z632⟩,(R u94 Z1532 94),Z2548,Z3564⟩,⟨(R u1 Z827 1),(R u101 Z1889 101),Z2769,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,(R u101 Z1937 101),Z2802⟩,⟨⟨(R u71 Z331 71),Z3936,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),(R u36 Z2234 36),(R u123 Z3086 123)⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,(R u57 (R u27 Z1251 27) 57),Z2392,Z3386⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1568,(R (R u51 Z2616 51) u59 59),Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,(R u36 Z2029 36),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z369 71),Z3956,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),(R u37 Z2287 37),(R Z3182 u30 30)⟩,⟨⟨Z547,Z4052,Z547,Z547⟩,(R u27 Z1347 27),Z2450,Z3454⟩,⟨⟨Z754,Z4156,Z754,Z754⟩,(R (R Z1657 u92 92) u128 128),Z2686,Z3679⟩⟩,⟨⟨⟨Z155,Z3888,Z155,Z155⟩,Z970,Z2121,Z2888⟩,⟨⟨Z446,Z3976,Z446,Z446⟩,Z1177,Z2341,(R u123 Z3256 123)⟩,⟨⟨(R Z596 u92 92),(R Z4073 u32 32),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1469 u30 30),(R Z2482 u128 128),Z3524⟩,⟨Z796,Z1758,Z2753,Z3746⟩⟩,⟨⟨⟨Z267,Z3913,Z267,Z267⟩,(R Z1018 u92 92),(R (R Z2168 u105 105) u122 122),(R u57 Z2918 57)⟩,⟨⟨Z470,(R Z3996 u60 60),Z470,Z470⟩,Z1221,Z2367,Z3329⟩,⟨⟨Z653,(R Z4098 u60 60),Z653,Z653⟩,(R u94 Z1536 94),Z2564,Z3570⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z2773,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R u37 (R u7 Z1962 7) 37),(R u51 Z2807 51)⟩,⟨⟨(R u7 Z335 7),Z3940,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1083,Z2261,(R u57 Z3111 57)⟩,⟨⟨(R u43 Z497 43),Z4021,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1291,Z2406,Z3403⟩,⟨⟨(R u7 Z723 7),Z4134,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1577 u32 32),Z2647,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,Z2051,Z2861⟩,⟨⟨(R u1 Z389 1),Z3960,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),Z2299,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,(R u27 Z1358 27),Z2459,Z3464⟩,⟨⟨Z765,Z4164,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2696 u100 100) u115 115),Z3710⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3897,(R u36 Z159 36),(R u36 Z159 36)⟩,Z993,Z2139,Z2898⟩,⟨⟨Z452,Z3980,Z452,Z452⟩,Z1189,Z2345,Z3267⟩,⟨⟨Z602,(R Z4078 u32 32),Z602,Z602⟩,(R u94 Z1475 94),(R Z2486 u128 128),Z3533⟩,⟨Z802,(R u36 (R Z1839 u35 35) 36),Z2758,Z3757⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3920,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R (R u43 (R Z2191 u35 35) 43) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,Z1225,Z2372,Z3334⟩,⟨⟨(R Z677 u30 30),Z4102,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1540 94),Z2579,Z3577⟩,⟨Z866,Z1905,Z2783,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z899,(R u101 (R u71 Z1999 71) 101),Z2815⟩,⟨⟨(R u7 Z341 7),(R Z3945 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1111 94),(R (R Z2270 u100 100) u107 107),(R u57 Z3118 57)⟩,⟨⟨(R u43 Z506 43),Z4027,(R u43 Z506 43),(R u43 Z506 43)⟩,(R Z1311 u30 30),(R Z2433 u107 107),Z3432⟩,⟨⟨(R u71 Z736 71),Z4139,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,(R u51 (R u36 Z2653 36) 51),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z922 27),(R Z2059 u100 100),Z2868⟩,⟨⟨(R u65 Z415 65),(R Z3965 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),Z2329,Z3221⟩,⟨⟨Z572,Z4063,Z572,Z572⟩,(R (R u27 Z1366 27) u59 59),Z2463,Z3479⟩,⟨Z776,(R u36 Z1725 36),(R u37 Z2710 37),Z3716⟩⟩,⟨⟨⟨Z181,Z3901,Z181,Z181⟩,Z997,Z2143,(R Z2907 u128 128)⟩,⟨⟨Z456,Z3985,Z456,Z456⟩,Z1201,Z2349,Z3317⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1528 94),(R u57 Z2497 57),Z3543⟩,⟨Z811,(R u37 Z1873 37),Z2765,Z3761⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1038,(R (R u43 (R Z2196 u35 35) 43) u59 59),(R u57 Z2951 57)⟩,⟨⟨Z482,Z4006,Z482,Z482⟩,Z1229,Z2379,Z3339⟩,⟨⟨(R u94 Z697 94),Z4119,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1545 94),(R (R Z2589 u113 113) u122 122),Z3591⟩,⟨Z873,(R u37 Z1910 37),Z2791,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,(R u101 Z1933 101),Z2796⟩,⟨⟨(R u71 Z327 71),(R Z3933 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R u43 (R u36 Z2228 36) 43),(R u57 Z2956 57)⟩,⟨⟨Z487,Z4013,Z487,Z487⟩,(R u57 Z1245 57),Z2385,Z3382⟩,⟨⟨(R u7 Z710 7),(R Z4126 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u27 Z1564 27),(R u51 Z2601 51),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,Z2025,Z2836⟩,⟨⟨(R u71 Z366 71),Z3951,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,(R u37 Z2278 37),Z3179⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4033,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2439,Z3445⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1634 94),(R u36 Z2663 36),Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z944,(R u57 (R u43 Z2076 43) 57),Z2884⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,(R u71 Z1172 71),Z2336,(R Z3236 u59 59)⟩,⟨⟨(R Z593 u92 92),(R Z4069 u32 32),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1408,Z2474,Z3512⟩,⟨Z790,Z1732,(R u101 Z2736 101),Z3724⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,Z1012,(R (R Z2164 u105 105) u122 122),(R u57 Z2915 57)⟩,⟨⟨Z462,Z3992,Z462,Z462⟩,Z1215,Z2361,Z3325⟩,⟨⟨(R Z647 u69 69),Z4095,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1533 94),Z2560,Z3566⟩,⟨Z833,(R u101 Z1891 101),Z2770,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R u101 Z1938 101),Z2803⟩,⟨⟨(R u71 Z332 71),Z3937,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,Z2236,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z492,Z4018,Z492,Z492⟩,(R u57 Z1253 57),(R u43 Z2394 43),Z3388⟩,⟨⟨(R u7 Z719 7),Z4130,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1569,(R (R u51 (R Z2618 u35 35) 51) u59 59),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,(R u36 Z2030 36),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z370 71),(R Z3957 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1141 7),(R u37 Z2290 37),(R Z3183 u30 30)⟩,⟨⟨Z548,Z4054,Z548,Z548⟩,(R u27 Z1349 27),Z2456,Z3456⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),Z2688,Z3689⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3889,(R u36 Z156 36),(R u36 Z156 36)⟩,Z973,Z2124,Z2889⟩,⟨⟨Z447,(R Z3977 u60 60),Z447,Z447⟩,Z1182,Z2342,Z3257⟩,⟨⟨(R Z597 u92 92),(R Z4075 u32 32),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1470 u30 30),Z2483,Z3528⟩,⟨Z797,(R Z1760 u100 100),Z2754,Z3752⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3914,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1020 u92 92),(R Z2169 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z473,Z3997,Z473,Z473⟩,Z1222,Z2368,Z3330⟩,⟨⟨Z659,Z4099,Z659,Z659⟩,(R u94 Z1537 94),Z2565,Z3572⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1899 101),Z2776,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,(R u37 (R u7 Z1973 7) 37),Z2808⟩,⟨⟨(R u7 Z337 7),Z3941,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1092,Z2262,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z499 27),Z4023,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1302,Z2411,Z3405⟩,⟨⟨(R u7 Z725 7),Z4136,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1581,(R u51 Z2648 51),Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z2052,Z2862⟩,⟨⟨(R u1 Z392 1),Z3961,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),(R u101 Z2304 101),Z3211⟩,⟨⟨Z569,Z4059,Z569,Z569⟩,(R (R u27 Z1363 27) u59 59),Z2460,Z3469⟩,⟨⟨Z769,(R Z4165 u60 60),Z769,Z769⟩,Z1712,(R (R Z2698 u100 100) u115 115),Z3712⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3898,(R u36 Z160 36),(R u36 Z160 36)⟩,Z994,Z2140,Z2901⟩,⟨⟨Z453,Z3981,Z453,Z453⟩,Z1194,Z2346,Z3272⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,(R u94 Z1476 94),(R Z2487 u128 128),Z3534⟩,⟨Z803,(R u36 (R Z1842 u35 35) 36),Z2760,Z3758⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3921,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1025,(R (R u43 Z2193 43) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4002 u32 32),Z479,Z479⟩,Z1226,Z2374,Z3335⟩,⟨⟨(R Z678 u30 30),Z4114,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1541 94),Z2583,Z3578⟩,⟨Z868,(R u37 Z1906 37),Z2784,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R u101 (R u71 Z2000 71) 101),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1113 94),(R (R Z2271 u100 100) u107 107),(R u57 Z3123 57)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z4028,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1312,(R Z2434 u107 107),Z3433⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,(R u51 Z2654 51),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u51 Z924 51),(R Z2060 u100 100),Z2880⟩,⟨⟨(R u65 Z418 65),Z3966,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1165 71),Z2330,Z3231⟩,⟨⟨Z581,Z4064,Z581,Z581⟩,(R (R u27 Z1367 27) u59 59),Z2465,Z3488⟩,⟨(R Z779 u32 32),(R u36 Z1726 36),(R u37 Z2714 37),Z3718⟩⟩,⟨⟨⟨Z184,Z3902,Z184,Z184⟩,Z1003,Z2154,Z2908⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R Z1203 u32 32),Z2351,Z3319⟩,⟨⟨Z626,Z4089,Z626,Z626⟩,(R u94 Z1529 94),(R u57 (R u51 Z2499 51) 57),Z3545⟩,⟨(R u1 Z814 1),(R u37 Z1879 37),Z2766,Z3762⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3927,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),Z2223,(R u57 Z2952 57)⟩,⟨⟨Z483,Z4007,Z483,Z483⟩,Z1231,Z2380,Z3351⟩,⟨⟨(R u94 Z698 94),Z4120,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1546 94),(R Z2590 u113 113),Z3593⟩,⟨Z875,(R u37 Z1911 37),Z2792,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,(R u101 Z1934 101),Z2797⟩,⟨⟨(R u71 Z328 71),(R Z3934 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R u43 Z2230 43),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z488,(R Z4014 u60 60),Z488,Z488⟩,(R u57 (R u27 Z1248 27) 57),(R u43 Z2388 43),Z3384⟩,⟨⟨(R u7 Z713 7),(R Z4127 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u27 Z1565 27),(R u51 Z2607 51),Z3620⟩⟩,⟨⟨⟨Z61,Z3854,Z61,Z61⟩,Z906,Z2027,Z2841⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),(R u37 Z2281 37),(R Z3180 u30 30)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4050 u32 32),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u27 Z1343 27),Z2443,Z3451⟩,⟨⟨(R u71 Z749 71),Z4154,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1635 94),(R u36 Z2666 36),Z3675⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R (R Z967 u91 91) u115 115),(R u57 (R u43 Z2080 43) 57),Z2885⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,(R u71 Z1174 71),Z2339,(R Z3237 u59 59)⟩,⟨⟨Z594,(R Z4070 u32 32),Z594,Z594⟩,Z1447,Z2476,Z3514⟩,⟨Z794,Z1737,(R u101 Z2742 101),Z3733⟩⟩,⟨⟨⟨Z264,(R Z3909 u32 32),Z264,Z264⟩,Z1015,(R (R Z2166 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨⟨Z467,Z3993,Z467,Z467⟩,Z1217,Z2362,Z3327⟩,⟨⟨(R Z649 u69 69),Z4096,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1534 94),Z2562,Z3568⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2771,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,(R u101 Z1939 101),Z2804⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3938,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1077,(R u36 Z2238 36),(R u57 Z3106 57)⟩,⟨⟨Z493,(R Z4019 u32 32),Z493,Z493⟩,(R u57 Z1254 57),(R u43 Z2395 43),Z3390⟩,⟨⟨(R u7 Z720 7),Z4131,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u27 Z1571 27),(R (R u51 (R Z2619 u35 35) 51) u59 59),Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,Z911,Z2031,(R Z2858 u115 115)⟩,⟨⟨Z386,Z3958,Z386,Z386⟩,(R u7 Z1143 7),(R u37 Z2291 37),(R Z3184 u30 30)⟩,⟨⟨Z549,Z4055,Z549,Z549⟩,(R u27 Z1353 27),Z2457,Z3458⟩,⟨⟨Z759,(R Z4162 u60 60),Z759,Z759⟩,(R u37 (R u1 Z1677 1) 37),Z2691,Z3707⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3895,(R u36 Z157 36),(R u36 Z157 36)⟩,Z982,Z2135,Z2892⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,Z1183,Z2343,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z598 u92 92),(R (R Z4076 u32 32) u60 60),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1471 u30 30),(R Z2484 u128 128),Z3530⟩,⟨Z800,(R Z1761 u100 100),Z2755,Z3754⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3918,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1021 u92 92),(R u43 Z2174 43),(R u57 Z2924 57)⟩,⟨⟨Z476,Z3998,Z476,Z476⟩,Z1223,Z2369,Z3331⟩,⟨⟨Z665,Z4100,Z665,Z665⟩,(R u94 Z1538 94),Z2566,Z3574⟩,⟨Z864,(R u101 Z1901 101),Z2780,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3831,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,(R u37 (R u7 Z1974 7) 37),(R u51 Z2811 51)⟩,⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1098 u30 30),Z2265,(R u57 Z3116 57)⟩,⟨⟨(R u43 Z500 43),Z4024,(R u43 Z500 43),(R u43 Z500 43)⟩,(R Z1309 u30 30),Z2418,Z3410⟩,⟨⟨Z728,(R Z4137 u60 60),Z728,Z728⟩,Z1582,(R u51 (R u36 Z2650 36) 51),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z919 27),Z2057,Z2863⟩,⟨⟨(R u1 Z405 1),Z3962,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3219⟩,⟨⟨Z570,Z4061,Z570,Z570⟩,(R (R u27 Z1364 27) u59 59),Z2461,Z3472⟩,⟨⟨Z771,(R Z4166 u60 60),Z771,Z771⟩,(R u36 Z1723 36),Z2700,Z3713⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3899,(R u36 Z161 36),(R u36 Z161 36)⟩,Z995,Z2141,Z2904⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,Z1195,Z2347,Z3278⟩,⟨⟨Z609,Z4084,Z609,Z609⟩,(R (R Z1499 u89 89) u125 125),(R u57 (R u51 Z2490 51) 57),Z3536⟩,⟨Z804,(R u36 (R Z1843 u35 35) 36),Z2762,Z3759⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3922,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1028,(R (R u43 (R Z2194 u35 35) 43) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z480,Z4003,Z480,Z480⟩,Z1227,Z2375,Z3337⟩,⟨⟨(R u94 Z684 94),Z4115,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1542 94),Z2586,Z3579⟩,⟨Z869,(R u37 Z1907 37),Z2786,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z2011,(R u51 Z2824 51)⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1120 94),(R (R Z2273 u100 100) u107 107),(R u57 Z3124 57)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4030,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R Z1313 u30 30),Z2435,Z3436⟩,⟨⟨(R u71 Z740 71),Z4149,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1601 u91 91),(R u51 (R u36 Z2657 36) 51),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u51 (R u27 Z926 27) 51),(R u57 (R u43 Z2067 43) 57),Z2881⟩,⟨⟨(R u65 Z424 65),Z3967,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2332,(R Z3232 u59 59)⟩,⟨⟨Z583,(R Z4065 u32 32),Z583,Z583⟩,(R u27 Z1396 27),Z2466,Z3508⟩,⟨(R Z782 u32 32),(R u36 Z1727 36),(R u37 Z2716 37),Z3719⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3903,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1006,Z2156,(R Z2909 u128 128)⟩,⟨⟨Z458,Z3988,Z458,Z458⟩,(R Z1206 u32 32),Z2356,Z3321⟩,⟨⟨Z629,Z4090,Z629,Z629⟩,(R u94 Z1530 94),(R u57 (R u51 Z2503 51) 57),Z3550⟩,⟨(R u1 Z817 1),(R u37 Z1880 37),Z2767,Z3763⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1054,(R u43 Z2224 43),(R u57 Z2953 57)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R u57 (R u27 Z1239 27) 57),Z2381,Z3352⟩,⟨⟨Z700,Z4121,Z700,Z700⟩,(R u94 Z1551 94),(R (R Z2591 u113 113) u122 122),Z3595⟩,⟨Z876,(R u37 Z1913 37),Z2793,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,(R u101 Z1936 101),Z2798⟩,⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1074 u69 69),(R u43 (R u36 Z2232 36) 43),(R u123 (R (R (R Z3050 u91 91) u107 107) u115 115) 123)⟩,⟨⟨Z489,Z4015,Z489,Z489⟩,(R u57 (R u27 Z1250 27) 57),(R u43 Z2389 43),Z3385⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u27 Z1566 27),(R (R u51 (R Z2615 u35 35) 51) u59 59),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,(R u36 Z2028 36),Z2847⟩,⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),(R u37 Z2285 37),(R Z3181 u30 30)⟩,⟨⟨Z546,Z4051,Z546,Z546⟩,(R u27 Z1346 27),Z2447,Z3452⟩,⟨⟨(R u71 Z751 71),(R Z4155 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1646 94),Z2684,Z3677⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3886,(R u36 Z154 36),(R u36 Z154 36)⟩,(R (R Z969 u91 91) u115 115),Z2117,Z2886⟩,⟨⟨Z444,Z3974,Z444,Z444⟩,(R u71 Z1175 71),Z2340,(R u123 Z3255 123)⟩,⟨⟨(R Z595 u92 92),(R Z4072 u32 32),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1468 u30 30),Z2479,Z3515⟩,⟨Z795,Z1755,(R (R Z2748 u113 113) u125 125),Z3735⟩⟩,⟨⟨⟨Z265,(R Z3910 u32 32),Z265,Z265⟩,(R Z1017 u92 92),(R (R Z2167 u105 105) u122 122),(R u57 Z2917 57)⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,Z1219,Z2366,Z3328⟩,⟨⟨Z652,(R Z4097 u60 60),Z652,Z652⟩,(R u94 Z1535 94),Z2563,Z3569⟩,⟨(R u65 Z843 65),(R u101 Z1895 101),Z2772,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,Z887,(R u101 Z1940 101),Z2806⟩,⟨⟨Z334,Z3939,Z334,Z334⟩,Z1080,(R u36 Z2241 36),(R u57 Z3110 57)⟩,⟨⟨(R u27 Z496 27),Z4020,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1288,(R u43 Z2401 43),Z3397⟩,⟨⟨(R u7 Z722 7),Z4133,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u27 Z1572 27),(R (R u51 (R Z2620 u35 35) 51) u59 59),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,Z913,Z2035,Z2859⟩,⟨⟨Z387,Z3959,Z387,Z387⟩,(R u7 Z1145 7),(R u37 Z2294 37),(R u94 Z3204 94)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R u27 Z1355 27),Z2458,Z3463⟩,⟨⟨Z762,Z4163,Z762,Z762⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u100 100) u115 115),Z3708⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,Z992,Z2138,Z2897⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,Z1186,Z2344,Z3266⟩,⟨⟨Z599,(R Z4077 u32 32),Z599,Z599⟩,(R Z1472 u30 30),(R Z2485 u128 128),Z3531⟩,⟨Z801,(R u36 Z1833 36),Z2757,Z3756⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3919,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1022 u92 92),(R u43 Z2183 43),(R u57 Z2925 57)⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,Z1224,Z2371,Z3333⟩,⟨⟨(R Z675 u30 30),Z4101,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1539 94),Z2567,Z3575⟩,⟨Z865,(R u101 (R Z1904 u69 69) 101),Z2781,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u101 (R u71 Z1988 71) 101),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z340 7),Z3944,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),Z2268,(R u57 Z3117 57)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z4025,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R Z1310 u30 30),(R Z2430 u107 107),Z3412⟩,⟨⟨(R u71 Z733 71),Z4138,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1583,(R u51 Z2651 51),Z3660⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,(R u51 Z921 51),(R Z2058 u100 100),Z2867⟩,⟨⟨Z410,Z3964,Z410,Z410⟩,Z1151,(R (R Z2325 u105 105) u125 125),Z3220⟩,⟨⟨Z571,(R Z4062 u60 60),Z571,Z571⟩,(R (R u27 Z1365 27) u59 59),Z2462,Z3477⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,(R u36 Z1724 36),(R u37 Z2703 37),Z3715⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z996,Z2142,(R Z2906 u128 128)⟩,⟨⟨Z455,(R Z3984 u32 32),Z455,Z455⟩,Z1198,Z2348,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨Z611,Z4085,Z611,Z611⟩,(R u94 Z1527 94),(R u57 Z2493 57),Z3540⟩,⟨Z806,(R u36 Z1844 36),Z2764,Z3760⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1032,(R (R u43 (R Z2195 u35 35) 43) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,Z1228,Z2378,Z3338⟩,⟨⟨Z696,Z4118,Z696,Z696⟩,(R u94 Z1544 94),(R (R Z2588 u113 113) u122 122),Z3589⟩,⟨Z871,(R u37 Z1908 37),Z2790,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R u36 Z2022 36),Z2830⟩,⟨⟨Z360,Z3949,Z360,Z360⟩,(R u94 Z1122 94),(R (R Z2274 u100 100) u107 107),Z3158⟩,⟨⟨Z520,(R Z4031 u60 60),Z520,Z520⟩,(R Z1314 u30 30),Z2437,Z3437⟩,⟨⟨(R u71 Z742 71),(R Z4150 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1602 u91 91),(R u36 Z2659 36),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u51 (R u27 Z932 27) 51),(R u57 Z2070 57),Z2882⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3969,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1169 71),Z2333,(R Z3233 u59 59)⟩,⟨⟨Z587,(R Z4066 u32 32),Z587,Z587⟩,(R u27 Z1397 27),Z2468,Z3509⟩,⟨(R Z783 u32 32),(R u36 Z1728 36),Z2722,Z3721⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3904,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1008,Z2158,(R Z2910 u128 128)⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,Z1212,Z2358,Z3322⟩,⟨⟨Z631,Z4091,Z631,Z631⟩,(R u94 Z1531 94),Z2541,Z3563⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2768,Z3764⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3931,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1056,(R u43 (R u36 Z2225 36) 43),(R u57 Z2954 57)⟩,⟨⟨Z485,Z4010,Z485,Z485⟩,(R u57 Z1242 57),Z2382,Z3353⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,(R u94 Z1552 94),(R (R Z2592 u113 113) u122 122),Z3596⟩,⟨Z877,Z1931,Z2794,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
