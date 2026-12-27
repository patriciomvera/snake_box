import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274993704) (lf 155653) (lf 155653)) (lf 93469629776035) (lf 17248559289) (lf 139104127639781)) (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289447) (lf 1679437) (lf 140754602934462)) (node (lf 99516071190661) (lf 3557187603) (lf 15101272265) (lf 3326251)) (node (lf 10805813397) (lf 16980074653) (lf 7181492323) (lf 12885426183))) (node (node (node (lf 1409392645) (lf 15302230116) (lf 1409392645) (lf 1409392645)) (lf 125905692565667) (lf 13490495621) (lf 110621361574202983892762670)) (node (node (lf 647215) (lf 126457259802696) (lf 647215) (lf 647215)) (lf 102816082649251) (lf 1695823) (lf 3260675)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 68725718491165) (lf 3260743)) (node (lf 14966579355) (lf 35738356244535) (lf 129757741613220) (lf 15435874311))) (node (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 44535120437257) (lf 1007667)) (node (node (lf 5435957257) (lf 15301640278) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 6510223377) (lf 3244303)) (node (lf 84122774184073) (lf 104465886920854) (lf 69825498701855) (lf 3211615)) (node (lf 53330676293661) (lf 96111964126363120197550110) (lf 127558852591782) (lf 13892780056))) (node (node (node (lf 79791760533807327459983364) (lf 12482895930) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875298467) (lf 8560226109437932765320) (lf 8389607516)) (node (lf 1812127763) (lf 35737416572945) (lf 52232641372183) (lf 3326235)) (node (lf 50031738724379) (lf 279255615845777434) (lf 436900847076114464) (lf 3187075)) (node (lf 123705863938193) (lf 140200551833759) (lf 8255299691) (lf 13892812828)))) (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (lf 55528894275619) (lf 565315) (lf 139104127590573)) (node (node (lf 95118293049477) (lf 1695811) (lf 95118293049477) (lf 95118293049477)) (lf 6789194545579406164104) (lf 5436448781) (lf 141304359002305)) (node (lf 10537312389) (lf 3959840803) (lf 123159866572952) (lf 3162431)) (node (lf 4228128799) (lf 12953428125) (lf 59930162520133) (lf 13422362631))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 1026932878649892996) (lf 1076488969238724782)) (node (node (lf 1433745) (lf 1695830) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 909391) (lf 3350935)) (node (lf 86871620378758) (lf 34088551858214) (lf 16980386013) (lf 3244363)) (node (lf 1318945) (lf 35738356211759) (lf 61029808365607) (lf 17046683655))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 396356904081195016) (lf 8389615723)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 1008921229322191048) (lf 3178773)) (node (lf 119307817394327) (lf 106115288719529) (lf 105785658228184424664121374) (lf 3342687)) (node (lf 53330676293649) (lf 140200686117051) (lf 128108608659625) (lf 126454038577176))) (node (node (node (lf 110510650499205) (lf 125356808634426) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 647245) (lf 140754468831452)) (node (lf 15944596496403) (lf 11215908654132681310224) (lf 423386749323493398) (lf 3195173)) (node (lf 10604478619) (lf 549471593488007194) (lf 141302345490649) (lf 10469212167)) (node (lf 123708011454617) (lf 35738356162593) (lf 15906726059) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 12483657786) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 55530505183301) (lf 1957999)) (node (node (lf 918828892453707908) (lf 15435874371) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034123400) (lf 14027432133) (lf 141304291885248)) (node (lf 1237015) (lf 3557179412) (lf 6376087579) (lf 3326271)) (node (lf 6375596059) (lf 16980025517) (lf 59380406698052) (lf 1105999))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 7449976881)) (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1958095) (lf 3293449)) (node (lf 13745439023113) (lf 105015777091751) (lf 14832738461) (lf 3178833)) (node (lf 35736342749209) (lf 69823350956063) (lf 56631426072614) (lf 11543969816))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 110514274869385) (lf 8523833435)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 1777861) (lf 3162391)) (node (lf 119309428072601) (lf 106115288703129) (lf 139652943691934) (lf 3342691)) (node (lf 88521357631641) (lf 140200686117039) (lf 128108541313192) (lf 11544002588))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 26391030841380) (lf 876623) (lf 69827176546398)) (node (lf 29139004497941) (lf 106114751766697) (lf 53332287348761) (lf 3211559)) (node (lf 51129505521691) (lf 12953542829) (lf 8302034753247350751392) (lf 1409031)) (node (lf 1335331) (lf 35738289045536) (lf 7315742821) (lf 98967321215016)))) (node (node (node (node (lf 872488965) (lf 1409103) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 11953940561512599404548) (lf 7449927727)) (node (node (lf 647185) (lf 13893173320) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 15906480325) (lf 3187075)) (node (lf 47830836387863) (lf 12416622757) (lf 68725718605853) (lf 3227973)) (node (lf 10805829783) (lf 1135012671697354924) (lf 130307766132933) (lf 15033171975))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855906) (lf 126457663250566) (lf 7382859824)) (node (node (lf 1140957193) (lf 16913129596) (lf 1140957193) (lf 1140957193)) (lf 3154468903) (lf 6510223437) (lf 3244301)) (node (lf 396334361072549908) (lf 104465954168998) (lf 53332690034775) (lf 3178845)) (node (lf 35736342732825) (lf 69823216705583) (lf 128108608413863) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 139650191573046) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774371) (lf 128106595131529) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 14832836805) (lf 3326231)) (node (lf 7969822186296669536392) (lf 864792845495992472) (lf 53332689952801) (lf 3285391)) (node (lf 123708011454623) (lf 140200551866551) (lf 7315742819) (lf 105563585773596))) (node (node (node (lf 7379382255801213173892) (lf 12885606464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824421) (lf 1695949) (lf 141304358887615)) (node (lf 10182836931262867980292) (lf 864788446912544912) (lf 6510288969) (lf 3162411)) (node (lf 414348759850500116) (lf 12550840477) (lf 9445746396616225063072) (lf 12214255623)) (node (lf 2886000675) (lf 12953575585) (lf 7315693645) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 123156577386536) (lf 286725) (lf 286725)) (lf 1351717) (lf 12953460897) (lf 130307900350637)) (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 101716168335497) (lf 5436448837) (lf 1153061708313116862)) (node (lf 10268876933) (lf 3959873587) (lf 15101272217) (lf 3178801)) (node (lf 8117288054694580748428) (lf 12953493677) (lf 6913024035) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 15436447846) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 125907571875973) (lf 140203773485287)) (node (node (lf 9961593105864873607174) (lf 138551887888456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 663631) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 34638307680279) (lf 12839366271999406604316) (lf 3342663)) (node (lf 12819095703) (lf 35738356244527) (lf 1062977070777794724) (lf 15436144742))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 48933703852041) (lf 811059)) (node (node (lf 3288604689) (lf 15435874390) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 101553310987325458780586000) (lf 3260687)) (node (lf 119307280507029) (lf 106115288719541) (lf 69825364451415) (lf 3244383)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 1071984270166769830) (lf 10201251864))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 8560262138234951729288) (lf 68727664902236)) (node (lf 3422740499) (lf 4362477609) (lf 51682952798278) (lf 3178785)) (node (lf 10404368998033204142098) (lf 549473243359494186) (lf 436900846807679008) (lf 3219847)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 7449960491) (lf 10469687324)))) (node (node (node (node (lf 548899) (lf 139649252048936) (lf 548899) (lf 548899)) (lf 29139809902597) (lf 581699) (lf 130307497500845)) (node (node (lf 918820095555379332) (lf 704579) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 6241755205) (lf 141304358772929)) (node (lf 12147990677) (lf 1482805) (lf 6376104027) (lf 3211583)) (node (lf 6375612447) (lf 16980123821) (lf 59930162520101) (lf 13422878792))) (node (node (node (lf 11074084997) (lf 102266661453876) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 1630279) (lf 1144045712696787118)) (node (node (lf 1695889) (lf 15033172047) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 1712335) (lf 3178761)) (node (lf 100066162565254) (lf 34088551858198) (lf 15101304989) (lf 3260747)) (node (lf 18144022470681) (lf 35738356211743) (lf 61029808136231) (lf 17046757502))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 396360752573235208) (lf 8389615707)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 941365585509941392) (lf 3227925)) (node (lf 119307280507017) (lf 106115288719513) (lf 105785658223678075989245982) (lf 3162467)) (node (lf 87045020344130017658339344) (lf 106115691372719) (lf 128108608430249) (lf 138548666662936))) (node (node (node (lf 92919001325701) (lf 126456320278586) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 745549) (lf 2089087)) (node (lf 29138736029715) (lf 97318524526761) (lf 1777753) (lf 3227941)) (node (lf 12483543195) (lf 12819325099) (lf 141302345490641) (lf 10470088732)) (node (lf 123708011454609) (lf 4362584112) (lf 16040943787) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 12886310976) (lf 1335431) (lf 1335431)) (lf 10773132748219717271556) (lf 55530236715013) (lf 7449960551)) (node (node (lf 139271) (lf 16912449603) (lf 139271) (lf 139271)) (lf 8560118009301034107016) (lf 14832771277) (lf 141304291655872)) (node (lf 30238247673875) (lf 29140413874196) (lf 1810525) (lf 3350935)) (node (lf 4228112407) (lf 16980025501) (lf 59380406698020) (lf 1695879))) (node (node (node (lf 13221601413) (lf 12080242740) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 7449747505)) (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 1712209) (lf 3326217)) (node (lf 18143619768329) (lf 105015777091735) (lf 16980353181) (lf 3211601)) (node (lf 53328528793625) (lf 34638576148527) (lf 60480052314150) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 128107132035269) (lf 8523833403)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 1810629) (lf 3211543)) (node (lf 6789122479188201341064) (lf 101716973658265) (lf 1843297) (lf 3195245)) (node (lf 123705863954589) (lf 140200686117023) (lf 128108407095464) (lf 98966515908636))) (node (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 22542538801160) (lf 745539) (lf 69827176546366)) (node (lf 29138736029701) (lf 97318390276241) (lf 5973401673) (lf 3227943)) (node (lf 51129237069845) (lf 12953542813) (lf 9445746397716005191840) (lf 1409159)) (node (lf 2617548835) (lf 4362469408) (lf 8389501035) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 1695916) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 13758963909) (lf 8523735087)) (node (node (lf 253959) (lf 13422477384) (lf 253959) (lf 253959)) (lf 102815948431523) (lf 13758931085) (lf 3195139)) (node (lf 47832447000599) (lf 12416622741) (lf 68725987057741) (lf 3342661)) (node (lf 12819112095) (lf 1135012671697289372) (lf 129757943210180) (lf 15033491552))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 1646665) (lf 7382630448)) (node (node (lf 3288473613) (lf 17046683727) (lf 3288473613) (lf 3288473613)) (lf 4228243499) (lf 6510223433) (lf 3326221)) (node (lf 396330512580509704) (lf 104465954168982) (lf 69825498701915) (lf 3195229)) (node (lf 53328528777241) (lf 69823216705567) (lf 130857454854342) (lf 10201096216))) (node (node (node (lf 40134926016521) (lf 105565599039546) (lf 40134926016521) (lf 40134926016521)) (lf 100617059377319) (lf 128107668906121) (lf 68727732019293)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 14832672917) (lf 3195163)) (node (lf 7969822190145161576584) (lf 864792845495894168) (lf 53332555735073) (lf 3309935)) (node (lf 88521223381137) (lf 140200551866543) (lf 8255283307) (lf 10469531676))) (node (node (node (lf 7379454313395251101828) (lf 123158187999296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 92919941079177) (lf 1925325) (lf 141304358756543)) (node (lf 86321931657349) (lf 3691421747) (lf 53332287234073) (lf 3195179)) (node (lf 414348759850500108) (lf 16980074677) (lf 6913040483) (lf 12214919222)) (node (lf 11208532131) (lf 17248559295) (lf 8389501005) (lf 109962437656616))))) (node (node (node (node (node (lf 548869) (lf 125355600674856) (lf 548869) (lf 548869)) (lf 29139809902627) (lf 17248559281) (lf 139104127639725)) (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 128105521160359) (lf 6241787981) (lf 140203706269886)) (node (lf 12147957909) (lf 3691405347) (lf 14564270233) (lf 3244337)) (node (lf 2214846491) (lf 12953493661) (lf 106993846205060452603936802) (lf 548871))) (node (node (node (lf 4630683653) (lf 16912842876) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 15369609413) (lf 140203773485231)) (node (node (lf 1187975) (lf 139651399532616) (lf 1187975) (lf 1187975)) (lf 129205167022243) (lf 647239) (lf 3293443)) (node (lf 84023517546408279781031942) (lf 30239992635415) (lf 12839492372788972978204) (lf 3162443)) (node (lf 14966579351) (lf 35738356244511) (lf 1892455) (lf 16912449543))) (node (node (node (lf 581639) (lf 105565330604086) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 396360752573235268) (lf 8188084274)) (node (node (lf 5436088337) (lf 16912449622) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 123709085556937) (lf 3293455)) (node (lf 88520954929289) (lf 101717107974313) (lf 69825364418591) (lf 3277151)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 130857387475110) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 12482953274) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 8389492828)) (node (lf 225194276496244755) (lf 3288670225) (lf 51682952798230) (lf 3244321)) (node (lf 10404369013426501156891) (lf 549473243359494170) (lf 436899747296051232) (lf 10200743943)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 4501501009324950700074) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 12081004596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 811075) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 7315497029) (lf 141304224555201)) (node (lf 12147925125) (lf 29140480991253) (lf 6241869851) (lf 3244351)) (node (lf 2080595991) (lf 16980123805) (lf 55531981545509) (lf 647175))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 56630687899719) (lf 1144045712428351662)) (node (node (lf 1302663) (lf 15034081376) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 1695943) (lf 3211529)) (node (lf 1253401) (lf 30239925518358) (lf 139103322218701) (lf 3293515)) (node (lf 35736342749213) (lf 69823350956087) (lf 60480052543558) (lf 85772107743256))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 396360752573218824) (lf 8389615675)) (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 1008921229322190992) (lf 3277077)) (node (lf 88520954912905) (lf 101717107875993) (lf 140202833862815) (lf 3228003)) (node (lf 87046200935750735069642768) (lf 106115691372703) (lf 128108474212521) (lf 139648178307096))) (node (node (node (lf 110511187370117) (lf 138550948364346) (lf 110511187370117) (lf 110511187370117)) (lf 22542605918217) (lf 876621) (lf 69827243663423)) (node (lf 29139004465171) (lf 106114751783085) (lf 53332287348809) (lf 3309861)) (node (lf 1286173) (lf 104466155389082) (lf 141302345490593) (lf 11274616839)) (node (lf 7084274890716363292816) (lf 4362584096) (lf 130857723322538) (lf 139648446742556)))) (node (node (node (node (lf 10872733828) (lf 1409091) (lf 10872733828) (lf 10872733828)) (lf 10773348921001831055364) (lf 11953832472922519257092) (lf 8523735147)) (node (node (lf 253969) (lf 17046683715) (lf 253969) (lf 253969)) (lf 1400875) (lf 15906513101) (lf 141304157438144)) (node (lf 47830433718291) (lf 29140413874196) (lf 68725987057755) (lf 3178821)) (node (lf 6375596055) (lf 16979959965) (lf 55531914428452) (lf 704519))) (node (node (node (lf 11074183301) (lf 13893009460) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 113263121064070) (lf 7315529777)) (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 53331750395977) (lf 3178765)) (node (lf 18143619751945) (lf 105015642742935) (lf 1135030266232406172) (lf 3244369)) (node (lf 53330676293663) (lf 34638576148511) (lf 131407277777095) (lf 100065759117336))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 96218610196643) (lf 114912455598217) (lf 8255266875)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1810581) (lf 3227927)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 53332690051153) (lf 3211631)) (node (lf 106113677910169) (lf 105015911309487) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 110512261177481) (lf 12885549120) (lf 110512261177481) (lf 110512261177481)) (lf 26391030841352) (lf 876635) (lf 69827176415294)) (node (lf 29139004465157) (lf 106114751766673) (lf 48934106505241) (lf 3309863)) (node (lf 51129505521685) (lf 16980123835) (lf 9445746397716005126304) (lf 12080021511)) (node (lf 2885984291) (lf 12953575609) (lf 68726792478821) (lf 102265856147496)))) (node (node (node (node (lf 2483101701) (lf 1409110) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 125907840344261) (lf 69826438324327)) (node (node (lf 385031) (lf 123158724870216) (lf 385031) (lf 385031)) (lf 129204227498147) (lf 15906611405) (lf 3227907)) (node (lf 47832446984211) (lf 12148056213) (lf 53332555702301) (lf 3211591)) (node (lf 14966595743) (lf 1135012671294636188) (lf 129757943210148) (lf 15301640199))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 8412526040113757855876) (lf 40136939708425) (lf 7248412720)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 53331750363153) (lf 3162383)) (node (lf 396334361072549896) (lf 101167352037526) (lf 69825498701911) (lf 3277149)) (node (lf 35736342732817) (lf 69823216672815) (lf 130857454854310) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 12482797626) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 8560262142083443769540) (lf 68727664902236)) (node (lf 1812111379) (lf 3288719401) (lf 120960776175764) (lf 3244315)) (node (lf 7969822190145161560200) (lf 864792845361676440) (lf 436900847076180048) (lf 3342703)) (node (lf 106113677893785) (lf 140200551866527) (lf 7315742763) (lf 109961632350236))) (node (node (node (lf 7379454317793767399558) (lf 125357211287616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104447402149) (lf 1925327) (lf 140754603065566)) (node (lf 99516339658901) (lf 3959857203) (lf 6510288921) (lf 3244331)) (node (lf 414348759850450956) (lf 12550774941) (lf 7181475939) (lf 12482723847)) (node (lf 11476967587) (lf 141300197744817) (lf 68726792429645) (lf 11274936360))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 55528088969251) (lf 9445602264933327044768) (lf 139104127590605)) (node (node (lf 112710479126669) (lf 647235) (lf 112710479126669) (lf 112710479126669)) (lf 128104984289445) (lf 7315529805) (lf 141304359002337)) (node (lf 99516339626117) (lf 3691405331) (lf 123709622395033) (lf 3326257)) (node (lf 2214846487) (lf 16980123829) (lf 1876069) (lf 1105987))) (node (node (node (lf 4630814725) (lf 17047060606) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 15369543813) (lf 140203773452463)) (node (node (lf 1302673) (lf 704591) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 778319) (lf 3326211)) (node (lf 100615985504407) (lf 34638307581975) (lf 15101305037) (lf 3195211)) (node (lf 14966841503) (lf 69823350956091) (lf 61029808365639) (lf 16912539772))) (node (node (node (lf 1122439) (lf 12214362166) (lf 1122439) (lf 1122439)) (lf 56628003282983) (lf 360328107062231048) (lf 8523849851)) (node (node (lf 5436219409) (lf 17046683734) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 123709085524113) (lf 3326223)) (node (lf 101715631349911) (lf 101717107974297) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 53330676293657) (lf 106115691405495) (lf 128108608659657) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 123157785346106) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 17249050861)) (node (lf 1220629) (lf 4362477585) (lf 48384350666774) (lf 3178789)) (node (lf 10404369013426501148690) (lf 549473243359428634) (lf 141302345490653) (lf 10201653272)) (node (lf 123705863905425) (lf 1581121) (lf 16040960235) (lf 125354795368476)))) (node (node (node (node (lf 1106053) (lf 12215222326) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 1613893) (lf 1135037413930598604)) (node (node (lf 918828892453732493) (lf 15301640259) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118005452542083208) (lf 7315628109) (lf 141304291885280)) (node (lf 810733705035423876) (lf 3557179428) (lf 8255168603) (lf 3277119)) (node (lf 4228112411) (lf 12148121757) (lf 59930162274341) (lf 1695751))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 98530627489893313900199942) (lf 7449976913)) (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 1827023) (lf 3227913)) (node (lf 18143619768341) (lf 34088551759894) (lf 16980353229) (lf 3342667)) (node (lf 53328528793629) (lf 69823350956079) (lf 60480052543526) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 12214517814) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 114912455614661) (lf 8523833451)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 1810649) (lf 3326229)) (node (lf 119307280490633) (lf 106115288703145) (lf 123160269275294) (lf 3309923)) (node (lf 87046201075363972919820304) (lf 140200686117047) (lf 128108541542600) (lf 92369446043676))) (node (node (node (lf 110512261111941) (lf 139650460008506) (lf 110512261111941) (lf 110512261111941)) (lf 26940786647049) (lf 745551) (lf 69826438225983)) (node (lf 15944596496389) (lf 106114751783081) (lf 6510288983) (lf 3326245)) (node (lf 18143888236565) (lf 12953542837) (lf 9445746397716005191888) (lf 11275395112)) (node (lf 8265006124671624773776) (lf 35738289045536) (lf 1941613) (lf 11544100904)))) (node (node (node (node (lf 1089541) (lf 13423181896) (lf 1089541) (lf 1089541)) (lf 10773348927598900822020) (lf 97926681079912863791333380) (lf 8523735143)) (node (node (lf 385041) (lf 13422420040) (lf 385041) (lf 385041)) (lf 1342130966160039970) (lf 14832738501) (lf 3162371)) (node (lf 30238650343447) (lf 3557064724) (lf 53332555816989) (lf 3195205)) (node (lf 6375858207) (lf 864793395117523100) (lf 59380406452260) (lf 1106006))) (node (node (node (lf 13221666949) (lf 12080300084) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1035941177416278150) (lf 7382859856)) (node (node (lf 1187857) (lf 16912449615) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 5436448841) (lf 3195149)) (node (lf 144128933447761928) (lf 855785096552431766) (lf 1826911) (lf 3342673)) (node (lf 18143888220177) (lf 69823216705591) (lf 131407277777063) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 138550679928886) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 128107668906181) (lf 8255135803)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 1613973) (lf 3277079)) (node (lf 7969822190145161576596) (lf 864792845495992488) (lf 53332690051105) (lf 3244399)) (node (lf 123705863954585) (lf 105015911309471) (lf 7449976939) (lf 102265050841116))) (node (node (node (lf 110512261243017) (lf 13893107776) (lf 110512261243017) (lf 110512261243017)) (lf 26391030824968) (lf 12175328519692063703106) (lf 69826371108926)) (node (lf 10182728842672787832836) (lf 106114751733905) (lf 5973401625) (lf 3326247)) (node (lf 144131132739452940) (lf 12550840493) (lf 9445746397715736690848) (lf 12080701492)) (node (lf 6644080675) (lf 12953575601) (lf 8389501029) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 15033794656) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 15369576645) (lf 69826438291503)) (node (node (lf 647199) (lf 125357748158536) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 15906480269) (lf 3252619)) (node (lf 47832447049751) (lf 101167217803412) (lf 68725987057693) (lf 3227975)) (node (lf 10671579287) (lf 1564735) (lf 127558718357668) (lf 15301927012))) (node (node (node (lf 73735) (lf 138550545711156) (lf 73735) (lf 73735)) (lf 1368103) (lf 44535120453641) (lf 1007715)) (node (node (lf 3288473609) (lf 15033172054) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 5436416017) (lf 3211535)) (node (lf 396334361072533512) (lf 855785096552431766) (lf 53332690001951) (lf 3342685)) (node (lf 53328528777233) (lf 69823216672799) (lf 1071984270166769830) (lf 10201194520))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059360931) (lf 7969930299079227113608) (lf 8389607532)) (node (lf 3422724115) (lf 4362477615) (lf 52232775720983) (lf 3277083)) (node (lf 32437539397651) (lf 1531963) (lf 436900847076180000) (lf 3252619)) (node (lf 123705863938201) (lf 140200551833775) (lf 7449960547) (lf 10469629980))) (node (node (node (lf 1207006482650996740) (lf 126456722931776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 97318121824393) (lf 15705161932) (lf 140754603065534)) (node (lf 10537345173) (lf 3557187619) (lf 5973286937) (lf 3309867)) (node (lf 10537361549) (lf 16980074669) (lf 6778806307) (lf 12483354682)) (node (lf 11476983971) (lf 12953526433) (lf 13429788191944845590604) (lf 13892911144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237642784ef10a1 0x237e27784fd0f85 0x238645f84f31139 0x238e27784f91135) (w 0x14e42af48e191c2 0x14742b248e58a2e 0x14fc27248e78972 0x18642d748e9823e)) (q (w 0x13c427348eb849a 0x8ac00a48ed8236 0x23c6321832891df 0x23ba479c2490b5e) (w 0x74c05a48ef8436 0x1d8438148f583c2 0x1aa435347038d7a 0x193432f48f7801a))) (q (q (w 0x23ee294866891f3 0x11dc34e875f0e51 0x2a41f148fd801a 0xf641cb48ff814e) (w 0xbec1884901879e 0x241617e830e9207 0x3434ec69f0d39 0x1a6c3b186be8d3f)) (q (w 0xc42483c00d0146 0x71c1f6490985fa 0x2436106830e9217 0x1b1a487c51f0abd) (w 0x1c8c363c0a30d52 0x244e28986649223 0x24562d786430659 0x18c35e87610d55)))) (q (q (q (w 0x80c2ce49178146 0x246e0f380b49233 0x5248ec105063d 0x17bc32f491f843a) (w 0x248e27b889a9243 0x52492c1a907d9 0x16ba493c223046e 0x6e41f949298492)) (q (w 0x24b629e855e9257 0x16f2497c53d09c9 0x134c2d049318b92 0x24d621380149267) (w 0x168249bc2e307e1 0x135c2d04939884e 0xcf40d181289277 0x1d8c393493d8672))) (q (q (w 0x24fe05184770d7e 0x1b424a0c3b70ce9 0x16a433946d18ec2 0xd441a987f69287) (w 0x4142828158928b 0x141c0f4815a928f 0x252e08284dc9293 0x253643e81e91191)) (q (w 0x107c4a7c5cd0b35 0x254e343887a92a3 0x524aac77f0029 0x107c2cd49578f06) (w 0x256e20f859e92b3 0x8a42cf495d8b9a 0x1bea4afc41f0b9a 0x1dcc00a46fb8ec6))))) (q (q (q (q (w 0x258e3bb801492c3 0x56a4b2c225063d 0x1d8c36d49678a0a 0x25a60f481548db7) (w 0x17bc4b5c41f0b41 0x25be17780b492db 0x25c6177825b0521 0xcf24b9c3cb066d)) (q (w 0x25de00a897584ae 0xb1c0cdc19b0169 0x25e612b8336858f 0x19fa4b9c25b12e5) (w 0x15ec2ca497b879e 0x25fe17d831292fb 0xcea4c0c2570511 0x19343304983879e))) (q (q (w 0x261e477831e930b 0x1c824c4c353020a 0x97414747218eb2 0x126424b86689317) (w 0x12661f0833a892f 0x15bc2bc819d03d9 0x263e304859c931b 0x2d24c8c21d051d)) (q (w 0xf1c19d499384b6 0xa440fd8292932b 0xf441e980b4932f 0x266e27788789333) (w 0x2676288850d0ac1 0x8024cfc4c50af1 0xd8c11f89a1852a 0x107c26e49a38652)))) (q (q (q (w 0x269e07f8154934b 0xf5419b49a98a0a 0xf6419d49ab84b6 0x26be29e8674935b) (w 0x1b6423b86a90e5d 0x26c60ef81548d53 0x220a4d9c4ef10c9 0xf7405a49b5876e)) (q (w 0x8b418f43db87b6 0x1814306847e87bb 0x26e62a68680936f 0xfca4ddc5ef0cd1) (w 0x1c9c23b49bd817e 0x26fe1cf833a8e4f 0x166a4e0c2550401 0x263a4e1c41f0bde))) (q (q (w 0x185c31b498f8452 0x271e3208660938b 0xcaa4e4c61d0ce1 0x190433a49cb876e) (w 0x273e3298362939b 0x11124e8c57b0b5d 0xfc24e9c4490182 0xc524eac0bf017a)) (q (w 0x191c32f431585fa 0x10e42e5843493af 0x276e3b1869a93b3 0x19da4eec57b0b25) (w 0x11da4efc6170a7a 0x19fa34cc6990e4a 0x1084231472587a2 0x8742ce49e180da)))))) (q (q (q (q (q (w 0x279620f845c93c7 0xc3a4f3c3ad07d5 0x49c05a49e98406 0x8bc213859e93d7) (w 0x27be2e3895a93db 0x3dc34b87610d91 0x17dc32f49f1801a 0x1b0c3ac870e93e7)) (q (w 0x27de05183c513eb 0x79417b8355080d 0x8e4008823c93f3 0x8f612482728473) (w 0x27ee2c9863f0cbd 0x27f602080430659 0x231a4ffc5c90515 0x9241944a018236))) (q (q (w 0x281625d844a9407 0x278a48dc1d71235 0x108c2cf49e38b92 0x17427f813a940f) (w 0x282e0cf816a9413 0x1a8e23b86a30e55 0x10942d0472b8e7a 0x283e12b8338941b)) (q (w 0x16720a2c1450511 0x17409f4a118b92 0xce250ac1bb1427 0xb8c1f94a17873e) (w 0x286e0dc83ec9433 0x159250ec72908ed 0x126c2d04a1f8976 0x288e0e083f29443)))) (q (q (q (w 0xaa2512c25d0671 0x6840b542c5858a 0x28a62bd85ac944f 0x1afc0514a2b885a) (w 0x285627d8a148d7f 0x159227dc4fb143d 0x1c0c0514a2d8376 0x17dc2c8470385d2)) (q (w 0xbd417680b4945f 0xbd621685b085db 0x24f2518c11b0655 0x8fc13a493d84ae) (w 0x28d62f785a09467 0x241a51bc23f0679 0xc3a51cc1170226 0x160c47e4a3b85f6))) (q (q (w 0x80c1444a3d8b02 0x29062fb8664947f 0xce2521c39f0681 0x19344f94a4584b6) (w 0xcec168819a948f 0x12f4225419b867a 0x14ac28084dc9493 0x233c27788c69497)) (q (w 0x293e27b88c6949b 0xcb2528c3a11461 0x83413b4a5385f6 0x1cbe397847694ab) (w 0x193452bc51f0cc1 0x296e28484dc94b3 0x25ca52ec2e31445 0x1d7c35749738692))))) (q (q (q (q (w 0x297e08884e68d5f 0x1c62530c11b0275 0x1a5c00647198ebe 0x191c33a4a638ec2) (w 0x299e29c84e294cb 0xa42534c9c70621 0xa6c100407580ea 0xa9e2f582a694d7)) (q (w 0x1982536c77f0169 0x12ec31e4a6f8c8e 0x29ce03880d894e3 0x29d61ef83e10169) (w 0x2d24b7c2f712dd 0x139253bc3cd0796 0x49c4c94a798222 0x170a4c9c33b0672))) (q (q (w 0x24322e1c4b1095a 0x14f44324a7b85f6 0x280a53ec86710de 0x8344104a7f85f6) (w 0x8fc101828c9503 0x2a1627085b09507 0x1b0a543c32709cd 0x27d405146c38eb2)) (q (w 0xb94544c3c313eb 0x1d8c3744a8b85ba 0x2a3610a86f10dd3 0x2a3e02480471291) (w 0x15de25784ab0aed 0x19fa4dcc68b1371 0x1d843714a918c46 0x28c0e58a938d7a)))) (q (q (q (w 0x2a5e30885c4952b 0x28a54cc0e702a9 0x150c49f4a939526 0x282c0aa4a9b8a8a) (w 0x2a7e1e48682953b 0x198a550c5e70cfd 0x1dc0ae46638c8e 0x29b64318a6c9547)) (q (w 0x2a96024804b066d 0x5c34f4aa7816a 0x12402583409553 0x3434e86dc9557) (w 0xa74100469d82c6 0x1a9c3898750955b 0xcb2353c00d0b0a 0x1b9a557c111047e))) (q (q (w 0x3410a86970ec2 0x2ac632185928d2f 0x1a12163c0d3058d 0x18442d74ab38a6e) (w 0x1ca43af874c956b 0x22b2394c4770b0a 0x19c1444ab78ae2 0x1a6e34d800c9573)) (q (w 0xf0255dc11b0659 0x65c17289f593ea 0x18e416e86710c72 0x82c34f4abd8ce6) (w 0x1a1255fc30105fe 0x276c3694ac18c22 0x1b0c05149db801a 0x2b0e08d84e48d87))))))) (q (q (q (q (q (q (w 0xf3c562c68b080d 0x2b2630b89d0958f 0x2ada565c4c70169 0xa9a55bc4af0956) (w 0x12bc2a742a7859e 0x154625785508a9f 0x18aa316c4b10c59 0x12c132462b8962)) (q (w 0x18a6258862884cb 0x4aa133c04b04cd 0x124094412b8092 0x132625584c88253) (w 0x132a266c4ab0999 0x11c03e44cb8956 0x1e6023807880fb 0x1a1203dc04700f5))) (q (q (w 0x1040914acd87b2 0x49602081248247 0x10ba261c4a30985 0x114218442f808a) (w 0x10ce02284328863 0x18202fc03f00bd 0xfc0314061807e 0x1056204841480c7)) (q (w 0x152220cc4090831 0x129c2a34549894e 0x152e253854a8a8f 0x105a310c4a90c41) (w 0x10342c244178812 0x94602182508b0b 0x93a090c0410241 0x10c129424f8086)))) (q (q (q (w 0x25c61a4897084a7 0x27824e5c3031395 0xfc48b49e18a0a 0x28f62068a3c922f) (w 0x264a51cc0411471 0xb8c5454993869a 0x26e61e489b89517 0x32350c6a10019)) (q (w 0x1b04051400d8d4a 0x1af635e80a28d4b 0x11da051c6c50145 0x1d2c2c244778e5a) (w 0x1b163a885848d83 0x1612396c74d0b09 0x1d8437c45858e9e 0x1c263b087088df3))) (q (q (w 0x1b0235ec7610d79 0x1d8c35b46c18ec2 0x1c5e3b187168d6f 0x1d4a39dc7630e75) (w 0x1d8c34d474b8ec6 0x1c9e3b187268d37 0x1b2a38fc75f0e3d 0x1d7c36a46cb8ebe)) (q (w 0x1bae3af86ea8dab 0x1cb2379c75f0de5 0x1d64350472d8ebe 0x1ac63a386b08d43) (w 0x28a006c7470019 0x1d1c23b40a38e8e 0x1ace38986b288ef 0x1b3a35dc7130d75))))) (q (q (q (q (w 0x1c4c36c46cf8e26 0x1b8638986e08db3 0x1bda377c7130ddd 0x1c4c38046f78e26) (w 0x1c1e38987068e03 0x10ba388c7130e21 0x102c218442f8816 0x10ce20584328863)) (q (w 0x10c2217c4a5085d 0x12942194431894a 0x1c4e3c980148867 0x10d221bc4ad086d) (w 0x12b421c4435895a 0x1d1e3c380148873 0x523a6c04d0029 0x1e4400a474f807a))) (q (q (w 0x1d4e3c9847e8ea3 0x523acc4ad13b1 0x1dbc00a475f8f16 0x1d8e3d580148ec3) (w 0x523c9c79f0029 0x1e8c00a476b8ed6 0x2b3e3cb801493b3 0x52568c77b0029)) (q (w 0x1e9c00a4ad38ece 0x2b5e3cd801495ab 0x85256cc4f9143d 0x1a7c3738a1d0bfa) (w 0xbec1944adb94c6 0x2b7e17d832a95bb 0x2b863e7820d0fcd 0x2872571c12b02a5)))) (q (q (q (w 0x197c28c85210c92 0x19c06c4ae58cca 0xbfc180869e95cf 0x2bae1ec836c95d3) (w 0x2bb627e84f90f79 0x2bbe27984ff0f85 0x248e57789230f79 0x2bbe3e684ff1149)) (q (w 0x237c45f84f70f89 0x2b4c27b8ace95e3 0x86412b820095e7 0xbac5534af58536) (w 0x44454c4aa785e6 0x2a6617d8adf0622 0x2bde3a38751120d 0x55a57cc6230bd9))) (q (q (w 0xcb408881550506 0x17cc49f4283847e 0x1e644834afb85be 0x82457ec88d1156) (w 0x67c0954aff9192 0x147c0e081789603 0x2c1631185ba9607 0x2c1e18182450651)) (q (w 0x21e2584c2411471 0xecc5834b0b8236 0x2c363a28546960f 0xa5a584c2451611) (w 0x178c587c00d0dfe 0x2c4e25c893e9623 0x24fa58ac05d04ed 0x16c258bc53b0a82)))))) (q (q (q (q (q (w 0x1c7c2184b198af6 0x185c3394b1b8d4a 0x2c7e30a8726963b 0x2c8625e84b5162d) (w 0x26ba591c6531639 0x6e43f24b258ca6 0x68c0944b27838e 0x18a2594c339067a)) (q (w 0x20d423f4b2b8bce 0x194c1d389ae965b 0xebc1d886a4965f 0x10401f813a9663) (w 0x2cd643b847e9667 0x286a59bc16b0305 0x171c2cd4b39874e 0xeec33a4b3b883a))) (q (q (w 0x17c42be8592967b 0x2d0630b8670967f 0x2d0e118821f15a9 0x19d25a2c3a71645) (w 0x17e450e4b47874e 0x2a5e11f8a969693 0x19ca5a5c7ff08fd 0x2d3632983b90c36)) (q (w 0x18f431c84b9163d 0x194c2a08b3c963f 0x2d462068644969f 0x2d4e25484a70ce1) (w 0x19d20e7ca93039d 0x2cf25aac1890316 0x49259ec653032a 0x70c1f84b5793b6)))) (q (q (q (w 0x2cf409c4b5985c2 0xfaa5adc65316aa 0xfb25aec2db0746 0x207a5afc1b1074a) (w 0x21d25b0c8c90466 0x158a5b1c8bb0d12 0x18e25b2c4a3094e 0xafc16182710b1e)) (q (w 0xe4c3e8458f85ba 0x254c4414b678722 0x1a2434688ce92a7 0xe1c1c987d896d3) (w 0x10401f813c96d7 0x2dbe2c185b096db 0x2dc65a88303108d 0x9d25b9c05d04e5))) (q (q (w 0xfb25bac271003a 0xbf41b24b778382 0x2c7c26086be96f3 0x6fc2b24b1f8c7a) (w 0x15c0e1813e96f7 0x2dfe0dc813896fb 0x6cc5c0c1930271 0x81e10385929707)) (q (w 0x4fa5c2c2e31025 0xfaa5c3c057036e 0x2e2e1d38b8985c6 0xce25c6c8b908fd) (w 0x1d543104b8f879e 0x2e4e1da832a9723 0x9d25cac48d0c79 0x7cc13a4b9784a6))))) (q (q (q (q (w 0x6c41f64b9984ee 0x2e76044803a9737 0x24fa5cfc1c30d49 0x2e86457888f0f3a) (w 0x20643b88815127d 0x81e2bf82069747 0x2e9625184a90c6d 0x15725d3c9fd0ef1)) (q (w 0x25825d4c4a3094e 0x2eb61198bab8446 0x17ec32e4baf846e 0xe141c187d09763) (w 0x1cae39585229767 0x11225dac1f70c89 0x45c09e4bb780ba 0xe3c40f4bb98366))) (q (q (w 0xb840e183f29777 0x1e64446893e977b 0x1ea444a893e977f 0x2f0e1db86729783) (w 0x1a6a5e2c3031405 0x2f2635f8bc7840a 0x1afa5e5c2c3127d 0xebc1f546fb8df6)) (q (w 0x1f6c49f4bcd85b6 0x15fc34f4bcf8ed2 0x45c5c94bd1943a 0x15f42c84b938606) (w 0x2f56310863a97a7 0x9ca0c2c18506c9 0x15fc3224bd7842e 0x6141f643098612)))) (q (q (q (w 0x6542af4185874a 0x22ac5df4bd9830e 0xed41d986a4977f 0x177e2ef864497b7) (w 0x2eaa5eec2e31255 0xe244064bab846e 0x1b843974bdf8fa6 0xd8c1b285dd02c6)) (q (w 0x2f8e169826497c3 0x9d25f2c53d0ce1 0xe143eb4be78492 0xc14183869a97d3) (w 0x46408a890697d7 0x2fb61528200822b 0x27aa5f7c3470679 0x29dc19c833b04c6))) (q (q (w 0x190433942638696 0x2fc6078831093d7 0x2fce02880ef027d 0x15cc2bc854d1595) (w 0x91c488842e9597 0x2872488c5af0b5a 0x285a5fac42f0e3e 0x82c5e44bf7847e)) (q (w 0xbec1d6832a9793 0x2fee108831297f3 0x1a6c5fec71d085d 0x64c36b812297ff) (w 0x300619683290d42 0xeac601c1b507d9 0xdb41b98168980b 0x210c3268856980f)))))))) (q (q (q (q (q (q (q (w 0x5e4010807e9813 0x52605c51102f6 0x4e2606c221046a 0xd1449e4c0f8376) (w 0x304e110859c9823 0x255260ac42d10c9 0xb8c4f34c178206 0x306e243893e9833)) (q (w 0x13d460ec42d09cd 0x71c1f94c1f8236 0x308e101831e9843 0x153a612c4bb0c75) (w 0x309e33e867f034e 0x2852614c1c10ac1 0x13c42724a1581e2 0x13045894c2b8236))) (q (q (w 0x30b632886709627 0x24fa617c2d90511 0x7241f94c318ca2 0x30d62098ae89867) (w 0xfc25a4c5f11691 0xca261bc3af05be 0x97442183ad139a 0x193c6184c39847e)) (q (w 0x30ee21685b29863 0x2c7c589848f0ab9 0x186c30a8651127e 0x19dc4d781b50392) (w 0x18fc2d64c3d87e2 0x12ec2b14c3f963a 0x310e13083409883 0x3116110823512a9)))) (q (q (q (w 0x311e29e853f13ed 0x1972624c02513e1 0x191c4f94c4b8c7e 0x28ae30b8a2a989b) (w 0x313e0828233063d 0x112a514c6171451 0x36c0904c51885a 0x315630c863a98a7)) (q (w 0x315e02d84bf18a1 0x16ca622cc451021 0xb541f24c59847e 0x6ec4874c5b8cf2) (w 0x271625d89c498bb 0x2afe18b8abf0621 0x317e30d8615127d 0x197a630c6471681))) (q (q (w 0x2bec49f8c638c92 0x17cc6314c6585be 0xebc1d8893e98c7 0x31a62a18b4098cf) (w 0x137410180e7062d 0x9c2635c41f13de 0x35422f4c6d841a 0x31c6574864498df)) (q (w 0xc3a639c5f51439 0x3ac1884ab19562 0x1afc352869b15d2 0xc3c0798ae898eb) (w 0xbfc1874c77862e 0x31ee31f859098f3 0x31f629f8539127d 0x24fa619c2e11865))))) (q (q (q (q (w 0xfcc60283a90392 0x155c5324c7f87d6 0xca4135830e9903 0x123c28a8a1c9907) (w 0x1992642c6610cbe 0x1982643c51b0bf6 0x322e28a8c898c96 0x3236207851309b9)) (q (w 0x1992647c5fb127d 0x3fc26e4c918a2a 0xbec64183ea9927 0x3256320865e9907) (w 0xcb264bcc150b61 0x2fac35f4c9997d6 0x91412089069937 0x327e0e2813c993b))) (q (q (w 0x328628a851b0e4d 0x13a2651c7410a91 0x17ec57d4ca5885a 0x24fa653c2e715f7) (w 0x7cc34f4ca98c3a 0x192c57d4cab943a 0x319257dc6610cca 0xeac57d85150a36)) (q (w 0x32b60f9830e95f7 0x1912657c1270931 0x10b42714cb18b16 0x30405e85629967) (w 0x31ee63d865e996b 0x18f265bc01f0831 0x1a6a65cc0bf0182 0x84465dc31101da)))) (q (q (q (w 0x16442cb864303ee 0x82434f4cbd8c6a 0x103c65e86be997f 0x190c2ca4cbd818e) (w 0x13944324cc1861e 0x33160c981971987 0x218465e81ad07da 0x1a7a65ec77d10ba)) (q (w 0x15fc18880ed01ea 0x3b41884cc78c86 0x8445748cba9993 0xb7c65e4cbb8412) (w 0xc3c2c58c7a997b 0x13cc4324c7b8c86 0x197c2c48c7a9997 0xb0c31045898c7e))) (q (q (w 0x32f41f586391662 0x140c26e886509e6 0x12ec25f88670a52 0x1d5c2be857b10c2) (w 0x331c187858b01ce 0x3c43db885d0efa 0x162443686430622 0x11fc12c8aac897f)) (q (w 0x1084431877f002a 0x172c03b84670836 0x204425f885f0a0a 0x80c10687b70fea) (w 0x190c188830f01e2 0x12fe259857b10d6 0xa3443285451871 0xb6417386a50c42)))))) (q (q (q (q (q (w 0x18dc31e8077056e 0x8342c587b70fea 0xc3c3ab80f10406 0x21744308cc70622) (w 0x21ac2be86430efa 0x24322c4c4bf0af6 0x172c3fa8c398c86 0x16262bd886b0b12)) (q (w 0x113422384f30865 0x17c0de89bc98f7 0x1a6c38e86ad18f6 0x3b407880f50b1a) (w 0x217c61c8311061e 0x15ec2bf84bf0b12 0x12fe3be885d0c86 0x15fe12e834d0671))) (q (q (w 0x19a22c4c2fb1086 0x164443785ef0d0e 0x137434f840f1662 0x162418880e701da) (w 0xfac1cf85030a52 0xfcc0dc81bd0f6e 0x12fc3be885d10c2 0x8343fa82110412)) (q (w 0x2b6a2c6ca2310ce 0x2b940ba85f51912 0x2184076869f07e6 0x844104877d10ba) (w 0x16243db4c7b841a 0xfcc188839f0372 0x16344368c7b07d6 0x1a922c6c20d0fea)))) (q (q (q (w 0x6b40de8a6d055e 0xa241f6812700e2 0x16241a6839f067a 0x210c12e877d10c2) (w 0x444521458985f6 0x6e427f813907da 0x210c12e85890f6e 0x217418882fb15d2)) (q (w 0xb9c35245898efa 0x15fc42183ab1487 0xe7c3db877d10c2 0x15fe43587f5056a) (w 0x6b40de82df0d7d 0x1a7c34d857f07da 0xb642c480ed01e2 0x2174430886b0b1a))) (q (q (w 0x824101885f0efa 0x15fe10687f50422 0x162615b82b30b5d 0x1a7c2c6cae91991) (w 0x6b40de85890d4a 0x18c42c84c7b87da 0x5f42868166997b 0x2540de80bb02ee)) (q (w 0x5f42868a1c8177 0x1fc0d6861302ee 0x32f420880bb0d7e 0x1b7437a824f0b5e) (w 0x2ba4006869b0d72 0x83418882fb0602 0x5de2c482110412 0x31ec1d5824f192d))))) (q (q (q (q (w 0x1df442e88610d7e 0x16241088209041a 0x305422546b9897e 0x1bd435c80c7017e) (w 0x5dc076800d0d36 0x12fc3be885d10c2 0x5de66582110412 0x6b40de83a90d49)) (q (w 0x1a7a35cc3f307d6 0x325e1888c1581da 0x1a9235cc2fb0d72 0xb0c1278cbd8de6) (w 0x219421685ad0b62 0xfac0d681bd0d72 0x1df442e886107e6 0x824108857f02ee))) (q (q (w 0x5de42f84bf041a 0x144c29489c710d9 0x1edc2bfc50309ba 0x165407380f1081e) (w 0x288c433830f062e 0x1a9235cc177097e 0x15942af80c7032e 0x2cfc50e4cc7856a)) (q (w 0x7041f68cc70a2e 0x2174430857f10ce 0x104434f87b70efa 0x39c07880f5081e) (w 0xc5c2ca82ff0602 0x12fc3be885d061e 0x332c35c817710be 0x123420a417790be)))) (q (q (q (w 0x298c38a85950b26 0xc5c17f830101ea 0x12fc3be885d061e 0x5622bfc1770876) (w 0x56a0ccc15d0332 0x27da35cc34d024e 0x1a1c47d4ccb817e 0x4fc05f8c74999b)) (q (w 0x70407884fd1706 0x325c3524ccf856a 0xfb415a82fb180a 0x158a64bc1c107e6) (w 0x185c31989f7032e 0xd34144823f0b5e 0x21841738c971086 0xfb415a877d10ba))) (q (q (w 0x1dc0e083f305b2 0xfcc66787b71366 0x217443081c107da 0x80c0bb84bf0efa) (w 0x8343fa82110412 0xb9c1f949b38afe 0x1a94667c1bd192f 0xea418880ed0d3e)) (q (w 0x217443082fb0756 0x305c0ae4cd18efa 0x1dfc12d82571236 0x1ae260bc34d10c6) (w 0xa241758aa71236 0x3344421834d182e 0x1404431877f073e 0x31ec1f5477f80ee))))))) (q (q (q (q (q (q (w 0x31d40c98136982f 0x1b7435680bb00c6 0xc0457485890d36 0x3c40dc831107e6) (w 0x219c60b877f0f6e 0x1df442e88611366 0x80c0bb843b097e 0x8343fa82110412)) (q (w 0x4da05dc57f1022 0xd041468111009e 0x80c17d884304ba 0xe7c07881770b96) (w 0x6e41f683f305b2 0x8343fa80bb10d6 0xa3607883110afe 0x2a6225fc34d1315))) (q (q (w 0x2044282877f124a 0x1edc03b84bf1086 0x21ac0bb85cb051a 0x80c10687f50176) (w 0x1b762bf82090422 0xfb41f983a91485 0x210c3be8861180a 0x1b7443381c1097e)) (q (w 0xbec18880ed0d3e 0x1edc03b84bf1086 0x2ec43585cb051a 0x83410482110fea) (w 0x1df442e857f0406 0x189c39240bb82ee 0x298c38a841482ef 0x216c1c58810851b)))) (q (q (q (w 0x14ec2ae40bb8176 0x13dc432457f8a2e 0x14642908c728c4f 0x271c34f86dd8cbe) (w 0x3b407a864105fe 0x1b72392c317061e 0x1b7632089c715d2 0x28743bfc5191911)) (q (w 0x1a7c57285fd0bea 0x84436e831101da 0x21b436ec7250412 0x1df442e88610176) (w 0x262e0788a688177 0x147c52049b38a3e 0xcfe093833e9487 0xbdc1778a77016a))) (q (q (w 0x193c3224a9986aa 0x2f462be8bd0982f 0xa22639c4bb0ab9 0x305c50e4c7b847e) (w 0x145c29d855e982f 0x19242fa865e99a3 0xc7c1c1835a99a7 0x1ecc60f883086b7)) (q (w 0x288266ac829106e 0xeb433a449f893e 0x16b431f86709443 0x5266bc42d0a7a) (w 0x1f8423f4cd98072 0x33761ec839a99b7 0x8bc10e874d0b81 0x33863238a5699bf))))) (q (q (q (q (w 0x33e14580cf051d 0x56a21bc5b9086d 0x56a2dcc1570052 0x98419e4ce380f6) (w 0x3cc029813e99cb 0x3fc28284dc99cf 0x33ae0cf812899d3 0xd8c0fa82b1120d)) (q (w 0x1792676c1c907d2 0x1a022f2cb130c66 0x2d44cc8407033a 0x12c4257867c833b) (w 0x33c62a0867499df 0x1d8a591c3b71645 0x256a679c21b0456 0x191c58e4cf5845a))) (q (q (w 0x33e624a84cc99ef 0x33ee037822f0525 0x33f61d7861f0ce5 0x33fe037842308c1) (w 0xbcc03382270525 0x340e2f7859c9a03 0x341612d83df0671 0xbe614580cf05f1)) (q (w 0x283a683c10d0029 0x12c19e4d09873e 0x80c6174d0b8092 0x34360868ad2985f) (w 0x4a2687c42d0f85 0x204a688c681034a 0xf6433f4d13872a 0x345e32386709a2b)))) (q (q (q (w 0x68e19e81a30671 0x23f268cc53d09c5 0x321268dc4110826 0x15ec17a4d1d99a6) (w 0x348625e85629a3f 0x348e25e81c90ac9 0x277a692c61719ad 0xce24efc9d117ee)) (q (w 0xce21eac25b07aa 0x1e41474bf7878e 0x13421a4d27819e 0x34a66928800886b) (w 0x19a2695c5c90b81 0x14ec5fa4d2d87f6 0x89c55c4bf58a7a 0x34be12e8d2a9573))) (q (q (w 0x108c67f8cf90b45 0x67c6034cf98b9a 0x1244265419f86da 0x179631a85e49a63) (w 0x1652699c8bd08fd 0x56a69ac4130422 0x34de05380710256 0x2f1269cc5ef0cc9)) (q (w 0xb844834bc58742 0x34ee07a80ed040a 0xc4418780f5178d 0x34f625d8444978f) (w 0x303a69fc3a107d9 0x1ea6a0c11b09e2 0x6640954d43819a 0x351e115831e9a8b)))))) (q (q (q (q (q (w 0x14464d4d498202 0x7fc1334c9b80ae 0xe8c0e486a49a97 0x10e26a6c3eb07e6) (w 0x1343ac4439809a 0x10de02584368eb3 0x11fa6a7c86308fd 0x2da44a94d519036)) (q (w 0x2da65d98bde92a7 0x33fa5efc5cd19f5 0xbcc55c4cfb8b9a 0x33fe17e8bf09573) (w 0x33d26a9c2dd18a9 0x4c49e4cf58b9a 0x337e2e48cde927b 0x2f3a0cdcd0b0335))) (q (q (w 0x22ec5e04bcf8fbe 0x31a63288c689783 0x2fd2146c4090519 0x8bc67c4bf5894e) (w 0x2c5e2538b1699f3 0x2e0a3a7c74f15ed 0x15dc5654af789fa 0x2a6e2538a9a9597)) (q (w 0x327208ac0410229 0x129c63e4b838086 0x2c4e2518b1298fb 0x311a62fc4a918bd) (w 0x129c5904c47894e 0x32762048d1a9643 0x331a64dc03f1935 0x33bc0ce4cc796ca)))) (q (q (q (w 0x179625185e4833b 0x2af2632c2e718c9 0x14f461e4abd96a6 0x30460098c10987b) (w 0x327a5fac40b17e9 0x8645354c9f80ae 0x33be4e68a0294d7 0xcea549ca930399)) (q (w 0x81434f4d1b8696 0xb341f24d558416 0x355e0d183390402 0x35662fe851b0cc9) (w 0x356e36186d70249 0x4f26aec20d15b5 0xb0c3384d5f80ae 0x14343954d618cea))) (q (q (w 0x13726b1c48f0bba 0x1bc41294d658922 0x18bc2ae4d678d36 0x35a6328853b0ce2) (w 0x35ae17282dd162d 0x2cc46b6c0f515d1 0xfb418b830f05c2 0x11ec29a4d6f87e6)) (q (w 0x35c61db83288a6b 0x11fa524c05b1491 0xbec5184d738c16 0x35ce3018d729aeb) (w 0x200a6bbc647135d 0x182c5064d7985c6 0xb8c3f84a0d8442 0x35f61cf83ea9af7))))) (q (q (q (q (w 0x198a6bfc25914d5 0x1ccc2614d818bee 0x276c6294d838d36 0x3616088813893b7) (w 0x20f26c3c13304e9 0x18da6c4c8d1041a 0xf5405a4d8b8976 0x39c4814d8d8346)) (q (w 0x35c61818d709b1f 0x3646456851f19b5 0x364e18381130659 0x2a7e25784b1153d) (w 0x19926cac10d0e25 0x12c43424d978a3e 0xe7c3424d99895e 0x36766be83389b37))) (q (q (w 0x367e17d83ad0651 0xcb26cac2571b29 0xf3c3414da181b6 0x353c56688bc9b47) (w 0x11e4258864d0c8e 0x1c4a6d2c47d095e 0x305450e4da78402 0x194c17e8644982b)) (q (w 0x15de0f485769b53 0x15da6d5c5ef13ad 0x368a2bbc7c10a06 0x17126d1c4af0962) (w 0x3cc18b4dad847e 0x36c669a89f09b5f 0x366a6d9c249065d 0x22f46dac4af0962)))) (q (q (q (w 0x35f616c8d7c9b6f 0x2dda6dcc5d90c89 0x28c44544dbb8742 0x36fe1a68a0e9b7b) (w 0xc7a6e0c24704e9 0x7fc1324dc3868e 0x37160fd8b2884cb 0x28726e3c51314dd)) (q (w 0x37263bf80ed1aaa 0x94a6e5c3030651 0xdfc40d4cbd997a 0x11e41d38d4f1b9b) (w 0x35b418b4dcf88fa 0x36646e788bc9adb 0x373e45c8b89073e 0x8346e8cc390b25))) (q (q (w 0x37560df85629ba7 0x375e45c838b1035 0x2c3a6e7cdcf10ee 0x22f26ecc0f303ea) (w 0xaec5874ddb8d0a 0x12c41e486848577 0x11f423c8d4f095e 0x17ec29086649bbb)) (q (w 0x37861c1881a9bbf 0xc3a6f1c65f1b9d 0x17ec2f989091b92 0x218c66d82fd1bc6) (w 0x11f423c83710712 0x373c444878f0942 0x1dfc60a4dc99036 0x373c444878f0942))))))))) (q (q (q (q (q (q (q (q (w 0x37846e48834982b 0x376a6e4cdcf1b4a 0x12c45c48b8b073e 0x376e6e48877095e) (w 0x144c2ba837d1b21 0x1a441f986610352 0x206c6ed8d4f159a 0x12ac25784790962)) (q (w 0x373c6d2865908fa 0x36466e4887705c6 0x218c60a85211309 0x206c1c4837119b6) (w 0x240c187820b040a 0x11f423c82fb18c6 0x30566e78d91109a 0x305660a8de11069))) (q (q (w 0xb8c5c489e71b6d 0x36444268c1510ee 0x36466da83ea982b 0x61c483c1f3120d) (w 0xfb456f8add01b6 0x8c444878f0942 0xb9c51d89031b6a 0x2b344268d9105be)) (q (w 0x15d26c8c4b1095e 0x12ac25786911b8e 0x170a2bac8bd0cb2 0x313445845c38b92) (w 0x12b412e8d2b1b6b 0x22c26dbcc150ffe 0x2b742fb823f0b86 0x22d46db884d13ae)))) (q (q (q (w 0x191c60a87ff163a 0x170e41a8d91117a 0x72449f851514dd 0x12840d48575115a) (w 0x22f41f388890f1e 0x372628a8ca68aeb 0xfcc330850b194d 0x22243c784a11682)) (q (w 0x17ec2f985750c8e 0x36dc45a89d7117a 0xec41d7884d117a 0x364445e85c3075a) (w 0x2d1445e4575906a 0x329a2e1c57510c6 0x12841b283eb0a1a 0x19340c288890f1e))) (q (q (w 0x20d42ba886305fa 0x12c432f86611b36 0x15d4431864d095e 0x2407b45c38b86) (w 0x16ea6c8c215106b 0x1ffc25684b10b92 0x36de45a8d9b982a 0x27cc45845c38b86)) (q (w 0x218c32685c31b9f 0x369432f45758aea 0x50414445c38bee 0x95c100833d0556) (w 0x40407e839b0e26 0x1ffc1a2822d063e 0x1e41444da5982a 0x1c4c1008cf50556))))) (q (q (q (q (w 0x1ffc1a2822d0156 0xf9c1cd810d182a 0x1ffc1a2822d063e 0xaa46d34079982a) (w 0x11f403c838f020e 0xd14116831f0166 0xf9c6d28c150ffe 0xd14116831f1b2a)) (q (w 0x170c4588c150ffe 0x1e632c857506be 0x353c055c3771035 0x15d423e847900f2) (w 0x2ae055857480f3 0x614330850d18c9 0x17ec059c36507d6 0xc0c1d081078cbe))) (q (q (w 0x128405588630c9a 0x1e442688890f1e 0x2ae60a87fe80f3 0x2134155c349066d) (w 0x44411f8327073e 0x10b460e85b3163a 0x1e443b80ab09e6 0x15ba23cc6170c8e)) (q (w 0x2f9445685011b8e 0x185c32384ab095e 0x373a23ec4791132 0x191c23e88b51b36) (w 0x86c00a447d9152 0x11e46db44a1863e 0x1a3c28088a91132 0x36d4335865908fa)))) (q (q (q (w 0x22d423c88a888fb 0x279223ccdb51b36 0x2ac25684ab0b9a 0x2ac23c88988157) (w 0x55a055cdb508fa 0xe7c6de44798256 0xc0c25784b10d06 0x2a7c4318da3109a)) (q (w 0x2ac45e807910ee 0x1e443b868b0aee 0x377223ec0ab117a 0x1e443b87e114b2) (w 0x11f445680ab117a 0x3ac07988f68157 0x21dc1c4881a88fb 0x375c03cc0ab00f2))) (q (q (w 0x12ae2608b7a8157 0x22f2256c1f506c1 0x325a257c3a71b32 0x30431d44b18392) (w 0x15d638f842e8adf 0x22b42818529156d 0x6a40dc81c10f82 0x15de03c88b907da)) (q (w 0x15dc3f083951035 0x1e445c80ab10ee 0x170e2168d3c8aef 0xe7c05584af10ed) (w 0x373445c40ab8aee 0x1e6055886300f2 0x139a055c3a107d5 0x46c60e44af8236)))))) (q (q (q (q (q (w 0x1c4e1d383ec8aef 0x1e3e2af84850ac5 0x26523e0c4230029 0x3c08747e18222) (w 0x34406b82908fff 0x213666f89fe9037 0x11fa431c07908fd 0x23d223fc0791542)) (q (w 0x1e405a487780f2 0x222603c891a816b 0x264a0cdc0790335 0x1e44cc489980f2) (w 0xf6e03c83da9153 0xb1a456c07914e9 0x1e453b42c780f2 0x22d603c8aa69163))) (q (q (w 0x98a176c07905d9 0x1e454c426380f2 0x22f603c8d729173 0x25ba47ac079136d) (w 0x1e46c6491b80f2 0x25be212886280f3 0x264e2b2850b0a95 0x16724ccc8ed0a95)) (q (w 0x2a043f749b7917a 0x18143068b4a93cb 0x14bc4314a758fde 0x19f41f0854e94ef) (w 0x228427a88c29533 0x2a9e0738310953f 0x2cd255bc52f1669 0xe7c19b4b4b8c0e)))) (q (q (q (w 0x305615a8c7496f7 0x4f26a7c1971881 0x71c50c4d738326 0x365610185a09b1b) (w 0x108426e4d998bde 0x368e21080149b37 0x3696212860b0b45 0x19a26d3c62312f5)) (q (w 0x36de2978db58c0e 0x218a6dec5131309 0x36dc47d8dcd8c02 0x149c280899e9b9f) (w 0x35966b285789baf 0x34ca6edc4330889 0x80c4824ddd8a5e 0x378e12d80b49bc3))) (q (q (w 0x3796300860710c5 0x18144314de792b2 0x37ae1ec83409bd3 0x23226f6c48b0889) (w 0x13c2244def93e6 0x37ce30085a09be3 0x16f26fac6230b89 0x30922dec5c50eb2)) (q (w 0x76c0ae4df785c6 0x37ee03980b49bf3 0x37e2676c1b519d9 0x1940ae407380e6) (w 0x37f62fb87e680cb 0x37fe11780810075 0x22624c8c2571321 0x1682700cd0b115a))))) (q (q (q (q (w 0x5c0304e038c12 0x381e2998c929c0b 0x3802704c6110b79 0xd3419e4e01869a) (w 0x383626b815c9c17 0x2d2707c0dd13e1 0xb7c1f54e1183b6 0x3ec5ce4e138752)) (q (w 0x38561cf83ec973b 0x7560f281d50169 0x109c70bc2350b41 0x97445c82909c33) (w 0x22e612e88b89c37 0x38761a6825d066d 0x32f270fc6030b41 0x1a1c6e74cbd8086))) (q (q (w 0x3886258893e9b9f 0x37dc63181b51795 0x2f2e50c8b890962 0x17a676c0dd19d9) (w 0x17a711c44913a6 0x76c0cd4e258d5e 0xe9c5bb415182a2 0x38a607d8ace9c4f)) (q (w 0x2fba715ca790679 0x4040a18ad704c2 0x1fd459788009c5b 0x207459788109c5f) (w 0xe541c088271c63 0x145428d8bca9c67 0x206471bca6f1c6b 0x209440b8771102a)))) (q (q (q (w 0x38862eb8e209c73 0x21b271dc5150a36 0x1c4a71ec8c5165e 0x1fd2640c3a71902) (w 0x21743be885f1796 0x2d4c28a851b1902 0x2f2e71e864714de 0x236c4378e351309)) (q (w 0x225445d880b114a 0x38e25e5cbcb0f52 0x209c1be87ef06fa 0x2f2e7198bcb06fa) (w 0x1f5a71aca5d0fa1 0x34ea71cc7e3165e 0xc3a69dca23074a 0x38d43f74d6d9ada))) (q (q (w 0xb8c3fa4e3586fe 0x38e40e0871307e6 0x2ddc5ae8d3a9c7f 0x1fb443789051212) (w 0x1ea444a88bb1016 0x34ee5e58e351c7e 0xfb41bf83a71055 0x21043e981c1101a)) (q (w 0x1faa69dcbcb1a76 0x1f6c3b487df1c6e 0x1f3a71aca5d0fba 0x38d471bc80919c2) (w 0xb6c52c89f69c6b 0x288c1f681971a46 0x236c0e0890f0a3e 0x22ec40588a50fda))))))) (q (q (q (q (q (q (w 0x34ec2758e350f52 0x222a5e5c3211796 0x2c6a69dc40b1a32 0x38c1884b1b894a) (w 0x300a071cc530242 0x14145e54e358762 0x103c2d088c89797 0x9dc2268203041a)) (q (w 0x2a4c170805b018a 0x191c4eb8b550bde 0x1e644558381119a 0x5b44678bcd113a) (w 0x38fc6bc83f29c7f 0x2a4a71fc803025a 0x39060c283eb0186 0xbf432983a70e26))) (q (q (w 0x4b40b68e3f10ce 0x200c5e687991156 0xc046644e3f919e 0x390e6aa8d6c9993) (w 0x39160d681bd0d49 0xfb4723c2e11661 0x390c724ce4507e6 0x2f3471f87e51992)) (q (w 0x22343cc88030a0a 0x2f2c41c88cf1156 0x5940724bcb89d6 0x16c6d6827481cb) (w 0x5240a841658186 0x139406d8d548293 0x19043728311061e 0x54604b8d610396)))) (q (q (q (w 0x5940e5c6111849 0x54454a41658186 0x5440c384e482a3 0x1e04438887502ca) (w 0xe0444041518a7a 0x14920b2c8830c8e 0x1b0c6b086470ca2 0x38c36986d70e76)) (q (w 0x216c0b289ae9b5b 0x13946d68b4f0326 0x157c3c78563097a 0x21e4439853d02a2) (w 0x4b40b68505086a 0x13ac3c088750642 0x21ec44187f7105a 0x1b4c62941519796))) (q (q (w 0x19041888bc709ca 0x6fc69041659992 0x5946b086a4978f 0x1392629ccc91c86) (w 0x193c4d78e3f8326 0x6bc668878f143a 0x21cc29e8bc718a6 0x3324721850510f2)) (q (w 0x1fdc43d81510fb2 0x21d443887811106 0xc840968bcb105a 0x2ae43b1415189d6) (w 0xa4416c8d9c9c97 0xd3412e80770b96 0x226c6d888c09b3b 0xbfc18089af0f2a))))) (q (q (q (q (w 0xc3c18b86410c86 0x34ec16c82890406 0xce40a5839f07d6 0xd34275812d067a) (w 0x9746ce84351a56 0x383e0118e0e9b63 0x1e44138a6b1c95 0x392e3d5834d04ba)) (q (w 0x15f41d186fb052d 0x15f6322836506d2 0xe5429f88db0c9a 0x209c06d80dd09ca) (w 0x2424011820913e2 0x392c43782fd120a 0x231c69588d50962 0x1ea444a88bb086a))) (q (q (w 0x13ac0968d9d1b62 0x1bee0b6815104ba 0x392e41b853d1c55 0x2102726c0fb12c5) (w 0x97427586fb1c96 0x21a237dc151069a 0x285c1f64e4b8176 0x36c4727c1c1142f)) (q (w 0x28fa6d8c25d069a 0x31f470e8b3f0296 0x12c416f82d9073e 0xfcc1f688e71882) (w 0x231c45288d50382 0x36c43d488950fda 0x13ac6ce84351a56 0x20c251fc34d04ba)))) (q (q (q (w 0x20dc29e85051882 0x28fc42087d30382 0x1bee0a884eb0df6 0x207c5358ab915ad) (w 0x1e6c1a6825d00f2 0x1c4c5a68e40947f 0x219c17e8653074e 0x544096816d147e)) (q (w 0x233c41c87991156 0x80c6b64a3f8df6 0xb6416f82891c8a 0x52c1cf83ed07d6) (w 0x1f941a6833d0672 0x22ac4468799147e 0x54412e86fb1072 0x28fe12e8e2a8df7))) (q (q (w 0x21ec535c8790a7a 0x5441a686fb1106 0xe3c718415189d6 0x5446cec3790df7) (w 0x38761c788269b63 0x5445dd81511b62 0x36c61c788129777 0x1f425ddc1511776)) (q (w 0x38e2715c3ed0382 0xdec7184e4196ee 0x147c3e84e518722 0x394e1bb882514de) (w 0x394c71c8ce11c79 0x394e5dd81511ca2 0x209a72ace150675 0x192460d4e578722)))))) (q (q (q (q (q (w 0x159429f82e105b6 0x243c1f986610cca 0x239472b88db0a3e 0x22ec44a87a909d6) (w 0x202c46387ed0382 0x306e5dd81511ca6 0x2b5a729c391103d 0xc7c40f821f0462)) (q (w 0x306c0a88e2d068e 0xdec592885a9837 0x29e41a3833b073e 0x13ac43c8e2d8a7a) (w 0x306c43d888302a2 0x6bc0df89f49cb3 0x14f46bb890f1ac2 0x22043238a5910f2))) (q (q (w 0x21d427583211cb2 0x220c5dd87d90f02 0x16f25ddcc1b10f6 0x50c6e14c1b85aa) (w 0x2eec477825d17de 0x5460a883471a16 0x2eee4b1890512a9 0x37ea61ec2e31879)) (q (w 0x1142744dfb808e 0x390c7234e598082 0x7046648a2307da 0x1e54453888b0fc6) (w 0x10b43ee4e47906e 0x30f272ec7e91cb7 0x397e69d8d19094a 0x2a4c1d380c307d5)))) (q (q (q (w 0xbf43898b5d030a 0x2f45494e618ca6 0x39961ca881e9cc7 0x33247218bcd1c91) (w 0x399e14c82009c93 0x1414734ccb310e5 0x21fc735c8790a7a 0x39be27581511cdb)) (q (w 0x32ca738c6d70241 0x23144518e738a7a 0x39de16185b29ceb 0x39e664286d501c5) (w 0xfac1f682e11525 0x2d540628a949cf7 0x2d566b0855f0aba 0x2f2c4418e6d10f5))) (q (q (w 0x352a5e5c15109d6 0x155c1f64d4b8596 0x1f8c1c7881c9cdb 0x39444628a6f0a3e) (w 0x292449f4e7d9796 0x10b430e851b0a2a 0x1f7c3ee8d1714de 0x39fe29e87eb0fd2)) (q (w 0x243c41283771c79 0x14146ce8e7f0382 0x34ec72c8bcd1c6a 0x394473e853d09d6) (w 0x38da6cecbcb02a2 0x2cbc3fa837b06f2 0x36745e58e379002 0x2d82728c8bf1b3b))))) (q (q (q (q (w 0x41418f889d1456 0x2f2c1a38e510a0a 0x36766ce81511196 0x21fc43d84eb1cd5) (w 0x311a6cec1511b3a 0x288c48783ed05b6 0x38743f681c114b2 0x10b45248e5711b6)) (q (w 0xc8428288c7114a 0x233c3d48bcb09d6 0x367446c880b1106 0x194c5a34bcb82a2) (w 0xcda6cec86b168f 0x38426f1caa51bc6 0x76c0a94e1183a2 0x10b42244e5180e2))) (q (q (w 0x11c03589769cd7 0x39cc4324977869a 0x6a43898e7d90be 0xd3407f897702a6) (w 0x20ac597883692ef 0x19d43298e7c9cff 0x13ac1c089769cfb 0x39cc56749779796)) (q (w 0x2d41eb89790ebe 0x26ac023806b00e2 0x24940a94e81869a 0x1392740c34d1d02) (w 0x26fc7404e8381c6 0x39cc41b4e81869a 0x18743974e739062 0x30c43638cd10ce2)))) (q (q (q (w 0x1e3c5b287950fc6 0x3a1e4e683109d0b 0x25e43af8cb3159d 0x39c0818e87073e) (w 0x13ac739834d1d02 0x12f46548cd69d0f 0x1e3c42f88650efa 0xe9c1d78b650ac6)) (q (w 0x2ddc71a81c119a2 0x25dc69d8e871c72 0x395225ecbcb09d6 0x36741c087e90382) (w 0x2f2c1a68151097a 0x1c4c67683ea897b 0xbf41d3865306ca 0xbf4188830f0046))) (q (q (w 0x222c1c08a7d12ef 0x14f425388370f2a 0x147451e4ca9897a 0xc4459080f50aca) (w 0x8fc2d786430b02 0xe7c1d7866f066e 0x1f8c0e08cc907da 0x20dc3ca888b1136)) (q (w 0x129c1a684eb1186 0x12f4654853d0a76 0x24fa25ecbcb02a2 0xebc0638c311392) (w 0x12f628284bc9393 0x2192590c6531985 0x19d41d3885f194a 0x25da590cd9d1642)))))))) (q (q (q (q (q (q (q (w 0x14f441b87951116 0x32965908a7d094e 0x38d41f683af1d09 0x226c3f181c1178e) (w 0x330e69d84e51953 0x330e66184e51185 0x16bc56785831551 0x80c144823f04ae)) (q (w 0x2aa644587951ada 0x14f466bc37f1039 0x13ac65283811986 0x54425e81110a0a) (w 0x33b61a6833a897b 0xf5c05a8a650f4d 0x39444d58ced073e 0x1aa272ac34d01fe))) (q (q (w 0x123c28a8b530c3a 0x29bc3238d1701c6 0x34ec71e8e3513ae 0x1aa65908d9d1cfe) (w 0x18742168c851145 0x19045f28b5309c6 0x1b5474080e70622 0x34ec71a8ca901c6)) (q (w 0x2c86190812d1ce6 0x2c8446b8ce10fd1 0x4b43548e551986 0xe7c67646a98642) (w 0x2314537855707da 0x54427586a90a7a 0x3482354c4bd1796 0x145430e893f0392)))) (q (q (q (w 0x345c67e8e350a36 0x1e5444d864714de 0x34ec27288a7118a 0x38d46b08e3a9643) (w 0x191c5378d1713ae 0x1e8445988d71a43 0xfca590cd3b1642 0x197c5378557194e)) (q (w 0x23143ca888b0c8e 0x129c29d85410a7a 0x141435481111642 0x12f60a884eb097a) (w 0x26ac67683d70169 0x1aa61a680ff1ca2 0x39440a981d10169 0x21e2590c06b01f6))) (q (q (w 0x21fc27585051cd2 0x21e26cec4bd02a2 0x12f625e8d9d0a7a 0x39d26cec101063d) (w 0xd341bd89bf14ca 0x38ee27584bd1796 0x217c434823f1a3d 0xe7c1d3833710ca)) (q (w 0x8b42758e3b1cfa 0x2f2c1a68105063e 0x14f45674e3b897a 0x89411588231c76) (w 0x544082831f0436 0x38ee25e8bcb069a 0x38ea72ac101159d 0xd344c34e3b8a0a))))) (q (q (q (q (w 0x86c1158ace9cd3 0x1240a18e689ce7 0x39bc25e8bcb1c76 0xd8c0fa8e0e8287) (w 0xbf448283651212 0x219c25ec653074e 0x2234096816d0d52 0x93a707c79b0f32)) (q (w 0x16c471dc69b0de2 0x190432182ff19fa 0x332418b830f01ea 0x19bc62c83369cd3) (w 0x7cc57e4e6f873e 0x9c51e85b10b12 0x13c22584490906 0xfac0d481bd02a6))) (q (q (w 0x15147348e6f07da 0x1f9466484e30a86 0xc8444e842d1c1e 0x2234455834d04d2) (w 0x141445f84eb0f32 0x95c61783ea9c1f 0x1f9456b8e6f1cd2 0x10b407f810309c6)) (q (w 0xd341348321113a 0x22fc2758799111a 0x232c2828e0f029e 0x13ac60e889c829f) (w 0x37fc67c4c2f917e 0x14146174cf98846 0x2f2c41c814f0222 0x50c43d81511196)))) (q (q (q (w 0x86c1158ad6829f 0x2f2c1a68105063e 0xa220a1c14f0286 0x3ec4ec414f84b6) (w 0x74470a8de2985f 0xd3472881530352 0xbac17980b49c1f 0x16c273ac2190512)) (q (w 0x28f44f88e7d83e6 0x3a1e06d84e69d03 0x242424180271d02 0x21bc224844b120a) (w 0x5b470786a9009e 0x22ec44a87a9025a 0x276a354c42d0f56 0x138c27380f50a7e))) (q (q (w 0x16c432185830622 0xfb41cf8337047e 0x1aa43f681c11992 0x1ea41a68321025a) (w 0x1aa62168a67112a 0x22944edc42d14bd 0x383e27588d90a0a 0x1d8c0e08e1512f1)) (q (w 0x1aa407f81030fda 0x13ac28288a51c1e 0x2f2c46388d9069a 0x50c44188cf02a2) (w 0x414679831e82a3 0x2f2c1a681511082 0xb8435241438286 0x2f2e29e8c6082a3)))))) (q (q (q (q (q (w 0x31861be8825103a 0x3182707c37d1039 0xb841f94e158702 0x13bc0e083b118a6) (w 0x1dc440c88150a7a 0x314e40e87d11c56 0x314a715c39f1cbd 0x3854190812d06fe)) (q (w 0xfb40e087ea98a7 0x16347214e5f94ca 0x1e946b78b310416 0xb8467088b71126) (w 0x16360e083ed07e6 0x16343f58bcb0fc5 0x28725e5ce1518a6 0x108401d4c538f1e))) (q (q (w 0x38562778cd69adf 0x3a2629e84ef09c9 0xfcc745c0c70ac5 0x38d430e893f0392) (w 0x146c28a8cfd1a2e 0x191c29e84ef14de 0x3a3e40488011d1b 0x1db43fc87fd0702)) (q (w 0x23944e44e919796 0x38d41f685630f1e 0x70429e84ef07e6 0x3a4e3e788011393) (w 0x1db43fc87fd1d22 0xdfc4064bcb9796 0x3a561a38bcb1d23 0x3a5441f8e8d106d)))) (q (q (q (w 0x2f2c419882f0eea 0xe547184bcb868e 0x21744e488649d2b 0x70438988610efa) (w 0x2f2c74bce951c72 0x217474688649d33 0x29bc5a98c810efa 0x3a3a74dce3d0c8e)) (q (w 0x3a3e3fe87f90eda 0x2f2e5e58e991d35 0x2f6274cc48d0519 0x5942728a1d0a3a) (w 0x13bc29e864f0ca2 0x6bc6688c5282cb 0x26bc5f283c10c3a 0x390c38681651ac2))) (q (q (w 0x1f64277853d1992 0x4b443c81658702 0x1e0443888750642 0x2f2c3fb8347105a) (w 0x14f45a043c186be 0x314e3238bd990f2 0x2f2c1e08cd19102 0x216c3298bd88783)) (q (w 0xf065e583c117b3 0x20aa5e5c90910b5 0x38ac19d4e9d965e 0x14f472c84e50222) (w 0xf041c0837b1c8e 0xe0474943c19c2a 0xf043fe87f90eda 0x20fc4198e8c8783))))) (q (q (q (q (w 0x1fac3ef8e8c9c2b 0x396470a858d1c57 0x385669d8e470a7a 0x13bc41b858d0fc5) (w 0x1f8a2c6cc611c2a 0x2092630c8c519c2 0x396471581c1121e 0x385669d8c610a7a)) (q (w 0x3854715c4ef18c1 0x3a3c2c6837906ee 0xe4471843c18782 0x3a6c1e08e968b1b) (w 0x4b40b243c18782 0x1e0443888750642 0x1fdc43c882d06be 0x5961e08cd10782))) (q (q (w 0xde44408ce10fb1 0x5961e0816506f6 0x33463c788e5127d 0x5961e0816517b1) (w 0x207a1e0ccc91c85 0x39243f28bd986fa 0x38563cc888d1156 0x20e4721c377103d)) (q (w 0x398270ac8031c2a 0x151473d4e479c92 0xe9c3298cfd0cea 0x3a3609688ab0f32) (w 0xb845378521177d 0x150c2a2861d119a 0x19d43398e5307d6 0x391c41c8e8d19fa)))) (q (q (q (w 0x38544338653074e 0x2234455812d117e 0x59443d88030f32 0x33f670787e282cb) (w 0x38562eb8e7909c9 0x191c4eb8d171c6a 0x275c70a8d169c8f 0x14f441288190c8e)) (q (w 0x4b471a84ef1a76 0x203270ac37d0642 0xe0470a8e7986fa 0xdfc3e84e1599fa) (w 0x3a3472387ea9d1b 0x34ec70a87d30fbe 0x4b467e853d09de 0x1f4267eca5d0642))) (q (q (w 0x318270ac37906ee 0xddc4124e4782da 0x14f4277890f1d1f 0xdec70a81c11c8e) (w 0x1f7c4bb4cfd99fa 0x1f4c3eb87db0ed2 0x3a4e67e8e949c8f 0x13bc6198dad09c9)) (q (w 0x32043be8a7d10ca 0x191c537851b16a6 0x39fc7498e3d1c6a 0x33f4190812d1c8e) (w 0x20ac1e086a494fb 0xb84430877d10ba 0xfcc71a8bcd074e 0x33f453e81c116ee))))))) (q (q (q (q (q (q (w 0x3206111801494fb 0x38f437d8ce11c71 0x163667e8a7d0b1a 0x3a0a37dc5c71bcd) (w 0xebc53ec6c30dae 0x38d41f683f3018e 0xe043e781c10ac6 0x1db43fe8321025a)) (q (w 0x20042778e2f0a7a 0x202267ec58d0fe2 0x200429e8cfd1a42 0x16343b687f90ffa) (w 0x32062138c8099fb 0x16362c68e3719f9 0x204a67ec37d1025 0x33844404d2186fe))) (q (q (w 0x33f43ec8d211bcf 0x1a9402d844c9c6f 0x21cc2078b4d0976 0x21f44f786090b42) (w 0xf041878203041a 0x21c443a83950fb2 0x204c5a782fd0f02 0x9844d04b4f90b6)) (q (w 0x109c06e895706d2 0x83426e89f110fa 0x8c2898203040a 0x24244c2830f01ce) (w 0xbf45a7888119c2 0x266c71b885b0ca6 0x21c40a1812d105a 0x59443f87f70f02)))) (q (q (q (w 0x13bc71641658b1a 0x33846d887d89343 0x59443c89a11102 0x39943f241658b1a) (w 0x39845ec88668b1b 0x22ac0968e490fca 0x20e44018799111a 0x2b5a4d0c16510f6)) (q (w 0x137401c881f043e 0x41418f8a6f0a26 0x26841a38e53119a 0x277a0b2c14302ca) (w 0x32404649a18c2e 0x18343028b3493bf 0x10b427684e29c5b 0x19a4300896e9c6f))) (q (q (w 0x50c34985331c0e 0x2344692889e9c7b 0x33e271ece3d1182 0x264400a80fb0872) (w 0x3ee1a680770b9a 0x223c4bb838110d1 0x3ec41d88af0f3a 0x5941a68d0b1c7a)) (q (w 0x1c45548b3081f7 0xe7c3378899016e 0x332416c83ed1952 0x1f8c4708a230382) (w 0x230c45387951116 0x3972554c34d106e 0xcec1cf8d1916ee 0x14f44708cc30222))))) (q (q (q (q (w 0x342c554caa9069a 0x118a654c165069a 0xd342e689910f82 0x272446047c180ee) (w 0x22bc3ce888f0fce 0x32a421c87c111a2 0xd34685814301f6 0xe0440840fb82ca)) (q (w 0xe5440e8b2f0f83 0x5941a68d0b1552 0x381c20785969393 0xb5410185ed0bde) (w 0x22644318d57059a 0x2d400a825b07aa 0x1cc0cc84210836 0x342c0a180ff1c0e))) (q (q (w 0x272403b80fb069a 0x19bc74242cd82ca 0x226411f80b70b5e 0xfb42c4839f0672) (w 0x1f8c71a81c11446 0xd344d08d3b069a 0x15d459849a18af6 0x226411f80b70b62)) (q (w 0x7041f6839f0672 0x13bc45387950fc6 0x10ec1a6857b1342 0x283c6d1845e8aeb) (w 0xfb42b1839f0966 0x1fa429e84ef0382 0x1dc1a685751186 0x27241668d0b0872)))) (q (q (q (w 0x50c0b2834d01f6 0xb36023815881f7 0x118e20f85cd08c5 0x1c46fc457580ee) (w 0x68c19c82d5016a 0x9741a680ff0b7a 0x59407d834d1a16 0xd3451f49a18286)) (q (w 0x1f8a4e4c53d02ca 0x28fe12e834d1c9e 0x272651f84ef1391 0x337c25f4a3f82ca) (w 0x3ea554c25d0b92 0x255a07dc9a1147e 0x25d40ac89a18206 0x21cc53c8077069a))) (q (q (w 0x21e429e84ef1966 0x28fe0b2814310fe 0x29ae43c84ef14d5 0x5941a680fb147e) (w 0x55c728819a81f7 0x2eea51fc0ff069a 0xbac1448203044e 0x96c1ea8e311cea)) (q (w 0xd340ae81db016a 0x2eee51f812701fe 0x1dc05a83d51949 0x4440938bbb00e2) (w 0xd340a18d0b147e 0x27cc4604bbb82ca 0x231403b84630c8e 0x50c5dd84ef11c2)))))) (q (q (q (q (q (w 0x2eee07d843902ca 0x29e41a689bf1cbd 0x2eec7158c610a7a 0x345a4dfc0fb02ca) (w 0x29bc50b85571c12 0x2eee497825d118a 0x6a41ea871310c9 0x1dc039815d016a)) (q (w 0x49c5dd84ef11c2 0xd3407f8a3f0222 0x50c4df8d0b1392 0x26fe07d8165069a) (w 0x29ac4408c5310fd 0x5941a680fb137e 0x26fe73a881e81f7 0x297c737892502b5))) (q (q (w 0x32aa492ccb3085a 0x28f42d685b10c3a 0x11242258483004e 0x39a42a18925009e) (w 0x3324190842d1966 0x27261bf881e8907 0x232c43d8b4510ce 0x37c44924a6b81f6)) (q (w 0x107c6f74925885a 0x13742078925113a 0x232c1a680ff117e 0x249653785130c8e) (w 0x22ac44e8483117d 0x120e4658799111a 0x10e423185f71191 0x24943f2848300ee)))) (q (q (q (w 0xd34134814313ae 0x37ba241c87b02ca 0x10e4470807708c6 0x29ac46686470906) (w 0x3ec41c81650286 0x2d460d8a0e8907 0x1c419e812715ae 0x9743cd834d00d6)) (q (w 0x40c4df8ad6924b 0x49c50b81a902ba 0x97443d834d067a 0x3ec241879b124a) (w 0x39d207dc1650286 0xdac100448384ae 0xdae12b8a0f1aae 0x24962d7863f1681))) (q (q (w 0x56418f804911dd 0x41425048ef820a 0x1286477806b008e 0x59407d88ef869a) (w 0x8d45ce40fb8286 0x236a4dfc42302cb 0x88443789851c06 0xa743154a6b86fa)) (q (w 0x88410085c50532 0x2d745e44b9d84c2 0x21bc6f082889777 0x2f2612d837d05d6) (w 0x209a60dc5ab0c75 0x2d2630c86f06fa 0x7440ed86c3055e 0x44407181550dae))))) (q (q (q (q (w 0x3fc27184e70a7e 0x22ec3d58143025a 0x3ec19088cf0f52 0x7460c984e881c7) (w 0xf0416d86a50a7e 0x1fb40e083f307da 0x231c2168a4901c6 0x22543d488a509f2)) (q (w 0x220c46788d91176 0x29ac00a40e381f6 0x26fc535cce90a26 0x31224dfc7ab083e) (w 0xc3c18b82ff0602 0x312646a820d12fa 0x2254096816d137e 0x3ec3d488d9104e))) (q (q (w 0x29743f640e381c6 0x220c46780e3137f 0x3a0418740e381f6 0x271c27380db004a) (w 0x137446d851314d2 0x4b40b680ff072a 0x22ec41388950286 0x3ec4678a670f52)) (q (w 0x15540e84ca5881e 0xf0416d8cc70d4a 0x1fb40e083f307da 0x112422584b5194a) (w 0x22543d4842d1492 0x3ec44188cf1176 0x1eac20f8a6a83a3 0x2254096816d1892)))) (q (q (q (w 0x3ec3d488d9104e 0x744452806d137e 0x293446380e3009e 0x220c467880b11b2) (w 0xdf4437406d81f6 0x13720e8c98501c7 0x236c0e88513126a 0x1eac4138395173a)) (q (w 0xc044f841d181fe 0xc5c69a893585fe 0x23541068c39061e 0x4b4452843503a2) (w 0x3ec0b688950f52 0x199446d41d18286 0x256428985330bde 0x3a62535c5c718d6))) (q (q (w 0x164c17f8301004a 0x30e418783170b2a 0x10ec53588d5041a 0x3ec3d4814303a2) (w 0x29ae52e88ce83a3 0x1b453581d10fd9 0x210407d880b1106 0x328435f406d81f6)) (q (w 0x233c70e89be83a3 0x3ec441880b00da 0x26fe0f989f080db 0x297c3544a6b8046) (w 0x89c3b146a9885a 0xb6414488270432 0x2d40d4825b07e6 0x1dc039815d0332)))))))))) (q (w 0x231c52686a9114a 0x233c1a687ab11b2 0x2e7607f88ef1082 0x2d2624c395104d) (w 0x1eac0ae81db1792 0xbc9869a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,65288783381669163501232261),(54,9371954901326381777049),(57,65289410679056260041703569),(58,70125113957525223174881425),(60,56524071293054690715107462),(61,900812294115631236),(62,900812294652559497),(81,14942214005766452543494),(85,35738087776304),(89,20771662081252574172268693514380263430),(90,95668115996806),(93,837725059920863261),(103,8560118005452542083217),(113,1144009423645032506),(114,5719862354968111621945484153880595),(125,9371954901326381654143),(131,2535603281402533181251544964022278),(138,1764762774112797123438590556241924),(144,10256632915856673923090),(145,10256777031044749778962),(146,10256777044239291965458),(148,10604445847),(149,12215107735),(161,9371954915070881226905),(162,455615133428830169469295992983),(164,977381735259152537),(167,55617340003333672759754888),(168,980472087565801094244515168262),(178,69218235075823471862808709),(187,1153061707843117231),(194,549474892626935839),(204,7969822189595405746312),(205,828762947555868816),(206,633902376256387104910263582854),(207,869299194237894807),(209,101167352037535),(229,131398149677104),(231,1947304459941199242945950717706246),(232,20771337609745775615846075549136060422),(234,869290396399902854),(259,59380406231075),(284,1026919682631073957),(286,463901000940683272),(295,10846928735012546469922),(296,10847144907794660253730),(297,10847144912193109418018),(305,8523265057397478129798),(306,819750801170038951),(307,1035923583082487970),(321,534841180249096177520994607154),(326,22972247214591635689095172),(339,131403183644834),(341,7121298996997744017558),(349,262463237929007686424283103236),(354,1053944579265757355),(355,105015240040582),(358,7969822186296669536391),(374,869292046472691846),(378,463924643527991334),(380,574462213456943489783199744164),(388,67076987772963),(394,32439150084116),(415,7010591510957521100953),(429,55012803293035415825744020),(437,76773873924016205154517155),(480,14647012061240600272902),(490,842274297670394025),(493,1148522920890466438),(494,1031425481885687956),(522,1459208065542299652),(523,11953940561512800755716),(524,1459221259950268420),(535,179226167279687),(536,179227241021511),(537,179227241136199),(538,1638599),(539,128106528039079),(540,1884359),(561,8449581673792694198408),(571,14942340130748496445506),(572,65288783480752204265234580),(574,123615100264523036400721926),(575,1153061708245860542),(577,455617249196601957908952973446),(587,140754468577477),(588,1148519072331456662),(591,125907840041101),(592,972878686729871513),(597,436899747295633425),(598,2287662005008273268762),(599,396364600662482969),(600,6510092305),(606,314456719652852702304954155014),(607,70126220757662197494259848),(609,12396644407632368042000),(612,123159329734856),(613,114912656949392),(614,123159329734800),(637,436899746289025049),(666,1135036313747824796),(675,12913153249393756520478),(676,12913288357932669026334),(677,12913288357382577635358),(679,15034212510),(680,17047478430),(695,60476360892425),(698,8449581673792694198425),(699,3800425643785031442457),(702,166074578143053653856460278356494445051910),(703,4685909893919766347805),(706,14905446649199623692322),(708,56631425900591),(710,139103254085660),(711,454901499743821865),(732,7969822190145161576581),(734,130857387237542),(737,3800466176732373262404),(751,67077659254834),(754,166074080067982920634036317751200314540038),(784,13503584176538450182190),(787,102260554547225),(788,131407344877742),(789,139654017663150),(790,139654017630382),(817,69827377856604),(843,247607956609005874137090015236),(844,14352044320389790793794),(845,14499438098204019703812),(846,1825580282690812405835944039596036),(847,14647012050793696116740),(848,14794586003383372529668),(849,14794766178158820032578),(850,14610172612439680614406),(851,2150187987981889525463080228667396),(852,23203379240870053904583348418669518561088434085941),(855,3252489),(856,3318025),(857,3350793),(859,3219725),(860,65288746528717261757423752),(861,3350797),(862,14351918195407746891782),(863,14462598659850004201478),(864,14352044326988337143842),(865,14794640053176776130566),(866,15053020601789300105250),(867,15089787958356128956422),(869,3252501),(871,3350805),(872,3186967),(874,3252503),(876,3350807),(877,3219739),(878,37782658456577109414617094),(880,3350811),(884,3219749),(885,3252517),(887,3350821),(889,3252519),(891,3350823),(892,3186987),(893,139103724937417),(896,3350827),(897,193137990749621263749699731462),(899,3350833),(900,3187007),(904,3350847),(905,69823350923296),(907,3219781),(908,3252549),(911,3252551),(912,3285319),(914,309515538076279680325013184518),(915,14499618272979467206722),(916,2150187987981889633573664434176034),(917,262472305979671133941301526556),(918,14647192232167689969698),(919,15053020595190753755202),(925,3219805),(931,10872717379),(933,3219821),(934,13355991172),(935,401132468977764085492573405188),(936,10872717391),(937,15705145479),(940,15637995689),(943,109962035494984),(944,92369849450536),(945,139648849444990),(949,89070911914012),(959,8389353501),(967,436900846807654432),(969,125355198283876),(992,139099764924474),(1008,869297544769232919),(1023,810733705035423879),(1037,8560230603689764896913),(1050,10182760370069404033028),(1062,8523427187535362990246),(1073,1917132),(1083,1013405584475791494),(1092,1013405584475758726),(1100,7010586999660439797894),(1108,1148524020670529670),(1110,1148522920622030982),(1112,869299743725060230),(1114,57430765657770061112615070),(1116,69822587350213336656715910),(1118,15906676909),(1134,123157516853302),(1135,10201342041),(1136,15034024025),(1137,13422567513),(1138,3579078226250094084125),(1139,436897547534204957),(1140,436897548205482015),(1141,56631425949743),(1142,436896997308817433),(1143,972878136974057625),(1144,54429986775078),(1145,495452588020785193),(1146,16980484269),(1147,15089733908562725355524),(1148,8389492795),(1149,140754468831457),(1150,2150158270771006118228631549427716),(1151,864796144299327633),(1152,9408699765738094035100),(1153,3691421716),(1154,3959857188),(1155,12961311711839042777250506621497425924),(1156,3959857172),(1157,53330676531225),(1158,55528894382121),(1159,4612122919274195189789),(1160,18278974272894011857553619267084222470),(1161,14832083052),(1162,495452587550883862),(1163,193140408490553001469529890820),(1164,129757943210021),(1165,869292046204256390),(1166,101167217803417),(1167,1031417234474451076),(1168,15905824890),(1169,13423018073),(1170,572017632728563750),(1171,125906229436550),(1172,495452590436704297),(1173,35737349365785),(1174,4685909894469522219040),(1175,572010484896292886),(1176,1071983720276500646),(1177,129757741818020),(1178,163424105334474099626738761732),(1179,35738288988192),(1180,129757741351045),(1181,129757741351061),(1182,828762948092846232),(1183,2150158270771006118235229424582662),(1184,572024229194063927),(1185,4686022490508258426919),(1186,833265447134036008),(1187,7416419879478747119752),(1188,68009493813736415738118280),(1189,990910678432129177),(1190,8412440461270913384512),(1191,1062975419631304873),(1192,129757741654185),(1193,1157564200911634496),(1194,102265454100538),(1195,105563988983872),(1196,129757943210185),(1197,127558718398628),(1198,125907571646628),(1199,125907571679401),(1200,11544051844),(1201,98966919217204),(1202,828761848849703060),(1203,7416419867933875028104),(1204,68010047216041584393093256),(1205,129757741654180),(1206,125907571605613),(1207,15705350341),(1208,8560158545546373832840),(1209,869295345141883030),(1210,828762948092846230),(1211,314466089307601593394048442374),(1212,7010591510957722460310),(1213,1153061708312879287),(1214,56631627382820),(1215,30240126828564),(1216,55617340003330373889319048),(1217,1148524020201087126),(1218,8389361723),(1219,828761848581095558),(1220,99517144965254),(1221,563000534513197081),(1222,5192853998051396058752934149816464),(1223,1139538264442904745),(1224,70126146975197199200444552),(1225,7099155351487940967603626408411166),(1226,869297544769233046),(1227,8560118009301034098824),(1228,7099155351487940976602027892391961),(1229,105559626555456),(1230,436899197002973211),(1231,77379554481080115515695264),(1232,864780199165861952),(1233,49571972792241068836315186),(1234,1031445275444060308),(1235,7969714102104837243016),(1236,7416311779893550694536),(1237,6899911046515867852950),(1238,1148520721666203798),(1239,572024229395619902),(1240,68010047053911997807755400),(1241,563003283292266521),(1242,9371810715761507786807),(1243,127558718169252),(1244,1148541612991144095),(1245,140754468700269),(1246,35736275525641),(1247,1338735604347671464843345454481412),(1248,788223404620939427),(1249,127558718398573),(1250,572016533216960585),(1251,8389361715),(1252,139103254831200),(1253,69822948237334),(1254,69825297104947),(1255,571991241496346666),(1256,60480052568102),(1257,396356904081195025),(1258,35738288791561),(1259,8523849836),(1260,126454709911654),(1261,680100174488068169),(1262,59380540940324),(1263,918828891447042180),(1264,1044945627757355141),(1265,1062976521021759651),(1266,1026915284315185189),(1267,69823350890544),(1268,11073396786),(1269,69826370846771),(1270,127558718136453),(1271,127008962584740),(1272,163418362088262686699541282820),(1273,8389607525),(1274,1582186424452580546205703156662278),(1275,2555776747748960717202868393869318),(1276,9445602264932320223377),(1277,68726725320740),(1278,3691397127),(1279,69823915520289693616095396),(1280,1143983578275848215),(1281,463904850171019305),(1282,436897547266080776),(1283,1044961021121560709),(1284,328785314464317460),(1285,12483518615),(1286,125907840114851),(1287,855785096552456355),(1288,1062976521021759652),(1289,3246955742287815188500),(1290,3578997142212260896793),(1291,828762947890716704),(1292,4362412064),(1293,35738288889881),(1294,14610298737421724516418),(1295,436899747295993888),(1296,572024229194113079),(1297,53330676416541),(1298,1040435979876753577),(1299,14966800539),(1300,69825901404230),(1301,572013784303591497),(1302,3579082729849251667993),(1303,68726255534148),(1304,391847256133091353),(1305,91812442480648),(1306,125907236061293),(1307,101167351906343),(1308,1582191373794443236556237485244420),(1309,3691421732),(1310,255045572327589054522597621764),(1311,7969817691493604991126),(1312,8389435484),(1313,68726255525917),(1314,855785096552505513),(1315,8389435451),(1316,3579064707203733987345),(1317,1013420430231576724),(1318,139653010145369),(1319,139646433173529),(1320,3210026235240525479961),(1321,30240126844950),(1322,454892702644117512),(1323,68727664812061),(1324,68725986779165),(1325,8265132246904217993364),(1326,53330676359197),(1327,83019034189894),(1328,3247018800378709966856),(1329,14351864145614343290884),(1330,69827377741886),(1331,436899197540294726),(1332,68725651185684),(1333,163419873577596614360759943174),(1334,837765198806908986),(1335,8523849820),(1336,59380138057776),(1337,62870636635070971071570060),(1338,139104127090728),(1339,16980459741),(1340,83019436851287),(1341,55529028624425),(1342,127960793234989266823108767329687271768070),(1343,463904850171043881),(1344,1026915276597567525),(1345,8560081976653508829221),(1346,3800470684180291043351),(1347,3247018808627597598759),(1348,2555776748051376657561661292544006),(1349,311984466277949303550063656966),(1350,10884029385444088365060),(1351,8301940162809621061767),(1352,1153061708111863998),(1353,1947304454500553425822304321011718),(1354,1582186419313723367543556622385158),(1355,127006881472551),(1356,9445881514501187559607),(1357,2576128491667288936085706539925510),(1358,65288857168646558186635400),(1359,1035937872303824921),(1360,1153061708246114494),(1361,65289410679062857581273236),(1362,104465954168967),(1363,9999654962),(1364,8523427186985137283208),(1365,12752183431),(1366,1058441031329284259),(1367,91819354808370),(1368,59380406329380),(1369,140203706007647),(1370,131398552535078),(1371,1139539363417817152),(1372,6789181034780523896965),(1373,391843407506751513),(1374,2576168110282792601012865480335366),(1375,14647012061240600199174),(1376,140202632265839),(1377,423386749323370521),(1378,77077322904564973222363296),(1379,77077322904561674620371104),(1380,69825901404198),(1381,5192928275965058066074050271379590),(1382,1148548761762881719),(1383,10872717398),(1384,100066430844982),(1385,89070643478552),(1386,138549337817212),(1387,123156175028320),(1388,53332488560672),(1389,1393944955634238029669111270132103687922827268),(1390,34088551882790),(1391,34088551882774),(1392,8412471988114417819676),(1393,55617303037778584380014728),(1394,14610384315710249123869),(1395,62870636635070970534658181),(1396,14647012061241271173124),(1397,1148520721598988442),(1398,109961364119641),(1399,1144024266716463193),(1400,15033630809),(1401,89070643478617),(1402,842273747243442339),(1403,436883800551792660),(1404,1148547663124029610),(1405,20771155021009460529056559064525438982),(1406,554626153516774707917492453380),(1407,37887541377321827859103476480848560132),(1408,12215083159),(1409,4612122903327317114900),(1410,1148547113166889158),(1411,32439284391977),(1412,1582191373794258791633498526580740),(1413,864726316518416407),(1414,14757827656764711682078),(1415,262463237301818387918158348292),(1416,274842637694672190667149590532),(1417,262472608100405034160608231430),(1418,328789163828871193),(1419,2576128492272046993798200480104454),(1420,56631627399206),(1421,30830265051100522454581254),(1422,69827176489022),(1423,21103685173510305193048165337413173254),(1424,455614528965879823710009999493),(1425,69825901060151),(1426,572010484828979259),(1427,1008892082800304153),(1428,101167352037528),(1429,131407546204334),(1430,128656552132660),(1431,572010484829003835),(1432,119688341966159519812812806),(1433,48380189507591),(1434,128656552230976),(1435,66497782988262836897218700),(1436,571992890763616281),(1437,1062976521022054601),(1438,69822948040727),(1439,7181475876),(1440,69827176489054),(1441,1135006623510863996),(1442,69825901109307),(1443,69825297129531),(1444,14610312254268725903426),(1445,9335119983066949877824),(1446,8523309103),(1447,42041521078741602838558828183188578345),(1448,8187830322),(1449,8523825231),(1450,172883715090398951496594595656973022330886),(1451,1744450650320982405170890815881220),(1452,292768063391211537),(1453,4685869343927108313108),(1454,35738087710761),(1455,35738087579673),(1456,1008905833407086688),(1457,1157564200911495232),(1458,53332220174368),(1459,16980025372),(1460,12952436764),(1461,139100368142364),(1462,48380659310599),(1463,56629546762275),(1464,100063745957947),(1465,328785315336847385),(1466,26391030841349),(1467,53330676531229),(1468,549473243359518746),(1469,828762947891413055),(1470,3246919713490326421521),(1471,3246919706893256671252),(1472,3246910701343672049684),(1473,1582191373794258791636246970105860),(1474,105564659392553),(1475,3246811620502199762961),(1476,4362584105),(1477,69823350923305),(1478,138554170245244),(1479,1148524020201087142),(1480,14462814868371346866222),(1481,32439284260889),(1482,43985633058864),(1483,727939572700668332718904590344),(1484,26391030816776),(1485,35738288906265),(1486,42207654375042345195272460798591483969),(1487,980472087565787576298069237766),(1488,564532698138107373520033136656),(1489,51987721358538431929761808),(1490,884815),(1491,12214222855),(1492,53332488683599),(1493,125906229493925),(1494,125906229436548),(1495,15369412773),(1496,68727664771149),(1497,12953493532),(1498,67073565040675),(1499,3246955758233149841433),(1500,3579064697305511960584),(1501,106179065928800743338298495913529268371462),(1502,35736879570961),(1503,554629177676250378731163729936),(1504,628911625031406149845175746576),(1505,572024230267805751),(1506,463906499706937385),(1507,3579091737048036646929),(1508,2832488674588008508720342549245174366459641909),(1509,864793387331919892),(1510,69823350825001),(1511,386269332112014665571836854288),(1512,2048768509300306193827614299308036),(1513,59380809375812),(1514,110621361551682785256013870),(1515,722987208006798498413974454276),(1516,123157852954720),(1517,119686534117683002794442758),(1518,35736879603737),(1519,8449514110450958409861),(1520,1360493835177742709519972781484735790412169234),(1521,1076460377775333538),(1522,572024230268117079),(1523,463901001410486280),(1524,869296994811068444),(1525,14499438109751106387972),(1526,1058448727910678691),(1527,824258248752439446),(1528,29140413816857),(1529,3246811622151735681029),(1530,38387305919409498479984711),(1531,869297544769233062),(1532,571992890495377430),(1533,454892702778163205),(1534,215510050996295),(1535,212947450041573385342862540804),(1536,14290539729910203940206604704790134788),(1537,53330676531231),(1538,53330676473887),(1539,869299194237894814),(1540,1135009372893569078),(1541,663564576439790453701067644944),(1542,125905692565638),(1543,3579064683011458121748),(1544,824258248953847960),(1545,1062977070777606307),(1546,106179065888221067641339624942728562917380),(1547,980486898124761147495993065522),(1548,69823350890537),(1549,463914746849394727),(1550,463919145969852438),(1551,463918595274367001),(1552,53330676416537),(1553,101167217672229),(1554,60479649685552),(1555,140754603065568),(1556,3579091739247529959453),(1557,436900846740365337),(1558,69826371108955),(1559,8486231943367959421030),(1560,2576170576490284032236265043787782),(1561,53330676359185),(1562,982954919263072627079889969158),(1563,69823350824992),(1564,55531981414441),(1565,495452589698654246),(1566,21103462044720837623171955344506429446),(1567,572017632728367166),(1568,436900846807621664),(1569,1040435979809480854),(1570,125906564980794),(1571,1967628966458137380985054450286598),(1572,139654956556414),(1573,68726725304412),(1574,8523849829),(1575,1031425481885720729),(1576,3800425643785501351944),(1577,7084121750183533617216),(1578,56630217932847),(1579,3800425643785031327761),(1580,91816603738182),(1581,9482702919763586662558),(1582,4612122919274195165209),(1583,314470320990737138909272211462),(1584,139648513851450),(1585,1024107),(1586,2535524053240387856300673834663942),(1587,21103644591356310488466182758950109190),(1588,69825901322327),(1590,454892702644117542),(1591,65289410742128095838478472),(1592,119990389043694981643026436),(1593,436900847076180041),(1594,12961311729172318836749695477174288388),(1595,14647012061240264695814),(1596,3557064739),(1597,6789194545579271716903),(1598,2150175607069896720337866078683142),(1599,17614238560734473457059873699916021766),(1600,1031432628711235718),(1601,292768064330965033),(1602,119688268377364150849486914),(1603,8389402701),(1604,8389361755),(1605,8389402715),(1606,118757188673605),(1607,20771398479256600583629481367193124870),(1608,68726725288027),(1609,990910678431932569),(1610,8389492787),(1611,4362338321),(1612,118779396995073917778444292),(1613,1582191373794627758048966672064521),(1614,2150185509078721673959301611405318),(1615,3579064689608527888401),(1617,14462814860124271362078),(1619,2535571098588731946571302363709446),(1622,29140413898787),(1623,1148519072331456665),(1624,549499084701319205),(1625,463922444571959369),(1626,436900846807162889),(1627,1459221259950268425),(1628,7247896585),(1629,983043171880908645190596796422),(1630,252563344060155608334577418256),(1631,982954919004746136508650536964),(1632,55529901039652),(1634,837717913430867999),(1635,980477830959744093445263982598),(1636,3557007379),(1637,20936923117559486195339417478492135430),(1638,140204713017569),(1639,4362313745),(1640,9683530061420153803311046948709507156902007668742),(1641,8389484645),(1642,7379517383582249967668),(1643,16980074582),(1644,108312969625734),(1645,128656551936028),(1646,77078319024241903599452316),(1647,1040457419346722981),(1648,69827377766429),(1649,4381495706021261492624337459609732),(1650,1040432681274597526),(1651,3246955748884884955141),(1652,990902432094724249),(1653,10403119255),(1654,855784545856987286),(1655,4685936917165052977193),(1656,572024229395415071),(1657,1144013822497169534),(1658,125907571744937),(1659,69827377815614),(1661,8449545644995675234437),(1662,105565666910272),(1663,32439150026777),(1664,8560118007651766509701),(1665,127558718095469),(1666,1148519072331587753),(1667,99516675170438),(1668,828762948092846143),(1669,12349530247),(1670,815240603197677592),(1671,684603773108674584),(1672,1153061705091317911),(1673,139101107101760),(1674,1153061708312830135),(1675,69827377872990),(1677,869299193969320086),(1678,119688268377361402070417474),(1679,463926292795432998),(1680,139101107347520),(1681,3579082729848782200849),(1682,572013784035156041),(1683,574464631308560197744541761668),(1684,6198678022550444384296),(1685,1040457421292904614),(1686,1139540462862344383),(1687,1040457421293019305),(1688,114912388489360),(1689,139653681873022),(1690,454917443333562373),(1691,65288783480757152201777297),(1692,15905824860),(1693,69825498644547),(1694,436897547266080836),(1695,35738087776288),(1696,3579060193705750372372),(1697,900812295256481924),(1698,65288783480748355504734344),(1699,828761848581095557),(1700,828761848581136517),(1701,126455314186407),(1702,980477830443131674390876635142),(1703,3579064707203264151583),(1704,15705145516),(1705,56630217924649),(1706,119988322805682997972582406),(1707,628931575259332240216985731235),(1708,68726255525965),(1709,1744480360882367976155257424183302),(1710,11419197076557505870962197447618467185180402565124),(1711,3246811622151467221009),(1712,69827176415279),(1713,269899946215329365795883155483),(1714,77379554481080115515359380),(1715,2068969203979851894350259825983492),(1716,4685963940414098202712),(1717,2576128492272046993798200681635846),(1718,14647012061240264728582),(1719,7416329789343385321605),(1720,69822948237350),(1721,3246910701343672049672),(1722,391847256133115929),(1723,572025878663061566),(1724,1008898681950707761),(1725,810740296265924657),(1726,12819243073),(1727,1040434329870999715),(1728,69827377799260),(1729,15952379012785535331404239574199746564),(1730,680091924392255508),(1731,1771072099553774870551),(1732,8486529193584326156325),(1733,60480388079689),(1734,53330676359193),(1735,9999671349),(1736,5923146977392594690244548810153988),(1737,30239120105491),(1738,129757741613093),(1739,68726725287965),(1740,125907235610661),(1741,990910678767403141),(1742,828761848245592197),(1743,571992890495377446),(1744,247725469846380563),(1746,1044961021390069924),(1747,9445881512852389896375),(1748,69825565515829),(1749,15905841277),(1750,11601717507936374861674255297724290966889844310022),(1751,29139474259973),(1752,105565264257088),(1753,463904850170945558),(1754,1153060608197492941),(1755,140754468774093),(1756,67077525037106),(1757,436884901942714397),(1758,14832083003),(1759,855784545857069209),(1760,463897153052680200),(1761,824258248618221716),(1762,828762947824410776),(1763,14832099453),(1764,20771398456974586570857357837525565446),(1765,34088820334630),(1766,139104127590604),(1767,140204712960225),(1768,486444288650321956),(1769,59380406329385),(1770,3579091737048506408977),(1771,1153045213423935648),(1772,17613609714419524723985938712654659590),(1773,98531217830747366064988228),(1774,1144053409278304382),(1775,8389238813),(1776,11073445941),(1777,57430765657765662059315344),(1778,16980484325),(1779,9298023774103567597597),(1780,139104127385773),(1781,1148520721598955670),(1782,3431490758462818295878),(1785,1139539913710534820),(1786,1148547113099509926),(1787,495449290224181289),(1789,905319193217540233),(1790,1026906485336940572),(1791,567035781593571926162277466245),(1792,1148518521636069520),(1793,1139536612960870564),(1794,9740479889253112872969),(1796,127004935766127),(1797,824251651682672790),(1798,7969880750134926712968),(1799,12550643798),(1800,783714856385847430),(1801,4362526767),(1802,12550840348),(1803,1062975419295572101),(1804,129757741424773),(1805,4706091014682797406519399298433158),(1806,139650124718206),(1807,1058471819668201636),(1808,151103483611955831594647724501052002910214),(1809,653658939804252231110171492356),(1810,14646894951705692151812),(1811,572010483352559645),(1812,729669461565677654),(1814,1139541010738946112),(1815,6862945469982849900584),(1817,1144053404109905985),(1818,69825498456095),(1819,463924094242054217),(1820,6862891426787321454620),(1821,1338772745269375909803418336673796),(1823,423386749323436063),(1824,6862891426787321454654),(1825,123157853151328),(1826,119686534126683053747314694),(1828,314460346467232055938534055942),(1829,1026922973514604573),(1830,6641557535997004259380),(1832,55616823408919120069165201),(1833,139103254782048),(1834,815240603264786518),(1835,139654956753022),(1836,51682952798215),(1837,7379400247656378327068),(1841,1947304454500553425822304320954374),(1842,139103254585440),(1843,788225053687054499),(1845,3800425643785031548936),(1846,436901396898914366),(1848,14757638469841804517394),(1849,99517145063510),(1850,455614226734465457947457683590),(1851,463909248754376742),(1852,102816418078772),(1853,15952318138319020459727333958613139462),(1854,463924642386845731),(1859,396364600662204435),(1860,69825498636310),(1861,3579091737046426058769),(1862,139100771549212),(1863,138551015940220),(1864,139100771745844),(1868,32945885226412326380421124),(1870,56221692011957276891422772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c6bf82191aad 0x49c4138bc900d6 0x3fc5ce825d147e 0x1b44778841069a) (w 0x28fe07d88830286 0x23bc42084f90d51 0x1d8c52f89788d53 0xe7c354834d0206)) (q (w 0x13e4463842d07da 0x1aa646c81c1114a 0x108441384830ec5 0x6640f780d508be) (w 0x1dc1a687ab02ba 0x1d8c10189808907 0x120c0738103062e 0x1dc21c83f305b2))) (q (q (w 0x233c0e0834d0d52 0x23bc4208a3f0fda 0x3ec441814300da 0x50c12e8a168287) (w 0x233c51f87ed0382 0x3ec036834d1106 0xeb41d3884280db 0x8dc111876081f7)) (q (w 0x191433685ae8287 0x1aa60618e8a8907 0x33bc6d988f11509 0x3145494a178492) (w 0x16ec0fd8be2947f 0x191c5104a858b82 0x2f264f28a3a973b 0x36b2019c0330851)))) (q (q (q (w 0x29bc28d84e51c6a 0x215c29e8c3317c7 0x1de4425884f1052 0x20da635c4eb025a) (w 0x30f2650c3ad1906 0x191c69d8ca5916e 0xbec4fe853d1442 0x32a665084eb075a)) (q (w 0x14f46548b9d107d 0x210a635cc6b1942 0x32864278b2f06f2 0x2194654c2e30155) (w 0x3292655c81d06ee 0x13ac69d8e591aee 0x3284655853d075a 0x2e72635c16d18d6))) (q (q (w 0x20044048b9d8a7a 0x38cc6358ca18fe6 0x32ae6898c6b80da 0x330e18880250831) (w 0x16c34c844d0e2a 0x161c25d8c5f0c2a 0x21cc3c0887110ea 0x21f2677c5150a36)) (q (w 0xbec6778cf994f6 0x191c5aa83bf1a2e 0x21d429e816d0f02 0x33be4408d77025a) (w 0x33bc68cc3791059 0x22046bb83b710b6 0x21143fb88791956 0x1414275806d18d6))))) (q (q (q (q (w 0xe4c641883898d7 0x200c0368851075a 0x39ea655cc6b10f6 0x20e41bb8867160e) (w 0x29946418545103e 0x22fc1d68cab119a 0x1e64428880310f6 0x4b40b68c6b1156)) (q (w 0x10c1974c6b80da 0xeb449b4cab8082 0x1f8c1d68c3c926f 0x1f3c3b487df0fb6) (w 0x215a6d1c4eb0faa 0x3924487882906f6 0x213c29e8b2f1086 0x7043bc88471096))) (q (q (w 0x36b61d68b76921f 0x368c48781c1126d 0x243e03684eb18d6 0x2f1c3c782b31861) (w 0x190419488e907e2 0x14f41d681c11442 0x1fcc400878f8ff6 0x243c3fe87f90eda)) (q (w 0x31ac275806d1b46 0x1474618490f8a0a 0x31cc08f83290582 0x13944d789cd0cee) (w 0xf0249bc53d178e 0x379a6d1c78110e2 0x1a946d1882d06f6 0xedc1df83bd10b6)))) (q (q (q (w 0x21cc29e8bc7126e 0x21143fb87d910f2 0x243c43a88710f02 0x141463584eb00da) (w 0x200c60c887a921f 0x1b44878c6b90a2 0x2a5e54b8328921f 0x368e111823713b1)) (q (w 0xca26f7cb7500c1 0x9244e849eb93d6 0xe4c1ca880c93a3 0x37e61d68c829be3) (w 0x19dc33a865118bd 0x249630b89249c0f 0xeb45378e6d1441 0xe043ea4e2b8c8e))) (q (q (w 0x212c4bb8e491086 0x1b46fc8779108e 0x171c3c787ce9c63 0x1db43fc87fd0702) (w 0x2ddc3e7478f89de 0x16fc3c78bc9072a 0x10ac2d58611100e 0x367c2718677047e)) (q (w 0xeb429e84ef1c5e 0x1b471887f31002 0x338429e8be28f1f 0x215c42788dd1866) (w 0x2f2609687791096 0x2f225f1c4ef1879 0x1b43c78ca11bf2 0x2cbc1bd88428f1f)))))) (q (q (q (q (q (w 0x20a40368bc9909e 0x20da61ec78f00da 0x1dd4417883317c6 0xe4c7204be3875a) (w 0x38be277855e9bf3 0x1e3c5f1837b1bf1 0x2c4a5f1cc3d075a 0x23a433b85630582)) (q (w 0x190432786510652 0x13bc29e83ad1442 0xe4c3e781c11bf3 0x1fe43b688010fe2) (w 0x2f8e3c78c3d17c6 0x1f546bb837901f5 0x213c414864714ae 0x2e7441b4c3d90ae))) (q (q (w 0x38ac4624b9d907e 0x34ec4fe8ca49c63 0x13bc51086410c8e 0x30f471883ad0a7a) (w 0x1b43c78be31942 0x2f8e2ea896e8f1f 0x30f6449864716a1 0x2d3c6b8824910fd)) (q (w 0x2dac1c0882d10b6 0x1b4422887909de 0x107c67c4b4f82da 0x137468c84ef19de) (w 0x2d541db851310b6 0x21e429e84ef1aee 0x3fc5a788810c8e 0x21d4487812d02da)))) (q (q (q (w 0x1e3c3fb88450f02 0x375458d490f80da 0x47c12284e31626 0x2b7449b864f0ca2) (w 0x14f44d784e5142e 0x348442d493789de 0x24dc5aac3b7169f 0x21143c0887110ea)) (q (w 0x243c3ec806d0fee 0x2a5a49bc78f10f2 0x273433b887f0856 0x13bc29e8a1709c6) (w 0xedc1bd885a942f 0x21e449b882d142e 0x1b43c787f7108a 0x1e3c48787d91bce))) (q (q (w 0x243e3008b4a8f1f 0x24de29e84ed18e5 0x1e3e036878f18d5 0x285e113821915a1) (w 0x2a5e25484a70ced 0xfaa568c06b02b1 0x1aa453e4b4b85b2 0x1de433b83eb056e)) (q (w 0x38d4427853d1096 0x2dae244807e94fb 0x59c0bc817b01ea 0x1b0c35e86df0d6a) (w 0x35b235ac565018e 0x1b7e35f86a51976 0x29f407d837f101d 0x31ae036812d11ba))))) (q (q (q (q (w 0x28ec535c0db14d5 0x34ec6cf8bf916ee 0xeb417d89fd0622 0x3296635812d1943) (w 0x367c5fc8a6b1205 0xbec3b487db061e 0x29ac1ca881c94d7 0x31ac09684ef1b5a)) (q (w 0x2f244144a6b994a 0xe4c5bb87e29793 0xe0474e4c6b906e 0x1b45e483ad18d6) (w 0x38e2635c39314d6 0x29ac63587d306f6 0x29ac0368bc91b5a 0x28863298a2094d7))) (q (q (w 0x275a250c3530941 0xec41d78be51c42 0x29bc53e851b0a2a 0x212c42b884f0c8e) (w 0x20a253ec779108e 0x237453e4b9d973a 0x32842778e3091bb 0x2e7409688dd025a)) (q (w 0x261a46eca6b00da 0x29f61a981050ef6 0x1fac1bc8a2110d9 0x231429e8df90382) (w 0x29f471588930f4a 0x1e3c0368a6b11ba 0x1a6c5e386be91bb 0x47408f82c113e2)))) (q (q (q (w 0x2b7456f867703e6 0xc3c5aa80230a7a 0x21c443a812d0622 0x21e427782fb0f02) (w 0x21cc46e806d108a 0x16ac43f85bf0b96 0x8fc30884e30856 0x14f43c78add0cee)) (q (w 0x21e4277806d108a 0x1b44228b5511ba 0x33f442d45bf91ba 0x21e43ec8d77076e) (w 0x1b4422888119c2 0x262446e882d0b7e 0x16fe3c788dd0f06 0x6b406180f515f9))) (q (q (w 0xc4406d81f30566 0x2b7c6cf83eb07da 0x1f9417d83ad1476 0x23742df8e6491bb) (w 0x16fc036885110f6 0x28862d2843891bb 0x1b7a535c617187d 0x394c41c4a7d835a)) (q (w 0x23762df88dd16ab 0xeb432289431b3d 0x8fc704494385f6 0x2e761d68d9f0ce6) (w 0x2e724a1c6471285 0x1e3c4a188cb0c8e 0x233443d806d10a2 0x20e246ec5bf11ba))))))) (q (q (q (q (q (q (w 0x16fc3cd88dd1312 0xf040a845bf8f1e 0xacc483415187e6 0xfac1f68add0186) (w 0x28ec08e80230f1f 0x29341888adf11d2 0x22ec44a87a9118e 0x21ba46ec8cf05f6)) (q (w 0x220c46e83a10702 0x23762df806d10b2 0x209a483cb77119d 0xe844a1c86f06fe) (w 0x220c46e87ed120e 0x237603685bf10b2 0x1fb2483c05b1705 0x249c4f749899892))) (q (q (w 0x2f266dd886e973b 0x233c1c9837b0fda 0x210403688591106 0x1e3a46ec5bf11ba) (w 0x1e3e0118adf01b6 0x596035842702c9 0x70466486b507e5 0x1e3c1d4837d0fda)) (q (w 0x1984437864b104e 0x29a46028a3b130a 0x30fe45d88950f52 0x28ec3c783a118c1) (w 0x30fc28f87ed180a 0x22543d48a4d0622 0x236c17d88cf1176 0x220c036885911ba)))) (q (q (q (w 0xddc413406d8b7e 0x198432688bb90de 0x237446d806d1082 0x38743f64a4d8b7e) (w 0x1b44208a4d0a3e 0x16fc46788dd11b6 0x122c247859680db 0x2fc00e8c748b7f)) (q (w 0x293638c841491bb 0x16ba61fc6b30e6d 0x91464d4c6b857e 0x32960208d5a9943) (w 0x32ee42b83451011 0x1afa677c2230b39 0x87c3b04cf98386 0x25823b0c7ef0462))) (q (q (w 0x3466112821b0456 0xdec74747618ec2 0x21b41c888109a43 0x79c0ae4d219a42) (w 0x2a96552889900e2 0x16b20a1c22d0285 0x37ea6adc40b081a 0x22240ab815d024e)) (q (w 0x10ac27348898a0e 0x28dc58c4d9f8b8a 0x36b6038815c946f 0x39ea6eac4b71535) (w 0x37e65e683ed0316 0x9d26fdc1870f1d 0x7e41284e0980ba 0x18c41f541f986c6))))) (q (q (q (q (w 0x2e5e5cc8b969c3b 0x2a4a5cfc1b1173d 0x29c0954e218316 0x38c61bb88229c57) (w 0x93a719c6071aa1 0xb7c53e4e398de6 0x29f61f583ed05ce 0x28da67cc1b119f1)) (q (w 0x2cb251bc42d14be 0x398a71ec60b0c06 0x38c44354e41807e 0x37e66fc86749c63) (w 0x191c3398e1d0cbd 0x240c6fd8a3a9c3b 0xcaa5fccbf907da 0x6f41f94dfb97d6))) (q (q (w 0x18ec24384c29c8f 0xb8c13a4e4f8c72 0x394e01f80430eda 0x3a4272ec3010621) (w 0x1c41444e5f86f6 0x99616582649cc3 0x3932019c49b0065 0xd4c6a442cb81fa)) (q (w 0x2c6e0228b1a8937 0x3592033c0671bfd 0x4c73a4d498a4e 0x2c860078b209acb) (w 0x2f4203ccd0b00f1 0x128c51f4bd1881a 0x37fe1a48e1a947f 0x3342552c34d1549)))) (q (q (q (w 0xad435a4cd196ca 0x386e1108e028d6b 0x38821b5c21d06d5 0x38861f683eb0186) (w 0x263a726c3811d19 0x9144f5498f8b92 0x7e46b849eb8c36 0x18f20fcc3030ca6)) (q (w 0xd145124e63947e 0x21743298b709ccb 0x39b612e83409cd3 0x16c2737c6f70eb9) (w 0xc7a73ac0450086 0x2f8273dc101046e 0x40c0324be1891e 0x241e02a890680cb))) (q (q (w 0x40c00a8a0d10c5 0x39c273fc96f09ba 0x185c2d64e718d42 0x3a0e08184dc9d03) (w 0x3a0a742c2e11c8d 0x40c6cd4e83884e 0x3a3e0eb86b89d17 0x138a748c2df173d)) (q (w 0x17f46334e938a16 0x80414d8d569d2b 0x3a6e08689d89d2f 0xfe022803f0895) (w 0x231274fc23f1591 0x3ac55f4ea18236 0x16b2751cc771aaa 0x43456b4ea58b02)))))) (q (q (q (q (q (w 0x231469288a29d4f 0x32606481829d53 0x1caa755c1e10335 0xc0c5184ead891e) (w 0x3ac610689049d5f 0x39e670a8e790fa5 0x3ace3e7838f0fdd 0x208275ac21d0e99)) (q (w 0x271c5184eb7989a 0x3aee1be88229d73 0x24b275ec53d1855 0x30e42ca44f189e2) (w 0x3c569492d841a 0x3afe2fb89fa95a7 0x19fa760c2c30c71 0x1e5449f4ec3854e))) (q (q (w 0x192c3224ec59116 0x3b164538ec49d8f 0xab25c0c1891701 0x70c64b4ec98106) (w 0x17ac16786289d97 0x3b3e1d088569d9b 0x3b4643383a110a1 0x19a2769c35d0675)) (q (w 0x1dba296c52d0c1a 0xce276acd0b068a 0x3aec4354ed787b2 0xbec17e88429db3) (w 0x3b7632089f29db7 0xf7c1f0890914d9 0x9641004edf87b2 0x3b8e45e85a09dc3)))) (q (q (q (w 0x3b9612d83df0681 0x2bea65fc211197d 0x1a5a773cc210962 0x192c6424ee983e6) (w 0x34f44424eeb943a 0x1682776c40b0812 0x3c44814eef92de 0x1be0378d6e9de3)) (q (w 0x3b2259bc085166d 0x7d434f4d6f844e 0x3bce76e83109d93 0x310277ac51f143d) (w 0x167277bc6111566 0x2240374ef98c06 0x289c2b9406f844e 0x22f449d40898306))) (q (q (w 0x3bf61d08a1a9df7 0x2422761cec315d5 0x15242724eff81e6 0x1392781c64b1e03) (w 0xc0c5284f058a16 0x3c1e20584e694a3 0x2e6a73bc2bf1ced 0x3b9c4854b9b8756)) (q (w 0x1dc440a8819103e 0x17ec7828ba29dcf 0x1d14781865f0cc2 0x3b2c7098c630d86) (w 0x19ac7738b9b0aa6 0x13dc08d88190ee2 0x35ca773c80f103a 0xd0c19c4d738312))))) (q (q (q (q (w 0x79c0ea806c9e07 0x3c260ca8ade9e0b 0x2ca785c1fb0671 0x358c33040b38c9a) (w 0x193432f836306ca 0x9e413d80d89ac7 0x342c45681fb0476 0xe3c18c833b067a)) (q (w 0x261a06cc1831416 0x9e613483451daa 0x2864409427b8216 0x3c3e4be88689e1b) (w 0x3c46330864d1021 0x20926a3c3451a8d 0x14cc2898f139e22 0x19fa78ac38f06f2))) (q (q (w 0x16842f386951532 0x14545ae8ba29533 0x20445af8bbd0a36 0x3c5e3d8881f104a) (w 0x209478cccd31041 0x204c3f78f131e2e 0xe141bc838f1e27 0x60a78bc347068a)) (q (w 0x292c40b4a0b9416 0x83c2ca840f0826 0x13942be81150c86 0x2ef4285850d0612) (w 0x17f43958b5d16be 0x1934788865f0bea 0x20843f7881109ee 0x20943b888151032)))) (q (q (q (w 0x5b440e87b11026 0xd1c1a283850216 0xde41c78f170aa6 0x29c03e803a841f) (w 0x1a120bfc16b02fe 0xc263118a910ad2 0x60c01d81e100f9 0x218c18485d080fb)) (q (w 0x292c0bf807d093e 0x13741bc8347068a 0x8dc2cf8f150216 0x127c01d41e1884e) (w 0x142454c845b10c6 0x1f2184c4270b3e 0x7840bf88ad0102 0x8dc26e83091496))) (q (q (w 0xe140858015084e 0xde41a383451e2a 0x1f4007896080fb 0x39aa03ec20f071e) (w 0x1f2c46288a300ba 0x37d42e840819012 0x33bc2d0841f086a 0xcc410082a90bd2)) (q (w 0xe3c1bc834507be 0x5fe107807d0446 0x37d42e282cf0551 0x27bc13084350402) (w 0x2cac058854e83c3 0x292c34a867f0d02 0x25bc2d0859f0ba2 0x8de0858345070a)))))))) (q (q (q (q (q (q (q (w 0xb3e20f8a4b1531 0x21aa184c5d10b3d 0x1934432885f05ea 0x235a22dc65f0c7e) (w 0x80411f845b0102 0x17442ce85ef0bd2 0xb3c4918309081e 0x88c0bf81e1046e)) (q (w 0x83c1c7837900fa 0xd1c1a283850216 0x1a142b6867e80fb 0x8042f482a88103) (w 0x1f20bfc3df0662 0x384478941e18726 0x8ec78583df10ee 0x10a424880d904f6))) (q (q (w 0x342c78a83850066 0xe41c7839306f2 0xce08581e1063e 0xcf426880730251) (w 0x3c2c0fd83e1115a 0x784685810b063e 0xc7c685803319b2 0xc7c640810b03c2)) (q (w 0xce0f08d0b0216 0x74c24c8ceb0305 0x4a4755818281b3 0x36628480d902d6) (w 0x5260a48a0b02a5 0x8ec015803101b2 0x342c4938987071e 0xde401984dd063e)))) (q (q (q (w 0x3660858f1503c2 0x52406c8a4b1e25 0xe1411d802b0062 0x261c1c7839306f2) (w 0x3c54019892709ba 0x42c0f0831f1a16 0x207451b881681b3 0x218c6fa88231042)) (q (w 0x33a40a48435010e 0x22b419e8b290296 0x249c06c8f0b03f6 0xe3c01984dd09d6) (w 0x78418f8d0b06f2 0x52019c10b1e2a 0xb32043c04700d6 0x35140ac40d98092))) (q (q (w 0x1dfc74a865e8293 0x26620b5c6471d0a 0x1b0c4fb840b0e8a 0x19240cb80c7127e) (w 0x31742b28b65090e 0x29643bf86650cc2 0x29bc61082b516da 0x74e0e384fd0a3e)) (q (w 0xf140f0c11b1e0d 0x121c324864d127e 0x1b0c38786650cc2 0x1b0c3a285650a96) (w 0x157c0cb8b6516da 0x1912107c1c709fa 0x4f400d80f901be 0x95c6b240df8272))))) (q (q (q (q (w 0x19dc15a8c308447 0x47c58d42378ce2 0x204a13dc4e509c6 0xb3601a8957043e) (w 0x21e2167c53d1585 0xaf4339430989ee 0xc5a198c3b906c6 0xb3441683b98406)) (q (w 0x32c432f42cd81ce 0xbf4326890508b7 0x127e1a283dc8933 0x37cc43186070b41) (w 0xfb40d68c648adb 0x3a922cac77f07d6 0xde43d648778c26 0x1184259863a9333))) (q (q (w 0x18f430c8a3e88c3 0x64433a4a0b8c72 0x268a0c8c3bb06ca 0x62472043bb8606) (w 0x1f2c1bf87b09347 0x27b448f4a3799c2 0xdf43d8491f93de 0x2ca61d38e1c9533)) (q (w 0x317632485f50cb9 0x320617282dd127d 0x1f62677ce2b00f5 0xb0c64d4d4586f2) (w 0x9246d989d1065a 0x2b7e1db8ade9937 0x35026d9c90510b5 0x19343224e2b81e2)))) (q (q (q (w 0x42421384dc9cd7 0x182c3018b349d2b 0x2f0e3298bc29d4b 0x16c755c2e504e9) (w 0x186412385b29e0f 0x3c5652f833c9e27 0x1f6278bc6f504a1 0x31d278dc85b0702)) (q (w 0x24f44074f1d8046 0x3c343f781390236 0x1ec440e81b909ee 0xe444098b6712c2) (w 0x41408683870636 0x3b7c3bb431b81ce 0x218c2f3867f115a 0x6042bc8dd7098e))) (q (q (w 0x26b20c0c0e70a02 0x6041cb89011a22 0x119c2da845e9a23 0x7b405480cd1656) (w 0x218c24b899f098a 0x1a0433f854d0bce 0x1a1c47d85290a02 0x7b67168812819b)) (q (w 0x14b6343852d1bd1 0x344418882fb101d 0x14b429480e7101a 0x332688c68711f6) (w 0x14a41ac81811202 0x344434388fb0a5a 0xfd46eb847e819b 0x1a1c47d80cd07fe)))))) (q (q (q (q (q (w 0x1a1c55088fa8303 0x117c0bb843886b3 0x43c0078029033a 0x267c262840303d6) (w 0x14a43438501092e 0x1ffc5654029871a 0x218c1ac83d107f2 0x3341c681810052)) (q (w 0xa629486870a02 0x131c54788a90cfd 0x7a429486870af2 0xfd433f40cd8a02) (w 0x375c43185e7019a 0x33634388fb03d2 0x5de550877307b5 0x5da0c0c579098e))) (q (q (w 0x5de343818103ce 0x10e42da83db0cfd 0x53422f8467009a 0x125c4cf84c503ce) (w 0x3341cb817710c6 0x23ec296802901fe 0xa629485010d0e 0x1682066c9091285)) (q (w 0x3320a6c41f0772 0xc6c014884101ce 0x8e40fd85bc8053 0x218c3028826819b) (w 0xa429484dd0836 0x96431641778a02 0xa7455685ed05a6 0x33044058203104e)))) (q (q (q (w 0x5dc72b8841125a 0x107c20788d50ec6 0x137420d88630842 0x5de28085290052) (w 0x15ec4b08ee11045 0x165c2c8820313ca 0x103c40685ef1042 0x137420f852d0842)) (q (w 0x23ec2f485010a52 0x137420d88630d0e 0x520c0c5010a52 0xc7c68588891b8a) (w 0x67628084dd0842 0x67418c817f12c1 0x140426e842107be 0x20844be882282ff))) (q (q (w 0x113c6fa8203033b 0x8e6343840f131a 0x11642288b050339 0x80c18c82390292) (w 0x2bc16880150402 0xe4c0bf88ff07c6 0x103c0c0838706f6 0x17a42968421083e)) (q (w 0x179c33f867d0a9a 0x137420d886311f6 0x5dc29485010d0e 0x27b475a40298052) (w 0x5de4ae85cd0aea 0x391a0bfcedb061d 0x1dfc6ef893f18ca 0xeac2ca418198c6))))) (q (q (q (q (w 0x6767098ddf0302 0x377c57280271499 0x17dc10689fa8473 0xb4e08d88c085a3) (w 0x19cc06d81f31621 0xedc4e58d71139e 0x2c3a18cc3310046 0x19cc2f181f501ba)) (q (w 0xcc401189cf06ca 0xca40c981228637 0x16e46714123865a 0x1a6c02a844a8663) (w 0x292449f86bf096a 0xb7417286c280ab 0x2b6c0768a6886b3 0x19243bf82110412))) (q (q (w 0x116a1dcc6650cc2 0xa3a1edc64d05fa 0x36ca1f1c0770b96 0x100e10683f999fa) (w 0x27c221cc9c313ad 0x16dc2f6444f9d0e 0x2cd42e88295155a 0x10942ce895706d2)) (q (w 0x137406e8e95083e 0x242407389f10a06 0xbf4326865f0bde 0x814409837d10b6) (w 0x1ee41fc82030416 0x9a40b6878110e2 0x2204295840310fa 0xfe60758e5c852b)))) (q (q (q (w 0x14341b482bb06c9 0xfe432f85fb0e56 0x261432682fd18c6 0x204c1be885b0577) (w 0x5b43c0887510e2 0x3a942d044519102 0xa542a9845088b3 0x119e20f8a4a88a3)) (q (w 0x36ba23fc20518f1 0xa5423f84510416 0xfe45f188fc852b 0x10b42ec872888a3) (w 0x11444f88e870c8a 0x116420f887310f2 0x81432f851b0a2a 0x24244c282030416))) (q (q (w 0x216c6d982fd0c9a 0x22043c0887510e2 0x5b41be887d10f6 0x266c40982950806) (w 0x15214ac29510f6 0x23c419682c3023a 0x14fc32185830b02 0x38dc17a8a670b66)) (q (w 0x248202ac249085a 0x11462d084038c9a 0x1316298841b19d1 0xa5614a8db11059) (w 0x2cc41f68e9107d5 0x165e65f8c768a5b 0x3b622dac3ad17f1 0x13dc46145b9874e))))))) (q (q (q (q (q (q (w 0x16e62dc8e1c8bc7 0xfcc290851918c9 0x6e450d83b114de 0x22443d085b90fd2) (w 0x237409f45199166 0xec41d782ff062e 0x3c450d831107e6 0x332c09f45b98372)) (q (w 0x2e0417e82fb056a 0x16e450d831107e6 0x22443d080f10372 0x208a2f1c5e31166) (w 0xdf44354729872a 0xbf432681068fff 0x22261be87e8820f 0x3ac439288a990d6))) (q (q (w 0x1e8441e8d891046 0x237646888b31122 0x1984326837710d5 0x24fc2fb8ec091ff) (w 0x1e841f588ff0a42 0x1dfc66988b31122 0x23440de81ad11ba 0x237641182e31432)) (q (w 0x9dc0c482bf1c81 0x21fa47fc3eb04e2 0x3be44b749019256 0x276414d82010502) (w 0x33a24c6c4270452 0x208a4cdc41f0a66 0x87c4ec499f86e2 0x1e3c18849c38462)))) (q (q (q (w 0x273e18181851476 0x384286817117c1 0x6141f6865f0cc2 0xe84181832b06ca) (w 0x22cc44880e18c9a 0x3a0c60989d882e3 0xe84602878e9493 0x95c7308e009497)) (q (w 0x1ca43f44a4d869a 0x232c1718a23151f 0x270c4114aa1900e 0x86c11589d89387) (w 0x74e0e98b768437 0xd1c46e8da31239 0x283c1118cdc8457 0x29c1a3849b13b2))) (q (q (w 0xfba24dce0100e2 0x283c526839f05b2 0xfbc6ce89d887df 0xd1c0e0822b100e) (w 0x201c10d887f11ae 0x8ae46b887f0456 0x8ac1f7c0330fd1 0x1f240e983ee8457)) (q (w 0x8ae43f88d70456 0x8ac1f7c3911045 0x389c435422b91b2 0x8ac1c987e906f6) (w 0x2ca47184acb90fe 0x8ac56588d71623 0x2c4446c422b90fe 0xdec4354acb90fe))))) (q (q (q (q (w 0xe3c4114b119672 0x2b2c46b8b110fd2 0xc7a565c87f11b2 0x2b2c3e483471386) (w 0x236459c8e309387 0x4143e4810b0fd2 0x208a4e1c87f1386 0x1f22565cda31df6)) (q (w 0x249c18f834717ba 0x1fa43d188071596 0x249e43f89c30066 0x127c24d893d1d35) (w 0x270c0198927068a 0x249e6e686688937 0x8ac4658dcf0935 0x30444ec422b9386))) (q (q (w 0x86c18f810d020a 0x235c46e8807068a 0xcc3f4822b07de 0x208a10dc9c310fe) (w 0x86e10d822b8706 0x191c43583c911b1 0x91464c449b8c9a 0x23762188b1b0e3a)) (q (w 0x198a4e1c1b71abd 0x194c4a04acb8bde 0x27ae1de89ea9283 0x21540b883ef11ad) (w 0x21ac115887f0436 0x2e2210dc82306ee 0x7460a422b873e 0xfb41f98193017e)))) (q (q (q (w 0xc5c0e38139027e 0x1a921f7c31105fe 0x30cc5dd4b119d46 0x2f8617e83689777) (w 0x27da5f1c98510d5 0x3b2c16f8af705f6 0xfcc50d85b90622 0x6ec45988910f42)) (q (w 0x29a257bc21b107a 0x2fe610d883d0a3e 0x39c5fc837f11ad 0x2fe6411837d0fd2) (w 0x304e10d83111079 0x2fe443582fd01ce 0xa4a5fcc21b107a 0x283a60ac07706aa))) (q (q (w 0x1ac03889d9115a 0x208a63cc34d0f46 0x297443f8c998716 0x15d2394c7290fd2) (w 0x8744c04ccb8a0a 0x3d471286a49303 0x33fc1d283a30962 0x21ac3f4890916ee)) (q (w 0x1134411837f072a 0x107c45084bb09f2 0x1ca445987a1081e 0x86c41e8c9910fe) (w 0x338e1148e0299bb 0x201c66eccdd1046 0x257c40347298e52 0x1f240e388231432)))))) (q (q (q (q (q (w 0x8a42d04cfd8a0a 0x37dc31b88070bde 0x12ec0368c270c22 0x33f44508a5b1046) (w 0x154c34a8bf909ba 0x24fa52dc87f0e52 0x287c6208515032e 0x22a250fc2df07d2)) (q (w 0x22443d08b77020e 0x208c39488d71166 0x22a610d883d10fe 0xe941d181d11309) (w 0x309e0e08ef483a3 0x309c67ecebb0fd1 0x318c45481d110d6 0x107c45084f90962))) (q (q (w 0x22443d0887f14b6 0x22a639488d71166 0x199428d87271721 0x296e6488c6313ae) (w 0x191423b81f70b09 0x241428d851518c6 0x2e4617e89850c9a 0x20f445988911db2)) (q (w 0x1ca446b85870436 0x22a64cf88a89a23 0x1fa44548a5910d5 0x1ca639488d71a22) (w 0x8445e88b490b21 0x330447388e5197e 0x326443f81c11992 0x22443d084dd081e)))) (q (q (q (w 0x234452188d71166 0x20f439484ef17f2 0x14fc36f48a98436 0x288c2588c4105be) (w 0x235a4cfc4ef0382 0x21fc5218bf99932 0x20f439488d1133e 0x1e8444888b30436)) (q (w 0x317c11b863a9a23 0x14742b18bc7035e 0x12ec2bf89370a7a 0x141468888a0846f) (w 0x21fa2bfc8c31152 0x33fc4358af706ea 0x15fc3e484fd01e2 0x290c46b821b107a))) (q (q (w 0x1ffa2bfc72911a2 0x234441189f30c9a 0x1ca6394857f0fd2 0x1ca446b857f151d) (w 0x1ca61c488228aff 0x86c41e89b30fd2 0xb7c644820e9153 0x242c76583f314de)) (q (w 0x144c454887f038e 0x14cc2bf48a98afe 0x21aa547c8a911ae 0x3c418882fd06ea) (w 0x86c41e8a8f0fd2 0x20f2454c8a911ae 0x22a443f821b0bc6 0x23422f1ca8f0fd2))))) (q (q (q (q (w 0x22a610182291d7e 0x15fc2898a4111a1 0xa4c4c685a2951f 0x18ec16183ea931b) (w 0x192c2fd8ca7127e 0x348c0da866518c6 0x12ec27c8ad90cc2 0x2a3c4c685cd1142)) (q (w 0x144c45988910f42 0xdc4454887f0afe 0x384c6478664931b 0x7240da864b0c92) (w 0x22443d08ad90cc2 0x22842bf85131166 0x21fc63c807710aa 0x1f242a9837100da))) (q (q (w 0x6743f44a8f8bc6 0x2bde45988910f42 0x178c3e4834d10aa 0x21fc547898d06fa) (w 0x2b6445045e386e2 0x14d40e0860f12ba 0x178c24e837d0fd2 0x154c1b8887f1152)) (q (w 0x208c32c857f0a26 0x14d62bf851317c6 0x136626c84db02b9 0x136e29a8cdd11ad) (w 0x38ba2f1c53517f1 0xad436f88c30a7e 0x1e8453e84b11446 0x15fc28988b31122)))) (q (q (q (w 0x21fc0e0821b107a 0x15fc29987e90bc6 0x136c468853511ae 0x14d6329831a89b7) (w 0xc622f1c37f10d5 0xf043f443198ca6 0x17ec3258389143a 0x199463186611046)) (q (w 0x22443d08c9911ae 0x201c2bf85131166 0x183e10d883d09b6 0x183c43f8a5d19f9) (w 0x235a450c4db100e 0x228443589851542 0x144c2a9860f10fe 0x21aa26dc4db0afe))) (q (q (w 0x86c41e82fd06e2 0x3c460988230aff 0x20f43e487290fd2 0xe543f4460f8436) (w 0x86c41e87c919fe 0x178e41185e31046 0x14d2394c37f1045 0xbf44848905074e)) (q (w 0x19140fb82ba9143 0x22cc44887a1120a 0x304c07880f309b6 0x20f43e482fd0c9a) (w 0x178c46b88a98436 0xcb40f98f1c931b 0x28ec08d8e131206 0x2dfa547c2fb1736))))))))) (q (q (q (q (q (q (q (q (w 0xdf408887e901e2 0x3b2c5478855135a 0x236441188c309ee 0x22cc44887a10a32) (w 0x235c10d883d0f92 0x21ac307887f0bc6 0xf0450e4519931a 0x178c46b48c39bbe)) (q (w 0x208c45487fe8bc7 0x329a3ffc0f10fd2 0x286c3bf89011702 0x197c45988910f42) (w 0x208c3e4895f153e 0xc4432089f311a2 0x183c1ae883d10fe 0x208c444821b0a32))) (q (q (w 0x86c41e890910d6 0x86c41e87c90ffe 0xc6c48245198bc6 0x22443d085e39212) (w 0x20f41d3865305fa 0x3334465460f8436 0x23d430788d909b6 0x1ca6394886b1046)) (q (w 0x232c2818e8313b1 0x23623e4c51909b6 0x318c46147ff9c3a 0x2bdc46b48898efe) (w 0x39c55248a98e52 0x146426d88cb14d2 0x86c41e872911ae 0x1f2436e88d09187)))) (q (q (q (w 0x1e8428188c30a26 0x136c46588b31122 0x235c10d883d0a32 0xe743f48af50e52) (w 0x215439483e70436 0x2224403439d9152 0x22cc44887a1073a 0x235c3f4821b107a)) (q (w 0x148447e439d8e52 0x3d407683b90412 0x334c3bf89031476 0x21541ec87fe8773) (w 0x235c1ce839f1152 0x28fa1cec37d0e52 0x18e431e81890586 0xe761ce88228dbb))) (q (q (w 0x3a3c0ae8223185d 0x14640ef834d18f2 0x1fa23ffc4db1196 0xe8c1d287ff0302) (w 0x1e84594810711b2 0x20f441188b31122 0x235c0b888550436 0x140c1ce886b0e52)) (q (w 0x1fa628c84db1196 0x18ec5cb8e6f0c41 0x6041f98a3f1c82 0x197c1d183a50be6) (w 0x1e8430782e3020e 0x4b426d88b31122 0x1fa4403864d0a32 0x235c0b8821b107a))))) (q (q (q (q (w 0x5c61ce886b0e52 0x146426d85031195 0x126c56288d8873b 0x21fc0f4865f13ae) (w 0x136c465851902e2 0x1e8c17688228937 0x15ca307c17110fe 0x21fa394c68b0a9a)) (q (w 0x208c3f4c17106e2 0x22c40938d1a8fff 0x14640b8887f0f46 0xedc2f148a9814e) (w 0x21ac17e88a910aa 0x1ca446c86470ffe 0x21fc0f488910f42 0x136c465851902e2))) (q (q (w 0x86c41e88d7073a 0x21ac4dc88d88bc7 0x136c465898514de 0x144c46b817110fe) (w 0xe7c55245e38bc6 0x107c18d80e70ba2 0x16844358311061e 0x8841b8857f1492)) (q (w 0x144c2f787c91046 0x22443d08a6f0936 0x191c10d883d073a 0xd2c0f48ac711b2) (w 0x232c0b8887f0a32 0x313446888d709b6 0x7a41a58ac711b2 0x232c28c817110fe)))) (q (q (q (w 0x235c2f1860f09b6 0x7cc54682508637 0x44405a832d055e 0x126c0ab80710bee) (w 0x9a41aa82830512 0x5c443f81e90f46 0xe7426d88cb0a32 0x80c10d883d05f6)) (q (w 0xc643f4886a8937 0x20f417d88910f42 0x17422bfc8230436 0x261477c8513134a) (w 0xdc46a4886b10c6 0x5c443f81e90d16 0xe7426d88cb0a32 0x15fc46c439d91ae))) (q (q (w 0x201c6c48823073a 0x39c10180230936 0x215417d8903061e 0x183c10d883d0636) (w 0x21fc64c88d70bc6 0x44c072417182e2 0x1c2c34f86db01d6 0x1e1c01e83c30e1a)) (q (w 0x3c3b18deb0ef6 0x29b4024804b0026 0x39605680a5015e 0x86e0098a1b15a5) (w 0x5b45378ead13ad 0x150c4d787870f22 0x191c339861d0cea 0x37ac3d58341073e)))))) (q (q (q (q (q (w 0x1e8a18dc0490096 0x86c3b5831b0b8a 0xe7c02686730c22 0xf1c4ab86470f2e) (w 0x1eac009800f0682 0x86e024804b1bd6 0x1ddc3b78e491bf1 0x1b45f7834d0aa6)) (q (w 0xf4323821b025a 0xe7c19e87870f22 0x3c1a083c712ae 0x12c6f587ab0026) (w 0x77c4d3421b8092 0x1dbc2818e490ed6 0x1b45f7834d0eee 0x11c3c38791007a))) (q (q (w 0xd041e38957067a 0x37ac3d58013001e 0x258218dc0490096 0x4c007839d872a) (w 0x1daa10dc21b0f4e 0x2b4c10d849b9436 0xf1c4ab839f0636 0x12c009800f0682)) (q (w 0x2b40528a6d0092 0x1daa10dc77b015e 0x77c0c28b5d02a2 0xc4407381550352) (w 0xf4009800f0092 0xbf402387870f22 0x1dba18dc5030c9a 0x2fbc3bb831b1c02)))) (q (q (q (w 0x86c025877b0092 0xd0218dc0a50f4e 0x2b418d84db87ca 0x86c1f3835f015e) (w 0xc6e025877b0092 0x30cc5ae8db9127d 0x6143c38791007a 0x35f419b451985fa)) (q (w 0x14643b7834d0512 0x1984101848f0a2a 0xc6c56b89050cbe 0x19340238013001e) (w 0x1245f787770436 0xc6e3d3804b0ef6 0x2c4228cc39f1555 0xf45af8bbd16ba))) (q (q (w 0x16b22bfc7870f22 0x3a4c3958a3d0bae 0x119c0b8878b085a 0x154c1ed879f1a5e) (w 0x1343c38791007a 0x33fc3b5848f0ef6 0x119e00780130436 0x119c56b85191215)) (q (w 0x24143b780e701e6 0xbf42bf831107f2 0x2bcc330865f0ef6 0x1e5c0098ad3001e) (w 0x126a233c21b0c9a 0x342c1cf83e500fa 0x2b4c23387770682 0x3c02483e70636))))) (q (q (q (q (w 0x2bc056804b0026 0x1e9c10d835f0ef6 0x1dec1a18d0a80fb 0xd041fa8d0a8637) (w 0x1e0c3bd804b0092 0xe743b5407d80fa 0x255c03e82e31446 0x1daa1cec013001e)) (q (w 0xc444b080f1072a 0xd343bb8ad305fa 0xe741f2c76f1daa 0x4c007821b0ef6) (w 0xf943bd439d80fa 0x1f4009800f0436 0xfd61cf8a1a87cb 0xd741c983410ed6))) (q (q (w 0x1dec025804915a6 0x1f44ab83e504d2 0x2582233c013001e 0x1ddc758879f0c12) (w 0x23ec1f2846717de 0x86c3bd804b0092 0x1f41ce879b0d0e 0xcf4009800f0ec6)) (q (w 0xe763bd804b0092 0x1241ce866b09b5 0x1dec05780ad0096 0x1daa1cec21b06be) (w 0xd2c5698bf1071a 0x1dec009800f1a16 0xc6c3bb82fd00fa 0x1e2a03ec21b073a)))) (q (q (q (w 0x1e5a10dc79709e6 0x3c18dcad709de 0x16d44ab439d8026 0x3c1bd83750eee) (w 0x1e1c3c8803d0026 0x137c4e543e580fa 0x1e5c1f289551282 0xa403e8013001e)) (q (w 0x240c3bb439d873a 0x86e1ce821a87cb 0x1240f48aa702a9 0x1f417d84eb008e) (w 0xd5c55380d8873b 0x1f417d84eb0642 0x1e7a1cec777073a 0x13cc1dc878b0aea))) (q (q (w 0x5540ef87970ed6 0xe74134831101ce 0x3c024877705f6 0x1e1c3c8803d0026) (w 0x13ac03e804d008e 0x29b210dc21b0f4e 0xfb44b083a106ee 0x2bc05680a5073b)) (q (w 0xd444ab81a900fa 0x86c082815501b2 0x4c023804909d6 0x4c0078af3001e) (w 0x86e009800f0636 0x153a18dc0db09c9 0x1a543404467815a 0x29b41cf83810937))))))) (q (q (q (q (q (q (w 0x7744ab8a4b07da 0x2943c38791007a 0x3c56b80af015a 0x5540d484670026) (w 0xc3c023804901ce 0x119e03e877705f6 0x29423383ff03dd 0x39c0aa80d9015a)) (q (w 0xbec18880470092 0x1e9a1ffc07d0eee 0x25045368ce106ea 0x2b405280af00fa) (w 0x3fc0ee815488cf 0x1b429e84670ed6 0x11c02483ff0f56 0x1e5c009800f15ae))) (q (q (w 0x7bc1c7877287ff 0x41406c815506a2 0x294023804907fe 0x6cc09c43ff815a) (w 0x155c2724467822e 0x136e03e811b0272 0x25bc3cf85f70c6d 0x1d8c34286110bd6)) (q (w 0x301c27285550a7a 0x2b4009800f09ba 0xe244b044df8a26 0x1a243d38a590ed6) (w 0x272c3c187630d02 0x4c00789550742 0x1d8a28cc39f00fa 0x137c4ab83ad0936)))) (q (q (q (w 0x153c28c839f0f4e 0x46c26d80e7015a 0xffc569821b0f2e 0x4c0078ad700fa) (w 0x3c41bd87768937 0xe04009800f0ed6 0x153c28c849b09bf 0x1e5c26d811b015a)) (q (w 0xffc569807d0436 0x126e009800f15ae 0x3e428f837b0f4d 0x4f400d86a10d9a) (w 0xc0c2ab877714da 0x30ac6ba8305060e 0x2943c3803d1462 0x1f408d80af015a))) (q (q (w 0x4c0078ad70f2e 0x2b5c3cb84db0936 0x4c1ff8ad3001e 0x29643b540f98436) (w 0xe1c1c289550f4e 0x126e009800f06de 0x136e009800f15ae 0x146603e821b059d)) (q (w 0x14c43cf842509b9 0x26cc32e876b0bee 0x1d4c34086890f4e 0x1340258df50a9e) (w 0x2b403e8d75073e 0x136c3bb85190ec6 0x2b5c1ff8ad301f2 0x15922bac013001e))))) (q (q (q (q (w 0x19245448b13038a 0x1a0434487a7130a 0x139429b853f0a72 0x1e1c3c8803d0aea) (w 0xbec19682bf073e 0x1f410d8d750236 0x136c3bb85190ec6 0xffc56980f90f06)) (q (w 0x15d6009800f15ae 0x1e7c2bfc0f317f5 0x14e43c580e508c6 0x23b4272842d0a7e) (w 0x35d415f804d008e 0xcb4124876f0496 0x39603e811b05f6 0x4e409e801b0d3d))) (q (q (w 0x2a241e181c50e1a 0x118e3c38791007a 0xe343d3898501c9 0x15d40b88e2b0ed6) (w 0x1e0c26d87770a32 0x3e410d800f15ae 0x4c1ff8ad300fa 0x83c26f87a681cb)) (q (w 0x2941d083a914da 0x137e03e80af015a 0x37ec1f882b30d7d 0x14e406084df065e) (w 0x4f42af85650036 0x71c47484f10272 0x1e4401e811b01ca 0x2b4c0078ad70f0e)))) (q (q (q (w 0x1f410d801307fe 0x1f2072c79701f2 0x1daa07cc0e707ca 0x4c0078d410216) (w 0x3e43cb80e700fa 0xffc569800f15ae 0xcb2072c0e50026 0xb3c03e40f98b56)) (q (w 0x2774013859087cb 0x1ddc24d878287ff 0x7409c897f038e 0x126e03e821b0036) (w 0x1dac1c689850f4d 0x6ec2ab87830786 0x1c3c009800f038e 0x1e4415f803d0d86))) (q (q (w 0x1f456089148787 0xe7c009800f0ec6 0x245c05f846089bf 0x9243b7849b0b9a) (w 0x107c26f82bf0b56 0x10ec02680470f22 0x23b4272853f0a6e 0x14240078ad707ca)) (q (w 0x1f410d811b01ca 0x15ba230c01315a6 0xafc2d58917017e 0x26f226fc43b0f22) (w 0xb0c3a7846319f2 0xc14183830317d6 0x126c26f832d122a 0xf4230879f1936)))))) (q (q (q (q (q (w 0x23b41f287870f22 0x39428484e50a7e 0x1f410d8ad30236 0x1186009800f15ae) (w 0x13402585cb0b81 0x327c02888dc88c7 0x11843d184630ede 0x23b421d8787007a)) (q (w 0x39428484e50a7e 0x1f410d8ad30236 0x1186009800f15ae 0x1f43c387911941) (w 0x93423187a289bf 0xe1c3d3446380fa 0x159406f87830a3e 0x7144ea80c10d9a))) (q (q (w 0x118c24d874f0d42 0xc1c3bb84df0ede 0xcbc3208643060a 0xf42308a311aea) (w 0x1424272853f0f0e 0x86c569811b01ca 0x4c0078ad700fa 0xc1675c807c81bf)) (q (w 0xc144e383c30659 0x71429f807d0236 0x1e0c1c687a70aae 0x4c0dd876b038e) (w 0x139406f813d001e 0x2b5c56983e50236 0x4c007807d0436 0xc161198e1e81bf)))) (q (q (q (w 0x31c211ec05d0479 0x37c3cb43c383ee 0x4c007839c81bf 0x1f405780ad014a) (w 0x255407087a6873b 0x7043b583790726 0x255c3c38791073a 0x136c009800f15ae)) (q (w 0x332435a43e580fa 0x29b41bf877288c3 0xbec188830f1496 0xf43c3879100fa) (w 0x118e05680a5015e 0x288c472851f08c1 0x292c474878f0382 0x86c17d8311061e))) (q (q (w 0xf43c3879100fa 0x126e1be877288c3 0x118c3d384610ed6 0xc441878a4b14da) (w 0x1e1c3c8803d12ae 0x2b5c05780ad014a 0xbec3cb8013001e 0x118603e83e50eee)) (q (w 0x1e4401e8ddf11f9 0x147c33086490f0e 0xc44011877f1992 0x118e03e82fb061e) (w 0xd5417889ff0f45 0x8243b782f50f3e 0x2584231820503e6 0x12c28f86610c7e))))) (q (q (q (q (w 0x1e2c009800f15ae 0x39406f87970a0a 0xbec187820308c2 0x118e03e83e50eee) (w 0xcb413581cb1b3d 0x8143d189f101b6 0x2b8c1aa876f00aa 0x8c231876b03ba)) (q (w 0xf4188830f01ce 0x12c02387870f22 0x3c56b8321015a 0x14143c5812d0026) (w 0xbec07280df0f2e 0x1f410d83e50eee 0xe2c3b940df88c2 0x37e06f87a708c2))) (q (q (w 0x4f2072c3830ee5 0x3943c141cb82ea 0x29b41bb877281cb 0x29405780ad14a2) (w 0x2be03e80e50f2e 0xe72056c0ad02d1 0x1240aa80e50352 0x1d9c2818105008e)) (q (w 0x255a057c0df015e 0x5540d481e91a7e 0x1d9c188850301ce 0x4c007804919fe) (w 0x1ddc17d80df008e 0x26c2072c07d015e 0x2320b4c0470092 0x1a2c6a480890712)))) (q (q (q (w 0x272c3c1876303c6 0x5a4569811b14a2 0x14ac03e80a50f2e 0x4c4aa80e50ed6) (w 0x1e7a044c0df001e 0xf6c6fa85ef1dde 0x24143d1865f0406 0xe343d385770c9a)) (q (w 0x29444e587830ec6 0x2b4c3c587970236 0x13402585030a02 0x86c057877701be) (w 0x4c072876b00fa 0x39c484404b801e 0x2bc3bb804b0112 0x12e009800f12aa))) (q (q (w 0x25a2026c18707d9 0x12407887670a06 0x1daa044c0e7008e 0xbec188808906e6) (w 0x37c057877700fa 0x12c3c1800f0026 0xa9c1bf87a68113 0x1e7c1b680810772)) (q (w 0x1d4c29384dd12de 0xf9c06c835704d2 0xfb41cf80ad0642 0x11c02481550352) (w 0x1d8c07887670a06 0x1e4401e87870b6a 0x4c3b5831101ce 0x1ddc17d8089001e)))))))) (q (q (q (q (q (q (w 0x37c025807d015e 0x179c1568772811b 0xb6418782030bd6 0x140c0aa81a907e6) (w 0x11c02480e701be 0xbec18880f10ece 0x2bc3bb80130ed6 0x11ec045807d0112)) (q (w 0x204052800f011a 0x5540d483ed073e 0x3c43b187670a06 0x1dac18885b501ce) (w 0xf4009800f0092 0x37c02387870f22 0x1f4057877705f6 0x3e025849b0112))) (q (q (w 0x173a009c5a50ba1 0x1694316403d8b4a 0x1262dd8170808f 0x18a2025c5c502e1) (w 0x1694133407d8b4a 0x2262e381708103 0x5c2045c5cb02e1 0x9740b8408d8b92)) (q (w 0x2b63118170814b 0x5c2057c5b702e1 0x9640b840d984c2 0x3964f7817081bf) (w 0x5c20b4c9e302e1 0x2be40b84187960a 0x86e59d817083c7 0x5c212cc26302e1)))) (q (q (q (w 0x310c0b8425d897e 0x98e66f817084c3 0x5c2133cd2b02e1 0x21340b842a79afe) (w 0xe762d28d4a855b 0x5c21dcc6fb02e1 0x37fc0b843db8b7a 0x11866fa817087cb)) (q (w 0x5c2231cda702e1 0x28940b8449b9522 0x136e4988170897f 0x5c226fc8b902e1) (w 0x2a140b844f199ca 0x146655481708a13 0x5c22bacb9d02e1 0x34bc0b845b5931e))) (q (q (w 0x16ee73281708b6f 0x5c22decd9f02e1 0x169459545c19cda 0xf8e1f181708b8b) (w 0x5c22e3ca1102e1 0x247c0b840cd819a 0x16962d28ecc82e3 0x301a2e4c6110095)) (q (w 0x3c00a45cb8162 0x4445bd8a6a802b 0x35722e7c42d183a 0xc3c2bf864b0412) (w 0xfe44e386610cca 0x3c460745d199a6 0x183e0208b568bc7 0x2d2311c42f16dd))))) (q (q (q (q (w 0x3c44c40b5801e 0x18b600788ac8c53 0x22c2163c00f058d 0x3c176465d801e) (w 0x966007825885db 0x246a350c00f1819 0x3c68346b5801e 0xf9600783e48d9b)) (q (w 0x137a0eac00f03a9 0x3c4c344df801e 0x15d600785748df7 0x3362387c00f1cfd) (w 0x3c7084729801e 0x5c600781708e9f 0x29ca007c00f1e09 0xa844e042f785ee))) (q (q (w 0x16942e28d6e8543 0x5441e08e448b4b 0x320c1d583a90ea7 0x1dbe08d89ca8ecf) (w 0x31aa026c04d0f1d 0x49c05a47738c32 0xf8a3bdcb210eef 0x12fa1f1c34d014a)) (q (w 0x31642e74783869a 0x1ad23c3c617085a 0xff61aa83fd067e 0x101a399c7331c9d) (w 0xe8c57f478b8cba 0xe940d683ec8f1f 0x5bc2568afc8f23 0x333c1f583ed05be)))) (q (q (q (w 0x2272256c7910046 0x25740f981f705ea 0x12b41d18aff15fa 0x3b410188bf0f22) (w 0xbf448489050046 0x1f94667837f10ce 0x1ca2256c81f072a 0x2342e3859b02d2)) (q (w 0x1e443c7830e82d3 0x29f407680f5199e 0x223445588c91212 0x207a3c7c2fd0f32) (w 0x2724433878f0b6a 0x12b6466858d095a 0x1b7c1d1858907d5 0x2b5a2c6c57b0f22))) (q (q (w 0x1d4a3c7c2270432 0xe5443387e516ba 0x1e6444688ab06fe 0x207c5c483f30312) (w 0x233425688031af2 0x1d4e1c5887a895b 0x4fc09d81b71471 0x12fc74f8338836f)) (q (w 0x12b43a988cc8f2f 0x1d4e0ea815a895b 0x5da3cdcaa709b9 0xf2c31441778a0a) (w 0x18a21e5c1d503ca 0x5743cfc0710cba 0xd5426784d50796 0x133e30089508797)))))) (q (q (q (q (q (w 0x2562156c0a50559 0x12b440f44d58112 0xb7c1d483f0895b 0x1e867688a1a87e3) (w 0x12b646684ad16a9 0xcc23d1c3471cf5 0x191c3394331824e 0x1eae5108cca8f4f)) (q (w 0x1f265758ceb1359 0x1fa61e789f90c51 0x22c3ffc07707c9 0x208e3d18ad6900f) (w 0x36b241ec3530df5 0x1734503484d83ca 0x164411c859290ab 0xce211cc65f0c7e))) (q (q (w 0x3a9c18f486b8cba 0x22461a1831e90ff 0x1f9244cc345063d 0xfd450747a18f42) (w 0x390c3d0834510fe 0x89640f82250fca 0xfd60968af10271 0x1dfc290819318c9)) (q (w 0xfd453483f307da 0x3c43cc888d1156 0x2c9c3f282251072 0x17ec5df4225895a) (w 0x41c5af88f90746 0x3b2c455888d0f32 0x2f821fac4ad18c6 0x21fe28687a183ea)))) (q (q (q (w 0x26141fa83a31e3a 0x24240838b5f120a 0x22ac44687990c9a 0x219a1fac4ad1d96) (w 0x207c1fa889d86fa 0xfd41c7883887eb 0xa32112c225103e 0x16441fc85d10916)) (q (w 0x197c10882090c7e 0x12b21fac5f71d7e 0x1e3c40f45d193e6 0x21447688dca8f1f) (w 0x380403648a990ce 0x1d3c59b48ad87ce 0x39c1d181810fca 0xbf44848107030a))) (q (q (w 0x22b441180a71072 0x8fc4548a4d04b6 0x207c455888d0f32 0x232433085130f1e) (w 0x1b4433864d0ba2 0x12b41f382250f8a 0x3b4418180b2820f 0xa2403888ad10a2)) (q (w 0x22ac4468799020e 0x198432f848f0f1e 0x8943e288670c9a 0xa042ce4107895a) (w 0x21441cf8127066e 0x1f1443380ab07d6 0x2d416c878f044a 0x41c40f82f305d6))))) (w 0x197c2f785d11192 0x41e25688670c9a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,14942159955973048942596),(7,1144009973669503121),(9,128106527785063),(10,1327236),(20,139103322054782),(25,140200014946461),(30,128108407095399),(31,48383880929287),(35,139654017171559),(36,130857454583910),(37,130855172620390),(38,12961311758887716257744121076222435334),(42,17115778057366090004492059910343041030),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,7969822190145161535621),(51,69218235057809073017856133),(54,139653010686105),(55,7416370333286044696709),(57,65289410679056260041703569),(58,70125113957525223174881425),(60,6899911046515465175184),(61,900812294115631236),(62,131407344418919),(64,783718705347706983),(67,92919605436553),(68,128108474212454),(69,128106594902118),(70,128108473950310),(81,14942214005766452543494),(82,100616656707686),(85,35738087776304),(86,140203773485158),(87,131407277252710),(89,2535494342074613157980039253737478),(90,11678236816),(93,837725059920863261),(100,66496823744058005491163273),(102,71939498793110549451530342),(103,8560118005452542083217),(108,100616522457190),(111,92919941062758),(112,4612037335486569078839),(113,1144009423645032506),(114,125907571605606),(124,4095641094161493803030),(125,837769594772398143),(131,8264979115718981976129),(138,1764762774112797123438590556241924),(144,10256632915856673923090),(145,84023517550922875531362322),(146,10256777044239291965458),(148,10604445847),(149,12215107735),(161,125906229436456),(162,455615133428830169469295992983),(164,7969822202239789465736),(166,1062975419630133268),(167,55617340003333672759754888),(168,12961311758884995842554548889969729542),(178,8449388001413779628165),(180,129757741391974),(181,172884213733456384201409879786205105856518),(184,1044961021121601638),(187,125907571646617),(191,102266795630628),(192,309508586310090530989908664326),(194,549474892626935839),(195,1148547113166618726),(200,572024226845179935),(204,7969822189595405746312),(205,828762947555868816),(206,37781809852305973625200646),(207,869299194237894807),(209,101167352037535),(219,119792354467904463218101748528959822299140),(229,28110772063615235758661640),(231,1947304459941199242945950717706246),(232,20771337609741241701296168668869296134),(233,563003284097572889),(234,106114550341785),(240,396364600461156377),(241,1148547663123529830),(246,139104127287360),(252,727947130257991412769911849000),(259,59380406231075),(263,20937876475001057692959566288476381200),(269,1062975419899781222),(273,55617339989819574940057736),(274,1008899231706521625),(277,12818325545),(283,2576106206630961623926206187675654),(284,37782916814583531122999325),(286,3800358072196287201305),(295,10846928735012546469922),(296,10847144907794660253730),(297,10847144912193109418018),(300,869295343665283174),(302,70124449807177977076711526),(304,855784545454309478),(305,1031417234541813862),(306,100067035119783),(307,1031433177661751398),(316,100617462030484),(317,252568181017997329591599218704),(321,534841180249096177520994607154),(326,22972247214591635689095172),(330,1135012669750247465),(336,842269348928454819),(339,842268249416818790),(341,7121298996997744017558),(342,8449437548707537297510),(349,170157135778610025725789459990155465113604),(354,1053944579265757355),(355,12819243169),(357,729669461565677620),(358,105564190449728),(359,4685909892270431592473),(360,68726255165481),(361,1026875694313054231),(374,106114751766686),(378,463924643527991334),(379,62871263824369477196325004),(380,574462213456943489783199744164),(386,1058471819668267181),(388,105559089479705),(394,32439150084116),(396,314456719431473757373266567174),(397,423386749323091987),(408,4381495706021814930979194659872912),(415,7010591510957521100953),(428,14794640054826781884422),(429,55012803293035415825744020),(437,76775239019107007375679651),(462,94019519832167),(476,139103590490214),(477,6051266209990364848183),(480,14647012061240600272902),(481,982961265865299113312958595076),(485,995401632803266713),(490,842274297670394025),(493,130853226463334),(494,1031425481885687956),(497,7416415369282788204646),(498,70124818805112594830000230),(503,1967611632577615003517378703294470),(504,35737819275296),(506,309515538076306709070743805958),(508,3556974611),(510,77680605177708426292412569),(511,486445391383642117),(513,15905824827),(522,1459208065542299652),(523,11953940561512800755716),(524,1459221259950268420),(535,179226167279687),(536,179227241021511),(537,179227241136199),(538,1638599),(539,128106528039079),(540,1044961021121257597),(551,14623272696601146327750351938570469380),(552,1031432077814243387),(556,8449491596850666700864),(557,563017030409011237),(560,1148547110884655206),(561,9445881512849839677542),(563,3579064697305511960596),(571,14942340130748496445506),(572,65288783480752204265234580),(574,123615100264523036400721926),(575,3557105699),(577,4685936919364143300646),(587,140754468577477),(588,68726255214645),(589,1153061708111528038),(591,1031424932129874068),(592,118759403888793),(597,436899747295633425),(598,15033401440),(599,396364600662482969),(600,6510092305),(606,314456719652852702304954155014),(607,855785096552456294),(609,12396644407632368042000),(610,112713432015001),(612,123159329734856),(613,114912656949392),(614,123159329734800),(615,1139539913710575785),(618,129757741654118),(620,8154348190872022229128),(621,1071982616738316390),(623,7121267468501817434214),(632,828762947690086502),(637,436899746289025049),(644,8560181062994285076582),(652,8449433037409784758374),(662,119688341966159517262675974),(666,314456719542172236214033358854),(675,12913153249393756520478),(676,12913288357932669026334),(677,12913288357382577635358),(679,15034212510),(680,17047478430),(694,139103590449316),(695,60476360892425),(698,125907571744870),(699,3800425643785031442457),(702,166074578143053653856460278356494445051910),(703,454892702778204165),(706,14905446649199623692322),(708,56631425900591),(710,17115859162239356485234769938396348422),(711,454901499743821865),(714,309508586679029926511235014662),(715,119989614136321549061472262),(722,591788537934720968390391930983),(730,1139536611417333862),(731,1031433178601300070),(732,2576083920687165116235796510351366),(733,855784546662424678),(734,8781397832704889380886),(735,55531578957860),(736,855784545856962662),(737,3800466176732373262404),(738,131407545745511),(739,1062975417483559014),(740,108862792130662),(741,869299194237935786),(743,455617248938158356702622834761),(751,67077659254834),(753,3579064696205866115094),(754,166074080067982920634036317751200314540038),(775,212945636025510547506212257796),(784,13503584176538450182190),(785,12027741054104078958627),(787,102260554547225),(788,855784545856987280),(789,139654017663150),(790,140200551833744),(814,106115691372688),(817,69827377856604),(843,247607956609005874137090015236),(844,14352044320389790793794),(845,14499438098204019703812),(846,1825580282690812405835944039596036),(847,14647012050793696116740),(848,15369347237),(849,14794766178158820032578),(850,14610172612439680614406),(851,2150187987981889525463080228667396),(852,436900846807425041),(855,3252489),(856,3318025),(857,3350793),(858,106114751733918),(859,3219725),(860,65288746528717261757423752),(861,3350797),(862,14351918195407746891782),(863,14462598659850004201478),(864,14352044326988337143842),(865,14794640053176776130566),(866,15053020601789300105250),(867,15089787958356128956422),(869,3252501),(870,12148031637),(871,3350805),(872,3186967),(874,3252503),(876,3350807),(877,3219739),(878,267424065029818834691742171142),(879,2048716508564178817836828718137350),(880,3350811),(884,3219749),(885,3252517),(887,3350821),(889,3252519),(891,3350823),(892,3186987),(893,101167217844372),(896,3350827),(897,193137990749621263749699731462),(899,3350833),(900,3187007),(903,8634107671771513987225),(904,3350847),(905,69823350923296),(907,3219781),(908,3252549),(911,3252551),(912,3285319),(914,309515538076279680325013184518),(915,14499618272979467206722),(916,13221798050),(917,262472305979671133941301526556),(918,14647192232167689969698),(919,15053020595190753755202),(921,14462742802528689586192),(925,3219805),(931,10872717379),(933,3219821),(934,13355991172),(935,95668317429913),(936,10872717391),(937,65289115531160426537730184),(940,15637995689),(943,109962035494984),(944,12148056104),(945,139648849444990),(947,193138595802867420967202955270),(949,89070911914012),(951,572004985391734809),(953,56631426015279),(955,824254399589310608),(957,455617249233495442757501714565),(959,8389353501),(961,855784545856987238),(963,55617339782617703163551817),(965,77378373727311667630702736),(968,35738087579677),(969,125355198283876),(971,7010591510957722165349),(973,990910678431080498),(975,869295344739098761),(976,4501271295502686904346),(977,1031424932129742981),(979,69827377872958),(981,1031434826929086567),(992,139099764924474),(996,9408681751889541677208),(1008,869297544769232919),(1012,9445881489759424290969),(1023,70125113998061468111806566),(1027,7416460412975978848358),(1037,8560230603689764896913),(1050,10182760370069404033028),(1054,99517144965268),(1062,65289115531157677758644369),(1066,1031434826929176709),(1073,1917132),(1077,869295895434543248),(1083,7181492294),(1087,36875669002503905045946403),(1092,37781809852299375615909894),(1096,869295345544495252),(1100,824258248953856148),(1102,1008901434823671866),(1104,4685770268035720323078),(1114,57430765657770061112615070),(1117,139650124464186),(1118,15906676909),(1135,10201342041),(1136,15034024025),(1137,13422567513),(1138,3579078226250094084125),(1139,436897547534204957),(1140,436897548205482015),(1141,56631425949743),(1143,972878136974057625),(1144,54429986775078),(1145,495452588020785193),(1146,16980484269),(1147,15089733908562725355524),(1148,8389492795),(1150,2150158270771006118228631549427716),(1151,1947304460243504520857998739079192),(1153,3691421716),(1154,3959857188),(1155,1582208708279871308746537518120969),(1156,3959857172),(1157,53330676531225),(1158,55528894382121),(1159,1139541013222129728),(1160,18278974272894011857553619267084222470),(1161,14832083052),(1162,495452587550883862),(1163,193140408490553001469529890820),(1164,129757943210021),(1166,101167217803417),(1168,15905824890),(1169,13423018073),(1170,69825901346854),(1171,1153060608197492940),(1172,495452590436704297),(1173,35737349365785),(1174,55529901039657),(1175,572010484896292886),(1177,129757741818020),(1178,163424105334474099626738761732),(1179,572010485164728393),(1180,129757741351045),(1181,129757741351061),(1182,828762948092846232),(1183,2150158270771006118235229424582662),(1184,69825297080375),(1185,139654956302394),(1186,833265447134036008),(1187,7416419879478747119752),(1188,68009493813736415738118280),(1189,990910678432129177),(1190,8412440461270913384512),(1191,1062975419631304873),(1192,129757741654185),(1193,1157564200911634496),(1195,105563988983872),(1196,129757943210185),(1197,127558718398628),(1198,125907571646628),(1200,11544051844),(1201,98966919217204),(1202,828761848849703060),(1203,7416419867933875028104),(1205,129757741654180),(1206,125907571605613),(1207,15705350341),(1208,8560158545546373832840),(1209,869295345141883030),(1210,828762948092846230),(1211,314466089307601593394048442374),(1212,7010591510957722460310),(1213,1153061708312879287),(1214,56631627382820),(1215,30240126828564),(1216,69217792399012145541701768),(1217,1148524020201087126),(1218,8389361723),(1220,139654956302364),(1221,563000534513197081),(1224,70126146975197199200444552),(1225,7099155351487940967603626408411166),(1226,869297544769233046),(1227,8560118009301034098824),(1228,842272646321373208),(1229,1139536613296283801),(1230,436899197002973211),(1231,16783471055941260690102248195454377990),(1232,864780199165861952),(1233,237708063920772435063622270985),(1234,1031445275444060308),(1236,7416311779893550694536),(1237,6899911046515867852950),(1238,1148520721666203798),(1239,572024229395619902),(1241,563003283292266521),(1242,9371810715761507786807),(1243,127558718169252),(1245,140754468700269),(1247,1338735604347671464843345454481412),(1249,3246811620502199779345),(1250,572016533216960585),(1251,8389361715),(1254,69825297104947),(1255,2474647110241306690671028726046726),(1256,495452590638030889),(1257,396356904081195025),(1259,8523849836),(1261,680100174488068169),(1263,918828891447042180),(1264,1044945627757355141),(1266,1026915284315185189),(1267,69823350890544),(1268,11073396786),(1269,69822679736361),(1270,127558718136453),(1272,163418362088262686699541282820),(1273,8389607525),(1274,1582186424452580546205703156662278),(1275,2555776747748960717202868393869318),(1276,9445602264932320223377),(1277,68726725320740),(1278,3691397127),(1280,1143983578275848215),(1281,463904850171019305),(1282,436897547266080776),(1284,328785314464317460),(1285,2190755281858463900940390925271046),(1286,125907840114851),(1287,855785096552456355),(1289,3246955742287815188500),(1290,3578997142212260896793),(1291,819750251279982646),(1292,4362412064),(1293,35738288889881),(1294,14610298737421724516418),(1295,11419163613187382626986685083188842838406990004230),(1296,1630311),(1297,53330676416541),(1299,14966800539),(1300,69825901404230),(1301,572013784303591497),(1302,3579082729849251667993),(1303,68726255534148),(1304,391847256133091353),(1305,91812442480648),(1306,125907236061293),(1307,6899766900536230780952),(1308,1582191373794443236556237485244420),(1309,3691421732),(1310,255045572327589054522597621764),(1311,237708969987889299084955287558),(1312,8389435484),(1313,68726255525917),(1314,855785096552505513),(1315,8389435451),(1318,77075773301490041740353689),(1319,139646433173529),(1320,391848905669009433),(1321,30240126844950),(1322,454892702644117512),(1323,68727664812061),(1324,68725986779165),(1325,309518561497795515099183071278),(1326,53330676359197),(1327,83019034189894),(1328,3247018800378709966856),(1329,14351864145614343290884),(1330,69827377741886),(1331,436899197540294726),(1332,68725651185684),(1333,69825901150270),(1335,8523849820),(1336,59380138057776),(1338,139104127090728),(1339,16980459741),(1340,83019436851287),(1341,55529028624425),(1342,250087464424392286592387227654),(1343,463904850171043881),(1344,1026915276597567525),(1345,8560081976653508829221),(1347,3247018808627597598759),(1348,2555776748051376657561661292544006),(1349,311984466277949303550063656966),(1353,1947304454500553425822304321011718),(1354,1582186419313723367543556622385158),(1355,8523472958),(1356,102814874533912),(1357,2576128491667288936085706539925510),(1358,65288857168646558186635400),(1361,65289410679062857581273236),(1366,1058441031329284259),(1367,91819354808370),(1368,59380406329380),(1369,140203706007647),(1370,131398552535078),(1371,1139539363417817152),(1372,6789181034780523896965),(1373,391843407506751513),(1374,2576168110282792601012865480335366),(1375,14647012061240600199174),(1377,423386749323370521),(1380,69825901404198),(1381,130300651741276),(1382,1148548761762881719),(1383,10872717398),(1384,65288783422201560281809029),(1386,138549337817212),(1387,123156175028320),(1388,53332488560672),(1389,1393944955634238029669111270132103687922827268),(1390,34088551882790),(1391,571989591960494102),(1392,8412471988114417819676),(1394,14610384315710249123869),(1395,62870636635070970534658181),(1396,14647012061241271173124),(1398,109961364119641),(1399,1144024266716463193),(1402,842273747243442339),(1405,20771155021009460529056559064525438982),(1408,12215083159),(1409,4612122903327317114900),(1411,32439284391977),(1412,1582191373794258791633498526580740),(1413,864726316518416407),(1414,14757827656764711682078),(1415,262463237301818387918158348292),(1417,262472608100405034160608231430),(1418,328789163828871193),(1419,2576128492272046993798200480104454),(1420,56631627399206),(1421,3763460089245669244944),(1422,69827176489022),(1423,21103685173510305193048165337413173254),(1425,69825901060151),(1426,572010484828979259),(1428,69827377504315),(1430,128656552132660),(1431,572010484829003835),(1432,119688341966159519812812806),(1433,48380189507591),(1434,128656552230976),(1436,571992890763616281),(1438,69822948040727),(1439,7181475876),(1440,69827176489054),(1441,1135006623510863996),(1442,69825901109307),(1443,69825297129531),(1444,14610312254268725903426),(1445,11878801470),(1446,8523309103),(1447,139101106339898),(1448,8187830322),(1449,8523825231),(1452,292768063391211537),(1453,4685869343927108313108),(1454,35738087710761),(1455,35738087579673),(1456,1008905833407086688),(1457,1157564200911495232),(1458,53332220174368),(1459,16980025372),(1460,12952436764),(1461,1207009231430066180),(1462,48380659310599),(1464,100063745957947),(1465,328785315336847385),(1466,26391030841349),(1467,53330676531229),(1468,549473243359518746),(1470,3246919713490326421521),(1472,396351403905458196),(1473,1582191373794258791636246970105860),(1474,105564659392553),(1475,3246811620502199762961),(1476,4362584105),(1477,69823350923305),(1478,138554170245244),(1479,1148524020201087142),(1480,309515841119530948559884476469),(1481,32439284260889),(1482,43985633058864),(1483,88859811120687052333850632),(1484,26391030816776),(1487,119686534126683053747281926),(1488,564532698138107373520033136656),(1489,51987721358538431929761808),(1490,884815),(1491,12214222855),(1492,53332488683599),(1493,125906229493925),(1494,125906229436548),(1495,15369412773),(1496,68727664771149),(1497,12953493532),(1498,67073565040675),(1499,3246955758233149841433),(1500,3579064697305511960584),(1501,132042519677083010633278886074140510535686),(1502,35736879570961),(1504,628911625031406149845175746576),(1505,69826370822199),(1506,463906499706937385),(1508,76773652301831256272199709),(1509,864793387331919892),(1510,69823350825001),(1511,386269332112014665571836854288),(1512,250093812170447533423001124868),(1513,59380809375812),(1514,110621361551682785256013870),(1515,722987208006798498413974454276),(1516,123157852954720),(1517,119686534117683002794442758),(1518,35736879603737),(1519,8449514110450958409861),(1520,549471593689333786),(1522,572024230268117079),(1523,463901001410486280),(1524,869296994811068444),(1526,1058448727910678691),(1528,29140413816857),(1529,3246811622151735681029),(1530,38387305919409498479984711),(1531,869297544769233062),(1534,215510050996295),(1535,212947450041573385342862540804),(1536,14290539729910203940206604704790134788),(1537,53330676531231),(1538,53330676473887),(1539,869299194237894814),(1540,1135009372893569078),(1541,663564576439790453701067644944),(1544,824258248953847960),(1546,70125113998057619821199513),(1547,980486898124761147495993065522),(1548,69823350890537),(1549,463914746849394727),(1550,463919145969852438),(1551,463918595274367001),(1552,53330676416537),(1553,101167217672229),(1554,60479649685552),(1555,4612122915974653943837),(1556,3579091739247529959453),(1558,69826371108955),(1560,2576170576490284032236265043787782),(1561,53330676359185),(1562,982954919263072627079889969158),(1563,69823350824992),(1564,55531981414441),(1565,495452589698654246),(1566,138546988474418),(1567,2760969),(1568,436900846807621664),(1570,125906564980794),(1571,1967628966458137380985054450286598),(1572,139654956556414),(1573,68726725304412),(1574,8523849829),(1575,1031425481885720729),(1576,3800425643785501351944),(1577,7084121750183533617216),(1578,56630217932847),(1579,3800425643785031327761),(1581,9482702919763586662558),(1582,68726658211932),(1583,314470320990737138909272211462),(1584,139648513851450),(1585,1024107),(1586,2535524053240387856300673834663942),(1587,21103644591356310488466182758950109190),(1588,69825901322327),(1590,454892702644117542),(1591,65289410742128095838478472),(1592,119990389043694981643026436),(1593,436900847076180041),(1594,12961311729172318836749695477174288388),(1595,14647012061240264695814),(1597,6789194545579271716903),(1598,2150175607069896720337866078683142),(1599,17614238560734473457059873699916021766),(1600,2150158270771006118236879430336518),(1601,292768064330965033),(1602,119688268377364150849486914),(1603,8389402701),(1605,8389402715),(1606,118757188673605),(1608,68726725288027),(1609,990910678431932569),(1610,8389492787),(1611,4362338321),(1614,2150185509078721673959301611405318),(1617,14462814860124271362078),(1618,212949262803023434589264822288),(1619,2535571098588731946571302363709446),(1620,35738087776297),(1621,4161200135),(1622,29140413898787),(1623,1148519072331456665),(1624,549499084701319205),(1625,463922444571959369),(1626,436900846807162889),(1627,1459221259950268425),(1628,7247896585),(1629,9297992278594801811496),(1630,252563344060155608334577418256),(1631,119989614136321549866778630),(1632,55529901039652),(1633,11953940561512599298098),(1634,837717913430867999),(1635,980477830959744093445263982598),(1636,3557007379),(1637,1031434828875374745),(1639,4362313745),(1640,1182071540700702368564615520339482680095801350),(1641,8389484645),(1642,7379517383582249967668),(1643,16980074582),(1645,128656551936028),(1648,69827377766429),(1649,1139536612960870569),(1651,3246955748884884955141),(1652,990902432094724249),(1653,10403119255),(1654,855784545856987286),(1655,7379517376985113370756),(1656,572024229395415071),(1657,1144013822497169534),(1658,125907571744937),(1659,69827377815614),(1660,118477608307068424572575750),(1661,8449545644995675234437),(1663,32439150026777),(1664,8560118007651766509701),(1665,127558718095469),(1666,1148519072331587753),(1668,828762948092846143),(1670,815240603197677592),(1671,684603773108674584),(1673,139101107101760),(1674,1153061708312830135),(1675,69827377872990),(1676,12148088997),(1678,119688268377361402070417474),(1679,463926292795432998),(1680,12147720250),(1682,572013784035156041),(1683,574464631308560197744541761668),(1684,6198678022550444384296),(1686,1139540462862344383),(1688,114912388489360),(1689,139653681873022),(1690,454917443333562373),(1691,65288783480757152201777297),(1692,15905824860),(1693,69825498644547),(1694,436897547266080836),(1695,35738087776288),(1697,900812295256481924),(1698,864793944939560988),(1699,824258248953725061),(1702,980477830443131674390876635142),(1703,3579064707203264151583),(1704,15705145516),(1705,56630217924649),(1706,119988322805682997972582406),(1707,628931575259332240216985731235),(1708,68726255525965),(1709,7382818883),(1712,69827176415279),(1713,309514026919005166987890802716),(1714,55616971036922052972101768),(1715,2068969203979851894350259825983492),(1716,4685963940414098202712),(1717,2576128492272046993798200681635846),(1718,14647012061240264728582),(1720,69822948237350),(1721,396351403905458184),(1722,391847256133115929),(1723,572025878663061566),(1724,1008898681950707761),(1725,810740296265924657),(1726,12819243073),(1728,69827377799260),(1729,15952379012785535331404239574199746564),(1730,680091924392255508),(1731,1771072099553774870551),(1733,60480388079689),(1734,53330676359193),(1735,9999671349),(1736,5923146977392594690244548810153988),(1737,30239120105491),(1738,129757741613093),(1739,68726725287965),(1740,125907235610661),(1741,990910678767403141),(1744,247725469846380563),(1746,1044961021390069924),(1748,69825565515829),(1749,15905841277),(1750,65288783422205408773832849),(1754,1153060608197492941),(1755,140754468774093),(1757,436884901942714397),(1758,14832083003),(1759,855784545857069209),(1760,463897153052680200),(1761,824258248618221716),(1763,14832099453),(1764,20771398456974586570857357837525565446),(1768,486444288650321956),(1769,59380406329385),(1770,21103644603738431148913084906686513158),(1772,17613609714419524723985938712654659590),(1773,98531217830747366064988228),(1774,1144053409278304382),(1775,8389238813),(1776,11073445941),(1777,57430765657765662059315344),(1778,16980484325),(1779,9298023774103567597597),(1781,1148520721598955670),(1782,3431490758462818295878),(1783,653654103178505948025053118473),(1784,16979828788),(1785,1139539913710534820),(1787,495449290224181289),(1789,118779397026608461018873860),(1790,1026906485336940572),(1792,1148518521636069520),(1794,9740479889253112872969),(1795,314465182539449904476115304454),(1796,328789163828887577),(1797,824251651682672790),(1798,7969880750134926712968),(1799,12550643798),(1801,4362526767),(1802,12550840348),(1803,1062975419295572101),(1804,129757741424773),(1805,1139536612960870563),(1806,69827377504318),(1808,1947346554134476421414485649195014),(1809,653658939804252231110171492356),(1810,14646894951705692151812),(1812,729669461565677654),(1813,3579060193707361017881),(1817,1139541013557977260),(1818,69825498456095),(1819,463924094242054217),(1820,14646958014196714102818),(1821,1338772745269375909803418336673796),(1822,1067479017849200692),(1823,423386749323436063),(1826,119686534126683053747314694),(1827,35737349365777),(1828,314460346467232055938534055942),(1829,1026922973514604573),(1830,16980074524),(1831,12396707466273219805200),(1832,55616823408919120069165201),(1833,11274821639),(1834,815240603264786518),(1835,139654956753022),(1836,51682952798215),(1837,7379400247656378327068),(1838,3556933651),(1839,16980074548),(1840,55617081717386495296479377),(1841,2190737936190730283264697402851334),(1843,788225053687054499),(1844,102266796236867),(1845,68726053888050),(1848,1338772741642229448518014897012740),(1849,99517145063510),(1850,6913015815),(1851,56629546967087),(1852,12549783580),(1854,463924642386845731),(1856,69825901379654),(1857,1031445275443667077),(1858,35736879603729),(1859,396364600662204435),(1860,69825498636310),(1861,990910678767444101),(1862,139100771549212),(1865,418884799030812742),(1867,628931575185540754824962015395),(1868,32945885226412326380421124),(1870,56221692011957276891422772),(1871,91817744588901),(1872,1134975279509479447),(1873,14647012061240600240134),(1874,1067479018654507072),(1876,9298059802902398820449),(1877,22542538645512),(1879,391847256401567769),(1880,55529297059881),(1881,99517076930588),(1883,125355869331581),(1886,572010484828921881),(1887,8389435428),(1889,633902376145720155115045011610),(1890,32039855021072293331976208),(1891,68726054150194),(1892,119988322760644801400455172),(1893,4362280977),(1895,9297978736455878959163),(1896,8264979114614571147327),(1897,58035449928507909146345622),(1899,1148520721666203814),(1901,102266795630643),(1902,8389435443),(1905,125907236135076),(1906,1148518522038853782),(1907,9408659227290441883673),(1908,247607956609014882985612197892),(1909,119688268305301607734149186),(1910,109957673058371),(1911,129758077427876),(1912,30240126771225),(1913,68726255165460),(1915,77076031263133510375383072),(1916,1058473471150235812),(1917,125905692557461),(1918,292766415063326745),(1919,32439149993989),(1920,866596112205264287751437795350),(1921,869299193969549478),(1923,40134926188561),(1924,427876053152079903),(1925,855785096552423587),(1927,8412553023771659157540),(1928,102266125131868),(1929,56629546836009),(1930,6789226069122295193670),(1931,14905428604010761609250),(1932,125355869315179),(1933,1139516263136444444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e44288ed1139d 0x1e640838353069a 0x8943e288ab111a 0x41e25688670c9a) (w 0xcaa140c0711c01 0xbec51d8311009a 0x2b5c45a85a4809b 0x2940938e011a2a)) (q (w 0x26b457a8ed707aa 0x674428834d07b2 0x22343cc87e50d2a 0x41c40f86591156) (w 0x8943e2806d095a 0x207c083837d07ce 0x41c1c4887a820f 0xe0c41c4225903e))) (q (q (w 0xaec43f872a8657 0x17cc0798905130a 0x193432f83110bf6 0x41c1b8887a8577) (w 0x1e8410a45a5903e 0x241448480f502e6 0x2874375832b0c9a 0x17ec2f986610efe)) (q (w 0x22ac446865f0bee 0x41c43d8269103e 0x1f942d288670c9a 0x38e2083c4ad044a) (w 0x2c642d68a1d0582 0x25ca112c57b10ee 0x5160ea825b028a 0x169617982eb0169)))) (q (q (q (w 0x1f9440f8ca91139 0x1e6408388030ece 0x219a2e8c8ab111a 0x6743f280ab06f2) (w 0x22343cc85d11072 0x41c6bc84ad1156 0xddc44488388ba3 0x22343cc8bd90fca)) (q (w 0x200c256881f1156 0x27cc5b04767820e 0x19341a38105063e 0x2144256876710ce) (w 0x2f743e2478f8ba2 0x1f9444488390f1e 0x200c455888d0f32 0x233a3c7c4ad020e))) (q (q (w 0x1e8625680331652 0x1cb43e2c41f0025 0xa5c37e85a10b3a 0x1cac2868be10c8a) (w 0x80c10285ef0bf6 0x241463186610cbe 0xbf44f988c902da 0x20e45c483a30c9a)) (q (w 0x1744428878f0f42 0x41c44688ab1006 0x1746256876710ce 0x1684272841f11c1) (w 0x1cac28580db117e 0x17cc15d866113e2 0x1e6432f85ef0bf6 0x27cc46488ab111a))))) (q (q (q (q (w 0x2424011864d05fa 0x12b448282050406 0x1e6444481071006 0x200c25688ab111a) (w 0x13d462842bb820e 0x2f6444487e48dfb 0x22343cc82bb10ce 0x41c40184ad1156)) (q (w 0x207c2e8887b0656 0xaee1068724820f 0x1f32195c3b70775 0x329a1ddc9b319c2) (w 0x1f7c61087691c6a 0x41c3d68a6f0a2a 0x1f643f687db13ae 0xeee03681070776))) (q (q (w 0xbfc0798c6311f9 0x1e0443a830f062e 0x12b63dc83f910e2 0x24240118a3d18e1) (w 0x28741be85c710b6 0x21d44f98c6310fa 0xa543fb88710f02 0x123c28a86470cb2)) (q (w 0x80c4eb85ef14de 0x275c28a848f095a 0x1ee440983f914de 0x1b41dd8883020e) (w 0xec46e489d6895b 0x2db41f9890b14de 0x318427e81c716ca 0xeec63184b103a2)))) (q (q (q (w 0x13f45b68b651216 0x174608384ad038e 0x13f42e88d3b1129 0xdf43db45d1820e) (w 0x1eec08389770e5b 0x1f343d887bf0eca 0x1b41dd84ad0ba2 0x25dc51b87b68777)) (q (w 0x1eec3b287bf0f9a 0x1eb2256c06d020e 0x25dc3db84ad0702 0x1f2c3b287bf0f9a) (w 0x41c1dd806d0f76 0x71c38987c0895b 0x31241ca8107095a 0x21b41be88248ba3))) (q (q (w 0x41c0e387130ecf 0xeec2e884ad11b6 0x1fac44985b88ba3 0x1e6672687d68f1f) (w 0x17443c787130b72 0xeec0e38b6d16ca 0x34ec08384ad09fa 0x1e3e08384ad09fa)) (q (w 0x1fb444a80f107dd 0x2db45b285d10f1e 0x41c25681c709fa 0x17465c08cf0895b) (w 0x26bc65a8d6113e9 0x742e8860f0a7a 0xc5c481864105fe 0x3c40dd8311027e)))))) (q (q (q (q (q (w 0xfe427e85e319fe 0x1e3e68987d88ba3 0x21c43c088750ba2 0x1ee444183bb1102) (w 0x1b60368107095a 0x15921ddc2d111b5 0x31f2256c4b50a36 0x1e862b2855f018e)) (q (w 0x3cc35780631ae5 0xfbc7758a1f18ca 0x2d945b683f31216 0x12c428a851b038e) (w 0x18d42b247c189fa 0xfcc3e086650fbf 0x16b23f2c4fd038e 0x229a401c4a50952))) (q (q (w 0x13cc659481f89c6 0x1efc27b88a69047 0x21461d68a969073 0x219e27e81c716c9) (w 0x225a43dc4ef114d 0x8c10a40298052 0x229a43fc903061e 0x1d42444c8971046)) (q (w 0x168440c82350442 0x128c20f86370bde 0x200c2bd88af0952 0x207a401c4a71112) (w 0x18ea444c4a7094a 0x174225488d85c6 0x13cc453489d89fe 0xa601488899112)))) (q (q (q (w 0x21441cf8dbf1095 0x2643c684a71c0e 0x21d44438469013e 0x225c2948e8b0ea2) (w 0x21823a8c0291112 0x25241ba811115be 0x1d441f283551096 0x22c275883900ee)) (q (w 0xa44018889112e 0xa625384a5103e 0xf643c188670f7d 0x1b443a81071006) (w 0x1dc12e406d8052 0x241443382030f7e 0x200c44488970116 0x41c43a806d10c2))) (q (q (w 0x3c54453406d8052 0x1b43ff834911be 0x225c04584a5014a 0xa408388031112) (w 0x9761c5881880db 0x24121f2c37f1031 0x2ac16c8add1506 0x1dc1f288610742)) (q (w 0x97443a88670f7e 0x225c045806d1096 0xa408388031112 0x1b604581708053) (w 0x25620b8c6070435 0x5c4431421b8c02 0x5c644488971006 0x2d8c5a98641061d))))) (q (q (q (q (w 0xa43fe820d07ce 0x19a42f78dd084bb 0x1ff4106825d07cb 0x22bc53b825d8052) (w 0x21ec5d4417182e2 0x97429481070a26 0x5c410d825d915e 0x9720b8c889112e)) (q (w 0x225c40181710112 0x8341f241719112 0x12a4251888c8437 0x5c443a80290ffa) (w 0x5c628081068053 0x41a12ec68d020d 0x1a1c08343e58d16 0x129629481068947))) (q (q (w 0x41a253c503020d 0x77c08344a98ad2 0x1406295810683bf 0x41a281c527020d) (w 0x153408345278ace 0x14ae2b581068a53 0x41a263c4c7020d 0x7a408345078a0e)) (q (w 0x7660ec810683d3 0x41a0ebc1d7020d 0x79c08341eb83d6 0x15362bc810683cf) (w 0x41a2b3c573020d 0x154c2a741078ae2 0x13262a984c88a9f 0x1a52266c5530999)))) (q (q (q (w 0x154c34945698aa6 0x7be2a981ee8ad7 0x3a2a2a9c5530d1d 0x2a400745718a0a) (w 0xbde0f282f6801f 0x3b0a2b9c3551099 0xd540a2457987b2 0x1a1e0218e3a828b)) (q (w 0x7e20c8c6530321 0x17dc11c41f9876e 0x1a2e1c888188473 0xa634580291065) (w 0x2e82345c2e31629 0x2642f785f709aa 0x11bc23480a1013e 0x200c01488b708e2))) (q (q (w 0xa65d28889112e 0x1a4204cc1051079 0x10bc43b409f8cd6 0x1d0c3a0871f0e4e) (w 0x1132050c54b0052 0xc942d844698976 0x5b408743258c86 0x1040c68e70821f)) (q (w 0x11be05284da831b 0x245a040c1fb0101 0xa44fb44718052 0x1a360148a3889b7) (w 0x2a2a347c0291479 0xa457246938052 0x1d460148ca68d2b 0x1a923c6c02915b5))))))) (q (q (q (q (q (q (w 0xa450e46a58052 0x1ff60148b088f7f 0x28a35ec0290d79 0xa435f40a38052) (w 0x1b0e01486c28d7f 0x1cba363c0290d8d 0xa4393472f8052 0x1a8e01486a28e4f)) (q (w 0x11da34cc0290d31 0xa439544778052 0x1ffe014893e8e57 0x73a401c0291661) (w 0xa45ed41cf8052 0x207e0148b1e9033 0x452419c0291221 0xa454441158052))) (q (q (w 0x20f60148afa9073 0x31d2425c02918fd 0xa45c1484d8052 0x21860148c8490a3) (w 0x1c92433c02918c9 0xa464e47258052 0x21ee0148c1690eb 0x3532443c0291a39)) (q (w 0xa438148898052 0x22360148a928e07 0x25da44bc0291c89 0xa454a48a78052) (w 0x15f6014857c9153 0x3922455c02917a1 0xa461848ad8052 0x5460148150915f)))) (q (q (q (w 0x1b7a458c0291949 0xa471046df8052 0x22d60148b9e9167 0x241a45bc02919f1) (w 0xa463348b98052 0x230e0148a7c917f 0x2ca464c02911f9 0xa40b540b38052)) (q (w 0x1656014859482d7 0x268a0c0c0290301 0xa46b148cb8052 0x233e0148c80919b) (w 0xd62468c0291691 0xa465e43598052 0x156014805491af 0x2eea1f7c02907dd))) (q (q (w 0xa40e848d98052 0x2376014899e83a3 0x38246fc029139d 0xa45c840e18052) (w 0x23b60148a5a91c3 0x67247dc02911fd 0xa411b419d8052 0x14b6014852c846f)) (q (w 0x16322dcc0290b71 0xa40db458d8052 0x8e60148238836f 0x1321fac02907e9) (w 0xa4112404d8052 0xaee01482ba844b 0x3baa2e8c0290ba1 0x129449340298052))))) (q (q (q (q (w 0x180469948fd9b6e 0x645b546078c0e 0x62c17087fe8033 0x29941f583ed0a16) (w 0x23fe38c87be8317 0x1c843a24901882a 0x241e326886e8e43 0x2446082835102ad)) (q (w 0xc7a198c0a70661 0x33a248bc105175e 0x5aa48dc41f0a02 0x1614322416b99a6) (w 0x191248fc4770b0b 0x249e65f858b0602 0x1ce629286990e71 0x7660ec81eb0169))) (q (q (w 0x32ca498c3a51805 0x10ac025493f98fa 0x225c76483609293 0xfac1f682df02de) (w 0xe8402649558046 0x25a621685ac92bf 0x7d445a80230d3d 0x241448483f90562)) (q (w 0xbf41b183eb07da 0x22d464b86a492ef 0x1b143224987997e 0xb6c1d483ea931b) (w 0x263e6028c330d4a 0xc5a4cfc4a50cd1 0x22924d1c027004a 0x1a64665850b1966)))) (q (q (q (w 0x106438a88c71442 0x268c2458587112a 0x26c600780b4934f 0x26e61d08a1b0f99) (w 0x23324dec10b0df5 0x1f3444a890b1372 0x672466c3030742 0x26e644188950f52)) (q (w 0xde43f649c190b2 0xe0c41349c19382 0x231c52888ba9393 0x1f3442c83871106) (w 0x21ba45dc8db0132 0x216404c88cd1382 0x220a45dc3e71176 0x1d8a45dc8bb1392))) (q (q (w 0x26444c810d127a 0x22ee67988bb068a 0x286c1cf8d8512f1 0x52466c1b9068a) (w 0x22644e0c10d1822 0x272e13180e49393 0x1a6c0fb81f305e9 0xe8c46388a50d7e)) (q (w 0x333c076895512ba 0xe5401187ed0f22 0x209c2da8229120a 0x22543d482fd1212) (w 0x25564a188bb1082 0x17662ec85d712d1 0x273e44a8c630fc9 0x275645d884104d2)))))) (q (q (q (q (q (w 0x276632485d90cbd 0x8c74381f30d0d 0xc3c188858905ea 0x277621686410c7e) (w 0x277433089a71a79 0x332c452842d13b2 0x288427789d50f9a 0xc841348895118e)) (q (w 0x136a4d3c8bb1082 0x10b44ec81d11cee 0x7240da8ccb114a 0x27541f983eb0f9a) (w 0x1ea44638a21134e 0x255446d8321112a 0x169413182f892ab 0x23415681a30592))) (q (q (w 0x2554156c0a508de 0x21d414642c987ce 0x164433280ed0916 0x18fc324864b0622) (w 0x84417cc65f0c82 0x11be2fb8ebf0412 0xdd443749558f52 0x15c75549a799fe)) (q (w 0x27762f78ab093ab 0x3a409e81ab10a1 0x6de12081b70ffa 0x1a94346871f0c45) (w 0x2fda311c11b022e 0xcb24f1c349014a 0xb7c62a49ef98f6 0x330461a802893eb)))) (q (q (q (w 0x27de4fd85f5061e 0x103c25385011925 0x1854351874493ff 0x25045e18a310a8e) (w 0x151e1818b93076e 0x2f9a30ac6a31619 0x396c3f146a385c2 0x28461d68e1c940f)) (q (w 0x3102354c53d0d51 0x123c31e4a1d9152 0x10c42ae871d0e4e 0x194432784e31626) (w 0x13bc69d89af0d52 0x157204ac0950a7a 0x122c39c4431818a 0x25465a81bf089a))) (q (q (w 0x2c4c2ae85631aee 0xca416084e30b56 0x193c272811f139a 0x19446558d3b0cee) (w 0x25629e84ef135e 0x22e402f800304a1 0x1aac37a848b089a 0x1af4051827b115e)) (q (w 0x16ac589855d012a 0x193c19484e30582 0x273408f811d0ca2 0x34ec27289af0cee) (w 0x3af429e84ef1956 0x2563088d8a8007 0x194603b850502b9 0x1fc44188ccb1075))))) (q (q (q (q (w 0xc9c492471d8f66 0xc29e84ef09ca 0x18fc2d38be48e73 0x13922d3c53d09c6) (w 0x169c24183238646 0x34ec11b8a1c9173 0x14f413d853d1cb2 0x10c6218855e84f7)) (q (w 0x1eba42ac22f10a9 0x26be4a287b9069e 0x3c6c1ba838d0fad 0x9ec2608563037e) (w 0xefc1db83ad0a7a 0x3af439c8003077a 0x1274431427b89de 0x33a416787b2893b))) (q (q (w 0x17bc331851f0fa6 0x20fc277808912b2 0x22e2167c41f04f6 0xc29e84ef0492) (w 0x13a407c8be48cc7 0x198c38e811b0646 0xc29e84ef1442 0x3e613d883f0c8e)) (q (w 0xb3c4ac85131595 0x9ec41f80f90112 0x207a07cc5870876 0x146c62f86a90bee) (w 0x13bc5f28d810a2a 0x191c00183bd077e 0x9ec41f80f91076 0x75207cc82f0eea)))) (q (q (q (w 0xdcc3e942cf85de 0x3e441889370a3e 0xeb441f882b105a 0x3e613d8003076e) (w 0x216a177cac30f95 0xdbc6a2466397d2 0xedc1d686638cc6 0xdbc6f346a98006)) (q (w 0x1aa413d8003075a 0x21b428f89368e3b 0x9ec00183b70e3a 0x16ac24146a98d52) (w 0xef41df8b1b0b4e 0x1aa4271853d0646 0x13bc29e80f90862 0xdbc43643238006))) (q (q (w 0xc8c68b84839102 0xc1db83ad0a7a 0x120a191c0f904f6 0xedc1d683230a3e) (w 0xc8e07c827b0006 0x198a14ac2950fb1 0xeb41db80f90646 0x14f417743238006)) (q (w 0x1eb2177c4ef04f6 0x1eb2241c7b71532 0x1ee41db87b706e6 0xc1778ce1075a) (w 0x22a42af42ef9d7a 0xdc441244318862 0xedc1d6888110da 0x3da331c27b0006)))))))) (q (q (q (q (q (q (q (w 0x175c39786cf0636 0xc3c18889d70046 0x3384218851b0a2a 0xbbc09686631a2e) (w 0xc8c17d8c3d174e 0xeb41df83bd04f6 0xc84277853d0006 0x241429a89088007)) (q (w 0x1f4218dc3b705df 0x141c551432386e2 0x10c62a1872a877f 0x294a191c3230fad) (w 0x2941ed46638222 0x332c51085188d53 0x10b478a471d80ee 0x1ce61a682ad04ae))) (q (q (w 0x79c40fc1d70169 0x111249bc2831173 0x24e24acc48d090e 0x8744ae4939845e) (w 0x27dc4938860939b 0x198428d865f0bea 0x28765c084da93ef 0x5740aa834b0255)) (q (w 0x137469880a701a2 0x287e21a85b68257 0xa240a280710f15 0x13242534a25869a) (w 0x574354862b08f6 0x5401a803115ce 0x79405484df100e 0xd343c183cf04b2)))) (q (q (q (w 0x19cc32988108063 0x1e0c1e58d2c8993 0x1aa626488da8797 0x1aa4626890713e5) (w 0xf2c28c89e31042 0x334308862b0bce 0xe7c1e780310432 0x96405485190f06)) (q (w 0x1c412c40319a32 0xa22018c031019b 0x29426f8031019a 0x2ec3eb4031869a) (w 0xf2e0818ad4819b 0x137e4c18553094d 0x129c2a9854f0d09 0x52c144825b0b8a))) (q (q (w 0xc433384df024e 0x137e1a683fb080a 0x260428cc9390029 0x137c1a684050296) (w 0x137e1a683fb0676 0x2b3c3af8d250ec5 0xfee1fd8cec8d53 0x2352403c1030d51)) (q (w 0xa4a483cd1f1a4a 0x137c1fd814b007a 0x14141a684050062 0xff43cf82888297) (w 0x1ddc0ab43fb869a 0xff60ea834d0ae6 0x52202c103159d 0x52c1fe82570206))))) (q (q (q (q (w 0x30720a5c3fb04b6 0x1ae435a43fb89e6 0x137e0a587e887fb 0xff61a683fd080d) (w 0x24920a2c2cf0289 0x1aa401842cf8a7a 0x27e405a47e989be 0x54c19ac127066a)) (q (w 0x95c40387e900d6 0x137c018834d04b6 0xcfa26fc14b028a 0x28941fbc6b507ee) (w 0xcd23f4c14b069a 0xcd63f4825b0296 0x259a26fc4df0fd1 0x5141a684df00ee))) (q (q (w 0x141c0ad44df866a 0x9fc3c5480780ee 0x5140a5834d00e2 0x137c253414b8fd2) (w 0xcd41a6814b02b6 0x7540a94145828a 0x1d4a0a5c34d12e6 0xf4018427f92e6)) (q (w 0x57219ac145043a 0xf226fc1e9094e 0x1d4e0188145045e 0x25822e7c4f30b9d) (w 0x1d4c19a803d0452 0x133219ac031028a 0x137c2b9845f0926 0xe401a85050ae2)))) (q (q (q (w 0x154408340399442 0x41c1f285508927 0x7a435c84d90a9a 0xc5441d44d9869a) (w 0x154c1ba897d1e1e 0x24417b865d07fa 0xd3432880e701fe 0x23bc01881450406)) (q (w 0x194c5f240918a0a 0x2354460886905ef 0xb5c308819f12fa 0x7940ea865d12e6) (w 0xc40a282030122 0x2441e78a0e8123 0x106c0fe821909b2 0xa1c207872908a6))) (q (q (w 0x14142e6814504fa 0xd345c74091869a 0x9fe1a6827e83cb 0x117c1a684c710d5) (w 0xa1e0188a210a0a 0xf1c41386170991 0xc410c8dbf073e 0x3a243b142d7828a)) (q (w 0xa1c0f282d7159e 0x1414048827f0222 0xd3413e83350072 0x265a01cc031028a) (w 0x278435c80150d6a 0x25c40ea834d0a0a 0x265a048c0311442 0x5141a681fb07ee)))))) (q (q (q (q (q (w 0x20741fd881683ab 0xd4113814b0222 0x5140188091002a 0xc63cf803903aa) (w 0x205a01cc1011a8d 0x21cc5a2885f15ea 0x24bc25340918062 0x54c0ae811109d6)) (q (w 0x96c167881e8203 0x4040078079047e 0x1ac0818b4510be 0x19ac44d80910ebe) (w 0x2460188873069a 0x109c01d80cb1c01 0xa2404888a50206 0x32e1a6828f007a))) (q (q (w 0x168426b84d102b9 0xbcc16281018bd2 0x8047008ed7058e 0xf4065875f141e) (w 0x22941a68289051e 0x340440b40cb8122 0x20c40b4145807a 0x40c0a284270076)) (q (w 0x32c12b875f1c02 0x32e04888a5069a 0x205a0a2c227102d 0x32c0a2875f0432) (w 0x24604888a50502 0x2de2065c2eb029d 0x1a5a0a2c653074e 0x52e17a8d1f0b06)))) (q (q (q (w 0x3a1c011814f937e 0x22543d48909120a 0x209c07184f3085a 0x38e3f6812d04d2) (w 0x7564d583d70169 0xbd40f2c2c10d0d 0x38c463427d92d2 0x75c164890681c7)) (q (w 0xd3419b8de3047e 0xfb41cf8a5f001e 0x9fe279842d0352 0xc4432182ff04f9) (w 0x139c088815301ce 0x9a400b806b04fe 0x10b444a834d0642 0x25d213ec4f31992))) (q (q (w 0x9f43b18a5f069a 0x38c463842d09e6 0x3b5c484886481c7 0x5c07a8acf04ae) (w 0x4441fd80e3069a 0x2d4065881c81c7 0x129c1a6815d03ce 0x13e4620427d8502)) (q (w 0x5740178ae684ff 0x9fc0f384a90a56 0xbe29b83f305b2 0x34540178619112d) (w 0x1e541a686110d0a 0x8fc56785af07b2 0x21941ec8ed7141e 0x190c17e8ae91c02))))) (q (q (q (q (w 0xa044458795069a 0xad46a784da805f 0x288c27c81c116ee 0x380409380b704fa) (w 0xd34190835f135a 0x2b3a13fc7950cd6 0x231411186091272 0x163452b881d1182)) (q (w 0xd3405b80a704fa 0x2194140888b0f2a 0x39c187820304fe 0x9fe0488e010622) (w 0xd34253819904f9 0x3bdc2d7427d8502 0xe7c31f8289047e 0x7045bb827f05b2))) (q (q (w 0x80c13e8a2309f2 0xd3418880e7061e 0x26b213ec2810122 0xbf4017886501c6) (w 0x19ac048834d04fa 0x2b3c2028ad0805f 0x24240ea886481c7 0x56c0ab807101ce)) (q (w 0x25e41cf83ed0352 0x2422071c34d01c6 0x516389814502de 0x5144328af51039) (w 0x3c1ea80b483ab 0x2b3c202806b02ba 0xd34071812703aa 0x3e463814510ca)))) (q (q (q (w 0x33844328cd71189 0x231c00784a7028a 0x127a007c03110f2 0x39cc18f40e3820a) (w 0xd340078837020a 0x230462688c4801f 0x1f8c46380e30726 0x383c43240e3801e)) (q (w 0x20dc4458795097a 0x21e4463812d01c6 0x3e00787e30062 0x3804714842700cd) (w 0xd341ec8a0f159e 0x35c67d40e3801e 0x38c3f1802f17be 0x28845678039106e))) (q (q (w 0xf647008783141e 0x3c0188879069a 0x19c01787e281af 0xc443c8405084e) (w 0x20dc21a85b7001e 0xd343bd402f8072 0x3c0178e008073 0x34c080402f959e)) (q (w 0x8046b282890552 0xa047008d050346 0xd340178257043a 0xbe38e80d7001e) (w 0x20741118d01159d 0xd3470080a700e2 0xdfc4624067801e 0x1e542c6823910ca))))))) (q (q (q (q (q (q (w 0x2304258843b1116 0x35e0188879005e 0x3fc26280730999 0xd3422f80d70fc6) (w 0xbc01e80770eb2 0xbc01e850500ce 0x131c700407380ce 0x1d64007850708be)) (q (w 0xbc033803d00ee 0xd344b2407380e6 0x20dc65782231caa 0xd3401e807700e6) (w 0x19e033802f001e 0x68c55c8223159d 0x3c1a682811c02 0x207403380a500e7))) (q (q (w 0xb9c723858c80cf 0xe4441b80d78b1a 0xc443c888b0f2a 0x28ba071c02f1182) (w 0x38c46241018af6 0xbc46088650202 0x38e0528067081e 0x38c1bf8a2f1189)) (q (w 0x2942bd8067081e 0x38e01788c1103a 0x57468084570079 0x38c3f1874f0072) (w 0xd34065802f014a 0x3c1408067006e 0x18b419f402f903a 0xbc1448ab90b4a)))) (q (q (q (w 0xd341408729002a 0x3e40e8067001e 0x3c12b80731039 0x1f4c1658e50801f) (w 0x1c40f3815a805f 0x3c74e8840806f 0xf5c4d881528073 0x258c01c806b0206)) (q (w 0x382c12b825b069a 0xd8432083668073 0xd92039c2b100cf 0xbd4071c6430c7e) (w 0x6342c182f48203 0x20c41fd810102be 0x5c08181590a0a 0x3c096832112c6))) (q (q (w 0x29411f839f105e 0xbc03889ad1056 0x382c12b80390c5a 0x8bc01d4017869a) (w 0x5c676402f884e 0x2ae41118962802f 0xe6093834d00e2 0xf440680a51c02)) (q (w 0x80c526403b802e 0x103c210897d12c6 0x1dc06980d508be 0x88c40640d38a0a) (w 0x34c032896301ab 0x1dc282808b1c02 0x49c1a687590076 0x206a01dc83b002e))))) (q (q (q (q (w 0x2784232896304ae 0x34e038834d0a0a 0x8fc080c0391019 0x288406988311a3e) (w 0x34e41d800f002e 0x5c06980a50201 0x5a01dce010076 0x210429e84ef14f2)) (q (w 0x16da01dc00f0076 0x1c7421a883107f6 0x3c00b81110076 0x129c70685a0802f) (w 0x79c01c82a90bd2 0x380476b820100e2 0x258c4ba821d1a0a 0xe600b834d1082))) (q (q (w 0xe601c825712c5 0x16dc01dc4f30f0d 0xd3438e84351062 0x328a01cc039001e) (w 0x180c04740d38e4e 0x140c28081e710c6 0x3a0c0ae802f1266 0x1ac11784a70206)) (q (w 0xe600b834d0072 0x96c14482c70c51 0x6640ae81e7016a 0x23e1a68017094e) (w 0x23e04782271019 0xb54101897d07b5 0x103c31483d51aae 0x313441f84a509ba)))) (q (q (q (w 0x23c4b18e011082 0x5740f380b504b6 0x20ec018834d0332 0x23e00b84a70072) (w 0x258c12d82191ccd 0x1ae047806b101a 0x2d409381d702ad 0xd34047807100d6)) (q (w 0x1cba035c017094e 0x1044127808f8dee 0x16b4224861f0c3a 0x13cc65985431632) (w 0x13c4420857b085a 0x1c40a088311c02 0xc84134804f00ee 0x20ec417800f069a))) (q (q (w 0x40c4b181f10072 0x66c0ad403980d6 0x5c253834d006e 0x49c06a40178072) (w 0x1ac0818963002e 0x24200bc039069a 0x5201bc00f07f6 0x1ffa01cc231043e)) (q (w 0x3a145ae87910bfa 0x21bc66989fb0efe 0xe3c1bb88d50fda 0x22543d488270466) (w 0x1ca426e406b8406 0x35651184a7094a 0xc7c0358e5711b5 0x1ae1a3880b020a)))))) (q (q (q (q (q (w 0x1faa080c4350095 0x1e8c5d6415396ce 0x57e1c88b4282b7 0x6361a3822b0671) (w 0x57c41282e301a9 0xc7c0fd803302a6 0x3560c68347020a 0xdec5b38dbb1021)) (q (w 0x302c2af418d8722 0x31bc032419b8a2e 0x1a920eac5050842 0x1ad403a41918322) (w 0x12fc1a483cd0cba 0x1d61a480a50116 0x75e1f281d9080d 0x77c25385010acd))) (q (q (w 0xcc32c839a8457 0x209a06ac3e701aa 0x3561af80d51716 0x19f40d3854f0949) (w 0x203a13ec49b015a 0x1ec455880310632 0x20543b8831101e2 0x69c2a7427f85fa)) (q (w 0x1c9c08c8ca2850f 0x10b474984e71966 0x180471942a989ea 0xb161248a528563) (w 0x39e2164c3031021 0x35440842cb82da 0x62a167c7ef06f6 0x5ae537816b179a)))) (q (q (q (w 0x7ec1398e050475 0x5ac4138ed7047e 0x27ec2fe87bf0d5e 0x20543b888211e32) (w 0x1fbc3bf8e850406 0x3544088e7902b6 0x23bc3f782cf104a 0xd1c0828505063e)) (q (w 0x35621d880d025a 0x6e40adca190fdd 0x62e40980d50f62 0xcc4088b29104d) (w 0x20340c587d11cf2 0x1f420c5c813104a 0x26f41cd423b97ba 0xb5e406818b068a))) (q (q (w 0x2334175c4f71039 0x9e4073810d002a 0x20340c582d71cf2 0x62e40980d50f62) (w 0xb5e1a289c10df5 0xb5c3f783930475 0x203440980d50f62 0x2f745b340d58316)) (q (w 0x41449e86cc8317 0x8ee1a28d19063e 0x1ec43f7818b1025 0x2034409823b059e) (w 0x5ac11d87ee8317 0x19842df88150ee2 0x3c6418f82030c8e 0x5ae2c38347020a))))) (q (q (q (q (w 0xe9c597843114c9 0x3c640b58e791022 0x20542c386610b7e 0x41440e831f0406) (w 0x5ae323880d068e 0xc7c0b58bab1041 0x5ae4068347020a 0x1d8411f8b8504e1)) (q (w 0x209c019839b1dae 0x41418f820302d6 0x62c412880d068e 0x1746b9416b9026) (w 0x16ec38587ef078a 0x199429082a90e4e 0x13fc19088150bee 0xe7c3bf85871e32))) (q (q (w 0x1f4440b881d06be 0xad41cd88270066 0x6e406a83f31436 0x209c01987d103a6) (w 0x20940b587b1101a 0x136a167c8130316 0xad402e82e11ae6 0xc5650786cc85af)) (q (w 0x286a19ac345093e 0xcd43f783f305ae 0x20841cd835f07b2 0xcc3e881b9059e) (w 0x20341908771104e 0x1ec427f88130316 0x35606a881702d6 0xb3e50d83790fa1)))) (q (q (q (w 0x38541d883af0301 0xb3e40a8771059e 0x242c28585d70e55 0xe9c59c8a650ce6) (w 0x275c24782cf1022 0x1ec406a864714de 0x20340c5882502d6 0x258206ac813102a)) (q (w 0x208434b893903e2 0x3ac07987ef0932 0xbf418888150ee2 0x193432f85ef120a) (w 0x5ae06a88251022 0x1494308848f0c6d 0x310429b850b0d0a 0x257440b84fb0976))) (q (q (w 0x261c35f88210e76 0xe7c1d1820305ce 0x3ac5af83ed120a 0xc441f9882701e2) (w 0x1dc427e81c7114e 0xbf440987ef102a 0x5ac32c80d51022 0x128c158899e8317)) (q (w 0x1afa167c3a7104e 0x58c36d81c305be 0xfb41f580670cae 0x241434b81f512ee) (w 0x3c407980eb16be 0xbf440a87710622 0x204c41082cf1022 0x5ac0c5881101aa))))))))) (q (q (q (q (q (q (q (q (w 0x213434e807282d7 0x195c1f683eb0386 0x3ac0798a1b12ee 0x1ce5af82fd0622) (w 0x1ce03983a3130d 0x2d7c482818b8412 0x5ac0e1c31101d6 0xbf440988150ee2)) (q (w 0x38020b5c0d51022 0x77c513815d0192 0x128c1cb80ff0456 0x32625384a5069a) (w 0x20543b8816d0979 0x8ae06a88131022 0x209c11581450fa1 0x1ec440888130192))) (q (q (w 0x1b7a064c0d50616 0xfb43e8822b8746 0x1c40ae81a90e9e 0x1dc47008d05016e) (w 0x3544098811102a 0x23743e842cf869a 0xb5e40988150ee2 0xfac2fc83a31745)) (q (w 0x15f416c86550c7a 0xa0405b84bb0512 0x10b429c80a51c02 0x37406d8e8709ca) (w 0xd3416b816d13e2 0x13bc18880230406 0x1dc4453882705fa 0x24141048931102a)))) (q (q (q (w 0x20443d8800f0192 0xb3a16bc0d51026 0x39c16b88170a0a 0x229c41382fd0622) (w 0x204449888150ee2 0x204c06a87b10192 0x3a1c774814a859f 0xab440b842d05af)) (q (w 0x20543b888210e3a 0x8c3f7800f069a 0x24142778311059e 0x35440882fd0192) (w 0x1fbc0b587b1001e 0xab652388108193 0x10b4187802305ad 0x10d427985b70622))) (q (q (w 0xab4410871d102e 0x1ec400780c9104a 0x1fbc40a877102d6 0x32606a881105fa) (w 0xe7c0388b4b0511 0x204c052878300f2 0x5ae3f7834d0192 0x10b44b48e8703c9)) (q (w 0x8240b5857b1a3e 0xc4418780230406 0x3c2798321102a 0x25a2167c0d50fde) (w 0x23420f2cd1f03ca 0x209c55884e50a86 0xcf476b82030222 0x1a7c0f280a502d6))))) (q (q (q (q (w 0x190c17f83011a6a 0xc8440a8771059e 0x3c279834d0192 0x25820b5c0d50fde) (w 0xf647008a0f03aa 0x205c03b834d0192 0x7963f78a2102d6 0xbfc18089a31d31)) (q (w 0xb3e1878cc11562 0x3141d78e391005 0xb641f983eb0c76 0xb3c10182090512) (w 0x209c74f8ac90c2e 0x354190877103ca 0x205c03b834d1026 0xa420f2c7ef02d6))) (q (q (w 0x29404587831afa 0x5ac40b807703ca 0x5ae3f7834d1026 0x29403c8263019d) (w 0x25820f2c34d011a 0x1c40678991045e 0x1fbc064834d00f2 0x205a067c16b1042)) (q (w 0x209c06785cd0b9e 0x794007834d1dae 0x1fbc064816b1042 0x26b43c38826819f) (w 0x205c01b84f30222 0x794007834d0b9a 0x1fbc064816b1042 0x20844f68960806f)))) (q (q (q (w 0x1fbc067825702d6 0x1f45664037806e 0x10d409485b7034a 0x2fb44ae82a11bd6) (w 0x1712067c21d04ae 0x139c56681111dca 0x168421688230a6e 0x248c21a84270b6e)) (q (w 0x25744b0881d102e 0x32401b8827019e 0xbfc656416b8fde 0x52131c3f90d0e) (w 0x209c067816b045e 0x33e01b80c90fde 0x29bc28587c10e55 0xec41d781811682))) (q (q (w 0x5ae32f8cf70be6 0x5ac63b808d1231 0x3b2c2f785fb0a5a 0x1dc4412864713ae) (w 0xe0440987ef102a 0x207427b85b90fa2 0x35440988150ee2 0x33c01b87b10192)) (q (w 0x16c4160824e819f 0xbac3d8416b8b5a 0xadc1f54291806e 0x1dc41fa42d78586) (w 0xdc3d880d5102a 0xbae21d80cf1042 0xb7c1f981b91c99 0x183c05f8114866b)))))) (q (q (q (q (q (w 0x2e041f982ff0422 0xc4418b8139027e 0x3c40dc8cc91436 0xcd41c088150fa2) (w 0x33c4108291066b 0x32419088130f62 0x3541758825006e 0x324190833485d7)) (q (w 0x33c41088130522 0x32601b87b101aa 0x192c10488750b21 0x27cc75f85f70c7e) (w 0x3244128cd307f2 0x33c41082eb102e 0x3543b880370f62 0xafc40184da806f))) (q (q (w 0x268c0c480bd15d2 0x24b450c830f1712 0x3ac45c28a5518da 0xc8440a8771041a) (w 0x32601b881301aa 0x298c35983f900c1 0x110420b87150e36 0x18e431d8205091a)) (q (w 0x268c15f82c304e2 0x29c44ac8cb6819f 0x73403084f9087a 0xf0455f86e3026a) (w 0x1a9435e87190d5e 0x2e240c489a3019e 0x2072067ca19017a 0x11143108291885a)))) (q (q (q (w 0x29c425d84f90bae 0x1d7403088cb1bee 0x355409a80ed0d5e 0x242435286c70416) (w 0x2e240c48b5d120a 0x2e140678a19017a 0x204c06a80370192 0x2072067c771102a)) (q (w 0x1dc455f8d551d0e 0x139c40e42eb902a 0x332434d86d30242 0x10fc17586e5039a) (w 0x2dd440a8df70886 0x9c410282c30c76 0x1dc406784db057e 0x286405e81890642))) (q (q (w 0xdc4098b851712 0x25ac40b42eb81aa 0x80c064882105d6 0x18e42f782bf04e2) (w 0x1dc406784db0586 0x286405e81890642 0x204c01b8b851712 0x17434d873285d7)) (q (w 0x81417583f91b1a 0xafc161827116ea 0x20543b880cf09b6 0x2e240c48b850642) (w 0x3544098a19017a 0x19b42c240cf806e 0x37dc53885d70c2e 0x2ba407b80610012))))) (q (q (q (q (w 0x1b8c00d8135039a 0x28c35786cb157e 0x22b45e688030d7a 0x20543b880bd019e) (w 0x28640c48b850192 0x204c06a80371712 0x12c2798c50819f 0x18ec308881d086a)) (q (w 0x37da0e6c43b018a 0x223427c8a050b56 0xc4407681cd11ae 0x62419087710602) (w 0xafc11f8b991432 0x2e245c280cf04ea 0x73640980d5006e 0x16ac2d1840f088d))) (q (q (w 0x282c009863b0bde 0x225c12981c9018a 0x1a6c34f86f10d7e 0x20543b8843b039a) (w 0x32441082690642 0xafc5cc8a190312 0x82c1018b8904ea 0x204c5c280cf04ee)) (q (w 0x1f420e6c0d5006e 0x28640e481bd1236 0x144c69c893284a7 0x266c28289a5104a) (w 0xf0455f87d101ce 0x73440b82530d4a 0x208440a87710f62 0xafc50c81890192)))) (q (q (q (w 0x9dc1018b8904ea 0xdc4098b85019e 0x2ef442640c981aa 0xafc10580c9039b) (w 0x33c13a82771732 0x1dc450c8b890312 0x204c01b8b85102a 0xe743e4403781aa)) (q (w 0x33e6ca89048193 0x20440188cff0f61 0x86c3e883750fde 0x35601b83e5071a) (w 0x1c9434a8cc9197d 0x23e440883730fa2 0x1dc406a88250bee 0x75a06ac037102a))) (q (q (w 0xf3c1a483d50d6a 0xf0463187be84a7 0xdcc3e882778efe 0x1dc412982eb8fde) (w 0xf943408529102a 0x33a129c037079e 0xcd6326865f0bde 0x25bc41282531022)) (q (w 0x140c06a88211b6e 0x120423d803707ca 0x94e28c882081ab 0x193447c89f30bde) (w 0x33fc3e8838d104a 0xc41a487b1141e 0xcd219fc037079e 0xd8648289e512de))))))) (q (q (q (q (q (q (w 0x14bc6db821b1041 0x1fbc1b088250d12 0xcfe23d8037067e 0xbaa1b0c3730fa1) (w 0x209424088150ee2 0xdc19f881106ea 0x1ec44d987d085d7 0x2094175803106e6)) (q (w 0x35419f881106ea 0x1f142ce40d5806e 0xc3c10189e51be6 0x1a244bd849b0bce) (w 0xbae17e8037079e 0x4c23188e107c9 0x241420f82030b3a 0x197c41085ef066a))) (q (q (w 0xbac412864d148e 0xbae01b88151aa2 0x26540d084010d01 0xf3c1b6819f180e) (w 0x6942008994833f 0x25ec34283e50a9e 0xdc1e7819f0bd6 0x67e06a82eb1022)) (q (w 0x35420d0cddf04ed 0x15e206ac0d5033e 0x20944d983e519d6 0xdcc4d683750fa2) (w 0xd2450780310f62 0x94a0cfc037079e 0x283c32f85ef0bee 0x69632680370692)))) (q (q (q (w 0x20941c68bf10fa1 0x67c40882fd034a 0xdc01887b1079e 0xfe458740d581aa) (w 0xd243cb8820833f 0xdd440841a5806e 0x2794129c037120a 0x69606a8827034a)) (q (w 0x129412e82b10cd1 0xe3411b87d085d7 0x1684277841f102e 0x80c17582b1103a) (w 0x20543b881a504a6 0x69606a8827006e 0x137c40b805d0f61 0xd4015808904e6))) (q (q (w 0x36ac2d0859b0406 0x1fbc4b084271d12 0x12fc11f80d90222 0x207401b83390676) (w 0x9cc02e881684a7 0x16842cd82030112 0x3646d58961084e 0x11f4362433f847e)) (q (w 0x36a4482890903ee 0x17ac2ea836d1022 0x4a42de80b10c56 0xcfc1a0811119d6) (w 0xd2c3f787b109ee 0x1dc440e82530692 0x161c4138037102a 0x191c47c8abc8253))))) (q (q (q (q (w 0xcfe1b9881084a7 0x307440b841f019e 0x44401b881d09ee 0x17ec13b87d10f62) (w 0xd2c3f782530bde 0x1dc419c83410692 0xdc1f38321102a 0x172c04042538c2e)) (q (w 0x33c2d0839d1022 0x10b440b841f129e 0x8fc6d585b3103a 0x209c094861704a6) (w 0x31c3814081806e 0x69404088248253 0x6944128eb701aa 0xbba040c0d5104e))) (q (q (w 0x204417e88150ee2 0x209c01b839f078e 0x2a6a040c0d50102 0x175c247881d169a) (w 0xe1c41289d70cc2 0x19cc05b88150ee2 0x19741cf86530cea 0xf3c41383c71022)) (q (w 0x356040880d006e 0x127c0868a0f12c1 0x3541a189f31042 0x20941b788110c9a) (w 0xdc040880d070e 0x4445198336834b 0x4143d88a0900ba 0xdc1a1889101ce)))) (q (q (q (w 0x1fbc06a8081101a 0x2044068bab034a 0x2094228881084a7 0x107c5d5838706de) (w 0x203401b8253102e 0xab441242538102 0x203401b838706de 0xb6412988210102)) (q (w 0x197c5d58a3484a7 0x19344f98821083e 0xe1c412836f1022 0xdc040880d055b) (w 0x137c015896085df 0x1f441a18a570057 0xdbc408864d070a 0xc7401b8387104a))) (q (q (w 0x1ec21b3c081101a 0x80c0fd836716e6 0x1fbc1778817047e 0x6543ff4367834a) (w 0x2d34504877f170e 0x209c6ef8c631682 0x36412f8a5703ae 0x41408687b112c2)) (q (w 0x205c1b3889101ce 0xd0c40a877105de 0x1fbc06a83850fa2 0x20443268253034a) (w 0x20341c3882506de 0x20820d2c0370102 0x205c11c865f12da 0x224408287b109fe)))))) (q (q (q (q (q (w 0x19341c287d1102a 0xe1c412836f1022 0x69401b8081101a 0x13bc01587b083af) (w 0x7ec18e881d09ee 0xdc1a181a503ae 0x3547818081101a 0xae01b8081101a)) (q (w 0x1afc091811f0659 0xde36982e504d6 0x1dc4038aaf051d 0x4a431b40818b9a) (w 0xc1c6d040d58c72 0x6c01182728253 0x75e32587be834b 0xc6448242538c92))) (q (q (w 0x203417d88150ee2 0x1ec2177c02b101e 0x207218ec81d183e 0x3a1c0a74343983e) (w 0x1dc460f842d00aa 0x8c015880f102a 0xd9e279881c829f 0x35421b6c4f309cd)) (q (w 0x240c40643938a06 0xac40780e7020a 0xe6e29b8822872f 0x1240a482850ba5) (w 0x10a42f3802d0096 0xac26b84971aa2 0xe5c26e899f073b 0x12843f743c7894e)))) (q (q (q (w 0x1dc40268b89101a 0xeb4015880f102a 0xf1c1e6c25d1026 0x203c13d84a71456) (w 0x10ec21a881d0056 0x15ec31043d78b0e 0x19fa1fbc59117a6 0x18dc308867d050e)) (q (w 0x2042143c5ef0cce 0x257c46e83fd9c9a 0x1374253818d101a 0xe5c40e88150ee2) (w 0x3892202c02b101e 0x1a9453d8a3b0422 0x23a4258880d089a 0x1dc4251818d0976))) (q (q (w 0x105e015880f1c26 0x19a4143c4bb050d 0x10142078417078e 0x10d440e812d06ce) (w 0xf5c41385870876 0x105c4dd8590878f 0x105c2078404882f 0x4b41b383c70af6)) (q (w 0xf1e1eb8827103a 0xa1e26e8287094d 0x16442bd84d10739 0x240c0738287081e) (w 0xe1c334880d0bde 0x209c1e388130d12 0xac407858707ae 0x78a143c43b086a))))) (q (q (q (q (w 0x257c2168811054a 0x204c0c6880d088a 0x19a425186890976 0x1dc44b082b112de) (w 0xd9c015880f102a 0x2084213840f103a 0xf34334418d850e 0x209c13d84a70562)) (q (w 0x2074015880f031a 0x20320c6c2871042 0x9ee1018bab1476 0x20840c682b10b42) (w 0x636015880f050e 0x9ee015827b101d 0x32cc6288cb918f9 0x18dc28d82b711da))) (q (q (w 0x16842f7866514e2 0x137425384bb04f6 0xe5c40e88150ee2 0x634412836718c6) (w 0x65424287fe850f 0x32cc22289d309ce 0x192c0c388eb085a 0x199432f88270c7e)) (q (w 0x1dc42f7859913ae 0xac4078c63102a 0x2fb41cc4187881e 0x4c14283550942) (w 0x52413d89610b3a 0x34f422484a7009e 0x103c0158397085a 0x20941438187084e)))) (q (q (q (w 0x207421d8435031a 0x39e4408419586ce 0xd5c070819d0616 0x203c40a87711026) (w 0x4ac2a642858056 0xa1420081e90257 0x29c0f38478850b 0xac142814900f6)) (q (w 0x78c0ff8460814f 0x171c0538003104e 0x2074268827b12c2 0xe5c015880f086a) (w 0xd9c0c38195084e 0x209421d8435103a 0xa1c4b78287031a 0x23b40a78902814f))) (q (q (w 0x147c31b82b71cf2 0x137425384bb14e2 0x19345178811081e 0x27cc33289fb0c7e) (w 0x205405388210bee 0x6344128397103a 0x29e015880f06ce 0x53e517863f13e5)) (q (w 0x39320c3c19d0fa1 0x20320cace5f1de2 0x203c1b781e39de2 0xeb450d41e78056) (w 0xac40781e71026 0x39340ffc0a70f62 0xa16001881c84f7 0x20941b98a111025)))))))) (q (q (q (q (q (q (w 0x203c0ff87d104f6 0x3a8c45a427b8056 0xf943f788131432 0xafc11f868104ce) (w 0x1dc46ba8a53073e 0xac407811b102a 0x1fbc3498c24850f 0x16f413382870c22)) (q (w 0x8fc2168537032e 0x35d452984e709ca 0x10ec21a88270ee2 0xac407881d0236) (w 0xd9c165828786be 0x9ee13d80a70f62 0x1f4401581e3101d 0x6740f3881283c7))) (q (q (w 0x2ebc2d082b1104a 0x1dc413d87d103c6 0x203c05387b1102a 0x16820f1c96f0056) (w 0x25bc49081e7975e 0x78c40888250c9a 0xe84518881c84f7 0x1ec413d83871026)) (q (w 0x78c4088303014e 0x204a13dc02b101e 0x33fc3e8838d12be 0x29c3d888150ee2) (w 0x20921cbc02b101e 0x9ec4068397066a 0x78e0f1881112de 0x294413dc3871025)))) (q (q (q (w 0x203440e802b101e 0xe6605387b1072e 0xe640cac1951021 0xac40780a70f62) (w 0x13940cb85488733 0x20743a0811b1462 0x192c2c884110e4e 0x275c32f86410c7e)) (q (w 0x20841b388151e32 0x203c05387b103c6 0xe761cc88250056 0x16602980590d19) (w 0xcb40e780ef036d 0x4ec1818b93160e 0x17dc1ce41b7827a 0xe6441281e31042))) (q (q (w 0x29641b78810839f 0x1bec085839d8fa2 0xe6441281cf069e 0x2cfc1358d92878f) (w 0x104c208872f0d36 0x2ee422686c70d7e 0x1fbc02e820705ca 0x29c431b82b7078e)) (q (w 0x1dc42fb84bb1922 0x78c4108367102a 0xac40780a70f62 0x78e0e78399104a) (w 0x1c0a103c8ab10f5 0x27da1e3c637056e 0x13bc40e43cd8c9a 0x20944c2833e87af))))) (q (q (q (q (w 0x1006289833f8a66 0x10162828817014e 0x205c210841b13bd 0x3fc05384dd0306) (w 0x5740158b010802 0x77407f840502ae 0x208454082ce8803 0x29c26e8817083e)) (q (w 0x3fc3b8833f082f 0x20341aa87ef080a 0x105a19fc40106a2 0x1fbc406833f0a26) (w 0x1014200835506a2 0x12a19fc77101fe 0xde440644018bd6 0xac055880e880b))) (q (q (w 0x1ec425384a0882f 0x203c1d08b671436 0x105c17187ef0056 0x105c4af880c882f) (w 0xac40788150ee2 0x1f444af8df0882f 0x20543b884171b76 0x38220bc02b101e)) (q (w 0x203c20b8825102a 0xd4c32844178056 0x17ec059441b820a 0x19341d083030cbe) (w 0x384c1d586de8843 0x397c214c8c3199e 0x1dc415888210863 0x1f44015880f102a)))) (q (q (q (w 0x110e20b88110702 0x2b6440b895102b5 0x1f440e086690a26 0x2044221899f0702) (w 0x10a4410415b882e 0xe043e88e5f02b6 0xac40788150ee2 0x1f420adc4171022)) (q (w 0x20543b883810862 0x203c41084171022 0x35d440e44318056 0xff620b83fc8887) (w 0xe621ebc3d70945 0x25740bd88170a26 0x80c03f819b02ce 0xc3c47386b70db6))) (q (q (w 0x3d417387ef0d7e 0xc441f98a191992 0x209c25181c107ae 0x1dc41d683ab0752) (w 0xac40782fb082e 0x1dc4026815b07fa 0x397c015880f102a 0x56e20b88110862)) (q (w 0x9d20b3c3e90099 0xea4478419b9bde 0x177a1ccc8eb049a 0x3b9c3d843d78bc2) (w 0x209c0ce87d119d2 0x20543b8881d0006 0x209420f802b101e 0x3b9c41343fd82b6)))))) (q (w 0x28ec6cc86648863 0x1dc40ce87d1080a 0x203c20b8811102a 0x56c412841f0056) (w 0x1fec3fd0a26 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(6,14942159955973048942596),(7,100616656592982),(9,128106527785063),(10,1327236),(11,6752319071829623316532),(12,1207009231430066185),(20,14610384314612012646466),(21,1499308),(23,8449369975469257064581),(24,106115154387097),(25,140200014946461),(27,65133287449797893581273292458437001222),(28,12148121765),(29,6789226047682825085001),(30,128108407095399),(31,48383880929287),(35,139654017171559),(36,130857454583910),(37,130855172620390),(38,2435262985793991778310),(42,2089328376143321511229624991162374),(44,180759195041038193900940091401),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(50,7969822190145161535621),(51,34088820228122),(53,76773541869103832089215041),(54,125907571646566),(55,7416370333286044696709),(57,137485043685527081976781372333863855079430),(58,905329640255856742),(60,6899911046515465175184),(61,900812294115631236),(62,131407344418919),(64,38053228599286568471778065979737038898),(67,92919605436553),(68,128108474212454),(69,128106594902118),(70,128108473950310),(71,1328620170230988866),(72,7379521881134630494280),(74,131398888071241),(76,12148088985),(79,141304157175935),(80,2555838654423512278886047728287774),(81,1823983139865886726),(82,100616656707686),(83,120957823033417),(85,35738087776304),(86,140203773485158),(87,131407277252710),(89,309507981847180732473360662534),(90,11678236816),(93,837725059920863261),(100,631405944106836994339579822183),(101,55617339998828973620756616),(102,837755299376349237),(103,1062975419294638133),(105,311992929976338370547667189790),(106,33249444824377891171319814),(107,255046175904996590160470843398),(108,100616522457190),(111,92919941062758),(112,562986241667588151),(113,54429986807834),(114,125907571605606),(124,6641399877020267503668),(125,837769594772398143),(128,130855306838118),(131,8191345279406278180960),(135,810731505810702365),(138,215421515808933400127878594564),(144,10256632915856673923090),(145,84023517550922875531362322),(146,10256777044239291965458),(148,30239120072723),(149,5192841617441487021953610480255072),(161,125906229436456),(162,571992890763812893),(164,7969822202239789465736),(165,17115575196125504046563243853403439108),(166,1062975419630133268),(167,8389435460),(168,1338799982066081742430052236369926),(169,99516272312348),(173,16979951681),(175,99517413499004),(178,8449388001413779628165),(179,19949674348098083476480006),(180,129757741391974),(181,88859848212345678522023970),(184,14564270176),(187,125907571646617),(191,102266795630628),(192,37781367125934157930405894),(194,549474892626935839),(195,51989566190566293560025094),(197,16782842246768442624118817665614757894),(198,1139531663547768905),(200,119688341880582879414714374),(202,1139505267617488921),(204,7969822189595405746312),(205,79791760641907464358526992),(206,4611983291740613484550),(207,2150098842092227139156790516695044),(208,4611983285142604193798),(209,101167352037535),(210,22542538678277),(219,1070555559890055266666592121752667925910716422),(225,250083837610012928011676098566),(229,28110772063615235758661640),(230,10967449453085341633995995119328739332),(231,1053963270627262537),(232,2535563673063673692252786527436806),(233,563003284097572889),(234,60755828175034758819020933),(235,14610384323958465462338),(236,106114550341728),(239,88521223381088),(240,396364600461156377),(241,8634067124529111859273),(242,8449451059505949515878),(243,129757741613237),(244,106113677860960),(245,106113677795424),(246,139104127287360),(247,7084274890716363227233),(252,88860733674069567843188776),(255,8117409660129044406301),(259,65799361907464091041672799739101364228),(263,20937876475001057692959566288476381200),(269,9445872497398072647721),(273,55617339989819574940057736),(274,2089338280267692862198718212145186),(277,16782842246769651771371418773610430470),(283,314466089676631054858930331654),(284,563005483590893597),(285,12282405033),(286,3800358072196287201305),(295,10846928735012546469922),(296,10847144907794660253730),(297,1783494180170465346),(300,869295343665283174),(302,141304224292960),(304,855784545454309478),(305,163424407639797053169464451076),(306,100067035119783),(307,1031433177661751398),(315,37781736065323080777703430),(316,100617462030484),(317,139100369027136),(318,9445881522748263211110),(319,3914930955960088400793478707453981),(320,1148518521636069513),(321,534841180249096177520994607154),(322,94566523609143),(323,567033061621018613110261850137),(326,22972247214591635689095172),(328,94564912799815),(330,1135012663508934684),(336,842269348928454819),(339,842268249416818790),(340,20937491124075077819245240001363460121),(341,7121298996997744017558),(342,110513872085164),(344,139104127590572),(349,37782658402526766255284230),(354,463901001746030614),(355,12819243169),(356,102266124558387),(357,12550643764),(358,105564190449728),(359,454903148340084742),(360,68726255165481),(361,1026875694313054231),(363,7449616431),(373,1139536612759535712),(374,106114751766686),(375,810742499449987093),(378,463924643527991334),(379,572017632325853243),(380,309517654544955676075722063876),(386,1058471819668267181),(388,105559089479705),(394,7010591510958527815829),(396,314456719431473757373266567174),(397,38385830008724824099536902),(398,774702705704247351),(401,106113341538332),(402,463909248217538583),(405,6051266212743170449463),(408,534850550051491080441796223129),(410,1031432075196457013),(415,106114416091289),(417,774675765655953433),(428,1805970391362158598),(429,55012803293035415825744020),(432,106115422847004),(435,11543453769),(437,76775239019107007375679651),(438,47833655328790),(457,128657692917856),(459,9335043387777954046005),(460,56629211357231),(461,122602459422793),(462,7121258458552910979169),(476,139103590490214),(477,9372080965826560565289),(479,60755311598650549368684640),(480,14647012061240600272902),(481,982961265865299113312958595076),(483,267419229363438371770514669574),(485,1134996176808091772),(486,309515538777287487471737020422),(490,842274297670394025),(491,7449960498),(493,130853226463334),(494,1031425481885687956),(497,7416415369282788204646),(498,141304358510688),(503,240186966424658276016449552390),(504,35737819275296),(506,37782658429555511650361350),(507,110621361574204083337199662),(508,3556974611),(509,56630687899670),(510,1031434827129954369),(511,486445391383642117),(512,1058454775560192102),(513,15905824827),(514,102815881207860),(522,1459208065542299652),(523,11543257147),(524,1459221259950268420),(525,905323042246492313),(528,4611983291740882132998),(532,30527812208251332227997702),(535,179226167279687),(536,6715389531243806203929),(537,179227241136199),(538,1638599),(539,128106528039079),(540,1044961021121257597),(545,774653224459608089),(551,14623272696601146327750351938570469380),(556,8449491596850666700864),(557,563017030409011237),(563,3579064697305511960596),(564,436897547266064392),(567,563005482315522054),(568,21762362033678585266511876),(571,1824016129241743426),(574,123615100264523036400721926),(575,3557105699),(577,83566776254488),(585,76774907085813264256581728),(588,68726255214645),(589,1153061708111528038),(590,15906717917),(591,1031424932129874068),(592,118759403888793),(593,141304359002208),(594,16980353120),(595,14563876960),(597,436899747295633425),(598,4612122915974922444832),(599,396364600662482969),(600,6510092305),(606,314456719652852702304954155014),(607,855785096552456294),(609,12396644407632368042000),(613,114912656949392),(615,1139539913710575785),(618,129757741654118),(621,311979932621640291905047756806),(623,7121271958905895845984),(632,828762947690086502),(637,436899746289025049),(640,14832345184),(641,14832738400),(643,119310501748832),(644,8560181062994285076582),(652,129757741392034),(659,141302211256416),(660,140202699120736),(666,314456719542172236214033358854),(675,314465787518913584051813539865),(677,12913288357382577635358),(678,9445723876418527690848),(691,9445732885817342558304),(692,141304157175905),(693,141304291393633),(694,139103590449316),(695,60476360892425),(696,120959769190533),(697,7969862727489610219665),(698,125907571744870),(699,3800425643785031442457),(703,454892702778204165),(708,56631425900591),(710,2089338273013732066594577149198342),(711,454901499743821865),(714,37781736065329679256756230),(715,119989614136321549061472262),(722,97318390276254),(723,4685936919916181127255),(730,1139536611417333862),(731,1031433178601300070),(732,314463368781781092510665482246),(736,855784545856962662),(737,3800466176732373262404),(739,1062975417483559014),(740,108862792130662),(744,314466088864870721826681200646),(748,490951190168395849),(753,3579064696205866115094),(754,166074080067982920634036317751200314540038),(771,1144053409479696510),(778,262472306053458114634186244126),(784,13503584176538450182190),(785,140208299562163932339147103056662091579396),(787,102260554547225),(788,855784545856987280),(789,139654017663150),(808,7416419872882147139732),(817,83016819318822),(837,328798509677707289),(838,163424709612943488351884935172),(839,31133492715769044853112836),(841,38083487868849825580826630),(842,1783494179163750429),(843,247607956609005874137090015236),(844,1751958535203815490),(845,14499438098204019703812),(847,14647012050793696116740),(848,15369347237),(849,3800322043399268081672),(850,1783450743219552262),(851,2150187987981889525463080228667396),(852,9371846798439227383905),(855,3252489),(856,3318025),(857,3350793),(858,106114751733918),(859,3219725),(860,65288746528717261757423752),(861,3350797),(862,1751925545827958790),(863,1765436344710070278),(864,14352044326988337143842),(865,1805968741356404742),(866,15053020601789300105250),(867,1841997538375368710),(869,3252501),(870,12148031637),(871,3350805),(872,3186967),(874,3252503),(876,3350807),(878,267424065029818834691742171142),(879,250083837167232510801697964038),(880,3350811),(884,3219749),(885,3252517),(887,3350821),(889,3252519),(892,3186987),(893,101167217844372),(894,3800421136337113128968),(896,3350827),(897,19344621101940865436352518),(899,3350833),(900,3187007),(903,8634107671771513987225),(904,3350847),(905,69823350923296),(907,3219781),(908,3252549),(910,1031434827868741785),(911,3252551),(912,2875719),(914,37782658402526765919739910),(915,1769972933713297474),(917,32040076413534073833144348),(918,779209057398898712),(919,1837526928123854914),(924,4645147223525910094146538186661961),(925,3219805),(931,10872717379),(933,3219821),(934,13355991172),(936,309517956370640773950334025734),(944,12148056104),(945,139648849444990),(947,138549002207290),(949,89070911914012),(951,572004985391734809),(953,56631426015279),(955,824254399589310608),(959,8389353501),(961,855784545856987238),(963,55617339782617703163551817),(966,170159296342070068353355981294128169271300),(967,139101106339868),(968,35738087579677),(969,125355198283876),(972,139098690371612),(973,990910678431080498),(976,144295842330126387893238477125109915320326),(977,1031424932129742981),(979,69827377872958),(981,1031434826929086567),(991,1783483732595408962),(992,2535563673064669820937465579765785),(1007,4021827107815978049568),(1008,869297544769232919),(1010,309517049934530480010655236121),(1022,163424709428498565612926271492),(1023,262470491963644309505084358662),(1036,14610105065593773359110),(1041,56631157776457),(1049,2231320101671632279791634856673286),(1050,10182760370069404033028),(1052,311980235037580650697946431494),(1054,2535541380773754550894716847783942),(1061,2150175605558333572413412574887942),(1062,1338770269389075937576639440928772),(1064,163424709428498568361369796612),(1066,125907571646597),(1072,14610384323408709820482),(1073,1917132),(1075,309512213456488770397886726150),(1082,262473817026188621641226010630),(1083,7181492294),(1087,88255274428409791583158306),(1091,14610384323408374276162),(1092,119687235102965002542497798),(1094,237698391407338813264566026246),(1096,869295345544495252),(1099,14610114065644726231046),(1100,824258248953856148),(1102,360328107062009881),(1104,4685770268035720323078),(1108,158470228893074475671022075910),(1109,30529029805961730265759748),(1110,38385830035745321546653702),(1111,314473947251642101741538902022),(1112,25993897577256564964868112),(1113,237713201929364838273316487174),(1114,14610114065644726198278),(1115,14462540113055049785350),(1116,95668317397088),(1117,139650124816510),(1118,15906676909),(1119,2576128490155725788161253572739078),(1121,30527812208255180518694918),(1124,262470491963644302907209203716),(1125,29016544167688114276597769),(1127,262470491963644311155090112518),(1128,1783485382601162818),(1132,16118228248875984687684932382610309126),(1134,2048763556633270175118262045745158),(1135,302077319260012413655192084486),(1137,13422567513),(1138,3579078226250094084125),(1139,436897547534204957),(1141,56631425949743),(1142,37783027526586366589157422),(1145,495452588020785193),(1146,16980484269),(1147,15089733908562725355524),(1148,8389492795),(1149,237704134358433848958984093720),(1150,140754468773984),(1151,1463728159052103746),(1152,32039854976034099578814468),(1153,3691421716),(1154,3959857188),(1156,3959857172),(1157,53330676531225),(1158,55528894382121),(1159,1139541013222129728),(1160,7969862734087149789334),(1161,14832083052),(1162,495452587550883862),(1163,125906430894233),(1165,1031434826123780192),(1166,101167217803417),(1167,2474716445765130446693381471354914),(1169,13423018073),(1170,69825901346854),(1171,982961267451935292378220634118),(1172,495452590436704297),(1173,35737349365785),(1176,53330676506655),(1177,129757741818020),(1178,163424105334474099626738761732),(1179,4381431328605709904279086085627954),(1181,129757741351061),(1183,144296839352535274598401538634684622307334),(1184,69825297080375),(1185,139654956302394),(1186,833265447134036008),(1187,7416419879478747119752),(1188,130853024612423),(1189,990910678432129177),(1190,8412440461270913384512),(1193,1157564200911634496),(1194,9371513511723756068893),(1195,105563988983872),(1197,127558718398628),(1198,125907571646628),(1199,2435262984144724336646),(1201,98966919217204),(1204,495452590436966473),(1205,129757741654180),(1207,15705350341),(1211,302077319260012413655057637382),(1215,30240126828564),(1218,8389361723),(1220,139654956302364),(1221,563000534513197081),(1222,123314935083683803256209442),(1223,14610258191279639044102),(1225,7099155351487940967603626408411166),(1228,842272646321373208),(1230,436899197002973211),(1231,140754468831328),(1232,864780199165861952),(1233,4630945797),(1234,1031445275444060308),(1235,76776124467294250499022873),(1236,7416311779893550694536),(1239,833265441161150488),(1241,563003283292266521),(1242,9371810715761507786807),(1243,127558718169252),(1244,9371810749850528964637),(1249,3246811620502199779345),(1250,572016533216960585),(1251,8389361715),(1252,824258248953856152),(1253,1031434826929193062),(1254,125907571646627),(1255,628911625732413943796686192665),(1256,495452590638030889),(1258,22542538711057),(1259,8523849836),(1260,563008784206323785),(1261,680100174488068169),(1262,130298906320932),(1265,869297544702009446),(1266,1026915284315185189),(1267,69823350890544),(1268,11073396786),(1269,69822679736361),(1270,127558718136453),(1271,455615133428821146869764079638),(1272,163418362088262686699541282820),(1273,8389607525),(1274,56630218072111),(1275,309521885785522507104397991942),(1277,68726725320740),(1278,3691397127),(1279,86321931223109),(1280,1143983578275848215),(1281,463904850171019305),(1283,900805694293860380),(1284,328785314464317460),(1285,2190755281858463900940390925271046),(1286,125907840114851),(1287,855785096552456355),(1288,69827377504311),(1289,3246955742287815188500),(1290,3578997142212260896793),(1291,819750251279982646),(1292,4362412064),(1293,35738288889881),(1294,20937125941655522712030134606579761158),(1295,1031434278112927846),(1296,1630311),(1297,53330676416541),(1300,69825901404230),(1301,572013784303591497),(1302,3579082729849251667993),(1304,391847256133091353),(1309,3691421732),(1311,237708969987889299084955287558),(1312,8389435484),(1313,68726255525917),(1314,855785096552505513),(1315,8389435451),(1319,139646433173529),(1320,391848905669009433),(1321,30240126844950),(1322,454892702644117512),(1323,68727664812061),(1324,68725986779165),(1326,53330676359197),(1328,3247018800378709966856),(1329,14351864145614343290884),(1331,436899197540294726),(1332,68725651185684),(1333,69825901150270),(1335,8523849820),(1336,59380138057776),(1338,139104127090728),(1341,55529028624425),(1343,463904850171043881),(1347,3247018808627597598759),(1358,65288857168646558186635400),(1366,1058441031329284259),(1369,140203706007647),(1370,131398552535078),(1371,1139539363417817152),(1373,391843407506751513),(1375,14647012061240600199174),(1377,423386749323370521),(1380,69825901404198),(1383,10872717398),(1386,138549337817212),(1388,53332488560672),(1390,34088551882790),(1392,8412471988114417819676),(1396,14647012061241271173124),(1398,109961364119641),(1399,1144024266716463193),(1402,842273747243442339),(1409,4612122903327317114900),(1411,32439284391977),(1413,864726316518416407),(1419,2576128492272046993798200480104454),(1421,3763460089245669244944),(1422,69827176489022),(1425,69825901060151),(1426,572010484828979259),(1428,69827377504315),(1430,128656552132660),(1433,48380189507591),(1434,128656552230976),(1436,571992890763616281),(1438,69822948040727),(1439,7181475876),(1440,69827176489054),(1442,69825901109307),(1443,69825297129531),(1446,8523309103),(1447,139101106339898),(1448,8187830322),(1452,292768063391211537),(1453,4685869343927108313108),(1454,35738087710761),(1455,35738087579673),(1460,12952436764),(1462,48380659310599),(1464,100063745957947),(1465,328785315336847385),(1466,26391030841349),(1467,53330676531229),(1470,3246919713490326421521),(1472,396351403905458196),(1474,105564659392553),(1475,3246811620502199762961),(1476,4362584105),(1477,69823350923305),(1478,138554170245244),(1482,43985633058864),(1483,88859811120687052333850632),(1484,26391030816776),(1489,51987721358538431929761808),(1491,12214222855),(1495,15369412773),(1496,68727664771149),(1497,12953493532),(1498,67073565040675),(1499,3246955758233149841433),(1502,35736879570961),(1504,628911625031406149845175746576),(1505,69826370822199),(1506,463906499706937385),(1508,76773652301831256272199709),(1509,864793387331919892),(1511,386269332112014665571836854288),(1513,59380809375812),(1514,110621361551682785256013870),(1515,722987208006798498413974454276),(1518,35736879603737),(1520,549471593689333786),(1522,572024230268117079),(1526,1058448727910678691),(1528,29140413816857),(1529,3246811622151735681029),(1530,38387305919409498479984711),(1534,215510050996295),(1535,212947450041573385342862540804),(1536,14290539729910203940206604704790134788),(1538,53330676473887),(1540,1135009372893569078),(1544,824258248953847960),(1546,70125113998057619821199513),(1548,69823350890537),(1549,463914746849394727),(1550,463919145969852438),(1552,53330676416537),(1553,101167217672229),(1554,60479649685552),(1555,4612122915974653943837),(1556,3579091739247529959453),(1558,69826371108955),(1561,53330676359185),(1563,69823350824992),(1564,55531981414441),(1565,495452589698654246),(1566,138546988474418),(1567,2760969),(1568,436900846807621664),(1570,125906564980794),(1571,1967628966458137380985054450286598),(1572,139654956556414),(1573,68726725304412),(1574,8523849829),(1575,1031425481885720729),(1576,3800425643785501351944),(1577,7084121750183533617216),(1578,56630217932847),(1579,3800425643785031327761),(1581,9482702919763586662558),(1582,68726658211932),(1583,314470320990737138909272211462),(1584,139648513851450),(1585,1024107),(1588,69825901322327),(1590,454892702644117542),(1593,436900847076180041),(1595,14647012061240264695814),(1598,2150175607069896720337866078683142),(1601,292768064330965033),(1603,8389402701),(1605,8389402715),(1606,118757188673605),(1608,68726725288027),(1610,8389492787),(1620,35738087776297),(1621,4161200135),(1624,549499084701319205),(1625,463922444571959369),(1626,436900846807162889),(1627,1459221259950268425),(1629,9297992278594801811496),(1631,119989614136321549866778630),(1632,55529901039652),(1633,11953940561512599298098),(1634,837717913430867999),(1635,980477830959744093445263982598),(1636,3557007379),(1639,4362313745),(1640,1182071540700702368564615520339482680095801350),(1641,8389484645),(1642,7379517383582249967668),(1645,128656551936028),(1648,69827377766429),(1649,1139536612960870569),(1651,3246955748884884955141),(1655,7379517376985113370756),(1658,125907571744937),(1659,69827377815614),(1663,32439150026777),(1665,127558718095469),(1668,828762948092846143),(1670,815240603197677592),(1671,684603773108674584),(1675,69827377872990),(1676,12148088997),(1680,12147720250),(1683,574464631308560197744541761668),(1684,6198678022550444384296),(1689,139653681873022),(1690,454917443333562373),(1691,65288783480757152201777297),(1694,436897547266080836),(1695,35738087776288),(1697,900812295256481924),(1699,824258248953725061),(1704,15705145516),(1705,56630217924649),(1706,119988322805682997972582406),(1708,68726255525965),(1709,7382818883),(1714,55616971036922052972101768),(1715,2068969203979851894350259825983492),(1716,4685963940414098202712),(1717,2576128492272046993798200681635846),(1718,14647012061240264728582),(1720,69822948237350),(1721,396351403905458184),(1725,810740296265924657),(1729,15952379012785535331404239574199746564),(1731,1771072099553774870551),(1734,53330676359193),(1735,9999671349),(1736,5923146977392594690244548810153988),(1737,30239120105491),(1738,129757741613093),(1739,68726725287965),(1741,990910678767403141),(1746,1044961021390069924),(1748,69825565515829),(1749,15905841277),(1750,65288783422205408773832849),(1754,1153060608197492941),(1757,436884901942714397),(1758,14832083003),(1760,463897153052680200),(1761,824258248618221716),(1763,14832099453),(1769,59380406329385),(1770,21103644603738431148913084906686513158),(1772,17613609714419524723985938712654659590),(1773,98531217830747366064988228),(1774,1144053409278304382),(1775,8389238813),(1776,11073445941),(1778,16980484325),(1782,3431490758462818295878),(1785,1139539913710534820),(1787,495449290224181289),(1789,118779397026608461018873860),(1790,1026906485336940572),(1792,1148518521636069520),(1796,328789163828887577),(1801,4362526767),(1802,12550840348),(1803,1062975419295572101),(1804,129757741424773),(1805,1139536612960870563),(1806,69827377504318),(1809,653658939804252231110171492356),(1813,3579060193707361017881),(1819,463924094242054217),(1822,1067479017849200692),(1823,423386749323436063),(1829,1026922973514604573),(1831,12396707466273219805200),(1833,11274821639),(1836,51682952798215),(1837,7379400247656378327068),(1838,3556933651),(1840,55617081717386495296479377),(1841,2190737936190730283264697402851334),(1844,102266796236867),(1845,68726053888050),(1850,6913015815),(1852,12549783580),(1854,463924642386845731),(1856,69825901379654),(1857,1031445275443667077),(1858,35736879603729),(1859,396364600662204435),(1862,139100771549212),(1865,418884799030812742),(1867,628931575185540754824962015395),(1872,1134975279509479447),(1873,14647012061240600240134),(1874,1067479018654507072),(1876,9298059802902398820449),(1877,22542538645512),(1879,391847256401567769),(1880,55529297059881),(1881,99517076930588),(1887,8389435428),(1890,32039855021072293331976208),(1891,68726054150194),(1893,4362280977),(1895,9297978736455878959163),(1897,58035449928507909146345622),(1899,1148520721666203814),(1901,102266795630643),(1902,8389435443),(1905,125907236135076),(1908,247607956609014882985612197892),(1910,109957673058371),(1911,129758077427876),(1912,30240126771225),(1913,68726255165460),(1916,1058473471150235812),(1917,125905692557461),(1918,292766415063326745),(1919,32439149993989),(1920,866596112205264287751437795350),(1923,40134926188561),(1924,427876053152079903),(1925,855785096552423587),(1928,102266125131868),(1929,56629546836009),(1930,6789226069122295193670),(1931,14905428604010761609250),(1932,125355869315179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c3a885fb1095 0x301433286610bb6 0x209440a87710a26 0x111e015880f02b6) (w 0x1ec448583ad0861 0xff440b8447014e 0x56c412802b101e 0x20543b8819c87fb)) (q (w 0x56c412802b101e 0x246c223c7d10863 0x14040c3445187fa 0x1dc42288817014e) (w 0x2094015880f102a 0x1372228c3fd02b6 0x1f4428084051b1e 0x203c0b8841f0862))) (q (q (w 0xff420b88110056 0xb2c508828687fb 0x56c41283670f62 0xff440b802b101e) (w 0x61c22884171022 0xac40788150ee2 0x41a0c3c15b104a 0x6b43ff43fd9172)) (q (w 0xde4026880c880b 0x105c40888150ee2 0xde6015880f088e 0x19942c8848b1745) (w 0x27cc2fb863f0c96 0xde41d483ab1042 0x56c41281871e32 0xde6173802b101e)))) (q (q (q (w 0x20940c38a411041 0x1214395441782b6 0x27cc2fb864b0c7a 0x111c0b68821102a) (w 0x56c41281871e32 0x212a218c41706f2 0x105c218851b0a2a 0x20543b88f1906f2)) (q (w 0x203c0ad8825030e 0x32c4187415b8056 0x203c17d818793ae 0x61a1bcc6470056) (w 0x3c41b041878c8e 0x107c40b80a70f62 0x80c40885130b42 0x17bc18782ef14de))) (q (q (w 0xde441089d71206 0xbec185815b1026 0x1ec2177c02b101e 0x6560c68397032a) (w 0x203c142c2850949 0x65417788250056 0x2094015880f102e 0x9fc408419585de)) (q (w 0x267c3e885ef06ea 0x2074001825d071a 0x56c409830f13ca 0x2094015880f05f6) (w 0x24a213fc82105de 0x13ac3f785a70c2e 0x257407282eb103a 0x9fc0738203134a))))) (q (q (q (q (w 0x56c4098903061e 0x2094015880f05f6 0x203c142819505de 0x65617788250056) (w 0x56c409868904f9 0x1c0a13ec52f1aa2 0x2b7453f863b049a 0x1a0433e839f0c22)) (q (w 0x15740df81af0a6e 0x56c3b884bb15b2 0x129413e802b101e 0x3c43d8818d0a26) (w 0xe3434487d11206 0xac407815b1026 0x205c1b38195104e 0x174774832c831b))) (q (q (w 0x8c0a784690262 0x240c07582fb061e 0x205c053831c8263 0x1f42126c02b101e) (w 0x1ec407881310a02 0x1efc38c84190ee2 0x205463186610c96 0xc3c48180230bf6)) (q (w 0x144c33285f705f6 0xac407881706ce 0x388a098c18d104a 0xcfc3e882770522) (w 0x1c6420c8131025a 0x17ec39787bf0d66 0x1984332864b0bee 0x20543b8824d0a26)))) (q (q (q (w 0x240c011815b1026 0xd9c63182fb061e 0x2094015880f102e 0x171c3f74131831a) (w 0x21842f788211aaa 0x20543b8865f13e6 0xbec18782030262 0x2094015880f18c6)) (q (w 0xd9c143424d831a 0x193440880a70f62 0x82443a814e84fb 0x322c126827d1042) (w 0xbec18781950ee2 0x29c3d880eb18c6 0x205c0c688251206 0x110a126c02b101e))) (q (q (w 0xf940e7849b073e 0x203c05387b1049a 0x205c0ad88130056 0x4c60ca88270262) (w 0x17bc2fb89331041 0x80c09885130cca 0xac40782fb061e 0xb12098c18d104a)) (q (w 0x20743f787b10236 0x3944d2895d0a0a 0x1ec20c6c02b101e 0x122c464833f01d6) (w 0x53c104864b0fa2 0x63441089f30472 0x204c40a87710a26 0x39c098843b02b6)))))) (q (q (q (q (q (w 0xc4418780230406 0xac4078c6305f6 0x17dc4b58820831b 0x80c0c686650bde) (w 0xac40782fb061e 0x3234332418d8262 0x240c07385f7029e 0x1ad408889ee832b)) (q (w 0xd5403b819902b2 0xc3c282820313ca 0x240c07380f10f62 0x4c4015880f05f6) (w 0x634412838d0fa2 0x36520e7c15b1026 0x73c20f830f0562 0x203c17d818d104a))) (q (q (w 0x9ea098c1310056 0x2ecc409418d82b6 0xdbc78841cf82b6 0xb24518424d8a26) (w 0x56c409839f0792 0xe7213dc02b101e 0xab4409427d867e 0x9fe098880d02b6)) (q (w 0x56c409839303c5 0x2504285854683c7 0xb2c0ff87d0850b 0x275c2fd82851022) (w 0xac407881514de 0xe1c41280a70f62 0x4c4406815b1026 0x126a0ffc27f102e)))) (q (q (q (w 0xf94015880f0686 0x2072015c15b1026 0x7fc413802b04f6 0x205c0f180a70f62) (w 0x934098880d04fe 0x56c4098387104a 0x204a015c131101a 0x28b2053c15b04fa)) (q (w 0x1ec40e7815b8a3e 0xd9c01584bb014e 0x4c4406827f102e 0xac0c688248057) (w 0x2b62015c131101a 0x81c2a540a78376 0x239c0538c410a2e 0x4c63a181bb05f6))) (q (q (w 0x2cd207cc0f9106d 0x3e4414418d8902 0x73e30b82f681f3 0x21e20f1c00f1001) (w 0xcaa0ffc8450006 0x100410042078ca6 0x5421a801301b2 0x16844b7841f084e)) (q (w 0x562126cbaf0b3a 0x20b213dc1571a86 0x16841018a3b175e 0x206213ec90f083e) (w 0x8fc56e86971e0e 0x2cd434f8aad1476 0x7c4506822101ea 0x255c17e8cc90622))))) (q (q (q (q (w 0x386442d87d9105a 0xac1bf83950722 0x243c43887810b0e 0x1bd213ec27d10e6) (w 0x9fe0b58e230d62 0x1afa142c6f302d5 0x158a143c1b50392 0x14ec61642918a16)) (q (w 0xa461488564855b 0xac6322850f1965 0xb2620488ff0831 0xb2e1b8838b10d9) (w 0xaa175ccff1c95 0x27cc3f342ef8716 0xbde17787eb0c9a 0xc7639781f111ed))) (q (q (w 0x1cba195c71f0d49 0xd0e03f833f8d76 0xaa1b0c51f1851 0x162449f436786e2) (w 0xaa1bcc42d10ee 0x151433a43939c2e 0xe7627b8836872f 0x3242200c51b1761)) (q (w 0xbd220bc5151ad2 0x10b4279863f150e 0x110e29f8e3e8863 0x111e0f483e5080d) (w 0xdc601583711055 0xaa114c2290055 0x12744d2437d86fa 0x886110802a88a3)))) (q (q (q (w 0x114e2258cb70889 0x160458b8bf51e25 0x12e429e85411066 0x115e30b84bb0982) (w 0x16b4393844317f9 0x91c31f864f115e 0x115c49286770ce2 0x12ec26084b9055a)) (q (w 0x5c41444578c2e 0x29c415b863688bf 0xcfa15bc5f70976 0x2e400c84890a22) (w 0x5f40bc855f0aca 0x19a00cc1bb027e 0x2e61d98add0572 0xaa0bcc1450f6d))) (q (q (w 0xae63db817d86fe 0xcfe0e083ed074e 0x1f321d9cb250f85 0xe44015433f867e) (w 0x16dc4e5843488c3 0x16d40154463814a 0x11a663187fe88cb 0x2d04537850b0e55)) (q (w 0x17cc1d783b10302 0x11e64eb8cf70bf6 0xaa23dc23b0f65 0x5e43d64481860a) (w 0xe441ca837f0f66 0x51425e41798056 0x1eec0d6818086ff 0x12260bc87cb0eca))))))) (q (q (q (q (q (q (w 0x12241f683b10301 0x1eec3b281790f96 0x12361d78e1c8913 0x1cb224bc8b30ce9) (w 0x1eb424b849b874e 0x191c3b2848d0912 0x5e60bc87cb0056 0x155c45f85d71a2d)) (q (w 0x146c1f583f30392 0xfa42ab86748393 0x122424d83ec8913 0x275c3d6802b0392) (w 0x1eec52b8c8b0cc2 0x72632381790eca 0x19ac1c0833f0f59 0x7260e487cb02f2))) (q (q (w 0x7243db83a70765 0x17bc0f341c982f2 0x129447a866883cf 0x1834015433f8056) (w 0x8ae3c8822a8767 0x1ee2244c6050055 0x128c12e87cd02f2 0xcc3d64179867e)) (q (w 0x5e2019c1c90f9a 0xcc11d87af14ba 0xb6c1d281508067 0x1eec3d783f307da) (w 0x125e0bc81c10eca 0x158428b851d0e5d 0x18cc30986850a6e 0x160c0f985af0c22)))) (q (q (q (w 0x1b1c3e386970b6a 0x1d943dd82e70dbe 0x5e40e081c90f9a 0x3b4482802b04d2) (w 0xe7c15a83a501ea 0x125c1f983ed0622 0x1ecc17e81790382 0x17bc53840338066)) (q (w 0x126e1ca802a892f 0xce019849d8f5a 0x12a644482df0d49 0xae225ec4b11262) (w 0xbbc3dc40338066 0x1ee2019c0330573 0x8fc2e444c58392 0x17a263cd710ce6))) (q (q (w 0x11142258413017e 0x234438f86af0866 0xba2264c6370c76 0x234431b86390982) (w 0x10bc391871f0e0e 0x185c51488eb055a 0x295c3d642ad8af6 0x1f2c494863f070a)) (q (w 0x4a460044cd870e 0x130c363873689b3 0x18e424280c7056a 0x107c0f38c4b0c6e) (w 0x1ef2063c7650876 0x64c26680c71a1e 0x190c501832d0b66 0x1f2c4e887c71252))))) (q (q (q (q (w 0xaa063c249070e 0xdde3db81e786ee 0x1ee43b287bb0842 0xdec3db44cd818e) (w 0x1ee426687cb178a 0x2f1415c40c7818e 0x1edc1ba87b88573 0x29743d6437b8572)) (q (w 0xae43db837b0702 0x4a44f842b982f2 0x27c21c0c1a506f7 0x36c49481a50b06) (w 0xbec12482c50622 0x1ecc3b287bb099b 0x1d943dd81a1018e 0xae43e580c70f66))) (q (q (w 0xae627b88c0818f 0x143e7048b7517fd 0x9244e882d31229 0xb7419542d3818e) (w 0x114287842f022e 0x24a42d989150b06 0x9244ea8d931ab6 0xcae4db802a822f)) (q (w 0x10ec11e80130406 0x31c1698269022e 0x92408d8914822f 0x1ab2063c0c7022e) (w 0x121c0cd85ff0e96 0x9d431c863b0182 0x21f41718117984a 0x31c096865905de)))) (q (q (q (w 0x24a42c0824913a2 0x30cc24787fe847b 0xea432f8c8b0cc2 0x24540c980411ab6) (w 0x24a42c0863f0492 0x274411e88d311e6 0x1f9c1c2883a85a7 0xb4c43e8a57099a)) (q (w 0x31c096823d11a6 0x245402089d11ab6 0x8f6494863f0492 0x8f611e82ef04f9) (w 0x2204169c3830055 0x8f611e8487907e 0x196452b8b690529 0x8f6494863f047a))) (q (q (w 0xc3c08b82b5006d 0x1a6c43089030252 0xc3c09481a51aaa 0x31c096823d1206) (w 0x10447989d11ab6 0x18fc3218249122a 0xde49485810b06 0x66a08bc0031189)) (q (w 0x10bc26087230d66 0x18da11ecc250c76 0x10ec25d80131a06 0xb943638723085e) (w 0x1336134823d056a 0x10ba287c9930ac5 0x30402d850f0e42 0x10fc5eb405b8d46)))))) (q (q (q (q (q (w 0x143c091842f0002 0x1d1436b86ed0e46 0x16c36180a30d8e 0x1ba410b45118492) (w 0xfa4143827116ea 0xea41d682490a22 0xc44094869e87d3 0x4a60b38b75131e)) (q (w 0x1b5c09180db1205 0x924094805b0d86 0xea41d681930082 0x356c063812d07d2) (w 0x64c02085b313a2 0x160c3218249122a 0x16e47980371252 0x9d434f8cb50d49))) (q (q (w 0x47427082e316ea 0x160c01b83a900b6 0x16cc47980410326 0x92448a8d5b1252) (w 0x31c096823c806f 0xb8401b84ef0492 0xeac02283a90d8e 0x13e4277842f0e46)) (q (w 0x1abc352405b806e 0x92402d85b28253 0xd4448b405b91e6 0x25fc10184cc82cf) (w 0x230443c8167106e 0x64c02289d100b6 0x1b6409180db11e6 0x13e42d9842f0e46)))) (q (q (q (w 0x24a432180c7025a 0x92448a803709de 0x16e771802a806f 0x8f641b8c3b1061) (w 0xc3c481820b09b1 0x4a40cd43e985f6 0x18ec13a80c1087e 0x4a602283a905c6)) (q (w 0x8cc217c41f08b1 0x1a4c1378905105a 0x3046c14459970a 0x18e431d8b750bf6) (w 0x2e12060c87308b2 0x9cc13a8203085e 0x138443986710182 0x21e443e8c3b023a))) (q (q (w 0x18fc6ad89d1006e 0x4a402289290b06 0x23cc2d989150326 0x30612480c7025a) (w 0x107c2d081671c79 0x10be1a884468253 0x2292223c83b11aa 0x111c094823d085e)) (q (w 0x4742708d550ce2 0x274401b80c71876 0x24a431f8d5b073e 0xb6413982030182) (w 0x64c17286a50056 0x9d416e88f3122a 0x8f612485b3008a 0x406d8903042d))))) (q (q (q (q (w 0x1b5c375823d0246 0xb941ac82dd0d4a 0x190c4e8827304ea 0x64c02289290b06) (w 0x4b447985b3122a 0x313a11ec0c70492 0x25fc41b842f86a2 0x10fc31d826f0056)) (q (w 0x1336172856e88b3 0x10fc2618c3f0335 0x133431c863b0bf6 0x130c2428c4a89b3) (w 0x1dfc5b444c38c6a 0x130c31b85fb119e 0x356c03081a512fe 0x1cdc13789290b02))) (q (q (w 0xb7435e86ab0d8e 0x31c096803709b2 0x64c26685b3008a 0x1864798249122a) (w 0x230409180db08b1 0xd6436b8061085a 0x64c060823d09b2 0x16cc48a8643008a)) (q (w 0x92447989d11252 0x18601b80c7025a 0x21e2060c2491875 0x69601588c50716) (w 0xe0c1658905107d 0x8f601580610716 0x22041acc27d10f9 0xb8c137823d0707)))) (q (q (q (w 0x393a11ec9d100c2 0x18ec21f819b187e 0x92411e85b3099a 0x8f601b80c7025a) (w 0x116641683911101 0x111c1c581291145 0x24943528d5508b2 0x1142708193023a)) (q (w 0x31c6ad85b3122a 0x9cc10188f3073e 0xac16e82e505b2 0x9d417181a50182) (w 0x1844e88249047a 0x180c2284037806e 0x240c10180e70b42 0xc3a030c41f061e))) (q (q (w 0x30617d83e9040a 0x1f8a063c3a11369 0xe24094c7ad0236 0x1dfc6ef87fe847b) (w 0x46c4ea8879047a 0x34344d243e98056 0x23243de81f102e2 0x2dd478387b3023a)) (q (w 0x9dc3e187c70a26 0x27cc33088cf0ffe 0x1ee411e877f1bbe 0x924309802b07d2) (w 0x2e9c5838bc50c9a 0xc0c1968a03076a 0xc843268b710492 0x10bc420411d806e)))))))) (q (q (q (q (q (q (q (w 0x377c46a802b04ee 0xdea11ec64d13e6 0x2424482820b040a 0x1fb41c2884106f7) (w 0x2e9c6b880c7047a 0x8f609683030642 0xc0c1908ba706f5 0x344016807a86f7)) (q (w 0x153426e815508aa 0xb6253850101fe 0x129c01689110fa5 0x2e1203dc3e503d2) (w 0x5540278275071e 0x1f6407e84a703be 0x9a41bd807b105a 0x4b4181832d0222))) (q (q (w 0x1bbc5da821680f7 0x9dc397827116ea 0x197c6318ddf0c62 0x8f403d877f13e6) (w 0xdc3268b71023a 0x2e9c1248a03178a 0x20fa03dc3030642 0x129c48880fd85de)) (q (w 0x7b44cf411d83d2 0x47444084a3042f 0x254c1f28880823b 0xcb4088811c847b) (w 0xc0c5e2824900f6 0x9de1c38840823b 0x35c408e80c711b6 0x1ec1818a030492)))) (q (q (q (w 0xfa617788da823b 0x20640aa804f1d55 0xbbc44983c1094e 0x39c1c1824903d2) (w 0x474482820d1206 0xc845d38a03178a 0x924181832d0222 0x77c016411d80f6)) (q (w 0x9a406387d9047a 0xe2417787ea805b 0x474016823d8056 0x280c196811100f6) (w 0x2f141248d710606 0x47675087ca805b 0x1ee21c1c129071a 0x1224431442f9616))) (q (q (w 0x33fc1c38836888f 0xc0c19681790236 0xe0c181832d023a 0x2f1403d802d085e) (w 0xb61818249065a 0x188c3ff84bb0521 0x92430989d511ce 0x13f40dd8bf30376)) (q (w 0x2c1c01b87cd112a 0x2e9c124832d1ae2 0xc0c50183b50642 0x1a2433f407b805a) (w 0xe7c1c1c0370c22 0x47403d83031406 0x29641818249065a 0xcb45e2842f005a))))) (q (q (q (q (w 0x188a03dc3030492 0x158c620863316ea 0x2f3a08ec24913aa 0xe243f58c910a36) (w 0x18cc318802b0aba 0x71409982750c26 0xa5427e80370492 0x102c20685b08267)) (q (w 0x18c46c3850e885f 0x1c9c3a28c910c5e 0x193435f86c30802 0x1a24462861313aa) (w 0x2f1401b84fd10f2 0xc845d38d71160e 0x46c2178a03076a 0xb41248303065a))) (q (q (w 0x924217811c88ab 0xac1ca8128823b 0x1a0c29b811d0266 0xdc30884fd08aa) (w 0x2e9c1968b07178a 0x280c1da839f0642 0x1ec124802d0606 0x2f40618274823b)) (q (w 0xe143d940c39152 0x1ee43d6842f06f6 0x1ec08e8249178a 0x143c63e856280f7) (w 0x1d1430986330802 0x2804196411d8d86 0x35c403d87cd0606 0xe14420407b8492)))) (q (q (q (w 0x35c452c837b0fda 0x4b4124842f005a 0xc0c50180c700f6 0x280c13b80c68253) (w 0x31e1248d710606 0x2294099c50500c1 0x30446a84ef00aa 0x31c482820d0056)) (q (w 0x2e9c6b8812911b6 0x10bc01683030642 0x31e03d812d0492 0x228a094c2ef06b1) (w 0x15409488d30266 0x83401580c109de 0xc845d38bc5120a 0x4b4124842f0606))) (q (q (w 0x3060168a5900f6 0x4a652c8bc5090d 0xe2c5e283911059 0xb406081290056) (w 0x3043c782948183 0xdec41b4129978a 0x4b4124842f070a 0x9de27787e30267)) (q (w 0x251c0278c2304e5 0x4143f180550fba 0x2e9c1bd87d306a2 0xc0c19681110642) (w 0x9dc0968249085e 0x1934172811c86a3 0x4b41bd411d907e 0x26a40278275023a)))))) (q (q (q (q (q (w 0x30c21781111ae2 0xc845d383b5025a 0xe140ee8bc5160e 0x924181832d1406) (w 0x4761bd88308187 0x30c08e80550265 0x2e9c01b8351070a 0x92421783030642)) (q (w 0x3040948277025a 0x4a41c1802d00f6 0xc0c501839f018e 0x1561ce87b2805b) (w 0x107c18284510b41 0xda03dc233020a 0x3c42740c18c2e 0x211400787f68187))) (q (q (w 0x476277884e818f 0x3c22094c6cf01ed 0xb0c56e4133832e 0x1dc01e42338582) (w 0x213a13bc2890516 0x802145c849046e 0x99a12ac2550546 0xb5403e42a3885a)) (q (w 0xbe63c682f88583 0xaa182c38f0055 0xbcc015432d8712 0x8d611a802a85e7) (w 0xaa118c2310055 0x864015421f843e 0x89e113802a8433 0xaa1a8c60b0055)))) (q (q (q (w 0xa6c01542f185e2 0xd66301802a8537 0xaa14ec29d0055 0xa64015429f853e) (w 0x20e041802a8533 0xaa042c0850055 0xbb4015437b95ea 0xe0e350802a85db)) (q (w 0xaa1c2ca0d0055 0x36940154389917a 0xe3e70d802a8717 0xaa1c8cd650055) (w 0x1c3c0154395942e 0x115677c802a876b 0xaa22cce970055 0x88c01544c3955a))) (q (q (w 0x1336752802a8447 0xaa288cce30055 0x3bec01542a7854e 0x14b62d2802a8a57) (w 0xaa0b2c1650055 0x1bc015435b86b6 0x14be70c802a80df 0xaa065c0cb0055)) (q (w 0x38f401542cb8596 0x57e0af802a8a73 0xaa01cc0390055 0x1ec015406180c2) (w 0x1ee2818b348057 0x14ee00a86cd1b35 0x216a29ec45512dd 0x17b229fc1e705a6))))) (q (q (q (q (w 0xc4405429d853a 0x2f822a0c8830f9a 0x140c43145478bba 0x221c6ac82528a07) (w 0x152e1fc85970a93 0x24242a7c36710dd 0x16e110805a8aa3 0x1a5a2a9c3a111bd)) (q (w 0x336a2abc1f71156 0x240a2b0c4890766 0xb6c6e0456f8702 0xad422186be8af3) (w 0x15f63b483f307da 0xa222c2c3ab0ffd 0xd34700828105e6 0x135c1ee4281814a))) (q (q (w 0x8b6116808d0b3e 0xbce0f388f90fad 0x8b43f381530bee 0x322c61987fe845b) (w 0x27cc12687e687bb 0x23e407085ef0faa 0x54c0f387d70c9a 0x8b63ec87db045a)) (q (w 0x11b42eb841507ed 0x393c2ba86210fce 0x2e5c02e80510fba 0x1c5c379875b0e62) (w 0x22dc45a80a30d7a 0xd1c3d68c21177a 0x2d743ea83a7074a 0x1da450c80ab07d6)))) (q (q (q (w 0x1f6411687d705c6 0x29443f1405183ce 0x1eb43ea81e70fae 0x1443e78353068a) (w 0x25da028c7d9045a 0x1f5a051c653074e 0x1f6c3b488a1054e 0x2d7c039422d8fa6)) (q (w 0xa04039c7ad07f2 0x99c4af87e70faa 0x7c43ed8769086a 0x37e482820301be) (w 0x257c3ea83e300e5 0x80c06f80e50fce 0x1fb415387d7120a 0x1f4c3ed8769045a))) (q (q (w 0x1ce0f887d900a2 0x1f5406c84c319b5 0xe143ed876912be 0x24141018eb10fce) (w 0x3a3475f87ea81bf 0x37c3eb82210fce 0x1f3c3ec80510fa6 0x15ba116c20300e6)) (q (w 0x2b8407287dd00ba 0x36413a82710faa 0x8b414d8201047e 0x1f3c06f87d705c6) (w 0x1f6c3b481f100e6 0x1ce3ec80510fa6 0x2e2450c8a710db9 0x1dac29785ef05c6))))))) (q (q (q (q (q (q (w 0x1cc1348ae10ed2 0x9a457080e50fba 0x1f6410180510fa6 0x1ff419e87d481bf) (w 0x1f6c5048b7d0222 0x22d2116c23f09fe 0x2e2450c8d55057e 0xd7413a822d01d6)) (q (w 0x1da406f812d00ba 0x3943ee820b0fb6 0x1f4c1348ae105c6 0x37e3ec820300a2) (w 0x23422a838b19b5 0x12ec2be84c8845b 0x12c414384f911da 0x1c9c48083f9056e))) (q (q (w 0x192c24588c90e56 0x27cc669814f0cca 0x99e3ed87690bee 0x62a138ce8d0fd5) (w 0xa0424e83f916be 0x9c43eb88a10fda 0x1f6c3b482670fd6 0x84410487cf0406)) (q (w 0x1443e9822d0fce 0x37c3e782030fb2 0x1f9c10482668317 0x37c3e78203045a) (w 0x1f4c3ec89030046 0x257c3eb40df80a2 0x1f6c3b480df04e2 0x1f543ec80510fa6)))) (q (q (q (w 0x14bc00a40df8316 0x190432f818b8bde 0x1cc0be87eb061e 0x1f4c06f89050fae) (w 0x37c75f407380a2 0x1f5c13880730fce 0x1443e980df120a 0x1ce251899e80a3)) (q (w 0x3a4c39584851bd9 0x1f54210815281bf 0x1da40f3849f0fae 0x336a116c7d90fb6) (w 0x1982133c35106b2 0x396c2e1843101be 0x1f8c27987dd0fb6 0x25742d087dd081e))) (q (q (w 0x1fac1338c630452 0x257c3eb804d02fa 0x1da411687d30fb6 0x130a140c0510fb2) (w 0x109c00a8cdb04ae 0x1faa14dc229084a 0x8a428885a10806 0xa6e14087d50536)) (q (w 0x14540cb84b10ffd 0x33dc2fd84791682 0x275c323848d14de 0x1fb40be87eb18c6) (w 0x1f6402887db0ed2 0x12ec27c844c856f 0x100e41187e2868f 0x197c2fd872b0a16))))) (q (q (q (q (w 0x19043ed8c6314d2 0x20c01744318622 0xdec70080710ed6 0xbd40f988c8805f) (w 0x18fc325830f0bf6 0x37c33089c70cca 0x10c43f180f31cb6 0x1f6c3b487dd09fe)) (q (w 0x1f944ae83f918c6 0x9c4631802f0f5a 0x1f6c14d87d7056e 0x8a413487d900a2) (w 0xa043ea822d0fa6 0x240c1248380805f 0xe045de868c8107 0xb141d482050416))) (q (q (w 0x240c51d8249009a 0xbc5c487ce845b 0x32476b42818fb2 0x2ba4763872e8193) (w 0x1c4410585fb0b52 0x282c31d82750e1a 0x31405e83c511f6 0x318c17180970962)) (q (w 0x156c330429b8312 0x3c4c2bc863f09b2 0x354c3b982c3057e 0x624171829b09b6) (w 0xd74064429b9432 0x1f54185829b025a 0x1f6402887cf045a 0x19ac1af87690fb6)))) (q (q (q (w 0xbc1388281056e 0x2d745af81cc8193 0x736482820b040a 0x10b42ac8c1b0335) (w 0x22342778e8709ca 0x1abc06d8a1905c6 0x396c1b6422d8d4a 0xd6422842818fba)) (q (w 0xa0420f85050b42 0x1eb44f880db0fc6 0x80c102820b039a 0x3243eb8909120a) (w 0x1f3c02887db0ed2 0x1122064c7d9005e 0x1f7402e84ff140e 0x17bc2d0840f083e))) (q (q (w 0x370c3d6815311f2 0x79c3eb802d0faa 0x1f3c06487d3175e 0x14aa017c051005e) (w 0x1f9a017c02f0706 0x9c4064c02f1de6 0x9c607389090fae 0x1f6c3b4895f0f31)) (q (w 0x5214dc7eb0fb2 0x6640f7822303aa 0x396c28280770ca2 0x10ac3d6834d001e) (w 0x1bcc34f816b07f2 0x12f43e780230412 0x1f5c7588909120a 0x1442bd87db0ed2)))))) (q (q (q (q (q (w 0x1f54138802f0fce 0x3a343ec87d30536 0x158403942718fd6 0x5f43eb88a10fda) (w 0x1f6c3b487eb04e2 0xb3a138c7d30fb2 0x142c322830d0806 0x15ec3b4864b0cc2)) (q (w 0x32401787e700a2 0x9c40178dfc8537 0x1994245872a856f 0x1f6c14d82b70b22) (w 0x9c466980510af6 0xa6e01787e70fa6 0x36c21d82810fc5 0xffc2c88cbf1202))) (q (q (w 0x15ec3ed87690b26 0x1f9c66980c900a2 0x249c1674051805e 0x1524028865b13ee) (w 0xbc3f38d591916 0xa6c52087690fb6 0xbc3f387d304e2 0x326082827880a3)) (q (w 0x1f9c2fb82f300a1 0xbe0288153005e 0x16c3b582670a5d 0xd9c0174051883e) (w 0x354c14b8be082a7 0x232448f86ff01ba 0x10042f984bb08ee 0xbf4645847f0046)))) (q (q (q (w 0x2424326890511f2 0x1f6c3b481530fae 0x14602887dd0b0e 0x8542a386eb10c1) (w 0x23e4326800901ba 0x1a3c32240dd8046 0x322c011848f01ba 0x241447c898505fa)) (q (w 0x19343ed87691212 0x1f3c0b48b690fae 0x2da20a9c587005e 0x99c017815300a2) (w 0xc8a028c02f06ce 0x36c3534153866a 0x1cac285864509ca 0x1f8c2798c63040a))) (q (q (w 0x3942e387dd0f9e 0x8c10185ef091e 0x241447c898505fa 0x1f6c3b4864d1212) (w 0x99e3eb80510b0e 0x99a138c2d3005d 0xbc13887d306ce 0x1f4c0a9802e84cf)) (q (w 0x37c4c2832282a7 0x1f8c72d89d909e6 0x1f6c0a9841f0fba 0xb4c1338051005e) (w 0x4c29e4051805e 0xcd4482841f0406 0x1fac177802e82a7 0x9744cf405180a2))))) (q (q (q (q (w 0x197c493854884bb 0x61a133c9050c9a 0xad456e418785fa 0x9c611986390566) (w 0xbc02882f70645 0x14675880ba805f 0x1f2c4628eaf10d9 0xa0624d802e84f3)) (q (w 0xba085c10b005d 0xb4c4dc429b860a 0xade14d846111b6 0x21640358bdd0f99) (w 0xa6c1698883056e 0x682035c8bb1016 0x1ac42088950f52 0xbce14e8014856f))) (q (q (w 0x286444b8b5d1285 0x210444a87a90782 0xbde15b88db00d6 0xbdc182c2ef1105) (w 0x14215bc2b711b6 0x13b42e142f782fa 0x23dc0a9898c861b 0xbf43268905040a)) (q (w 0x318c1b388d510de 0x1ea41fc80f305a2 0x21042a88269112a 0xcb4017415380d6) (w 0xcb615b88830647 0xeea1b6c8fb07e5 0xbc03588410936 0x74444643bb856e)))) (q (q (q (w 0x2e2446d818918c6 0x21bc5ae849b07e6 0x22543d480b706fa 0xffe171812d005e) (w 0x80612f82990401 0x624446822d11b1 0x8b65ae89051712 0x18ec46d85a91cd5)) (q (w 0x2f4062849b04ea 0xbc44a87a9045a 0x242417e82e307e6 0x984463806b1082) (w 0x4b410080b5024e 0x80c5c4839f07fe 0x1d8c0358841120a 0x33a05ec02f18c2))) (q (q (w 0x210447c85ef084e 0x2f41be886f00d6 0x2354017849b11b6 0xcb415b88590776) (w 0x1ea40e68c60817b 0x3160358841112a 0xcb405e87cd005e 0x3c401740bd856e)) (q (w 0x55c0388776819f 0x2102130c8b902ba 0x146214cc06b0932 0x13cc32f85ef0e72) (w 0x2354326800f114a 0x236c42c80310532 0x235438e80bd1016 0x2f440588db0532))))))))) (q (q (q (q (q (q (q (q (w 0xf54130429990b2 0xcb6280802e856f 0x21bc1a684a7056d 0x2f440580e70532) (w 0xdf4017429990b2 0x1ac4208955056f 0x5ac749808e8777 0x23540f2842d13b2)) (q (w 0x197c437848f0776 0x190432182ff05fa 0x2294279831114d2 0x202c00788db112a) (w 0x1ac4208859017a 0x1c7442c408f8532 0xa6605e880b011e 0xbc0ef80ff077d))) (q (q (w 0x23c14c88d512aa 0x2f44058859069a 0x23e035884111b6 0x210444a87a907e9) (w 0x273400a429980d6 0xa6446a85cd13da 0x236c04787cd0876 0x4921ddc0bd1016)) (q (w 0x5a40d5813b0552 0x197c67380530bde 0x1efc32086d515d2 0x1dfc6ef831114d2) (w 0x202c44a87a901e2 0x2bbc63183f9114a 0x236c03588410776 0x14e05e808f0f9a)))) (q (q (q (w 0x10b406f898518c1 0x22940178895118e 0x236c1dd8aef18c6 0x216450f8053011e) (w 0x14e1dd80bd1016 0x27cc65f841103ad 0x14c46a8ebf029e 0xeec45283f918c6)) (q (w 0x1ea446d808f0f9a 0x14e0358841112a 0x2e0415a81150249 0x3b2c50d83f30272) (w 0x3c44d388830372 0xfe434d86d300a6 0x22543d4806b1082 0x84410480531312))) (q (q (w 0x293c035884111aa 0xc3c17e8942811f 0x456035884100a6 0x4520ebc17d00a5) (w 0x1164043408f811e 0x129c130825b0196 0x39c101834d0062 0x75c4378909120a)) (q (w 0x202c42c808f0f9a 0x21e0358841017a 0x3a0c27987390ec5 0x129438e84a7114a) (w 0x202c42c8031001e 0x23e0298087017a 0x24ac5c082b509b5 0xbc0788cff1436))))) (q (q (q (q (w 0x254c5778ecb0936 0x14c03588410f52 0x14c47e808f0f9a 0x12542cd408f810e) (w 0x5c4510845d10c6 0x23c2e684cf083e 0x21c02980bd1016 0x202c42c808708c6)) (q (w 0x2fc40174053817a 0x1504437838d05fa 0x2f442c83e706ea 0xfba043c06b1082) (w 0x22543d48c49019e 0x34ca047c06b1082 0x109c6f98ddd1b6a 0xd341b58763045e))) (q (q (w 0x13e42b5808f0f9a 0x14c05e880b10b2 0x21e0438883114a 0xbac46e800f0f99) (w 0x1ea424d817d005e 0x2f44058859112a 0x235445280531106 0x23e043806b1082)) (q (w 0x262208ac39f097d 0xf9c1ba854105d6 0x21c05e8859011e 0x7ba043c06b1082) (w 0x1b7c3288199016e 0x1dc484879101ce 0xbc5bb8a23056a 0x1ea462489430a0a)))) (q (q (q (w 0x220c029834d112a 0x202c04388590062 0x23e0358841017a 0x2164047871d11a9) (w 0x21e04380bd1016 0x21bc1ba83ef1105 0x126c01780f119fe 0x210444a87a909fa)) (q (w 0x21c3e6805300d6 0x23e0be82ea810f 0xc8a0ebc49b005e 0x1f3403588411366) (w 0x2f442c880b0062 0x7be04388db00a6 0x236c02980bd139d 0x21040f78883010e))) (q (q (w 0xdec3b1422f80d6 0x126407f886f00de 0x1c7446a8955005e 0x1ac420808711b6) (w 0x202c42c822f0f9a 0xf34630406f817a 0x1bc45288950f52 0x2104029808711b6)) (q (w 0xdec354436b80d6 0x59621a85b702ca 0x594207833510dd 0xdac46a85b70b86) (w 0x1bc21a88a509de 0x202c11787cd001e 0x21c46d8859017a 0x596035884100a6)))))) (q (q (q (q (q (w 0x192425682b50f41 0x7045118b770a3e 0x22940b2802f14ae 0x1f3400784ef00de) (w 0x216444a87a9045e 0x7bc44180bd1016 0x14e04388db00a6 0x30146318c871781)) (q (w 0x14c64584b11c26 0x21e4c2854e80df 0x1b2443780dd01ed 0x146c017869906e6) (w 0x220c63180870a3e 0x9a4096889500de 0xc4418780231916 0x1ac420805305f6))) (q (q (w 0x22941e6854e817b 0x220c1aa81dd0ca2 0x255401780ff00de 0x210444a87a9017a) (w 0x2f61f4806f80d6 0x126c017817d1791 0x236c02980bd1106 0x3014352406f80de)) (q (w 0x37603784a4817b 0x21bc150893717d9 0x874188895f01ce 0x1ea42538e830ec6) (w 0x1ac42082fb112a 0x1bc334895300a6 0x874777416581ba 0x1bc2538e830ec6)))) (q (q (q (w 0x376303816501ba 0xbbc44184291311 0x1ac42088950f52 0x37606e88d500a6) (w 0x7a4017819d1105 0x14c44a87a903be 0x59606e88db00de 0x257c0ce82b710dd)) (q (w 0x5741aa888303bb 0x22543d4831101ce 0x1ac420805305f6 0x7be0b280dd11b6) (w 0x77210ec06f094d 0x1ac42088950f52 0x144c09541dd80a6 0x39c0ee8883010e))) (q (q (w 0x8740f780770622 0x1bc02982fb02ca 0x37446d806b1082 0x53c4ff802e810f) (w 0x37446d806f12aa 0x139a095c06b1082 0x10d408884f30546 0x2040ab8283114a)) (q (w 0xc3c481820301ce 0x2104037805305f6 0xd5410e816500d6 0x235404380dd0d22) (w 0x25ba037c8c70256 0x3a0c26e87630986 0xb22040c4a70a02 0x322c53883470bf6))))) (q (q (q (q (w 0x8fc135826d0102 0x684631802f0702 0x235409688950f52 0x814105820314f6) (w 0x240c07382fb061e 0x202c035884100a6 0x1414030408180de 0x235417d8081114a)) (q (w 0x1bc405805314f6 0x250a030c06b1082 0x210444a87a912be 0x236c182805300d6) (w 0x3c44c4406180c2 0x18a037c0610f9a 0x4c4356850f0982 0x82465f869b0e86))) (q (q (w 0x178c0898e2b08ce 0x13f40dd813f003a 0x220a040c2fb0626 0x7cc34b80c502a6) (w 0xbc463811b14a6 0x240c1fc802301e2 0xbec44a87a9061e 0x210403087cd00a6)) (q (w 0x3bf4437408780d6 0xbc177817d1106 0x14c04388db0936 0x2322043c0610f9a) (w 0x192c324820901d6 0x3afc18880270822 0xa642fb814f0cbe 0xbec44a87a911b6)))) (q (q (q (w 0x21c029806b1082 0x210403780610f9a 0x14c17d831100d6 0x111a029c06b1082) (w 0x3bc401740618766 0x1be07f802e80d7 0x1fea043c2210029 0x77c01740c59a52)) (q (w 0x3ae23b86fe81bb 0x370a07fc143063d 0x107c02d41138ec2 0xe941d181808257) (w 0x1db43fc8eb31012 0x44c0ce87f28263 0x4c450d87af020a 0x3acc3b687f91012))) (q (q (w 0x79c3fa411388c2 0xfea089c1130263 0xb4c3fb41438222 0xa543fb41138226) (w 0x55e2e08ed282a7 0xd9414b816101d5 0x14bc56740eb86c6 0x108c1c941658256)) (q (w 0x7762c18e7c8377 0x3620efc12d1245 0x130c14e825f008e 0x144c7418015076a) (w 0x241444f85ef0406 0x217c4c2818711f2 0x1ef433584eb06ce 0xbec18d418783be))))))) (q (q (q (q (q (q (w 0x8761b3885e83df 0x22140c3884903de 0x9620c3c8310f12 0x131a032c34b00ca) (w 0x191c5f2422f8ca6 0x99613285ec84bf 0x392135c3590a5d 0xb6c3ff426d8706)) (q (w 0x128c24942999096 0x56633181588543 0x25da151ca5910d1 0xc16326879d111e) (w 0xc4e47c848f0e55 0x67a18fc7010d89 0x3bfc322836903ee 0x1e7444786610a1a))) (q (q (w 0xe8c23a82fd0c9a 0xada0cfc305120a 0xc1617183f30372 0x67c434877f056d) (w 0x197c2f78164833f 0xd8e0ef84f70c96 0xb5c15f8e091c9d 0x394c7518735116a)) (q (w 0x9a41718b891432 0xdf43fa436b9d96 0x11e40ab43738746 0xdcc3b68ecb09b6) (w 0x464088812d0616 0x142c272811b0fe6 0x19841cf83e71002 0xd8c1b5877f005e)))) (q (q (q (w 0x322c32589f3033e 0x37641b4438188e6 0x31dc1c082fd1212 0x200427281190d4a) (w 0xbc23a876d06e6 0x142c2868ecb0efe 0xd8c1b583f90cc2 0x322c32589f3033e)) (q (w 0x1be4373437388e6 0x3cc0fa8215052e 0x241448483690746 0x1984286847505fa) (w 0x322c32589f306d6 0x2d041e2438188e6 0x26c4fe87090d82 0x7dc10a86970dce))) (q (q (w 0x5a20fbc645061e 0x298c04d83c51682 0x39643ca438d8e12 0x18d42d78dda8727) (w 0xfcc27280630c62 0x6c40c98d730e46 0x10641c9884d11ee 0x98c1c686ab0e2a)) (q (w 0x7dc32182ff05f6 0x17bc1fc8ecb01e6 0x136c23c816883ef 0x7dc4818b331702) (w 0x142c765847508d6 0xdac32f85ef0cc2 0x192c4f9819f06c6 0xe041b984731916))))) (q (q (q (q (w 0xafc2d7816883ef 0x17bc1b981f705ae 0x67c32f83110c86 0x2c6a131c64b13e6) (w 0x1bcc271824f0b5e 0x18d445a88b1089a 0x98c1f582df0c62 0x9c09f813b0362)) (q (w 0x190c17f8697003a 0xc4418b89031666 0xfe4330850b1d96 0x67c1b1836b0cbe) (w 0x11cc645864b13e6 0x21341e18c7684c7 0xfb416f81b1116a 0x3cc765847307d6))) (q (q (w 0x198428582630726 0x192c4f9819f06c6 0x160c34b830e8703 0xafc0b485af0c86) (w 0xe041b981f705ae 0xdac13180f30726 0x142c1fc865f0bde 0x27cc0cf83630cc2)) (q (w 0x67e32584731916 0x26c04e84e71d89 0x1e3402080450126 0x24e104820d0bfa) (w 0x1994395848b029d 0x15fc22d864b0126 0x334c1fc816d061e 0x24e76e8311019e)))) (q (q (q (w 0x24c04dc409029d 0x13f45b6854a8127 0x1e541fa409d838e 0x27404984ff09ee) (w 0x27627b888a8127 0x2172049c09b0125 0xbf45a8409b86fa 0x26e04d816d8c9a)) (q (w 0xad410a86e90d7d 0x286c1f983171702 0xbc0dc80f117ba 0x1e140498ecb0136) (w 0x26e04e800b000a 0x17b204ec2290b39 0x68c29641f7853e 0x2d7449883dc8347))) (q (q (w 0xc5c49a830e84c7 0x334c6ac834285af 0x160c2d743438efe 0x10c529877886c7) (w 0x3b446440438082 0x322c14c437381ea 0x128c02942999ab2 0x21743be83ee8703)) (q (w 0x3c427e831105fa 0xcc4af87b4871b 0xce3b287bb0f6e 0x126c0178073071a) (w 0x16e21c9c48902fa 0x33fc42e877d0c4e 0xe4c02981c90777 0x7260be849b005e)))))) (q (q (q (q (q (w 0xe3403983bb00a5 0x218c1d98033005e 0xce24d817d0392 0x2312039c3890571) (w 0x13dc03981c98126 0x13dc0e488c080e7 0x77c27b807302ca 0xb7c17e8a1c80e7)) (q (w 0x3b2c2dc8a1b0622 0x3bc40dc80f107e6 0x211c740815682cb 0x1b7c08884db0816) (w 0x2e0409c8b33017e 0x190c17e82fb027e 0x286c188839f056a 0x3c4096830b07ce))) (q (q (w 0x4b401941578372 0x55c15cc0730393 0x1cc0b241579256 0x55c447879d0392) (w 0x55e1be886880e7 0x1c4c24d8767005d 0xe36029802f038e 0x24c44987a50385)) (q (w 0xbc3b382fd0392 0x24e04981c900e6 0x7344828bb50d2d 0x3cc1fc864d05fa) (w 0x13f43ce888f07de 0x55c0e4809311a6 0x55e0498073005e 0x148c0b186e10e7d)))) (q (q (q (w 0x123c0fa83690a1a 0x261447c80f30d2e 0x2d7c48481cd120a 0xdf4434864d05fa) (w 0x223c469815707f2 0xbc0e480930f3a 0x33c534407380e6 0x3252049c5130a02)) (q (w 0x534067c3110bde 0x1cc0b889a501ce 0x80c49d414d8126 0x190432f85ef062e) (w 0x3620abc0730622 0x2fb42f6823f156a 0x109c4318015054a 0x1cc0ab84dd084a))) (q (q (w 0x242442f86430126 0x240c42483170406 0x190432f85ef029a 0x13442d040938622) (w 0x197c2f7809302af 0xc5c10183110c82 0xe2428c409380e6 0x26c039836b0ff6)) (q (w 0xdf442f41c3829a 0x7c446485fb11f2 0xc4c4c242a58f12 0x318c15281c28627) (w 0x3c4079802f033e 0x5341fc809b0126 0x3c459981648127 0x1caa0a6c2b90136))))) (q (q (q (q (w 0x271c32f81658bf6 0x10ca0e1cc630c82 0x34c38f877309ca 0x1efc2ab88bf0ffe) (w 0x11242268045096e 0xfac0d88135025e 0x318c76583f907e6 0x103c18880f306d6)) (q (w 0x80c03983890b42 0x5340cf81c3061e 0x34e15c809b0126 0x113402284b710cd) (w 0x1160d881350892 0x2db434b81f10029 0x103c21380d3008a 0x3cc10183890b42))) (q (q (w 0xdac0e18311061e 0x26c0398587033e 0x24c0a682b907f2 0x22fc3e0820e808b) (w 0x3b2c6318d8d190e 0x322c6108b6d056a 0x26c02281c71216 0x257445140458572)) (q (w 0x123c292409395b2 0x1afc308873b0c6e 0xa4429b81970d06 0x257445184bb1882) (w 0x15a440482290126 0x3c4017838d0936 0x3b2c022807307ce 0xb7c0e38b6d1b1a)))) (q (q (q (w 0xae4485839f1842 0x102469e84708127 0x4fc5c0840b000a 0x2db416f809307de) (w 0x71c610890b1b1a 0x215a002c2b91d96 0x7cc55d814b0b6e 0x2ba418788c5086a)) (q (w 0x224c1fc86a5109a 0x3c415b40939146 0xe945c0886d0137 0x34e0e482b9008a) (w 0x19ac1be806b09b5 0xfcc16f8b6d1d96 0x724022886d01a6 0x16e415b406b8572))) (q (q (w 0x2db4436806b00a6 0x11415c81c91126 0x3cc4ae809280d7 0x8a403589090127) (w 0xb7c5b68ecb008a 0x34c03981c907e6 0x1140e488090572 0x24241d1809280d7)) (q (w 0x1e9403581b11d96 0x1140e488090452 0x1140e4876700e6 0x1ae03581b9005e) (w 0x1ce3088ab300a5 0x4bc32b8f011189 0x21b448480a312ee 0x224c363874906fa)))))))) (q (q (q (q (q (w 0x72416f81b10f4a 0x286c1f583ed005e 0x1415c8ecb008a 0x224c0e68766800b) (w 0xbc1348e53008a 0x126c002806b17ba 0x140358bdd005e 0x334c6028298800b)) (q (w 0x1ae1c4852e808b 0x212a049ce130179 0x8c6c840a390ce 0xc4418786cb0dd6) (w 0x2f617e8005097a 0x122423083b31659 0x3ce253894a81a7 0x5f401780d70199))) (q (q (w 0x10843fa40cd8936 0x35e404876d0ff2 0x802086c10d1a8d 0x13fc509412f8442) (w 0x1a603481d4826b 0xaa0a6c2210655 0x1024480402b8a0a 0x6c61a68260833f)) (q (w 0x17420e1ccab1bf5 0x10342ab41c9800a 0x756150854c839b 0x14a100c2fb10fd) (w 0x19e4029420f87b2 0xa6633d805284c3 0x14a150c3cf00a5 0xf8402942a58792)))) (q (q (q (w 0xdae1ef80528573 0x14a1bec3d100a5 0x1894029438d87a6 0x2b605680528727) (w 0x14a1d9c3e500a5 0x1a0c02943bb8a52 0xf0e33f8052877f 0x14a1e2c68100a5)) (q (w 0x1a1402943c98cfa 0xf36335862a80a7 0x15aa023c66b008d 0x14c401743cf8cd6) (w 0xf4e299802e87a3 0xba0edc1db005d 0x21401741098212 0xbe0c1802e810b))) (q (q (w 0xaec664820905f1 0xf120c1ccd30e4a 0x255a15dc3c90582 0xbe610c82c1844e) (w 0x4020edc1db0169 0x184c31b43d9815a 0xf7e159863a87bb 0x255a1f0c4f514c1)) (q (w 0x13721f2c10d1822 0xf0a1f4c06f065a 0xc3443c43ef841e 0x2762f7809c87eb) (w 0xfee21684f50891 0xada084c1090029 0xffe43887810342 0x216c1ff817d1101))))) (q (q (q (q (w 0x130a1ffc31105fa 0x9f44ab884501b2 0x83443e83b51d06 0xbf442d44038406) (w 0x100c20cc30f02fa 0x10c625384a50847 0x2be14e80af0985 0x13344ab83830b3a)) (q (w 0xcb41f48e8312de 0x2204168887d0342 0x21c43c084a70862 0x22040d082948863) (w 0x216a14ac8710f02 0xaf42f68067053e 0xb7461286110586 0x12ac0d7816f0d4a))) (q (q (w 0x135443984f915b2 0x108c2898ab70c02 0x1e041e0829507fe 0x21f2033c43110e2) (w 0x19e14a806705ee 0x21f41a389a510e5 0x103c16b8cc10036 0x19c1e984dd0806)) (q (w 0x39c09688710f02 0x19e218829507fe 0xa7e012801b068d 0x83443e8de502ad) (w 0xa5403384190406 0x55e18487b880cf 0x17bc6e984cd10f9 0x21142788956857b)))) (q (q (q (w 0x26c09d89030222 0x318c4c6409b8a5e 0x1e04326890908fa 0xbf423f858710e2) (w 0x21cc02e809b10b6 0xd7415e815709aa 0x19c3dc82690616 0xbde14088808587)) (q (w 0x26c42d8cff0586 0x55c26a887300ba 0xc2c033835d0f72 0x359a04dc2bd04d2) (w 0x29545b98d350566 0x29ec23f86430602 0x21c43c0830f00ba 0x21f410680670f72))) (w 0x678136 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,69825498636343),(2,4362510361),(6,14942159955973048942596),(7,100616656592982),(9,128106527785063),(10,1327236),(11,6752319071829623316532),(12,262472608174223535651697139732),(20,14610384314612012646466),(21,125907571744921),(22,56628808704041),(23,8117288053044910587932),(24,106115154387097),(25,139098421993525),(27,60480052191273),(28,1482917),(29,6789226047682825085001),(30,128108407095399),(31,48383880929287),(33,12214247431),(34,2535551293663280838445638281723910),(35,131403317502055),(36,130857454583910),(37,130855172620390),(38,2435262985793991778310),(40,837725059585220637),(41,130856783429758),(42,98966247776308),(44,180759195041038193900940091401),(45,15369535651),(47,9740061028098951421956),(48,2072813),(49,9740205152083120300036),(50,65289115526649130328825958),(51,7084009131602929426473),(52,7416482931522797707397),(53,1876101),(54,125907571646566),(55,10268876828),(57,104462061264991),(58,905329640255856742),(60,6899911046515465175184),(61,1053963821725253696),(62,131407344418919),(64,171519096399156926412519468761811333054470),(65,2089251613885993283102096230645766),(66,9731940380),(67,15369281668),(68,128108474212454),(69,128106594902118),(70,128108473950310),(71,1139536053607309337),(72,7379521881134630494280),(73,14610258191279638839302),(74,131398888071241),(76,12148088985),(77,8449473532966818193449),(78,127558718136429),(79,141304157175935),(80,2555838654423512278886047728287774),(81,20771337609744868847694398729455124486),(82,100616656707686),(83,436899746289000473),(85,35738087776304),(86,131407411134566),(87,8707921676807452254310),(89,309507981847180732473360662534),(90,11678236816),(92,265742618141777946),(93,837725059920863261),(94,247617326706544180837310758918),(96,69825901027369),(97,92919000907830),(98,7379454304047120261160),(99,7084238822330750910504),(100,100617462030489),(101,6789226074075533967496),(102,76468358574804330078445574),(103,130300516933652),(105,16980484148),(106,33249444824377891171319814),(107,9297996775043644186664),(108,100616522457190),(110,88520954478620),(111,2150173130585392182801594914979868),(112,562986241667588151),(113,54429986807834),(114,125907571605606),(117,20272877059324789673911444252838346781),(121,990899682308989024),(124,819754096751550516),(125,837769594772398143),(126,106114952691764),(127,1031425481885515816),(128,130855306838118),(131,8191345279406278180960),(132,10872856604),(133,12147925020),(134,100617462030469),(135,810731505810702365),(137,12148080680),(138,828762948092346431),(139,1134976933408022583),(142,100062068416566),(144,10256632915856673923090),(145,84023517550922875531362322),(146,10256777044239291965458),(148,15089562766279528562692),(149,15369576611),(151,125906363736227),(152,99517077078056),(153,52230493741087),(154,328785314934104084),(161,83020040822857),(162,571992890763812893),(164,7969822202239789465736),(165,17115575196125504046563243853403439108),(166,15571132579),(167,8389435460),(168,1338799982066081742430052236369926),(169,1135012670488444956),(172,534845713204356845768913887270),(173,4612122915975123410969),(175,12148056188),(178,309517956961071707693775339548),(179,125907034874009),(180,129757741391974),(181,88859848212345678522023970),(182,68723973513269),(184,14564270176),(187,125907571646617),(188,139098422247448),(190,2072763),(191,102266795630628),(192,37781367125934157930405894),(193,309515538519001538093572472836),(194,549474892626935839),(195,60453412234661670926622792),(197,15369257069),(198,128655745982528),(200,119688341880582879414714374),(202,972846245767209013),(204,7969822189595405746312),(205,79791760641907464358526992),(206,4611983291740613484550),(207,3911115109379162546180),(208,4611983285142604193798),(209,828762948629766310),(210,8322203712),(216,65288746551240207293907040),(219,1070555559890055266666592121752667925910716422),(221,129757741654149),(225,14499438113599665651716),(228,38386973738381490360885254),(229,28110772063615235758661640),(230,245139331413531887117577273348),(231,572013784035156027),(232,2535563673063673692252786527436806),(233,563003284097572889),(234,76472675630909606962905184),(235,139103522168857),(236,106114550341728),(237,783714856452956188),(238,56629546754083),(239,13422501913),(240,396364600461156377),(241,100615582302248),(242,8449451059505949515878),(243,1532085),(244,106113677860960),(245,106113677795424),(246,139104127287360),(247,4685770264736917004294),(251,130857723322555),(252,88860733674069567843188776),(255,864791192536883264),(256,10773348929249242054690),(259,738679957609734199),(263,105015911309438),(267,1153060605713449024),(268,11342749859),(269,9445872497398072647721),(270,109964115378234),(271,12148056227),(272,15369281699),(273,6789226070776596381832),(274,2089338280267692862198718212145186),(275,11342749829),(276,15369314469),(277,2048686797701373507247487576047622),(278,9409386962579169659429785362474239531938281029638),(279,7305482666420912742455),(280,12148056197),(281,61026586763311),(282,15369281669),(283,314466089676631054858930331654),(284,563005483590893597),(285,12282405033),(286,12953026588),(294,1062975418423222440),(295,10846928735012546469922),(296,10847144907794660253730),(297,1783494180170465346),(298,1058442131042238627),(300,869295343665283174),(302,139104060186720),(303,572025879535558743),(304,141303284752510),(305,2535563673064042631638959857672198),(306,8781713157802637459623),(307,37782658542145502737506310),(309,15772459141),(310,15369576550),(312,59377319321647),(315,564556274995850791849297125479),(316,9297996766251510644791),(317,534850550051423518200377278596),(318,1139536612691542071),(319,140212619999407817692146916392277771485188),(320,2072604),(321,534841180249096177520994607154),(322,119989688067422379770708002),(323,14462684238689358585862),(325,4056932569291607800677344204791814),(326,22972247214591635689095172),(328,436899197540237344),(330,1135012663509033001),(332,141302211010686),(333,1482780),(334,130857723322531),(335,53331213066245),(336,106115691372670),(337,8412553035868434866205),(338,106115691405438),(339,102815679930470),(340,20937491124075077819245240001363460121),(341,7121298996997744017558),(342,21103583771367923164338350075335335976),(344,31133455826791098762207282),(347,1531932),(348,105015642677374),(349,1153050162366496871),(352,864784048261972032),(354,463901001746030614),(355,12819243169),(356,3911160153072286081028),(357,12953026618),(358,105564190449728),(359,454903148340084742),(360,68726255165481),(361,1581237),(363,19949231540658175953911812),(373,1026922973178863641),(374,12953460894),(375,2072769),(376,12953460905),(377,130857723322500),(378,463924643527991334),(379,105561438289948),(380,105564459016256),(386,102808699609113),(390,463924093772177476),(393,37782843005095834814996508),(394,7010591510958527815829),(396,314456719431473757373266567174),(397,38385830008724824099536902),(398,403600492662010000414735384580),(399,11031630393720617852962),(401,1581084),(402,463909248217538583),(405,15571132580),(406,14831845404),(408,534850550051491080441796223129),(410,1031432075196457013),(415,17181941856),(417,309515538777255941930494304260),(419,53331213451272),(424,15906676941),(428,15906726117),(429,6715430086732814680212),(432,4612122919273658589213),(433,60480052052003),(435,1581243),(437,105015642808446),(438,29016617963676006952960024),(440,106114952151092),(441,2150158270166174214993048353546246),(443,99516003336216),(444,140212620181986647464420478466090929881094),(445,102816619503779),(446,106115691307134),(447,38385830035748620886802438),(448,141304223744096),(449,1876133),(450,15369609379),(452,1941733),(453,127558718431396),(454,106115691176062),(455,139103590449315),(456,6789163018732545753224),(457,131407411535998),(458,100066900877366),(459,572024228724326431),(460,56629211357231),(461,122602459422793),(462,98962019614745),(473,141300197212256),(474,1053968221651796121),(476,139103590490214),(477,122606217838688),(479,1153052361390276734),(480,14647012061240600272902),(481,140753461821566),(482,140752388079742),(483,267419229363438371770514669574),(484,140753462083710),(485,1134996176808091772),(486,131407344418943),(487,141300130111585),(488,14832738332),(490,842274297670394025),(491,7449960498),(492,1058455874735947878),(493,130853226463334),(494,59380809392208),(495,60478508621863),(496,3210062261836507676680),(497,7416415369282788204646),(498,7084373982553421578304),(500,972885281919991836),(503,1153052359041409150),(504,35737819275296),(506,7084013648397300432960),(507,110621361574204083337199662),(508,3556974611),(509,3800421132488486887432),(510,67103500528896231798415456),(512,68727664812109),(514,17614096549201299611998955276368740358),(522,1459208065542299652),(523,572025878663094360),(524,1139516263136403492),(525,905323042246492313),(528,4611983291740882132998),(532,30527812208251332227997702),(535,6912761894),(538,1638599),(539,128106528039079),(540,1044961021121257597),(545,436897548205547551),(551,14623272696601146327750351938570469380),(553,97926681133960457836109894),(554,129208187396260),(555,314467903397406378127138299910),(559,6641589058989466239028),(560,2072757),(562,139103590228070),(564,309512213456488759951251079174),(567,563005482315522054),(571,1824016129241743426),(573,824251650742321176),(575,3557105699),(576,129207985799349),(577,83566776254488),(579,138546787123252),(587,130298638049328),(592,118759403888793),(594,16980353120),(595,14563876960),(596,119687235102965001334423558),(597,436899747295633425),(599,396364600662482969),(600,6510092305),(607,855785096552456294),(609,129203757678755),(610,105563317854232),(613,114912656949392),(614,130307497394240),(618,129757741654118),(621,311979932621640291905047756806),(623,7121271958905895845984),(637,436899746289025049),(641,15705284704),(643,119310501748832),(644,8560181062994285076582),(647,866596112242148767599620784158),(659,141302211256416),(661,15369273493),(662,11879653534),(663,15839568005),(666,314456719542172236214033358854),(668,130307497295924),(669,990910678767673506),(671,12147228730),(678,9445723876418527690848),(681,36874672761230334552875014),(691,9445732885817342558304),(692,141304157175905),(694,139103590449316),(696,120959769190533),(697,7969862727489610219665),(698,125907571744870),(699,3800425643785031442457),(700,463906498901516296),(703,454892702778204165),(706,17614096549201299612075528565802795014),(708,56631425900591),(710,2089338273013732066594577149198342),(711,454901499743821865),(714,37781736065329679256756230),(748,490951190168395849),(753,3579064696205866115094),(754,166074080067982920634036317751200314540038),(778,262472306053458114634186244126),(784,13503584176538450182190),(788,855784545856987280),(808,7416419872882147139732),(837,328798509677707289),(839,31133492715769044853112836),(842,1783494179163750429),(843,247607956609005874137090015236),(844,1751958535203815490),(845,14499438098204019703812),(847,14647012050793696116740),(850,1783450743219552262),(855,3252489),(856,3318025),(858,106114751733918),(859,3219725),(860,65288746528717261757423752),(863,1765436344710070278),(865,1805968741356404742),(867,1841997538375368710),(869,3252501),(870,12148031637),(871,3350805),(872,3186967),(874,3252503),(876,3350807),(879,250083837167232510801697964038),(880,3350811),(885,3252517),(887,3350821),(889,3252519),(893,101167217844372),(894,3800421136337113128968),(908,3252549),(914,37782658402526765919739910),(915,1769972933713297474),(917,32040076413534073833144348),(919,1837526928123854914),(931,10872717379),(934,13355991172),(951,572004985391734809),(953,56631426015279),(959,8389353501),(961,855784545856987238),(963,55617339782617703163551817),(967,139101106339868),(968,35738087579677),(969,125355198283876),(973,990910678431080498),(977,1031424932129742981),(979,69827377872958),(981,1031434826929086567),(991,1783483732595408962),(1007,4021827107815978049568),(1008,869297544769232919),(1023,262470491963644309505084358662),(1036,14610105065593773359110),(1041,56631157776457),(1050,10182760370069404033028),(1052,311980235037580650697946431494),(1054,2535541380773754550894716847783942),(1061,2150175605558333572413412574887942),(1064,163424709428498568361369796612),(1066,125907571646597),(1073,1917132),(1075,309512213456488770397886726150),(1082,262473817026188621641226010630),(1083,7181492294),(1096,869295345544495252),(1099,14610114065644726231046),(1100,824258248953856148),(1102,360328107062009881),(1104,4685770268035720323078),(1110,38385830035745321546653702),(1116,95668317397088),(1121,30527812208255180518694918),(1124,262470491963644302907209203716),(1125,29016544167688114276597769),(1128,1783485382601162818),(1137,13422567513),(1138,3579078226250094084125),(1139,436897547534204957),(1141,56631425949743),(1142,37783027526586366589157422),(1148,8389492795),(1153,3691421716),(1154,3959857188),(1156,3959857172),(1157,53330676531225),(1158,55528894382121),(1161,14832083052),(1166,101167217803417),(1169,13423018073),(1176,53330676506655),(1181,129757741351061),(1186,833265447134036008),(1188,130853024612423),(1190,8412440461270913384512),(1193,1157564200911634496),(1195,105563988983872),(1197,127558718398628),(1199,2435262984144724336646),(1201,98966919217204),(1204,495452590436966473),(1207,15705350341),(1218,8389361723),(1221,563000534513197081),(1228,842272646321373208),(1230,436899197002973211),(1231,140754468831328),(1232,864780199165861952),(1233,4630945797),(1234,1031445275444060308),(1239,833265441161150488),(1241,563003283292266521),(1249,3246811620502199779345),(1250,572016533216960585),(1251,8389361715),(1252,824258248953856152),(1259,8523849836),(1261,680100174488068169),(1262,130298906320932),(1265,869297544702009446),(1267,69823350890544),(1268,11073396786),(1269,69822679736361),(1270,127558718136453),(1272,163418362088262686699541282820),(1273,8389607525),(1274,56630218072111),(1277,68726725320740),(1287,855785096552456355),(1288,69827377504311),(1290,3578997142212260896793),(1292,4362412064),(1293,35738288889881),(1295,1031434278112927846),(1296,1630311),(1297,53330676416541),(1300,69825901404230),(1301,572013784303591497),(1304,391847256133091353),(1309,3691421732),(1311,237708969987889299084955287558),(1312,8389435484),(1313,68726255525917),(1314,855785096552505513),(1315,8389435451),(1321,30240126844950),(1323,68727664812061),(1324,68725986779165),(1326,53330676359197),(1329,14351864145614343290884),(1331,436899197540294726),(1332,68725651185684),(1333,69825901150270),(1335,8523849820),(1336,59380138057776),(1338,139104127090728),(1341,55529028624425),(1343,463904850171043881),(1358,65288857168646558186635400),(1371,1139539363417817152),(1375,14647012061240600199174),(1377,423386749323370521),(1380,69825901404198),(1386,138549337817212),(1388,53332488560672),(1398,109961364119641),(1409,4612122903327317114900),(1411,32439284391977),(1422,69827176489022),(1425,69825901060151),(1428,69827377504315),(1430,128656552132660),(1434,128656552230976),(1436,571992890763616281),(1438,69822948040727),(1439,7181475876),(1440,69827176489054),(1442,69825901109307),(1443,69825297129531),(1446,8523309103),(1447,139101106339898),(1452,292768063391211537),(1453,4685869343927108313108),(1454,35738087710761),(1455,35738087579673),(1462,48380659310599),(1464,100063745957947),(1467,53330676531229),(1472,396351403905458196),(1475,3246811620502199762961),(1476,4362584105),(1477,69823350923305),(1478,138554170245244),(1482,43985633058864),(1483,88859811120687052333850632),(1484,26391030816776),(1491,12214222855),(1495,15369412773),(1499,3246955758233149841433),(1502,35736879570961),(1505,69826370822199),(1509,864793387331919892),(1513,59380809375812),(1514,110621361551682785256013870),(1518,35736879603737),(1520,549471593689333786),(1526,1058448727910678691),(1529,3246811622151735681029),(1538,53330676473887),(1540,1135009372893569078),(1546,70125113998057619821199513),(1548,69823350890537),(1550,463919145969852438),(1554,60479649685552),(1555,4612122915974653943837),(1561,53330676359185),(1563,69823350824992),(1564,55531981414441),(1566,138546988474418),(1568,436900846807621664),(1570,125906564980794),(1571,1967628966458137380985054450286598),(1573,68726725304412),(1574,8523849829),(1576,3800425643785501351944),(1577,7084121750183533617216),(1578,56630217932847),(1579,3800425643785031327761),(1581,9482702919763586662558),(1582,68726658211932),(1583,314470320990737138909272211462),(1585,1024107),(1588,69825901322327),(1590,454892702644117542),(1593,436900847076180041),(1598,2150175607069896720337866078683142),(1601,292768064330965033),(1603,8389402701),(1605,8389402715),(1608,68726725288027),(1620,35738087776297),(1625,463922444571959369),(1629,9297992278594801811496),(1631,119989614136321549866778630),(1632,55529901039652),(1633,11953940561512599298098),(1634,837717913430867999),(1635,980477830959744093445263982598),(1636,3557007379),(1639,4362313745),(1640,1182071540700702368564615520339482680095801350),(1641,8389484645),(1642,7379517383582249967668),(1648,69827377766429),(1655,7379517376985113370756),(1658,125907571744937),(1659,69827377815614),(1663,32439150026777),(1668,828762948092846143),(1675,69827377872990),(1676,12148088997),(1680,12147720250),(1683,574464631308560197744541761668),(1690,454917443333562373),(1691,65288783480757152201777297),(1695,35738087776288),(1705,56630217924649),(1708,68726255525965),(1709,7382818883),(1717,2576128492272046993798200681635846),(1718,14647012061240264728582),(1720,69822948237350),(1721,396351403905458184),(1725,810740296265924657),(1734,53330676359193),(1735,9999671349),(1739,68726725287965),(1748,69825565515829),(1749,15905841277),(1750,65288783422205408773832849),(1757,436884901942714397),(1758,14832083003),(1761,824258248618221716),(1763,14832099453),(1770,21103644603738431148913084906686513158),(1775,8389238813),(1776,11073445941),(1785,1139539913710534820),(1787,495449290224181289),(1801,4362526767),(1802,12550840348),(1806,69827377504318),(1809,653658939804252231110171492356),(1819,463924094242054217),(1831,12396707466273219805200),(1833,11274821639),(1838,3556933651),(1840,55617081717386495296479377),(1841,2190737936190730283264697402851334),(1844,102266796236867),(1850,6913015815),(1852,12549783580),(1857,1031445275443667077),(1858,35736879603729),(1859,396364600662204435),(1865,418884799030812742),(1876,9298059802902398820449),(1879,391847256401567769),(1887,8389435428),(1893,4362280977),(1895,9297978736455878959163),(1901,102266795630643),(1910,109957673058371),(1912,30240126771225),(1923,40134926188561),(1925,855785096552423587),(1929,56629546836009),(1930,6789226069122295193670),(1931,14905428604010761609250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471599 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8340338781059d 0xcda033c09b10fa 0xa2409386b9058e 0x95c28280770722) (w 0x49c0a082228137 0xd344d08257067a 0x43c15b8bca824f 0x49c00880e70616)) (q (w 0x23401d88788283 0x220432989f310fa 0x79c2308d2710b6 0x21cc0a0882d068a) (w 0x95c0088127059a 0x50615083c48023 0x55e1c6837d0169 0xdc42b42b380e2))) (q (q (w 0x19c3fb42bd9012 0xb0e1d6804c80cf 0x215c1d68e1504f1 0x7c402c42798476) (w 0x39c366813f0272 0x1f2c0dc827880b3 0x348209cc09907da 0x215a09cc139074e)) (q (w 0x6e409a423b8476 0x21b213cc0e70216 0x20245c582c783ce 0x2ea09cc4610272) (w 0x5f44344145828a 0x143ce888f06fe 0xa040be81448613 0x7e441441458612)))) (q (q (q (w 0x35ec17186f3002e 0xfb41f58897098a 0xe9c5a68b451672 0x5f41f387751056) (w 0x51609c8281028a 0x1444987a506fd 0x1e0c42b41f9907e 0x34d2184c39f075a)) (q (w 0xc3c16b82cf0c86 0x1c414482031186 0x141a680a500f2 0xb3a038c3eb05b2) (w 0x30e445682d71a6a 0xf2a03cc005041a 0xb3c32882030136 0x6a40388a2b1146))) (q (q (w 0x3c0fc886d07da 0x215c03c8809069a 0x1f2c3d288930586 0x2d2038c83f000a) (w 0xf2c56a819900d2 0x1dc10180cb06f6 0x1e9445182cf0a0a 0x19bc4b441a9869a)) (q (w 0x15ec51081a91046 0x202400780710612 0x21b4161885700f2 0x20fc00287cb03f2) (w 0x5143d2889311a6 0x28ac46240718272 0xc64165407991a6 0x51617d8903061e))))) (q (q (q (q (w 0x224c3d2803110ae 0x3c5a0fcc0711102 0x8241de8a53001a 0x28ec518811b0afe) (w 0x14d216cc3f905f6 0xc441878349022a 0x215c4f1886d05fa 0x224c3d288c505b2)) (q (w 0x234c13480711102 0x1e603c81f90f96 0x215c26f80030559 0xc41aa80770116) (w 0x9a44408893182a 0x3c411e41159146 0xc4407381150f96 0x45644082f10406))) (q (q (w 0x220408a82fd0595 0x1c43d28079059e 0x1f84436407991a6 0xd243e58cff0bc6) (w 0x10b446241158062 0x12ec27c88e708a6 0x1b7c363871b03f3 0x48a11ec8930f4a)) (q (w 0x92c36882ad85ea 0x224c0fc86970e2a 0xa443d288e70d1e 0xf720fcc4f90976) (w 0x82465f88c911a2 0x1e9414888e703f2 0xbec25d84f91126 0x160c12582ac83f3)))) (q (q (q (w 0x1b7c35286970daa 0x6bc0df816f0172 0x332444987a503f2 0x241417d8311053e) (w 0x9a4778836710da 0x2e641f88571146 0x7041cc8c050479 0x215c05c88810962)) (q (w 0x8f205cc83f1146 0x2ddc2b182df032e 0x220425881c11446 0x12ec27c80b9022a) (w 0x101a05cc83f1146 0x12a0b7c2a10766 0xd1a0fcc0ad04ca 0x1441b423d80ba))) (q (q (w 0x20bc210426590f2 0x108442942ad8eea 0x21b216cc8d3111e 0x77413943099d9e) (w 0x49434f842d0486 0xd1418a88988487 0x20fc68c81e70612 0x9ce1cf87cb000a)) (q (w 0xc5629c852f12c5 0x234a18cc39f0785 0x87c3c9433788c2 0x8c60828dc30462) (w 0x1f1c0dc8a191009 0x79c43442318462 0x8c6118829a86f7 0x19641bec79d05b1)))))) (q (q (q (q (q (w 0x8c619b823106f6 0x13c19e8111026d 0x95c0dc81a30512 0x39c08286cd0f8e) (w 0x21a416c83451132 0xcdc32c879d03ce 0x4de14d82311a32 0xcea0d1c36b0671)) (q (w 0xe7c1e24231841e 0x4dc169887c84af 0xb661c0833e826f 0x1964177887d00e2) (w 0x17940b98564866f 0x1ffc0fa865517c2 0x23944738697039a 0xb9c16f80f51262))) (q (q (w 0x241466483f30622 0x36ec429800f09de 0x20140be886905fa 0xa0419b81c114ba) (w 0x143e3888f0f3a 0x4dc41d82ef10fa 0xea41d58e62839b 0x7d6002804d07e6)) (q (w 0x154a19bc32310f9 0x21a4326888f0f3a 0x4dc41d8337056e 0xba19ec1cd11a6) (w 0x2d404280d1153a 0x2d1c0d380dd06d6 0x14dc2a6833d10a6 0x129c15b88690ace)))) (q (q (q (w 0x1f1c06e832d00de 0x4dc41d8337000a 0x20141168a18805f 0x2d40d88909016e) (w 0x218c1e180ad0726 0x223c3ce83bb1182 0x4dc41d80050f8e 0xbc19e8853168e)) (q (w 0x14dc24882b710d2 0x1bc1f485670a9a 0x1f1c06e832d094e 0x4dc41d8337000a) (w 0x2163238364805f 0x5720d3c1cd06f9 0x2d406881550666 0x41c0d382b906d6))) (q (q (w 0x143e380dd0532 0x18a2068c1371076 0xc7a083c34d1b5a 0xda432282970b52) (w 0x2614189863b0a1a 0x17cc51f82751732 0xfcc1d283a31196 0x20141718b890cbe)) (q (w 0x1e7406881a7020e 0xbf406e802f111e 0x234c15b88690c9a 0x1bc19684a7039a) (w 0x20ec19b80050f8e 0xcdc1f3809f026e 0x11a2017c1cd005e 0x146c0c284b116ba))))) (q (q (q (q (w 0xbf43308c8b017a 0x234c447879d0c9a 0x20ec19b802f039a 0xbe15b8869026e) (w 0x129c0d8836b020d 0x8c204fc0dd00de 0x68440240d193b6 0x734469888f0f3a)) (q (w 0x37601781371076 0xbc447879d0339 0x55a083c1cd11a6 0x253425384070ae6) (w 0x39c07887c706aa 0x37401781371076 0xbc4481887d0766 0x20ec083887d01ba))) (q (q (w 0xcea0aac853026e 0x16541cf84bf0286 0xbc447879d1bbe 0x143e3800f069a) (w 0x734469883b113e 0x5540a1c0dd026e 0x6161b382ea82bb 0x1f1c01781371076)) (q (w 0x5740d3c87d0062 0x1e4a0aec15501ba 0x6c2113c219044e 0x26c06587930206) (w 0xd3403b8507044e 0x20ec113c0050f8e 0x5740aa80dd026e 0x83e107833882bb)))) (q (q (q (w 0xa841a48a4503b1 0x5061dd814083b3 0x7660ec816f0d6a 0x69a116c3490766) (w 0x55606e815502ba 0x7344698a1110f9 0x240c0b9808482bb 0xd9c43483b7130a)) (q (w 0x5540ae82fb005e 0x4dc41d81cd11a6 0x50e0a1808590a6 0xc4417e836710d1) (w 0x21f401887c701e2 0x20ec01780dd0286 0x21f20a1c085026e 0x37409b883b044e))) (q (q (w 0x1f1a0a1c143010a 0x3740a1803105d6 0xbc09b883b010a 0x2b62042c14306ce) (w 0x214a0a1c1c10a3e 0xfca083c87d020e 0x365c27785650c6a 0x7043e38107001e)) (q (w 0x4dc41d887d000a 0x234c01780850a3e 0xa8a06ec0dd039a 0x234c017808506ce) (w 0xb44017c0dd039a 0x37614d882c810b 0xfa4207814f005d 0xa044044107894e))))))) (q (q (q (q (q (q (w 0x556171836c826f 0x41c17b812d041a 0xa0441f415d805e 0x4dc083815d0536) (w 0x21406e4137820e 0x20aa042c2811102 0x57647c80dd856e 0xa6c16881738bee)) (q (w 0x140aa41a7805e 0x5e43e54155841a 0x55414d883e839b 0xbc0428281034e) (w 0x55621a81f8810b 0x69e002868b1061 0x14113c1130fe1 0x4dc14bc7af0463))) (q (q (w 0x682042c0850fee 0x4de41688710f02 0x20b410689dd133d 0x4de09b88810702) (w 0x14fa14cca41005d 0x17dc09b82a391f2 0x2202189c02f010a 0x4dc189831f88c2)) (q (w 0x101209bc02f010a 0x394c6ef882f0b1e 0xb440a78b891432 0xc4e669877f1d0a) (w 0xcce09b8085005e 0x19042048ba70339 0x17dc190865f029e 0x19640f38c08866f)))) (q (q (q (w 0xe46e1433993e6 0xcde19b83388677 0xce629085fd0cc9 0xcf642e877d0ffd) (w 0xcda1b2cb5d0ffd 0xbc19981050676 0x225a199c137010a 0xf0463683f3057e)) (q (w 0xb8c41f88931186 0x267c10d80d2866f 0x394c19b8381094a 0xbc09b8333010a) (w 0xb8c0558d208437 0x57e0af8dc28157 0x267a19bc10510ae 0x2ac19b838101a6))) (q (q (w 0x4dc199821b0616 0xc4c5ee81cc8157 0x86e52387b681a7 0xc4e0178bdd03ce) (w 0x34a199c0e10f6d 0x2ac042802f0626 0x2f7404240d3826e 0x2ac06981cd026e)) (q (w 0x34e3bf83728157 0x1fc209bca75133d 0x192c289818301e6 0x27cc332840f0826) (w 0x1fe42fb8239029e 0xdcc72e41838eda 0x8443bf8cd31192 0xc4e19c87250412))))) (q (q (q (q (w 0xbc05581830109 0x20241c08136810b 0x1fdc14b80ab010a 0xadc42d40858156) (w 0x4de2fb88f90157 0x96c0d14183805e 0x20b423781828347 0x24720c1c02f0f02)) (q (w 0x17dc1514297928a 0x60e0c1802f0547 0x60c4408381042d 0x1e04237882c8307) (w 0xcde73080b4842f 0x6562538195005d 0x65441787750339 0xc22083c183020e))) (q (q (w 0x656190804d056e 0x10a40c188930f4a 0x41c3d28893107e 0x212083c183005e) (w 0x144c3cd43698132 0x27cc520840f0c82 0x129c017836b829e 0xf541e581b086db)) (q (w 0xe7c507822b10da 0x224c3d288c3199e 0xdb442b809f069a 0x41c22f84a7005e) (w 0x27e0c1808506d2 0x192417382df0b09 0x7d4026848b0c96 0x53c4f98a41033a)))) (q (q (q (w 0x1d943dd802f0bee 0x41e0c1809f0f96 0x41c3d9819d0535 0x27c3e587650f76) (w 0xd7c10d41078306 0x11ec3b2846f0906 0x27c3e581070f6a 0x37204fc02f010a)) (q (w 0x41e002829b055a 0x2db4002882f0339 0x6720fac1070372 0xe840fa81e710ba) (w 0x41c0dc8a1b16da 0x102411c41f583be 0x10ec083821b829e 0x27c0c1802f03ea))) (q (q (w 0xc840f38308820f 0xa6c0dc81f587da 0x27c0028107107e 0xa6c0b941078306) (w 0x60c04f8005005e 0x18dc0ee862082e7 0x1d6c220843d0426 0x9c10d8d730dd6)) (q (w 0x60434a89fb08ee 0x20bc2fb8ddf029e 0xad43bf8cd30eea 0x4b402a83f31436) (w 0x84e13481b9000a 0x2db435f81e71989 0xce41f684090e4e 0x192416f82e7029e)))))) (q (q (q (q (q (w 0x27cc1f9864b0c9a 0x13fc10d42398372 0x2140c182130472 0x5ce0b9809f005e) (w 0x41c0b9823b107d 0x60c042809f000a 0x27e191808585b2 0x41e0b7814105d9)) (q (w 0x46c1f084f50395 0xd9c028882a8283 0x21401785f711f2 0x11bc3f84173813e) (w 0x27c01781730eda 0xf0a04fc08505a6 0x29ec41f4173815a 0xbc04f880905a6))) (q (q (w 0x23e44154183810a 0x17dc16982d106ce 0x41a0e5c085005e 0x1ebc083c34b03d2) (w 0x215a109c3b30fe6 0x84c0e581cd020e 0x60e0c180850766 0x72e1918cff0595)) (q (w 0x214169883f0306 0xd5469b409f813e 0x20aa0c1c1eb094e 0xb4c52381eb8176) (w 0x8e647c87b68427 0xbc19183670425 0x2b0c41b4213810a 0x61441f423b8a6e)))) (q (q (q (w 0xd3c1aa87cb0646 0x616042809f0426 0x231451881830399 0xa944368303073e) (w 0x27c109815710ae 0xbac3e542d1810a 0xd9c203883f03d2 0xecc17882d30646)) (q (w 0x614042809f0426 0xd240ec418585a2 0x2141d9809f030a 0x27c1778084813f) (w 0x27e47587fe810b 0x1120c2c2950fed 0x79c42d40459866 0x84e52c882d03b3))) (q (q (w 0xbc43887810626 0xb460a98881010a 0x1024397851f0251 0x322c18089c7004a) (w 0x17f448683171982 0x9610689fb0bea 0x2c0c0bd80210685 0x356416d87ff031e)) (q (w 0x1dfc62e83f31866 0x8628f81c116ee 0x322c5ae89310ffd 0x20ac6198cd31ab2) (w 0x20bc3ba80211cf2 0xb44042802f004a 0x1df442e8044804b 0xa6c28f89851086))))) (q (q (q (q (w 0xb44042802f03ce 0x41419d4045804a 0x11601280450253 0x1eec3b280210535) (w 0x2140178025008a 0x110c462402185a2 0x288c5bb82db02a2 0x13e469a82d70382)) (q (w 0x20fc1068c39059e 0x224c3d28085005e 0xa6c6dd82c6804b 0x4140af808510ae) (w 0xb4401087cb004a 0x146c1d580a28043 0x2904026864b0c92 0x1fe4133402593e6))) (q (q (w 0xadc3fa40458eda 0xc4c3f880450147 0xbc3b687f90fe2 0x44c04280211012) (w 0x26cc10940218042 0x116010808502a6 0xd920a8c0051cf1 0x322c6698d5916be)) (q (w 0x20bc0a8882b177a 0x13f40e38b6d000a 0x114042802f0536 0x147c14c40458042) (w 0x212022c045010a 0x11401088811b1a 0x11411887f6808b 0x2b40fb40218042)))) (q (q (q (w 0x20b41068418808b 0x11840104151805e 0x1eca0afc02102a2 0x297404241f78066) (w 0x57e010815f0502 0xb9c115817d0fe9 0x1db43fc83ed07e6 0x89c04281c1005e)) (q (w 0x57c3fb80210502 0x220410b81368043 0x1e04133885a826f 0xa5a0afc88110e2) (w 0x9a43dc81371a32 0x84e1e3863c826f 0x20b44d982b702bd 0xbc4408021026e))) (q (q (w 0x220401782a3010a 0x24c465f84a8826f 0x1c9c14383ec82bf 0x32446438cd3107a) (w 0x18f417382df0bee 0x30a10bc4bb0bee 0x17c476821718a2 0x12c416f8637000e)) (q (w 0x1b2c53884bb01ee 0x13ac0cf83110d5e 0x844320864904a6 0x146c28f85150812) (w 0x53c75f865f06d6 0x1e2fb82691482 0x1dd422f842101b9 0x1c521829b105e)))))))) (q (q (q (q (q (q (q (w 0x67c04a83ee800f 0x192428d87b50f6e 0x9447c82110c96 0x27ec0a7865f1482) (w 0x963b287bb0bee 0x13e461389990471 0x10843da40958bee 0x42c4cc88990f6e)) (q (w 0x25410d87650f76 0x15a401287b31a32 0x214010802f000e 0x3a1c0af4007826e) (w 0xbf42588311061e 0x12c46238562804b 0x224c3d288c3004a 0x27d421684ed0382))) (q (q (w 0x65441f40958976 0x37644987a50536 0x10a46dd82c7107d 0x37644987a501ba) (w 0xb5415c852d066d 0x139429b83c9078a 0x2414101815f01b6 0x294107886d1212)) (q (w 0x12c41a688930f4a 0x36e00784ef107e 0x10b4068802510d9 0x9642b88930f4a) (w 0x80c0cc80cb03b5 0xb3c28280770ca2 0x20fc06d80251146 0xd343d2829b00de)))) (q (q (q (w 0x9642b800f09de 0x288404a81a910d9 0x20fc06d84b10b1a 0x215c00780250192) (w 0x224c3d2856901ba 0x21401780070f96 0x572003c1370042 0x142fb81d30536)) (q (w 0x4dc042802f000e 0x2140e381f4804b 0x4dc0128005107e 0x34241f64095800e) (w 0x215c65d88990d9a 0x34640e38269012a 0x4dc002883f0042 0x1e0038085004a))) (q (q (w 0x1a012c2f907c5 0xf5c31040958f1e 0x32625d82710c6e 0x162c46886570c89) (w 0xfdc473828c8197 0x47c40c80d5037e 0x3241288a530652 0x1d5c37a80cb04e2)) (q (w 0x8441048cbf001a 0xbf42778a3b1992 0x19a41308782801b 0x2b431b8ab70bde) (w 0x21cc25d83db0c22 0x3442280a5004a 0x21c43c0817d10b6 0x1ee4230882d04d2))))) (q (q (q (q (w 0x25a430988748193 0xba206dc57b0562 0x12e428e863d0956 0x32c2c880db051a) (w 0x8441048cbf0e0a 0x5f442d89051992 0x21c43c082fb11d6 0x13bc230882d04d2)) (q (w 0x7c416040cb8af6 0x8fc0278225051e 0xbd46288411007a 0x12ec158830d085a) (w 0x13bc13488710876 0x21141a6802f0af6 0x88c0348956807b 0x1dc0cc81a3016a))) (q (q (w 0xbf401e88730a0a 0x49c1a6817d10b6 0x32451080cb108a 0x1184416809510f2) (w 0x84042802f0f72 0x3c4040403d800e 0x1a6230882c809f 0x254230808f1059)) (q (w 0x1a01ec007007a 0x34fc0f540818502 0x2040e0846102fa 0xf40428007005e) (w 0x1a942058284811f 0x2562bd8e75019a 0x1e0c3bc88470455 0xe944828209012a)))) (q (q (q (w 0xb9c1cf817d03d6 0x117c1f983ed05be 0x25623081c104d2 0x640bd80ef00fd) (w 0x66397851702c2 0x12ec62080730c6d 0x2f4c59f8027082a 0x1c6435b80190be2)) (q (w 0xe9435286bf0d8e 0xfb40f582df073e 0x239c0be83f3199e 0x7dc3ba882f00aa) (w 0x118404a81c10066 0x214017808f0102 0x1e01e80070042 0x663da80051051))) (q (q (w 0x2122010ca7b005d 0x1afa013c7bd1de2 0x1a01ec8390386 0xc8c003407385de) (w 0x1c48282ca80ff 0x562040c073107e 0xa2411f890301ce 0x48a03bc0770a0a)) (q (w 0x1dc05c408f8296 0x22e0458c1480ef 0xd54178807700fd 0x214003803110ae) (w 0xf7a03bc073107e 0xb2a04ac2510466 0x1bc404a8123001a 0x12ec664869b0da6)))))) (q (q (q (q (q (w 0x82403b808b1146 0xbec04082030422 0x2143e5803110ae 0x20fc44987a507ce) (w 0x2024178807f005e 0x215a006c00700e6 0x3427e804f022a 0x224c3d28007010a)) (q (w 0x202403f802f107e 0xd9c028400d80e6 0x1fc006883f009f 0xb4c003802f00e6) (w 0x290c03f4007800e 0x1e0038085005e 0x361918a5906e1 0x6cc0e2855b0425))) (q (q (w 0x1e040e484c480e7 0x7243e5407790e2 0x21b203fc7a51126 0x7a420d4081805a) (w 0x2563b78878810b 0x255a05acef10645 0x226408680070022 0xe9c41640119a32)) (q (w 0x25442d40c99056 0x3ec50d4095908a 0x79c04a40cb812a 0x313400340cd800e) (w 0x1e206ec02f01b7 0x213a03cc00705de 0x2c8c5148849085a 0x3f2085c007005e)))) (q (q (q (w 0x45603c810d85a6 0x45444081d70399 0x44066411f81ba 0x73408a811f105a) (w 0x3134038401181ba 0x1c0178011019b 0x1e603c80fc8023 0xbc25384a101b6)) (q (w 0x10d4117411f8022 0x1c422810b076e 0x267c62d81008217 0x29405480b10c52) (w 0x3c0938a2b0362 0x7b40be8873005e 0x1c0388881094e 0x22040be885b0216))) (q (q (w 0xbc06d800700e2 0x452008c011023e 0x1312052c02f01b6 0x1c038888103ae) (w 0x1c44408069014a 0xbc06d8007014a 0x191c4f9802e80d3 0xbc6268078814b)) (q (w 0x211203cc085000e 0x26a042c957040e 0x5f442d8085069a 0x12942b889570432) (w 0x1c03c80711102 0xbc0088069189a 0x2944044011800e 0x1a6008800705de))))) (q (q (q (q (w 0x4403480cd0fed 0xba008c007005e 0x4341918011009e 0x1c418f406981ba) (w 0x22040a88069000e 0x44034800700e2 0x1ffa008c02f01b6 0x22a034cb8716b6)) (q (w 0xbbc42b407985e2 0xc41778808810b 0x26e12080ea8117 0x1afc02b82e5172d) (w 0x45c00840578de2 0x29606e8857000e 0x42066c5f7005d 0x222a06dc00701f2))) (q (q (w 0x211c00380110006 0x3ae0b6885c8007 0x2202080c1310fe1 0x334085c00700e2) (w 0x7fc00340cd8646 0x3344eb410d8022 0xa0400383230216 0x456169883e819b)) (q (w 0x36a08bc0dd090d 0x36e0868117070e 0x43617780dd0229 0x43441680dd063d) (w 0x44670807e81bb 0x1dc17780cd000e 0x3740668011000e 0x1fe0f7800680ef)))) (q (q (q (w 0x10c03f817d0175 0x36c052802f019a 0xa2c1ca807880ff 0x1c08e8779019a) (w 0xe5413b40798022 0xd5403c8ac9047e 0xbc03f87f305e2 0x8403cc077000e)) (q (w 0x8dc167402181b6 0x4401780cd041a 0x8408e884f000e 0x36c00880790086) (w 0x86008800703fe 0x334670804f1011 0xbc0188011000e 0x8403b82ef021a))) (q (q (w 0x1fe670810a80f3 0x334008800708c2 0x33403f8010814b 0x8dc439407f800e) (w 0x1fdc063802509de 0x33403f817d00a2 0xc840088007005e 0x84052882d0f02)) (q (w 0x42a012c07900ee 0x1fe066802f0626 0x14442d81cf018d 0x20b4012807f02fa) (w 0xc8403c8781014a 0x1c01780cd0042 0x1c2010c0770022 0x4400380cd19c2))))))) (q (q (q (q (q (q (w 0x940018020804b 0x36a41ba885c8007 0x4400389b31126 0xb4c417840d019a) (w 0x1e012802110e2 0x1eec018804f0ff1 0xc169882f000e 0xbc012802110e2)) (q (w 0x1e2c38003819a 0xc26a85750a71 0x8629c81688023 0xc046809d13ad) (w 0x1dbc1b387f4804b 0xbe01287f31002 0x1fc4053806d1061 0x13e16980030a3e))) (q (q (w 0x20ac152823b0789 0xe74046809d11f2 0xc1d988290fe2 0xc8c017804f05a6) (w 0x10ac2578836805f 0x9a407280890a12 0x13e0018829073a 0x14612282dd04e9)) (q (w 0x20c2036c05b0629 0x13e28f80a7009e 0x1c600180890871 0x17441b814114dd) (w 0xf2038c0711062 0x6dc09e80ef0356 0x17408d83e11386 0x20c402e8051106e)))) (q (q (q (w 0xc8c02780710022 0xf9c3ba8829073a 0x258a017c02f05a6 0xc04689ed054e) (w 0x69c0118850807b 0xf841cb832f060e 0x99402e811b1462 0xeb45ac80111062)) (q (w 0x20ac01e81010c8e 0x13e4168829055a 0x258c022838510c5 0x13c028c06b0712) (w 0x20b441482ad1056 0x234195404f8006 0x21e2035c003175e 0x17432686610282))) (q (q (w 0x394422887310b6 0x44c0f38bdd0006 0xa6c0018baf00d6 0xd6a017c02f009e) (w 0x228c1f8805900d6 0xa6c07281b903be 0x220442b812d175e 0xbc41f81150006)) (q (w 0x860108002805f 0xedc6b885fb0135 0xd9c41589d70606 0x14e42d0896f0baa) (w 0x20a43f889eb0c8e 0x8601083230006 0x84027c3830005 0xc29c84d48043))))) (q (q (q (q (w 0xa4c159840680b3 0x23411482f106aa 0x10dc1ec40718006 0x16842ce896f03f2) (w 0x14bc04380778006 0xecc03880030a72 0x8402c800d03d2 0x20ac0ce82b68043)) (q (w 0x8441680718842 0xbc3ba87b31052 0xcca03cc2d30043 0x1fe3da87b903ce) (w 0x21e4228b291085 0x26a04ec0d70fed 0x318c6ef8303076e 0x284442d8b071ae2))) (q (q (w 0x264043829b013a 0x84017807f03ce 0xbca043c0790c8e 0x14bc2d0896f015a) (w 0x26e0018baf099a 0xa6c04d8e530339 0x6b45ae81808137 0x1fcc42182e307e6)) (q (w 0xa6c04d88450ef2 0x1e403f809903ce 0x860438021005e 0x20fa03cc5750005) (w 0x202203fc00302ce 0x22043e580991832 0x184418c8b88810f 0x26e44085691bee)))) (q (q (q (w 0xc2d081f912dd 0x166429380f2813b 0x18441e1804900a6 0xe7c04e85ef0c72) (w 0x1e421a8baf1712 0xc04c880905c6 0x1fc44080870136 0x26403c88091146)) (q (w 0x8442b883f0f96 0x1d450f4021805e 0x2cf409e402f8006 0x1a4393817500ae) (w 0x23e43bf85210be6 0x20ac1918b4d130a 0x44418805d06ce 0x1543f887750642))) (q (q (w 0xa024c7b3005e 0x20c411e840f00da 0x23e2029c7b300b2 0x2cb41c280030316) (w 0x20ac02983b302e6 0xa8401787f106ce 0xc8a024c0030092 0x12a029c64d14ae)) (q (w 0x4bc025c4c3079a 0x10d44b1822101b2 0x129c0f4801100ca 0xd9c415883f00a6) (w 0xcc417640578006 0x14c25381e902de 0xd9c415805700b2 0x1241a5802f107e)))))) (q (q (q (q (q (w 0x1fc2017c83f0042 0x2ca4415803d060a 0x252201ec82d0f66 0x103c4b78449015a) (w 0x80c13a85a1047e 0x1fc46bd81a700ba 0x44418838902d2 0x20b402a87b3007a)) (q (w 0xa1c50c40118006 0x17cc20b861b0e4e 0x100453884f91bee 0x2fb4431403d8c8e) (w 0x258c11080d9070a 0x2ca441585390a5e 0x98a024c003105a 0x29c441585fb0be6))) (q (q (w 0x15a46fb861107de 0x14e416883f0eea 0xa72028c0510005 0x3a0c1da8963015a) (w 0x20ac47c8dbd0bde 0x35ec02984a700a2 0x1fc402480591062 0x20b441f8011002e)) (q (w 0x460018021005e 0xa00bc5cd0005 0x1074001402f883e 0x1462d180028093) (w 0xa02bc5a10005 0x166c00140598b3a 0x1a6213800280cb 0xa036c4250005)))) (q (q (q (w 0x1c10a407586a2 0x1fe2cc800280f3 0xa043c59f0005 0x3114001409b86b2) (w 0x2964ad8002813b 0xa053c3850005 0x25bc00140ad8772 0x3361c780028177)) (q (w 0xa06bcdf30005 0x3a0c00140db876a 0x3be67a800281bb 0xa079c4550005) (w 0x16c00141018ada 0x42e4d2800280b7 0xa072c0e50005 0x1c66140898112))) (q (q (w 0x44e2958002821b 0xa046c08d0005 0x1c10041158f46 0x4763d58002822f) (w 0x1a5a08fc8550005 0xcd40014131800e 0x50613e8002826f 0xb220a5c24d0005)) (q (w 0x1354001414f800e 0x5660f2800282a3 0xa0aec5390005 0x884001415f8902) (w 0x5360a6800282c3 0xa0b3c3890005 0x14bc001416f8716 0x5a60b4800282e7))))) (q (q (q (q (w 0xa0bac00708a5 0xac001417b88ca 0x62e11480028057 0xa0cac2350005) (w 0x4ac001412f825e 0x5de0bb80028257 0xa07fc0ff0005 0x1c05e419984da)) (q (w 0x2f649d8002800f 0xa0cfc1bb0005 0x130c431400384d6 0x218c03a80568347) (w 0x26c0a541a78176 0x4401c806b034e 0x2ec04340118042 0x36ac02b402181e6))) (q (q (w 0x21e046802080d7 0x148400a85d50639 0x10c537877f0176 0x1a448180f501da) (w 0xbec4f4832300d6 0x21c3f9414b8022 0x6a63bc83230342 0x52e008814b009e)) (q (w 0x5120dbc18b010d 0x52c42b80110f4a 0x22040128066828b 0x440a284c5000a) (w 0x2345088152804b 0x5140278ce10042 0x97c2588c5e8297 0x387428d83b1109e)))) (q (q (q (w 0x1de442286611916 0x52e0a286470296 0x36c0108167015d 0x2be253832d002a) (w 0x2360468a1100cd 0x16206dc04f0041 0xbec4f4808d1b56 0x17bc0b487f2811b)) (q (w 0x1a405789d7115a 0x234422877900d6 0x440a2814b009e 0xb0c4404069804a) (w 0x51403488570f4a 0x1fc0aa40698022 0x218a035c4dd0176 0x142203fc0570136))) (q (q (w 0x6540b0818b0e9a 0x322c6438468811b 0x384c057cc050962 0x1d940d087ae828b) (w 0xc8c043890301e2 0x55600280668297 0x5543dc80e10905 0x386008814b010e)) (q (w 0x19c00287650339 0x440a580e1010e 0x640d4884481c3 0x38600880e10616) (w 0xc8a044c0890119 0x1fcc422808d8342 0x62c51d87790032 0x38410180110616))))))))) (q (q (q (q (q (q (q (q (w 0x28ec41740e18cb2 0x17404387f88297 0x39444281df0892 0x52a043c4090816) (w 0x1eec04382030072 0x20c2043c0e1108e 0x3863f887b3047a 0xcc0a5c2ef0281)) (q (w 0x544207846101c2 0x21220aac17b00c2 0x5543da87f3047a 0x15c207815102f6) (w 0x5f4065415580c2 0x5540bc828104ba 0x285419140cb80c2 0x52c3f98849108a))) (q (q (w 0x5440bd80f90066 0x28ec3d940f980c2 0xe410180f90f6a 0x35ec4f340f98196) (w 0x5f404a80050032 0x5ec07c817904ba 0x66065803900c2 0x9204ac1411089)) (q (w 0x22407240198032 0x1405a8880804b 0x4404387cb10ae 0x103c06680148113) (w 0x5ec230817301c2 0x25205ac06102a2 0x2d605a800505de 0x32e05a84610f65)))) (q (q (q (w 0x32c17780330f71 0x6404482d9016a 0x77c0f0888a8033 0x224c3dd8847015a) (w 0x27200cc0870032 0x36402540879bc2 0x2b52025c015025e 0x26c5c6408982c2)) (q (w 0x5840d1409d80ea 0x15a053c0a701b2 0x2d626980ad809e 0x102c44281df176d) (w 0x29c00a40cb8812 0x3660b380a782e6 0x1d443140198032 0xbec1b7882e81c3))) (q (q (w 0x3964238e69187a 0x26441782fb1879 0x79c73440f98032 0x4bc641882e825f) (w 0x21c41d680f90ff2 0x1a6034884701ca 0x454448821f0e8d 0x64008882f020a)) (q (w 0x394043804a81cb 0x54421a817306ce 0x642025cdab00d2 0x2d3419182fd0782) (w 0x224c3d2836710da 0x12c4048259016e 0x1a407280190062 0x21e41780108097))))) (q (q (q (q (w 0x1a44eb85ef014d 0x202445682b6814f 0x2204450886d02b2 0x21c05387a51126) (w 0x12c03480190252 0x21743268b708097 0x44043889303ce 0x25c05f8bd48023)) (q (w 0x1ab43aa834700be 0x321c0118727029e 0x28ec4818c8b18c6 0x1fec25d8019025a) (w 0x1da02fc7f30ff2 0x197c2f789050406 0x682034c7f50c9a 0xd9c034804301d6))) (q (q (w 0x1a60db80250646 0x61415b8a5d00bd 0x2ca02fc069036e 0x212a043c16d03a2) (w 0x1fd4421885d05c6 0x322c6318c87010e 0x6dc0c280430962 0x1a40cc805f1db6)) (q (w 0x5202fc0110096 0x5cc02280bb00b6 0x21740d0404582ce 0x36f419687f500d3) (w 0x80c073802100d6 0x11476d817f0622 0x129c0db80250086 0x44025801900be)))) (q (q (q (w 0x5cc04480768023 0x440db8025013a 0x3840b940118096 0x36400840038006) (w 0x1fd43be80688023 0x1fcc18d87f48033 0x9676d8e690086 0x42022c2ef0021)) (q (w 0x2e243f8404b82fa 0x2e24012405f81f6 0x12c04a80fb00be 0x44230817b008a) (w 0x1fc4654882a804b 0x1fd202fc82d1052 0x1fe43f987f712be 0x1a452e806680d3))) (q (q (w 0x5ec140805f0086 0x9402582d908c2 0x4606c8011008a 0x3740a48cef04f5) (w 0x20c46fb87f0804b 0x1240284045905a 0x388c35886ec8093 0x102c005840900f2)) (q (w 0x12e63987fa8017 0x17e00b818b0149 0xbc02d80030029 0x5c03a80488007) (w 0x64c41c40498316 0x13e027807e80b7 0xcb4095810909b9 0x15a033c02f02e2)))))) (q (q (q (q (q (w 0x47c01a87f1019e 0xbc08580e7021e 0x304414403582e2 0x67c00a40698fe2) (w 0x1f0c67f886480d7 0x1a6034801080eb 0x1aa03bc4570c75 0x1ae0178061019a)) (q (w 0x440018ce10171 0x10b40ba40798646 0x12ec0ad832280ff 0x21e41f88310f66) (w 0x30946b585f31389 0x1004062889b0f2a 0x356c323825f1a2e 0x3aa400886170006))) (q (q (w 0xbbc03c80110006 0x226659801080f3 0x25e40489b30f5d 0x1572006c00d107d) (w 0x1ce25d8c4100e6 0xb1453f8f0700b5 0x87202dc249005a 0x228c001832314b2)) (q (w 0x162462a409d8006 0x159431f81af0ffe 0x318c6458a570956 0x12ec05c851f190e) (w 0x29600884f91dda 0xc04e80430646 0xb415b885e813b 0x221442487fb0342)))) (q (q (q (w 0xb600880031146 0x202430c805b0021 0x16e0088857057a 0x1fcc31f8133013d) (w 0x322c52b804b0956 0x147c0d08c8718c6 0xc8c0088eed0086 0x10c01684f900b6)) (q (w 0xc1f3800d013a 0x21a016c2ef00f2 0xc016803115da 0x29644d987b68097) (w 0x12c19180b906ce 0x4401680030062 0x1e240d087fa805b 0xc451804b910a))) (q (q (w 0x6652c801880b7 0x31440ba826f1729 0x1c54462842d061a 0x3324011820514c6) (w 0x202443689051212 0x13e425d803f0032 0x13e477683670022 0xb4006832300b6)) (q (w 0x1ffa006c2ef0006 0xdc200cc5170a3a 0xb60188829076e 0x1d203cc1970c29) (w 0x1d641b832306ce 0x1dfc6318ddf00f1 0x191c30b87a71682 0xd9c43240798022))))) (q (q (q (q (w 0x1d440080c31646 0xd2401d40758022 0x1ecc60e811b1052 0xc49188310fe2) (w 0x92c1b140878022 0xc4204ec011022e 0x3c44b4809f8c86 0x29e00887b51092)) (q (w 0x1e1c3de8cff10bd 0xc491834906ce 0x1bac04e80a70022 0xc8c6318ddf0f7e) (w 0x356c3238b410a86 0x1d400180870c2e 0xaac42b40878022 0x44408d839f047e))) (q (q (w 0x10b460e8a6b0b66 0x185c04381cd1146 0x1d4491800d05de 0x1c9a043c0110006) (w 0x354053c6f10bf6 0x4642c182bf049e 0x25a443b85b30236 0x1e9c2168c69183a)) (q (w 0x20243fd876d0f5e 0xbbc30b8d5b010e 0xc03a892307ce 0xb467b40878022) (w 0xb600887f1107e 0x307471180010241 0x43404e8849085a 0x1c6435786d50dd6)))) (q (q (q (w 0x318c6ef8edb0f7e 0x15146ad832306ce 0x4b40018b410a86 0x4401886470c2e) (w 0x427981868003 0xd2c3c340018006 0x30742d983270fe6 0x1fec279842d163a)) (q (w 0x185c00186470002 0x2c8c16540018022 0xb4000808b010a 0x1d4043801105de) (w 0xb606587ba8003 0xb400680790645 0x1c9a018c0030002 0x21dc78986bf096e))) (q (q (w 0x1ecc2168c57113a 0x4449187751062 0x318c0b289d680eb 0x150c00686470cc2) (w 0xb401886471682 0x21600880030002 0x440208c1d0f11 0x1040d080848083)) (q (w 0x2d042a1854500ea 0x191c01680311246 0xc600880010006 0x315c43b8f131ba9) (w 0x356c21686fd0112 0x1d6008805d0c2e 0xbbc3d288a3034a 0xc0e681df07ce))))))) (q (q (q (q (q (q (w 0xc6000800d0062 0x216008803b00f1 0x20c4034834b0646 0x21e1348003105e) (w 0x68403c84f30081 0x21c6ad832300b6 0x185c32c82690006 0xc4000800d0022)) (q (w 0xd2c01d81a480b7 0xf9c17788a3057a 0x4430b82690006 0x6000803100b6) (w 0xc6008800319a9 0x213c02dc2a914d1 0x4477880f1108e 0x10b40ee80d2810f))) (q (q (w 0x1ed43e189031476 0x318c01380870f76 0xc402183231bbe 0x44001800d0002) (w 0x2edc2078064804f 0x20c44918837085a 0x4c00887b30006 0xc0ae822d0fe2)) (q (w 0x44000800d004e 0x2004078805a8063 0x16e00887af0ff2 0xb40d080410f29) (w 0x318c6ef804b00b6 0x449180310646 0x9c1168003001a 0x3f2013c00d0002)))) (q (q (q (w 0x3401381cd0396 0xe7c1cd83be804f 0x13cc27383250652 0x20dc018c011085a) (w 0x101c0c181568097 0xd540f483b305e2 0xdc308804a80b7 0x20a402d87f10492)) (q (w 0x441d980031062 0xc3c1018020806f 0x2343f9402185f6 0x10c02d8021108e) (w 0xc01b805b0026 0x4400680270002 0x402d80268043 0x9240184037801a))) (q (q (w 0xaf440488c50c22 0xc19f80111146 0xcfc42b40038766 0x3400083b30042) (w 0x401080370006 0xecc0834003801a 0x3400080270006 0xe2bb80108003)) (q (w 0x21ca000c2d30001 0x360008831000a 0x441f80051101 0x185c12f82648043) (w 0x426282810042 0x15dc13240278022 0x40088031908a 0xafc053824e806f))))) (q (q (q (q (w 0x16cc06f85831896 0x31a4216896910ee 0x2c7401b832104ca 0x4430b8d5b0c8e) (w 0xadc064405b8002 0x3458e805b000a 0x9a4013806703be 0x131414080210c8e)) (q (w 0x1fc2013c0110002 0x147298d7b00ee 0x185c6ad84fd02a6 0x99202dc0010022) (w 0x4400080370f0e 0x1a401d8264806f 0x77c0068037000a 0x9c1ae805b00ce))) (q (q (w 0x440008281098a 0x25a400640278536 0x1e418880350c86 0x21c44d9898b0a26) (w 0x20b401380f10c2e 0xde0008011098a 0x216c01b817d0041 0x20b4262802719fe)) (q (w 0x314a01bc2690002 0x21ca01dc0110002 0x21141a280ef010a 0x21c401d853f1786) (w 0x423088810c2e 0xde01380370022 0x6840108cff169d 0x43c08871105a)))) (q (q (q (w 0x21cc03a887880b7 0x196000878103be 0x4ac0af807b0a75 0xec032802f02e2) (w 0x402d84611102 0x9c26280370fee 0xec467b40378002 0x20ac0be80210302)) (q (w 0x20bc3ba8b45186e 0x131401b81b9000a 0xee0008011004e 0x17ec3bf81e70679) (w 0xec432f82e70be6 0x33dc1f983a7075e 0xec09c80110c8e 0x9c26280370372))) (q (q (w 0x103c05640278002 0xee00083e4806f 0x21cc3dc84fd0061 0xaea018c0010022) (w 0xfd202dc011004e 0x402b8065881e 0x216a02bc09b0022 0xfbc15a858901c6)) (q (w 0x18640b1807d0c76 0x1ffc1fc86e1055e 0x145428d85f30e5e 0x157403981b3038a) (w 0x15c02d85371882 0x21c4013882d0062 0x9a43dc84fd0f02 0xa0444085690316)))))) (q (q (q (q (q (w 0x402f88730976 0x54a018c29b0022 0xc600080310502 0x26cc67f8b4f1101) (w 0x29640ec40578002 0x20b4230888100b7 0x1ee4018800100ae 0x261405540318002)) (q (w 0x37c00082811102 0x21cc43c842d10ee 0x44438806703be 0x401887b90002) (w 0xfec0d5812480af 0x77c439813f0276 0xd400e89a30db2 0x377c28981310e5e))) (q (q (w 0x29a418b8c630efe 0x240c18882ff0602 0x3c4018878110e2 0x443dc8057105a) (w 0x254c19f401d8002 0x22040d0801c806b 0x1e044388027006a 0x441680570062)) (q (w 0xbc0af8b34803b 0x2112018c0010092 0x21cc43c80030076 0x743dc803103be) (w 0x57c0d340038002 0x2cd2018c039005e 0xc400980f302de 0x4400e80390006)))) (q (q (q (w 0x20c00840038002 0x14dc12b890a803b 0x9c02f800d1882 0x71c27e82810ad2) (w 0x1fc201ac0010006 0xc00280351b1a 0x9a40038482806b 0x120a01dc0030eca)) (q (w 0xec3d78b8903a2 0x1d943d984b118c6 0xd600180350f76 0x20aa010c0210f95) (w 0x21dc06f82b7130a 0x34132882f085a 0xd40338923000a 0x4400182810042))) (q (q (w 0x3a4c395403b8002 0x23e44c285d9091e 0x1f0c2418011085a 0x248c01d87bb0f7a) (w 0xa04010803500ce 0x5e00b8050806b 0x199404b85ef0316 0x50c3de802f14ba)) (q (w 0x196428f81d30f66 0x5a01dc003006a 0xde42874017805e 0x6436185810e8a) (w 0xfb41f989310746 0x12ec0be882b199e 0x1dd4417802709f6 0xc02a81c111ce))))) (q (q (q (q (w 0x62c00b40198022 0x5c5ee87f0802f 0xcc0fb8019001a 0xc01d802100c2) (w 0x32cc132400d806a 0x65c357801b00c6 0x6043df8d731702 0x2f747658c631bbe)) (q (w 0xfcc50d877f056a 0x6e4417877500aa 0x40018035000a 0x27c0b540058022) (w 0x1f0c21681dd01a6 0x1bcc6b6805f0f7a 0x1dfc6318ddf0f7e 0x1ecc0ce81a10f5e))) (q (q (w 0xc00287bb0eca 0x82002c011006a 0x9c006800505b2 0x136a006c29b000b) (w 0x4431f864d0ee6 0xfb41398808802f 0x74c0e080031432 0x14230800d0006)) (q (w 0x1f2c52c83768033 0x64006800508c2 0x215c1848eae8033 0x674421401b90da) (w 0x1484433402190ba 0x19343c8898516e2 0xe44e481e70042 0x1dfc0dc8b6d07e6)))) (q (q (q (w 0x3400280311246 0x79c00240218006 0xc5ee87fa804f 0x1fd43c881808067) (w 0xc8412140358ff2 0x1a94074835b0daa 0x4d413c813d1ae6 0xb45f9805d05c2)) (q (w 0x840138033006a 0xfcc50d8b6d056a 0xe4001800d0372 0x4400280311246) (w 0x27240f3801a8043 0x8446280390006 0x202200dc00508c2 0x1184010801b1432))) (q (q (w 0xc00681b9000a 0x27240ce87b48037 0xc0e687650f76 0x1eba010c0050072) (w 0xc00680211432 0x602013c01b0032 0x1ebc01381ad1e26 0x1ef43e1842d0042)) (q (w 0x1eec0028031001a 0x6400d81cd0eca 0x2f2001c0110006 0x4b4001400580c2) (w 0x1fdc08e8872801b 0x6600080030022 0x20d200dc1610225 0x31c4818117053e)))))))) (q (q (q (q (q (q (w 0x1bbc38a8175085a 0x322c39786990d9e 0x12ec4388c63190e 0x440008003001a) (w 0x2940008019105a 0x1e043fb8019023a 0x400180110cb2 0x1fc4038845e8043)) (q (w 0x9e001882f0eea 0xb600181771001 0x78c0218145109d 0xc6001802d1dda) (w 0xbc0bb81370145 0x24442440338006 0xee0018011006b 0x12600884bb00fd))) (q (q (w 0x1c5402480350ff5 0x3bb40208699028a 0x321c63180310066 0xc600180111916) (w 0x7046cb87df1445 0x8401380310a3e 0xec1cc80ae8043 0x643fd88850f12)) (q (w 0x8427784f9005a 0xa5441640218022 0xf4402740278002 0xc01785050216) (w 0x20a4124804a805b 0x11401e80530c22 0xb8c2b4802d1062 0x19640138e53105e)))) (q (q (q (w 0x4008802104d2 0x196401382e31446 0x37dc0cd402f8042 0x1ffc3578619048e) (w 0x9a472982e30052 0x12c46458c8718c6 0x440068a19036a 0x185c12484da8053)) (q (w 0x356c0b6842f1e26 0x28640da80290816 0x394c0178b890962 0x19640108269004e) (w 0x49c42240218022 0x20b40c280299b1e 0x282017c0030002 0x63c670877518fa))) (q (q (w 0x29a41b08d5b133a 0x17ec2f986311606 0x199417382df0c6a 0x7041f68ad907e6) (w 0x39c037851f005e 0xc00886590042 0xc1a980fe8043 0x26bc37d87f6805f)) (q (w 0x340018001020a 0xce14d80208063 0x147c52c8ad910bd 0xc40e0802b03ce) (w 0xc600180330042 0x4010805b0535 0x84018829b14ba 0xc600082f70043))))) (q (q (q (q (w 0x1bac07b8009022d 0x240c04980230d96 0x2600684b11476 0x78c1a6878701a1) (w 0x13e4436800910ae 0x202408e88a3000e 0x84140883f0f4a 0x1e00180110062)) (q (w 0x2600185050215 0xc6001845f0fe1 0x7c0a780d70319 0xc345338877081e) (w 0x2204063842d18a2 0x400c84bb0042 0x62c0a580030022 0x84440801909f2))) (q (q (w 0x2e2019c0010fee 0x1c0108809023a 0x20aa01ac0030022 0xcc018817d1b76) (w 0x334201ec035000e 0x294c091861309c2 0x92c0ee86d706c6 0x10c01181310d86)) (q (w 0xbec51d8c051206 0xb9c1f682b50642 0x4466481c107e6 0x25a42874041801a) (w 0x160430983cf0e92 0x65c3ff86690d8e 0x310401f82910a26 0x10401d84bb15b2)))) (q (q (q (w 0xad40308eed11ce 0x7041f982e707da 0xc0008011023a 0xf401a811d11c6) (w 0x440018033000e 0x10b443b8c7c807b 0xad447388011882 0x7041f982e707da)) (q (w 0x13e400887f90eda 0x1c01e806b0ff6 0xb5a003c0350066 0x1114225801f04de) (w 0x64c361401f801a 0x155429284e90e7a 0x82c4f8403394ce 0x311c55f89051d0e))) (q (q (w 0x12d4019855f198e 0xfcc1f682db003e 0x13e423f801d1866 0x76008800d085a) (w 0x10b422285591c6d 0x231400e80370022 0x1e9444988a309f2 0x1c0108281107e)) (q (w 0x1c1408026803b 0xc037802c803f 0x7424b88a2805b 0xb8c0108281005a) (w 0x2b200ec007003e 0x21cc000801100ca 0x1c013806100d6 0x740038a5d0002)))))) (q (w 0x760178808800f 0x4a40f3808110ad 0xc0088021000e 0x1c0828021003a) (w 0x1e00384610006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(1,152),(2,16979886229),(3,97),(4,14765596820),(5,26599061557919771187675140),(6,25),(7,100616656592982),(8,102),(9,128106527785063),(10,1327236),(11,311998673369961585034190258182),(12,4832362536),(13,1335445),(18,544758906659352902813139280020),(20,7084310916764132704309),(21,13490364569),(24,810683670678896680),(28,1482917),(29,109962504765494),(33,12214247431),(35,131403317502055),(38,2435262985793991778310),(44,15839592612),(48,2072813),(51,13489668124),(54,1679557),(55,10268876828),(56,54406273865950053475450886),(71,25394739536375580918416404240624027322326982901764),(74,139101107306560),(76,12148088985),(90,1933533),(93,1917125),(97,92919000907830),(99,7084238822330750910504),(109,232),(110,120960775823493),(121,15772483748),(128,16980148388),(137,1343637),(139,1315081331319046178),(142,110512261242983),(166,1900707),(167,477431043625361412),(206,4611983291740613484550),(208,4611983285142604193798),(216,65288746551240207293907040),(234,76472675630909606962905184),(238,56629546754083),(268,11342749859),(298,1058442131042238627),(319,140212619999407817692146916392277771485188),(321,534841180249096177520994607154),(334,130857723322531),(358,105564190449728),(378,463924643527991334),(406,14831845404),(415,17181941856),(448,141304223744096),(460,56629211357231),(480,14647012061240600272902),(500,972885281919991836),(510,67103500528896231798415456),(535,6912761894),(551,14623272696601146327750351938570469380),(594,16980353120),(595,14563876960),(609,129203757678755),(613,114912656949392),(621,311979932621640291905047756806),(641,15705284704),(700,463906498901516296),(845,14499438098204019703812),(850,1783450743219552262),(863,1765436344710070278),(874,3252503),(885,3252517),(953,56631426015279),(959,8389353501),(991,1783483732595408962),(1041,56631157776457),(1110,38385830035745321546653702),(1116,95668317397088),(1153,3691421716),(1156,3959857172),(1161,14832083052),(1195,105563988983872),(1201,98966919217204),(1204,495452590436966473),(1251,8389361715),(1272,163418362088262686699541282820),(1309,3691421732),(1332,68725651185684),(1476,4362584105),(1585,1024107),(1639,4362313745),(1705,56630217924649),(1709,7382818883),(1718,14647012061240264728582),(1763,14832099453),(1775,8389238813),(1831,12396707466273219805200),(1833,11274821639),(1850,6913015815),(1859,396364600662204435),(1925,855785096552423587),(1929,56629546836009),(1930,6789226069122295193670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2471599 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x240c51d8023089d 0x86412a81b1108a 0x54279842d03e2 0xfa443c80dd0176) (w 0x1fdc3c08871065a 0x1c253882d0032 0xc0008011001a 0x3b4125808e803b)) (q (w 0xbec481811701ea 0x3c5200fc011001a 0xd34279842d04b6 0x211406380218362) (w 0x1b543758d6d003e 0x318c6ef877f0f7e 0x643fb878110e2 0x1c253882d1102))) (q (q (w 0x40018011003a 0x43fb882d0052 0x6c404a40198006 0x86408080bb04aa) (w 0x129c25280dd12ae 0xa40018001000e 0x441687f70032 0x129c01240198006)) (q (w 0x36a00ec003000e 0x22040d080670026 0x9a4416878110e2 0x400880070032) (w 0x4c0a68014803f 0x1294012c00901ba 0x9a400384a7003e 0x6600180110032)))) (q (q (q (w 0x641668005003d 0x1c441f40198002 0x130a00fc82f0eea 0x2ec12a88b90506) (w 0x129c06e84dd002a 0x9e00182fb000e 0x221444584f30015 0x1c013832d033a)) (q (w 0x80c1908043023a 0x7c51d89030046 0xc008800d0032 0x27c466786be8017) (w 0x10b40ee8e870d36 0x1341d588c509e6 0x8c00588931146 0x7c51d80431206))) (q (q (w 0x47400c83210732 0x2e0018011001a 0x954259853707f9 0x13cc21684451046) (w 0x30c20780bb0432 0x129c06e84dd002a 0xc08e803b000e 0x7cc13f401f8022)) (q (w 0x30c17a84f3085a 0x377c187863f029e 0x271c330877f01ea 0x47401d8c6314d2) (w 0xcb428980190062 0xc0068011000e 0x215c010800e801b 0x2c01d801f001a))))) (q (q (q (q (w 0x4400384a7023a 0x129c012400b8006 0x360018011000e 0x3448985ef0169) (w 0xa72005c00b1012 0x5410c8255008e 0xcfc1c0806101ba 0x129425384dd0176)) (q (w 0x3e0088003000e 0x25a41018643061d 0x4c3fd880100b2 0x18430b800f0fe2) (w 0x129419f80090702 0x2e00880070016 0x600083570039 0x3e00582690019))) (q (q (w 0x6746e380170cc1 0x9a4729882f107e 0xfcc0c48ccf0a26 0xb8c003832d07d6) (w 0x92400b401d8032 0x6846e38661085e 0x333c28982691ca6 0xfcc0c48007065a)) (q (w 0x4400c82e307d6 0x15e421f8e4e802f 0x1a9430c8d531e26 0x5c44983c10e6a) (w 0xfcc1f58189003a 0x394c007832d199e 0x9a400c800705c6 0x752007c0110016)))) (q (q (q (w 0x3c2c1a084cb028e 0x11c16a80a90162 0x1640fe81fb0bda 0x5403680bb00c2) (w 0x137400083810026 0x129419f800901ba 0x129c0058269001e 0x60088003000e)) (q (w 0x1dd441f819d0061 0x80c0894009905e 0x640738009062e 0x26001800100de) (w 0x1fc44b182190009 0xc00480010206 0xc5c10180048017 0x407380090016))) (q (q (w 0x40c00d8962800b 0x22b2004c0030002 0x1dcc26d86171ab6 0x6b40de8e751712) (w 0xc4448183f30c86 0x1417180091212 0x6400080e700de 0xa000c0030022)) (q (w 0x3cc28140058132 0xac01c800d0026 0x40028105000e 0x110006) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h30 h52 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3991 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z859 u89 89) u113 113),(R u94 Z1645 94),Z2784⟩,⟨⟨Z284,Z4077,Z284,Z284⟩,Z1003,Z1905,(R (R Z3260 u123 123) u125 125)⟩,⟨Z480,(R u57 Z1245 57),(R u106 Z2260 106),Z3525⟩,⟨(R u94 Z690 94),(R u94 Z1536 94),(R u57 Z2499 57),Z3909⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4011 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,(R u106 Z1753 106),Z2832⟩,⟨⟨(R u7 Z316 7),Z4109,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1060,Z1958,Z3323⟩,⟨Z514,Z1341,Z2349,Z3647⟩,⟨(R u71 Z746 71),Z1554,(R (R Z2592 u113 113) u122 122),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4033,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1831,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z341 7),(R Z4141 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u56 Z2031 56),Z3385⟩,⟨Z574,(R (R Z1393 u89 89) u123 123),Z2392,Z3752⟩,⟨Z774,Z1574,(R (R Z2644 u113 113) u123 123),Z3950⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,Z958,Z1867,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),Z1199,Z2188,Z3449⟩,⟨Z609,(R (R Z1468 u30 30) u157 157),(R (R Z2459 u64 64) u176 176),Z3866⟩,⟨Z799,Z1598,(R u37 Z2714 37),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3997,(R u1 Z15 1),(R u1 Z15 1)⟩,Z873,(R u37 (R u1 Z1666 1) 37),Z2797⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,Z1017,(R u37 Z1909 37),Z3294⟩,⟨(R u106 Z484 106),(R u57 Z1253 57),(R (R Z2274 u107 107) u124 124),Z3606⟩,⟨(R u7 Z713 7),(R u94 Z1540 94),Z2547,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R Z1761 u97 97),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z4117 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),Z3328⟩,⟨(R (R Z541 u73 73) u107 107),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3665⟩,⟨Z758,Z1558,Z2607,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,(R (R Z1842 u52 52) u164 164),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z361 71),Z4147,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),(R Z2058 u120 120),Z3412⟩,⟨Z579,Z1425,Z2406,Z3757⟩,⟨Z778,Z1583,Z2677,Z3955⟩⟩,⟨⟨⟨Z180,Z4059,Z180,Z180⟩,Z970,(R u37 Z1873 37),(R (R Z3205 u122 122) u125 125)⟩,⟨Z441,(R Z1203 u22 22),(R (R Z2195 u59 59) u171 171),Z3489⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z1472 u30 30) u157 157),Z2467,Z3897⟩,⟨Z803,Z1614,(R u101 Z2736 101),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4001 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,Z1724,Z2806⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1021,(R u101 Z1932 101),(R (R Z3312 u120 120) u124 124)⟩,⟨Z493,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3612⟩,⟨(R u7 Z720 7),(R u94 Z1544 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1788,(R u56 Z2863 56)⟩,⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),Z3357⟩,⟨Z548,Z1372,(R u106 Z2373 106),Z3689⟩,⟨Z764,Z1563,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z940,Z1848,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R u106 (R u105 Z2145 105) 106),Z3422⟩,⟨Z591,Z1432,(R (R Z2434 u107 107) u109 109),Z3774⟩,⟨Z785,Z1588,(R (R Z2698 u120 120) u124 124),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1880 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z452,Z1219,Z2230,Z3500⟩,⟨Z656,(R u94 Z1528 94),Z2483,(R Z3901 u22 22)⟩,⟨Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2754 56),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4006 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,(R Z1737 u42 42),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z306 7),Z4104,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u101 Z1937 101),Z3318⟩,⟨Z500,(R u94 Z1325 94),Z2339,Z3635⟩,⟨(R u71 Z736 71),(R u94 Z1548 94),Z2579,Z3925⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z912,(R (R Z1817 u97 97) u107 107),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z335 7),Z4129,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1141 7),(R u56 Z2025 56),Z3375⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1389 u89 89) u123 123),Z2383,Z3742⟩,⟨Z770,Z1568,Z2630,Z3945⟩⟩,⟨⟨⟨Z159,Z4049,Z159,Z159⟩,Z947,Z1860,Z3158⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1182,(R u106 Z2154 106),Z3430⟩,⟨Z596,(R Z1443 u124 124),Z2444,Z3823⟩,⟨Z794,Z1592,(R u37 Z2706 37),Z3965⟩⟩,⟨⟨⟨Z189,(R Z4071 u107 107),Z189,Z189⟩,Z997,(R u101 Z1889 101),Z3246⟩,⟨(R Z465 u42 42),(R Z1232 u120 120),(R u60 Z2240 60),Z3517⟩,⟨(R (R Z675 u30 30) u142 142),(R u94 Z1532 94),Z2487,Z3905⟩,⟨(R u1 Z823 1),(R u94 Z1635 94),(R u56 Z2765 56),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,(R u94 Z1646 94),Z2786⟩,⟨⟨Z285,Z4078,Z285,Z285⟩,Z1004,(R u37 Z1906 37),(R Z3262 u123 123)⟩,⟨(R u106 Z481 106),(R u57 Z1248 57),(R u106 Z2262 106),Z3545⟩,⟨Z700,(R u94 Z1537 94),(R u57 Z2503 57),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1754,Z2843⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4112,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1062,(R u37 (R u7 Z1962 7) 37),Z3324⟩,⟨Z515,Z1353,(R Z2351 u42 42),Z3651⟩,⟨(R u71 Z748 71),Z1555,(R Z2593 u122 122),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,Z1836,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z342 7),(R Z4142 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),Z2033,Z3386⟩,⟨Z576,Z1421,Z2394,Z3753⟩,⟨Z775,Z1577,(R Z2645 u123 123),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,Z961,Z1868,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u1 Z401 1),(R u56 Z1200 56),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3469⟩,⟨(R Z621 u5 5),(R (R Z1469 u30 30) u157 157),(R (R Z2460 u64 64) u176 176),Z3868⟩,⟨Z800,Z1600,(R u37 Z2716 37),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3998,(R u1 Z17 1),(R u1 Z17 1)⟩,Z878,(R u37 (R u1 Z1672 1) 37),Z2798⟩,⟨⟨(R Z295 u69 69),(R Z4087 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,(R u37 Z1910 37),Z3300⟩,⟨(R u106 Z485 106),Z1288,(R u37 Z2278 37),Z3608⟩,⟨(R u7 Z714 7),(R u94 Z1541 94),Z2548,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1765,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z322 71),Z4118,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1104 94),(R u101 (R u71 Z1988 71) 101),Z3351⟩,⟨(R (R Z545 u73 73) u107 107),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2368 106),Z3666⟩,⟨Z759,Z1559,Z2613,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,(R (R Z1843 u52 52) u164 164),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),(R Z2060 u120 120),Z3415⟩,⟨Z581,Z1426,Z2408,Z3765⟩,⟨Z779,Z1584,Z2683,Z3958⟩⟩,⟨⟨⟨Z181,Z4060,Z181,Z181⟩,Z971,(R u37 Z1875 37),Z3211⟩,⟨Z443,Z1209,Z2223,Z3491⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u94 Z1475 94),Z2469,Z3898⟩,⟨Z804,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2742 101),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z885 u22 22),Z1728,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z303 7),Z4099,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1022,(R u101 Z1933 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z496,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3613⟩,⟨(R u7 Z722 7),(R u94 Z1545 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1791,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2011,Z3359⟩,⟨Z551,Z1373,(R u106 Z2374 106),Z3690⟩,⟨Z765,Z1564,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,Z943,Z1856,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u106 (R u105 Z2148 105) 106),Z3424⟩,⟨Z593,Z1434,Z2435,Z3811⟩,⟨Z788,Z1589,(R (R Z2699 u120 120) u124 124),Z3962⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1882 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z454,Z1220,(R u60 Z2231 60),Z3501⟩,⟨Z659,(R u94 Z1529 94),Z2484,(R Z3902 u22 22)⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2755 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4007 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,(R u106 Z1749 106),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z311 7),(R Z4106 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1054,(R u101 Z1938 101),Z3319⟩,⟨Z503,(R u94 Z1326 94),Z2343,Z3641⟩,⟨(R u71 Z739 71),(R u94 Z1550 94),(R (R Z2588 u113 113) u122 122),Z3926⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,Z913,Z1818,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z337 7),Z4130,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1143 7),(R u56 Z2028 56),Z3380⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1390 u89 89) u123 123),Z2385,Z3743⟩,⟨Z771,Z1569,(R (R Z2641 u113 113) u123 123),Z3946⟩⟩,⟨⟨⟨Z160,Z4050,Z160,Z160⟩,Z948,Z1864,Z3166⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1187,(R u106 Z2161 106),Z3443⟩,⟨Z597,(R Z1445 u124 124),Z2450,Z3824⟩,⟨Z795,Z1594,(R u37 Z2708 37),Z3966⟩⟩,⟨⟨⟨Z190,Z4072,Z190,Z190⟩,Z999,(R u101 Z1892 101),Z3247⟩,⟨Z477,(R u57 Z1239 57),Z2241,Z3519⟩,⟨(R (R Z676 u30 30) u142 142),(R u94 Z1533 94),(R u57 Z2490 57),Z3906⟩,⟨(R u65 Z840 65),(R u94 Z1636 94),(R u56 Z2767 56),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3993,(R u1 Z7 1),(R u1 Z7 1)⟩,Z866,(R u94 Z1647 94),Z2788⟩,⟨⟨Z287,Z4079,Z287,Z287⟩,Z1005,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z482 106),(R u57 Z1250 57),(R u106 Z2264 106),Z3547⟩,⟨(R u7 Z707 7),(R u94 Z1538 94),Z2511,Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4015 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,(R u106 Z1755 106),Z2847⟩,⟨⟨(R u71 Z319 71),Z4113,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1067,(R u37 (R u7 Z1971 7) 37),Z3325⟩,⟨Z519,Z1355,(R Z2354 u42 42),Z3661⟩,⟨(R u71 Z749 71),Z1556,Z2594,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4035,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,(R (R Z1839 u52 52) u164 164),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z343 7),(R Z4145 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),Z2048,Z3388⟩,⟨Z577,Z1422,Z2401,Z3754⟩,⟨Z776,Z1579,(R (R Z2646 u113 113) u123 123),Z3953⟩⟩,⟨⟨⟨Z178,(R Z4057 u107 107),Z178,Z178⟩,Z964,Z1869,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z410 u41 41) u137 137),(R u56 Z1201 56),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3471⟩,⟨(R Z623 u5 5),(R (R Z1470 u30 30) u157 157),(R (R Z2461 u64 64) u176 176),Z3895⟩,⟨Z801,Z1603,(R Z2722 u181 181),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3999 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z879,(R u37 (R u1 Z1678 1) 37),Z2799⟩,⟨⟨(R Z296 u69 69),Z4089,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,(R u37 Z1911 37),Z3306⟩,⟨(R u106 Z486 106),Z1296,(R u37 Z2285 37),Z3609⟩,⟨(R u7 Z716 7),(R u94 Z1542 94),Z2551,Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1773,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z327 71),Z4119,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u101 (R u71 Z1997 71) 101),Z3352⟩,⟨Z546,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2369,Z3668⟩,⟨Z761,Z1560,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,(R (R Z1844 u52 52) u164 164),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R Z2061 u120 120),Z3417⟩,⟨Z583,Z1428,Z2418,Z3769⟩,⟨Z780,Z1585,Z2689,Z3959⟩⟩,⟨⟨⟨Z182,Z4063,Z182,Z182⟩,Z973,(R u37 Z1876 37),Z3226⟩,⟨Z446,Z1210,Z2228,Z3495⟩,⟨Z652,(R (R Z1499 u89 89) u125 125),Z2471,Z3899⟩,⟨Z805,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4003 u22 22),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R Z887 u22 22),(R Z1734 u42 42),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z304 7),Z4101,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u101 Z1934 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z497,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2332,Z3632⟩,⟨(R u7 Z723 7),(R u94 Z1546 94),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,(R (R Z1813 u97 97) u107 107),(R u56 Z2875 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2022,Z3372⟩,⟨Z557,Z1384,(R Z2379 u109 109),Z3691⟩,⟨Z768,Z1565,Z2626,Z3943⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,Z944,Z1857,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u106 (R u105 Z2150 105) 106),Z3425⟩,⟨Z594,Z1437,Z2437,Z3820⟩,⟨Z790,Z1590,Z2700,Z3963⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z457,Z1222,Z2232,Z3505⟩,⟨Z665,(R u94 Z1530 94),Z2485,Z3903⟩,⟨(R u1 Z817 1),(R u94 Z1633 94),Z2758,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4009 u22 22) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,Z1750,Z2817⟩,⟨⟨(R u7 Z312 7),Z4107,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1056,(R u101 Z1939 101),Z3321⟩,⟨Z509,(R u94 Z1331 94),Z2344,Z3644⟩,⟨(R u71 Z740 71),(R u94 Z1552 94),(R (R Z2589 u113 113) u122 122),Z3927⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z916,Z1822,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),Z2029,Z3382⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1391 u89 89) u123 123),Z2388,Z3746⟩,⟨Z772,Z1571,(R (R Z2642 u113 113) u123 123),Z3948⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,Z952,Z1865,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z392 1),(R u56 Z1189 56),(R (R u106 Z2169 106) u122 122),Z3445⟩,⟨Z598,(R Z1446 u124 124),(R (R Z2456 u64 64) u176 176),Z3825⟩,⟨Z796,Z1595,(R u37 Z2710 37),Z3968⟩⟩,⟨⟨⟨Z192,Z4073,Z192,Z192⟩,Z1000,(R u101 Z1896 101),(R (R Z3258 u123 123) u125 125)⟩,⟨Z478,(R u57 Z1242 57),(R u60 Z2242 60),Z3521⟩,⟨(R (R Z678 u30 30) u142 142),(R u94 Z1534 94),(R u57 Z2493 57),Z3907⟩,⟨(R u65 Z843 65),Z1641,Z2770,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3994,(R u1 Z9 1),(R u1 Z9 1)⟩,Z868,Z1657,Z2796⟩,⟨⟨Z288,Z4081,Z288,Z288⟩,Z1009,(R u37 Z1908 37),Z3293⟩,⟨Z483,(R u57 Z1251 57),Z2267,Z3551⟩,⟨(R u7 Z710 7),(R u94 Z1539 94),Z2541,Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4016 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u106 Z1758 106),Z2850⟩,⟨⟨(R u71 Z320 71),(R Z4116 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z3327⟩,⟨Z525,Z1358,(R u106 Z2366 106),Z3663⟩,⟨(R u71 Z751 71),Z1557,Z2606,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z924,(R (R Z1841 u52 52) u164 164),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z344 7),(R Z4146 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2055,Z3390⟩,⟨Z578,Z1423,Z2404,Z3756⟩,⟨Z777,Z1580,Z2676,Z3954⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,Z966,Z1870,(R u94 Z3199 94)⟩,⟨Z440,(R u56 Z1202 56),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3488⟩,⟨(R Z625 u5 5),(R (R Z1471 u30 30) u157 157),Z2464,Z3896⟩,⟨Z802,Z1606,(R u101 Z2729 101),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z880,Z1712,(R Z2800 u120 120)⟩,⟨⟨(R Z297 u69 69),Z4091,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1020,(R u37 Z1913 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z487 u73 73),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3610⟩,⟨(R u7 Z719 7),(R u94 Z1543 94),Z2560,Z3918⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1787,(R u56 Z2862 56)⟩,⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),Z3353⟩,⟨Z547,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3670⟩,⟨Z762,Z1562,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3940⟩⟩,⟨⟨⟨Z141,(R Z4042 u107 107),Z141,Z141⟩,Z938,Z1845,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R u106 (R u105 Z2144 105) 106),Z3420⟩,⟨Z587,Z1431,(R (R Z2430 u107 107) u109 109),Z3773⟩,⟨Z782,Z1586,(R (R Z2694 u120 120) u124 124),Z3960⟩⟩,⟨⟨⟨Z183,Z4064,Z183,Z183⟩,Z982,(R u37 Z1879 37),Z3231⟩,⟨Z451,Z1213,(R u60 Z2229 60),Z3496⟩,⟨Z653,(R u94 Z1527 94),Z2482,Z3900⟩,⟨Z808,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2753,(R Z3980 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4005 u22 22),Z35,Z35⟩,(R Z889 u22 22),Z1735,(R u56 Z2811 56)⟩,⟨⟨(R u7 Z305 7),Z4103,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1046 u5 5) u22 22),(R u101 Z1936 101),Z3317⟩,⟨Z499,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2333,Z3633⟩,⟨(R u7 Z725 7),(R u94 Z1547 94),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,(R Z1814 u97 97),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R u7 Z1139 7),(R u56 Z2023 56),Z3373⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1388 u89 89),Z2382,Z3696⟩,⟨Z769,Z1566,Z2627,Z3944⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,Z945,Z1858,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,(R u106 (R u105 Z2152 105) 106),Z3427⟩,⟨Z595,(R Z1442 u124 124),Z2439,Z3821⟩,⟨Z791,Z1591,(R u37 Z2703 37),Z3964⟩⟩,⟨⟨⟨Z187,Z4069,Z187,Z187⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z462 u42 42),Z1225,(R u60 Z2233 60),Z3506⟩,⟨(R (R Z673 u30 30) u142 142),(R u94 Z1531 94),Z2486,Z3904⟩,⟨(R u1 Z821 1),(R u94 Z1634 94),(R u56 Z2764 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4010 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,(R u106 Z1752 106),Z2824⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1058,(R u101 Z1941 101),Z3322⟩,⟨Z512,(R (R Z1338 u89 89) u122 122),Z2345,Z3645⟩,⟨(R u71 Z742 71),Z1553,(R (R Z2591 u113 113) u122 122),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1825,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),(R Z4140 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u56 Z2030 56),Z3384⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1392 u123 123),Z2389,Z3749⟩,⟨Z773,Z1572,(R Z2643 u113 113),Z3949⟩⟩,⟨⟨⟨Z162,Z4053,Z162,Z162⟩,Z954,Z1866,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),(R u56 Z1191 56),Z2177,Z3446⟩,⟨Z605,Z1447,(R (R Z2458 u64 64) u176 176),Z3854⟩,⟨Z797,Z1597,(R u37 Z2712 37),Z3969⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4074,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1002,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u106 Z479 106),(R u57 Z1244 57),(R u60 Z2243 60),Z3524⟩,⟨(R u94 Z686 94),(R u94 Z1535 94),(R u57 Z2497 57),Z3908⟩,⟨(R u65 Z849 65),(R u94 Z1644 94),(R Z2778 u22 22),Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
