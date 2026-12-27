import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449485359) (lf 9076843046387410583718) (lf 15034081376)) (node (lf 927837191354318982) (lf 106115691405471) (lf 3195139) (lf 927837191354318982)) (node (lf 17593863946248) (lf 5436448837) (lf 12886007872) (lf 17593863946248)) (node (lf 8265006124671624773776) (lf 119311307448473) (lf 126455380754476) (lf 8265006124671624773776))) (node (node (lf 4630683653) (lf 11879702701) (lf 15638241481) (lf 17047486560)) (node (lf 14295127719955) (lf 581699) (lf 3178773) (lf 14295127719955)) (node (lf 17594132414476) (lf 1958095) (lf 15301640199) (lf 17594132414476)) (node (lf 12148056227) (lf 123159933780124) (lf 1523779) (lf 12148056227))) (node (node (lf 1368199) (lf 12148170899) (lf 140203773452463) (lf 1368199)) (node (lf 46732801155093) (lf 7822338331541218279556) (lf 3211591) (lf 46732801155093)) (node (lf 12819095707) (lf 14698602707) (lf 117657945423896) (lf 12819095707)) (node (lf 6912532515) (lf 6510329888) (lf 116561118134336) (lf 6912532515))) (node (node (lf 95118293049477) (lf 12953493657) (lf 17114783975) (lf 95118293049477)) (node (lf 117110136348821) (lf 8560226109437932765320) (lf 3309935) (lf 117110136348821)) (node (lf 53330676293649) (lf 51682885550102) (lf 123155772080156) (lf 53330676293649)) (node (lf 102816082649251) (lf 7047258149) (lf 15301640259) (lf 102816082649251)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 7047274597) (lf 15436734566)) (node (lf 5435957257) (lf 140200551866543) (lf 3326211) (lf 5435957257)) (node (lf 7969714099905612644488) (lf 1712333) (lf 1597575) (lf 7969714099905612644488)) (node (lf 15235063971) (lf 1827035) (lf 12080144436) (lf 15235063971))) (node (node (lf 13221601413) (lf 12953460909) (lf 130857656139946) (lf 13221601413)) (node (lf 10403111059) (lf 1859779) (lf 3277083) (lf 10403111059)) (node (lf 10805813389) (lf 12396576851988690042896) (lf 2080775) (lf 10805813389)) (node (lf 125906229436579) (lf 53332690001951) (lf 1695930) (lf 125906229436579))) (node (node (lf 9739988966106397196292) (lf 434212) (lf 140753462165680) (lf 9739988966106397196292)) (node (lf 83417800140907063963435012) (lf 127008023060679) (lf 3260747) (lf 83417800140907063963435012)) (node (lf 1318945) (lf 696388) (lf 17046896664) (lf 1318945)) (node (lf 15503515811) (lf 15101321377) (lf 126456722931776) (lf 15503515811))) (node (node (lf 647185) (lf 105015911211163) (lf 140203773386943) (lf 647185)) (node (lf 1237015) (lf 647245) (lf 3219847) (lf 1237015)) (node (lf 123705863954589) (lf 8191327264458147414166) (lf 98967589650476) (lf 123705863954589)) (node (lf 1053944579064422562) (lf 127558718603428) (lf 2080835) (lf 1053944579064422562)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 15638257893) (lf 123159530176596)) (node (lf 9731940489) (lf 35738356162593) (lf 3326217) (lf 9731940489)) (node (lf 102814874558611) (lf 1695823) (lf 1105999) (lf 102814874558611)) (node (lf 1351717) (lf 15101288661) (lf 13893009460) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 12953460909) (lf 200117827764268) (lf 7231862348606289805445)) (node (lf 29138736029715) (lf 55531042086981) (lf 3227943) (lf 29138736029715)) (node (lf 4228128799) (lf 15101206729) (lf 98966247473176) (lf 4228128799)) (node (lf 12148056197) (lf 140202833862871) (lf 15302344804) (lf 12148056197))) (node (node (lf 10268844169) (lf 12148170901) (lf 140753059315888) (lf 10268844169)) (node (lf 99516339626131) (lf 1646665) (lf 3211615) (lf 99516339626131)) (node (lf 53330676293663) (lf 14295916741) (lf 105563585773596) (lf 53330676293663)) (node (lf 1908901) (lf 15504023779) (lf 1695811) (lf 1908901))) (node (node (lf 647215) (lf 104466155389082) (lf 1153061708313116862) (lf 647215)) (node (lf 5838725143) (lf 1794253) (lf 10470088732) (lf 5838725143)) (node (lf 106113677893785) (lf 9076798001593970114710) (lf 13087637548) (lf 106113677893785)) (node (lf 97318390292645) (lf 1892455) (lf 116561655005256) (lf 97318390292645)))) (node (node (node (lf 1409359877) (lf 35737416605713) (lf 1908967) (lf 123159664394326)) (node (lf 14027202705) (lf 12953575585) (lf 3244303) (lf 14027202705)) (node (lf 120409073868947) (lf 909391) (lf 14362001415) (lf 120409073868947)) (node (lf 55528894341157) (lf 15101239453) (lf 125356405981236) (lf 55528894341157))) (node (node (lf 319495) (lf 1450129) (lf 17114718443) (lf 319495)) (node (lf 29139004497941) (lf 117111478853765) (lf 3211583) (lf 29139004497941)) (node (lf 6375858207) (lf 8265082710607389065360) (lf 13087473688) (lf 6375858207)) (node (lf 125906229502117) (lf 8265145767599913156766) (lf 13087801408) (lf 125906229502117))) (node (node (lf 9887797121270329483268) (lf 507926) (lf 1859795) (lf 9887797121270329483268)) (node (lf 117108525703317) (lf 468418346611163144) (lf 3178861) (lf 117108525703317)) (node (lf 53330676293661) (lf 1761367) (lf 10469629980) (lf 53330676293661)) (node (lf 102816082665643) (lf 15504007331) (lf 14362001475) (lf 102816082665643))) (node (node (lf 1433745) (lf 4362592303) (lf 17248821441) (lf 1433745)) (node (lf 1253401) (lf 1925315) (lf 12080701492) (lf 1253401)) (node (lf 123708011454621) (lf 123709622509769) (lf 116559775957036) (lf 123708011454621)) (node (lf 96768634470540) (lf 127008828350631) (lf 14227767375) (lf 96768634470540))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 9076870068535266164902) (lf 15301640271)) (node (lf 1187857) (lf 140200686117051) (lf 3227907) (lf 1187857)) (node (lf 17593863929864) (lf 663629) (lf 548871) (lf 17593863929864)) (node (lf 2617548835) (lf 123709622395033) (lf 17047060524) (lf 2617548835))) (node (node (lf 11074084997) (lf 12953460911) (lf 1908937) (lf 126459138850916)) (node (lf 10134659219) (lf 1614019) (lf 3195157) (lf 10134659219)) (node (lf 88521223397517) (lf 1712209) (lf 15301927012) (lf 88521223397517)) (node (lf 15369281699) (lf 123159933714588) (lf 1597626) (lf 15369281699))) (node (node (lf 1630343) (lf 12550824099) (lf 9372022478413690945710) (lf 1630343)) (node (lf 29139004465157) (lf 1630279) (lf 3162443) (lf 29139004465157)) (node (lf 14966579355) (lf 14430134419) (lf 123155503644696) (lf 14966579355)) (node (lf 6912598055) (lf 53332622835744) (lf 117660629778496) (lf 6912598055))) (node (node (lf 112711552966797) (lf 1482905) (lf 17114783959) (lf 112711552966797)) (node (lf 117110136283269) (lf 8560262138234951729288) (lf 3342703) (lf 117110136283269)) (node (lf 87046200935750735069642768) (lf 122610110881991) (lf 125354795368476) (lf 87046200935750735069642768)) (node (lf 129205167055019) (lf 6778560549) (lf 15302418532) (lf 129205167055019)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 57731273498697) (lf 2080847)) (node (lf 3288604689) (lf 140200551866527) (lf 3350935) (lf 3288604689)) (node (lf 155033153011739) (lf 1679557) (lf 13422362631) (lf 155033153011739)) (node (lf 11476983971) (lf 1794259) (lf 13087703092) (lf 11476983971))) (node (node (lf 11074183301) (lf 11879686289) (lf 827469) (lf 11074183301)) (node (lf 14161207443) (lf 1613893) (lf 3178785) (lf 14161207443)) (node (lf 720662262378037388) (lf 14027432137) (lf 2080903) (lf 720662262378037388)) (node (lf 12148121765) (lf 1576312652513787934) (lf 14228602964) (lf 12148121765))) (node (node (lf 9740205138888510980100) (lf 434196) (lf 130857454665904) (lf 9740205138888510980100)) (node (lf 83418980732527781374738436) (lf 7896134315035445444742) (lf 3342667) (lf 83418980732527781374738436)) (node (lf 35736342749213) (lf 696340) (lf 94568469331996) (lf 35736342749213)) (node (lf 15503581351) (lf 123710025113761) (lf 17047224384) (lf 15503581351))) (node (node (lf 253959) (lf 102816351084699) (lf 1153061708850118878) (lf 253959)) (node (lf 1677910035) (lf 181424653697090) (lf 10200743943) (lf 1677910035)) (node (lf 123705863954585) (lf 9076798002144061571222) (lf 12483657772) (lf 123705863954585)) (node (lf 1417261) (lf 1044961022799544484) (lf 2080963) (lf 1417261)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 128108608659657) (lf 125358553464916)) (node (lf 14026940557) (lf 4362584112) (lf 3178765) (lf 14026940557)) (node (lf 120409073885339) (lf 663631) (lf 1695879) (lf 120409073885339)) (node (lf 29140078338083) (lf 15101288605) (lf 116560312827956) (lf 29140078338083))) (node (node (lf 1105927) (lf 11879686289) (lf 1957999) (lf 1105927)) (node (lf 46730922074131) (lf 125907840344261) (lf 3326251) (lf 46730922074131)) (node (lf 6375612447) (lf 123709085524113) (lf 12483493912) (lf 6375612447)) (node (lf 15369412773) (lf 140202833862815) (lf 15436562534) (lf 15369412773))) (node (node (lf 13490069641) (lf 99517749035156) (lf 2023651) (lf 13490069641)) (node (lf 117110136283283) (lf 44535120437257) (lf 3277151) (lf 117110136283283)) (node (lf 35736342732825) (lf 14564368581) (lf 10469531676) (lf 35736342732825)) (node (lf 1908913) (lf 15772459235) (lf 1597519) (lf 1908913))) (node (node (lf 9961593105864873607174) (lf 102816283967642) (lf 1148553160883421374) (lf 9961593105864873607174)) (node (lf 87421443301523) (lf 1925325) (lf 11543085063) (lf 87421443301523)) (node (lf 123705863938201) (lf 123709622509781) (lf 109962706092076) (lf 123705863938201)) (node (lf 95119232770189) (lf 60480119693382) (lf 123158724870216) (lf 95119232770189)))) (node (node (node (lf 2483101701) (lf 1369121227842879504) (lf 15638257865) (lf 125358687682646)) (node (lf 7674638256168252833928) (lf 1153027620231053472) (lf 3260687) (lf 7674638256168252833928)) (node (lf 981871590655615122) (lf 1712335) (lf 14362402902) (lf 981871590655615122)) (node (lf 55528894275589) (lf 15101173917) (lf 126455917625396) (lf 55528894275589))) (node (node (lf 581639) (lf 12953460881) (lf 17114718439) (lf 581639)) (node (lf 46731190542357) (lf 125907571875973) (lf 3244351) (lf 46731190542357)) (node (lf 12819112095) (lf 14430150867) (lf 109961363914776) (lf 12819112095)) (node (lf 125905692565637) (lf 9371954918371161129118) (lf 109964048269376) (lf 125905692565637))) (node (node (lf 95117487743109) (lf 311318) (lf 1859763) (lf 95117487743109)) (node (lf 117108257235077) (lf 114912455614661) (lf 3211631) (lf 117108257235077)) (node (lf 35736342700049) (lf 6308945990) (lf 13892812828) (lf 35736342700049)) (node (lf 102815948431523) (lf 15772442787) (lf 14362894422) (lf 102815948431523))) (node (node (lf 1302663) (lf 4362592287) (lf 141304291655872) (lf 1302663)) (node (lf 18143619768341) (lf 1925339) (lf 1523719) (lf 18143619768341)) (node (lf 123705863905425) (lf 123709622509721) (lf 117659287601196) (lf 123705863905425)) (node (lf 96768634421388) (lf 9076870068535266394310) (lf 14228774996) (lf 96768634421388))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 9076870067985174806694) (lf 15302516836)) (node (lf 2214731785) (lf 140200686117039) (lf 3252619) (lf 2214731785)) (node (lf 10268893321) (lf 5436448781) (lf 1597447) (lf 10268893321)) (node (lf 23092294615075) (lf 1008925627905540248) (lf 12483723316) (lf 23092294615075))) (node (node (lf 13221568645) (lf 1450159) (lf 16040943787) (lf 17047519332)) (node (lf 10403094675) (lf 1630403) (lf 3277077) (lf 10403094675)) (node (lf 10805813403) (lf 53331750395977) (lf 15435874311) (lf 10805813403)) (node (lf 99517413499043) (lf 123159531061404) (lf 13423296584) (lf 99517413499043))) (node (node (lf 1122313) (lf 12550824083) (lf 15638077617) (lf 1122313)) (node (lf 46732801187861) (lf 56630687899719) (lf 3195211) (lf 46732801187861)) (node (lf 14966841503) (lf 14698569875) (lf 125354526933016) (lf 14966841503)) (node (lf 10847144907794593103878) (lf 53332622835744) (lf 123158187999296) (lf 10847144907794593103878))) (node (node (lf 918820095555379332) (lf 1581209) (lf 16577781975) (lf 918820095555379332)) (node (lf 6641530511650192507012) (lf 8560262142083443769480) (lf 3252619) (lf 6641530511650192507012)) (node (lf 88521357631641) (lf 122610110881943) (lf 126454307012636) (lf 88521357631641)) (node (lf 129205167022243) (lf 57181383196708) (lf 15435874371) (lf 129205167022243)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 7047274569) (lf 2080975)) (node (lf 5436088337) (lf 1144019871287591070) (lf 3178761) (lf 5436088337)) (node (lf 155033153003538) (lf 13758931085) (lf 13422878792) (lf 155033153003538)) (node (lf 15235113123) (lf 1794203) (lf 109963242962996) (lf 15235113123))) (node (node (lf 13221666949) (lf 1450157) (lf 827437) (lf 13221666949)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 3178789) (lf 7748434236364146507923)) (node (lf 1302559) (lf 15101206733) (lf 85772107743256) (lf 1302559)) (node (lf 11611185285) (lf 1576312102153994270) (lf 14362820694) (lf 11611185285))) (node (node (lf 10268778629) (lf 3557064724) (lf 140753461969072) (lf 10268778629)) (node (lf 86321931657363) (lf 8486430125394151096454) (lf 3178833) (lf 86321931657363)) (node (lf 35736342749209) (lf 5704810516) (lf 98966515908636) (lf 35736342749209)) (node (lf 1035923583015338118) (lf 141302345490593) (lf 13422362691) (lf 1035923583015338118))) (node (node (lf 385031) (lf 104466155454634) (lf 1153061708850118846) (lf 385031)) (node (lf 2080579607) (lf 1695949) (lf 10201653272) (lf 2080579607)) (node (lf 123708011454623) (lf 9076770979996205891734) (lf 105564659515436) (lf 123708011454623)) (node (lf 26941055082509) (lf 125909249589412) (lf 13422420040) (lf 26941055082509)))) (node (node (node (lf 1597603) (lf 1450033) (lf 15638257893) (lf 126458065109076)) (node (lf 14026940553) (lf 4362584096) (lf 3162383) (lf 14026940553)) (node (lf 102815008776339) (lf 647239) (lf 14227767303) (lf 102815008776339)) (node (lf 55528894275619) (lf 14698586269) (lf 117659824472116) (lf 55528894275619))) (node (node (lf 73735) (lf 12953460881) (lf 201218077605934) (lf 73735)) (node (lf 29139004465171) (lf 112713432342661) (lf 3178801) (lf 29139004465171)) (node (lf 4228112407) (lf 14027399313) (lf 105563317338136) (lf 4228112407)) (node (lf 15369281669) (lf 140202699612375) (lf 2080954) (lf 15369281669))) (node (node (lf 13490135177) (lf 4228177943) (lf 2023635) (lf 13490135177)) (node (lf 86321931657349) (lf 468418346611163204) (lf 3318163) (lf 86321931657349)) (node (lf 53328528777241) (lf 14295802005) (lf 13087506460) (lf 53328528777241)) (node (lf 1044931881714614408) (lf 15369789603) (lf 14227767363) (lf 1044931881714614408))) (node (node (lf 1187975) (lf 855786745484361882) (lf 17249067233) (lf 1187975)) (node (lf 118207768879251) (lf 1794255) (lf 11543830572) (lf 118207768879251)) (node (lf 106113677893777) (lf 119311441764553) (lf 11543371820) (lf 106113677893777)) (node (lf 792728653582860428) (lf 60480119693350) (lf 125357748158536) (lf 792728653582860428)))) (node (node (node (lf 4630585349) (lf 11879702701) (lf 15638241481) (lf 125359358771296)) (node (lf 1204243) (lf 1597507) (lf 3293455) (lf 1204243)) (node (lf 1286173) (lf 1695943) (lf 15033171975) (lf 1286173)) (node (lf 10773348923200854310916) (lf 14295867549) (lf 17047126068) (lf 10773348923200854310916))) (node (node (lf 1122439) (lf 12550840499) (lf 17114718383) (lf 1122439)) (node (lf 29138736029701) (lf 125908377247941) (lf 3277119) (lf 29138736029701)) (node (lf 14966595743) (lf 14698586323) (lf 10201194520) (lf 14966595743)) (node (lf 125906229436549) (lf 1843297) (lf 12885549120) (lf 125906229436549))) (node (node (lf 95118293082253) (lf 4161060886) (lf 1728691) (lf 95118293082253)) (node (lf 117110136316053) (lf 114912455614601) (lf 3244399) (lf 117110136316053)) (node (lf 53328528744465) (lf 6308945942) (lf 116558702215196) (lf 53328528744465)) (node (lf 129204227498147) (lf 8634112179769926238370) (lf 15033172035) (lf 129204227498147))) (node (node (lf 1433735) (lf 1432179870104141854) (lf 3162371) (lf 1433735)) (node (lf 18143619768329) (lf 1053962173398220994) (lf 1523847) (lf 18143619768329)) (node (lf 123708011454617) (lf 123709622493385) (lf 123156845821996) (lf 123708011454617)) (node (lf 3288719399) (lf 9076870068535266394278) (lf 14362001487) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 1908841) (lf 15435874383)) (node (lf 3288473609) (lf 140200686117023) (lf 3285391) (lf 3288473609)) (node (lf 14563877001) (lf 630853) (lf 1105987) (lf 14563877001)) (node (lf 11476967587) (lf 1008925627771322520) (lf 105565196386356) (lf 11476967587))) (node (node (lf 10000375941) (lf 12953460911) (lf 15772442795) (lf 17047535718)) (node (lf 14161191059) (lf 1728707) (lf 3195163) (lf 14161191059)) (node (lf 10537361557) (lf 53331750363153) (lf 15436144742) (lf 10537361557)) (node (lf 125905692565667) (lf 1826911) (lf 1523791) (lf 125905692565667))) (node (node (lf 40133852274697) (lf 1482805) (lf 140753462165712) (lf 40133852274697)) (node (lf 46732801122309) (lf 98531217821735768159698950) (lf 3244363) (lf 46732801122309)) (node (lf 8191210140627843104918) (lf 1744981) (lf 126454038577176) (lf 8191210140627843104918)) (node (lf 11745419427) (lf 6510215200) (lf 125357211287616) (lf 11745419427))) (node (node (lf 139271) (lf 12886376600) (lf 141304358887647) (lf 139271)) (node (lf 7822230218758660702340) (lf 8560262142083443753096) (lf 3187075) (lf 7822230218758660702340)) (node (lf 106113677910173) (lf 9076798002144061571270) (lf 17046929436) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 127558718603460) (lf 15436636262) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 7047258185) (lf 117661971955796)) (node (lf 5436219409) (lf 1581121) (lf 3227913) (lf 5436219409)) (node (lf 102815008792731) (lf 1679501) (lf 1695751) (lf 102815008792731)) (node (lf 8338730055520019054755) (lf 14967070875) (lf 12080242740) (lf 8338730055520019054755))) (node (node (lf 13221798021) (lf 106114751766673) (lf 630829) (lf 13221798021)) (node (lf 1220629) (lf 55530236715013) (lf 3195173) (lf 1220629)) (node (lf 2214846487) (lf 14027432081) (lf 94568200896536) (lf 2214846487)) (node (lf 15369347237) (lf 140202833862875) (lf 15033909344) (lf 15369347237))) (node (node (lf 13490004101) (lf 3557064724) (lf 1153052362061512880) (lf 13490004101)) (node (lf 117108257235091) (lf 8486466157489704943750) (lf 3342673) (lf 117108257235091)) (node (lf 53328528793625) (lf 5704810516) (lf 12483526684) (lf 53328528793625)) (node (lf 1368201) (lf 9445746397715736690848) (lf 13423370312) (lf 1368201))) (node (node (lf 647199) (lf 104466155454618) (lf 1153061708849987774) (lf 647199)) (node (lf 5838675991) (lf 1679555) (lf 10469212167) (lf 5838675991)) (node (lf 88521223381137) (lf 9076798002144061472918) (lf 11543273516) (lf 88521223381137)) (node (lf 3288703013) (lf 127558718357668) (lf 13893173320) (lf 3288703013)))) (node (node (node (lf 873787397950718084) (lf 35737416622125) (lf 15638257865) (lf 17047388244)) (node (lf 11879587985) (lf 4362469408) (lf 3211535) (lf 11879587985)) (node (lf 120409073901723) (lf 778319) (lf 14228185172) (lf 120409073901723)) (node (lf 29140078338053) (lf 15101239501) (lf 123157382692916) (lf 29140078338053))) (node (node (lf 188423) (lf 1581233) (lf 16040943847) (lf 188423)) (node (lf 46732801122323) (lf 125908377215173) (lf 3326257) (lf 46732801122323)) (node (lf 6375596055) (lf 15101206673) (lf 10201096216) (lf 6375596055)) (node (lf 99517413499013) (lf 140202699579551) (lf 12885450816) (lf 99517413499013))) (node (node (lf 7379382255801213173892) (lf 507942) (lf 2023603) (lf 7379382255801213173892)) (node (lf 99516339658901) (lf 468414498119122952) (lf 3342687) (lf 99516339658901)) (node (lf 35736342732817) (lf 972894631594852500) (lf 109961632350236) (lf 35736342732817)) (node (lf 163830319906859) (lf 15772475619) (lf 14228676692) (lf 163830319906859))) (node (node (lf 1302673) (lf 1564735) (lf 17249067201) (lf 1302673)) (node (lf 711652314142883974) (lf 1794243) (lf 12080021511) (lf 711652314142883974)) (node (lf 123705863938193) (lf 119311441764505) (lf 13892943916) (lf 123705863938193)) (node (lf 96768634470564) (lf 57181517430822) (lf 17047289928) (lf 96768634470564)))) (node (node (node (lf 2483200005) (lf 106114751783085) (lf 1908965) (lf 126458870415456)) (node (lf 1543675923) (lf 565315) (lf 3326223) (lf 1543675923)) (node (lf 17594132414484) (lf 1827023) (lf 15033491552) (lf 17594132414484)) (node (lf 11611185315) (lf 123159933780172) (lf 12886425664) (lf 11611185315))) (node (node (lf 1237127) (lf 12148170915) (lf 140203773485287) (lf 1237127)) (node (lf 46730922074117) (lf 125908377182341) (lf 3350935) (lf 46730922074117)) (node (lf 10671579287) (lf 14295916691) (lf 116558433779736) (lf 10671579287)) (node (lf 1368103) (lf 6510329936) (lf 13893107776) (lf 1368103))) (node (node (lf 112711552868493) (lf 1581237) (lf 135255098540210) (lf 112711552868493)) (node (lf 99516339626117) (lf 8560262142083443769540) (lf 3285391) (lf 99516339626117)) (node (lf 53330676293657) (lf 5839044630) (lf 117658213859356) (lf 53330676293657)) (node (lf 129205167038635) (lf 1876069) (lf 15033983072) (lf 129205167038635))) (node (node (lf 1433759) (lf 106115691405487) (lf 3187075) (lf 1433759)) (node (lf 17593863946260) (lf 1679437) (lf 12885426183) (lf 17593863946260)) (node (lf 123708011454609) (lf 123709622493337) (lf 125355869110316) (lf 123708011454609)) (node (lf 4228259887) (lf 8781695141208057757862) (lf 15033172047) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a607883a906b9 0x5a315c0ef06bd 0x61c0f382f985f2 0x5dc0b480808c5b) (w 0x5de13481f882d3 0x12d2317c1ab03f5 0x1cc10d849509ce 0x18ce11684488c63)) (q (w 0x122204ac09503a9 0x113a244c0030916 0x120a31ac3370472 0x125a241c003090a) (w 0xc039848109d2 0x6260c483dc890b 0x117a31bc1590529 0x1740fd4345868a))) (q (q (w 0x18ee0af82948c73 0x7ec0fc818703d1 0x18f60dc83e883d3 0x20231fc39305f9) (w 0xa6a320c16d02fe 0x62c0e646438462 0x191e0cc82488c8b 0x922324c05d0135)) (q (w 0x122c24f464b8322 0x384129448b80e6 0x1254273848c893f 0x402246c0730096) (w 0x5ec040464d808a 0x194619d83668c9f 0x114231fc39b0c7d 0x194e11981fb0126)))) (q (q (q (w 0x3da32ac33b06d5 0xdb2054c13f0152 0x13a4262413f8676 0x195e03982eb092e) (w 0x166232cc1430235 0x13f400b465b883a 0xcfc05644fd8b46 0x197e06780168cbb)) (q (w 0x198628b85fb0101 0x5a331c40907c9 0x6ac2bf45d78bae 0x6bc21081d48ccb) (w 0x8b411b856c8ccf 0x129e27484a68cd3 0xd5a335c46306d5 0x197e22c83d50cbe))) (q (q (w 0x2020bec17d0211 0x4ec04042238446 0xa04040413b8412 0xa8c15282e28413) (w 0xadc1f5466d802e 0xb24232836c8cdf 0x19ce00d824e8ce3 0x5a33ac3d107cd)) (q (w 0x7da33bc2450486 0xa1c040467983b6 0x874040467b850a 0x82613f8208843b) (w 0x9ca33ec1730211 0x43c040467f83b6 0xec4231846e8d03 0x93e00c824e8d07))))) (q (q (q (q (w 0x1a16144828b0101 0xfa2262c4c505d5 0xadc1f3468787aa 0x1a060ec86808d13) (w 0x113a345c3830cf9 0x92a346c43d044a 0x22416a468f8182 0x130c175469185ae)) (q (w 0xcdc1e7447f88fe 0x88e11d82228d27 0xd5a34ac42308a1 0xf4c1f3469781b6) (w 0x89611280808d33 0x1a6e0da82bf07d5 0xf4415b841307d5 0x11f427384a08d3b))) (q (q (w 0x12f2250c0030196 0x46a34fc49b09be 0x29605286a1871a 0x1a8e01b803904b5) (w 0x119416484130801 0x5ac327440187a2 0x1a9615d83ea8c9f 0x1322353c06303f5)) (q (w 0xd32243c2eb090e 0x10541f4434d8182 0x13260a98294882b 0x94a263c4c705d5) (w 0x56414b46a98372 0x1ab619584508d57 0x1ca357c0f50159 0x3bc07f4497892e)))) (q (q (q (w 0x1ace0aa83c68d63 0x1ad6117821f0101 0x96235bc2c507ed 0x3ac24246b981de) (w 0x30408146bb81da 0x1afe05c824a8d7b 0xbaa360c23d04a5 0x31412544cb8996)) (q (w 0x11841ec845e8d87 0x118421d83fa8d8b 0x123e272848e8d8f 0x1b26273847d0005) (w 0x7d2365c1db031d 0x79a366c19f03b6 0xf4c22146cf884a 0xf4436346d187a2))) (q (q (w 0xe9417883a08d8f 0xe9620e83e68743 0x11060e5844107f9 0x1b4e17782f7073d) (w 0x151236ac6470b8d 0x1a3c36a82650c8e 0xc8418d844e8dab 0x64415583ee8daf)) (q (w 0x1b5420f82490692 0x1b661e983e88dab 0xb141af46db883e 0x19ec1d984708dbb) (w 0xe241b346df8446 0x107c1f7438b8716 0xfbc15583488dc3 0xf8c12446e3835e)))))) (q (q (q (q (q (w 0x1b8c2e346e58692 0x108c36a856d0dca 0x1b9e02282e48dc7 0x190433d843d08e1) (w 0x11321e4c3c902fe 0x14c04d46418872 0x8c421186d68dd3 0x1bae0a4829a8daf)) (q (w 0x10e434a823b0dbd 0x15dc27a85710c7e 0x1a2c27646df8662 0x1a2e01f803d09e2) (w 0x168e2d1863f0a9d 0x168c31fc2830535 0x314060868b0792 0xcc41188641015e))) (q (q (w 0x11e436b824b08f2 0x1b7c361854a8daf 0x1b5e2c184790dae 0x11e411883310d29) (w 0x17409546d78dae 0x192619a86488dbf 0xbb617682f5073d 0x19da17ac38d04dd)) (q (w 0xe3417a812b00c2 0x4ac34081f885eb 0xe8417a839f061e 0x75233bc2ed0da6) (w 0x95c12681bf0322 0x9dc10485330182 0x8c40ba86488d03 0x3040c8824c8c93)))) (q (q (q (w 0x1bb602084ed03aa 0x1a0611884230d02 0x9c2377c0af0695 0x4940b3808103b2) (w 0x19de1d082ed0cee 0x19dc378c68f0a65 0x11b2379c3470dde 0x1bb437946f58876)) (q (w 0xe8432482310846 0xe843248681068e 0x1b5c132834705da 0x1a06347852e8c93) (w 0x99434080530c91 0x82433d85b48ddb 0xf41a382ed0dda 0x1b5c13286810c92))) (q (q (w 0x14c11886f28ddb 0x1a04324803d0dda 0x126a324c6d704ca 0x1a7c039449b89be) (w 0x5dc0f444df84fa 0x4ac1c6839f05e6 0x5d4117805d0dde 0x7a61a383a100f2)) (q (w 0xdba257c4e9095d 0x1b8a1b4c36908aa 0x171a1b7c6d50c92 0x4aa324c41f0dca) (w 0x6bc1f7469f82ee 0xaac15685c70daf 0x12aa324c6490692 0x16ea255c49509ce))))) (q (q (q (q (w 0x8221b7c36f0c92 0x7a61a382ed03d2 0x5a176c26506dd 0x44436686a7035a) (w 0x17417a812b073e 0x1b4c0f4867702ea 0x7a61a383a10dde 0x7a417ac68f09d9)) (q (w 0xdbc114836f05da 0xe86255807283d3 0x7a60f482ed0de1 0x1b54255c2650ad9) (w 0x90c367846c8c93 0x43c138826f08ae 0xa0c11384770446 0x19263248680844f))) (q (q (w 0xd220f4c6d503d2 0xc6c2264677855a 0x1a7c02e82090642 0x5e423c82310536) (w 0xbd637882f50dde 0x1b0c340c68f0a59 0xbb40f4836f05ea 0xbb620f845083d3)) (q (w 0x192217ac2270c7d 0x11b20f4c6d503d2 0x77c136436f8872 0x1a7e18781f88c93) (w 0x872369c1db04d9 0x1364218421d8466 0xbae17584c309ce 0x67423e84e70959)))) (q (q (q (w 0x25c09d44318006 0x4ee15682d4812f 0xa23ec3a708e5 0x3bc2d640038902) (w 0x130e23b863e8903 0xd7224dc49b00e5 0x10342d244d981de 0xfc054463f8b66)) (q (w 0x29609380a48153 0xb32093c20f0d9d 0xc8422142cd854a 0xb2e15282ca8887) (w 0xee2167c2a5059d 0xaa41ee43b9863e 0x626154818887bb 0x7321ddc31f0775))) (q (q (w 0x82c32241cd8082 0x3de01f80f68c8b 0x15a19cc31b0671 0xa8c1604057807a) (w 0x1b3e19086d08583 0x122163c03b058d 0xd40254049806a 0xeae18b83aa8097)) (q (w 0xca21d6c3170759 0xc6421a43298626 0x71601c81c4886b 0x11022d1c5a90b45) (w 0x8c4261444188c2 0x123601a848c8987 0xf2232fc2a90cbd 0x8c411343c988f2))))))) (q (q (q (q (q (q (w 0x1aee01b86ba844f 0x1ca17ac4c305e9 0x125403944998932 0x1ce24e8072892b) (w 0x128a24ac4e70929 0x13a4001449d89d2 0x128e27484c48007 0x1ca258c4e50961)) (q (w 0x12fc248407389aa 0x12ce25f84b28923 0x5a25bc4bf096d 0xa8c00b42a98552) (w 0xbbe17780168547 0x5a153c2a7002d 0xa9400b429d853a 0xbde17b8016854b))) (q (q (w 0x5a25fc505002d 0x173c00b44c38ba6 0x13562b88016898b 0x5a272c5eb002d) (w 0x155400b44e78bc6 0x14162f3801689d3 0x5a2aac5db002d 0x16e400b45718b16)) (q (w 0x14e629c80168b17 0xbf200bc5df002d 0x2c17e40138026 0x5600a82fc8017) (w 0xb1a17ec50905f9 0xb32163c3150542 0xc7416542cd863a 0xb3e18e82ce8597)))) (q (q (q (w 0xa7218ec0410c89 0x10c152429d8a0e 0x12fe01984be854b 0xbf2261c5110985) (w 0x143426242fd8a26 0x135627a84d4898b 0x139a272c52b09c9 0x13c427444e78a46)) (q (w 0x13c6293850489d3 0x175a27ac51b0aa9 0x13e42b845058a2e 0x144e280858a8a13) (w 0x5a28bc4ed0a71 0x11dc17a40178a3e 0x77c009851285eb 0x77c00585bf03b6))) (q (q (w 0x10ac0ce45398b7e 0x1b2424184ad098e 0x15560148064895b 0xbda2b8c0130a09) (w 0x114c201458b8232 0x91413943ff87fe 0x9ca201c2f70b16 0xe3420185b98486)) (q (w 0x20408782708807 0x91432e45cf8412 0x175e22b826e8ba7 0x87e10f822f0b9d) (w 0x1aba2e7c58b04dd 0x90c17b45db819e 0xf4c22f45df848a 0x91432480128bc7))))) (q (q (q (q (w 0x10fc1eb84288bcf 0x3a40e781088bd7 0x11420e7c1bf04b6 0x1212322c33708ea) (w 0x19262ee85ff0a3a 0xfea32ec05d03e9 0x11ba357c461087e 0x542b846c9874e)) (q (w 0x5400984e88ae3 0x5400984fc8da3 0x4c00a84d48dab 0x4c00585128dc7) (w 0x2c28446e5802a 0x1b8a376c0150026 0x2c36a46e38016 0x1bbe05d834a8dab))) (q (q (w 0x1bc60af81530ac1 0x13322c8c5910dd9 0x1b4223fc32908fe 0x16fc37244cd8016) (w 0x15c600585708da3 0x1b96159841307cd 0xf121d2c2b30749 0x117a376c313062e)) (q (w 0xd3a379c2a70552 0xd408046f78602 0x4d407f46f9806e 0x1bf60af82968df7) (w 0xa522b8c5fb0ae1 0x18401845fb829a 0x1bfe1ea83ec8063 0x117a380c15b0931)))) (q (q (q (w 0x148432b47038682 0xd22382c6030bc2 0xc5c1df4707853e 0x37c00b47098626) (w 0x1892385c56101a2 0xa5a386c61d08ea 0x177432b470f82b6 0x17a432b47118a3a)) (q (w 0x154c32b47138a52 0x10e4235471589de 0x37c06885048e2f 0x8be11786388e33) (w 0x111a388c5ff0e21 0x34412942db85b6 0x10ec1b184708e37 0x11641ab471d8d8e))) (q (q (w 0x1c861d886508e3f 0x1c8e15b871f07d5 0x1132392c0dd0d81 0x112a393c233065e) (w 0x8e411247298646 0x62e0c581e6844b 0x8e6122811104dd 0x932369c2430da5)) (q (w 0x82c0c5472b8336 0x9ec0a882948317 0x1cb61c083568417 0xfca397c15501fd) (w 0xae434b4731858a 0x1cce1eb845e8573 0x11b2051c0a301ed 0x1cd6230843b08ea)))))) (q (q (q (q (q (w 0xf0239bc3a70ca1 0x2c4125473982aa 0x1cf624b80030e77 0xa5a39fc3a90cad) (w 0x58432b474182c2 0xa4c14b820b04f2 0xf441ea81cc8e87 0xc0618086568e8b)) (q (w 0x1b723a3c0ef0201 0x90427e474981de 0x13441d5474b847e 0x120624081008e9b) (w 0x12d432b842f0435 0x12d613c827b092a 0x1184235814508d9 0x10bc3a1474f8876))) (q (q (w 0xec423a846a8ea3 0x1b1e20886c68ea7 0xfa23aac25f0b09 0x2023abc3d1035e) (w 0x8b4353475982ce 0x10dc1eb83fc8d4f 0x1d660ba87588eb7 0x120a3aec1990435)) (q (w 0x2d4125475f832a 0x1d8e05a84ac8ec3 0x65427d85a10b4e 0x1d9612581990336) (w 0xfd23b3c1fd04ad 0x922100c20103fa 0x4e424c47658eca 0x7fc1e383c1011e)))) (q (q (q (w 0x1dae04783c68ed3 0x1d8a3b6c43b08e5 0x1d8e12581950336 0x1dbe009800b01c9) (w 0xdc41b3837b01ed 0xa9427a83b108c6 0xbf40098015054e 0x1c0e231870281ef)) (q (w 0x9ba266c55b0999 0x2e429f455b847a 0xebc2374771818a 0x1dd612085128ee7) (w 0x1dde142843d08d9 0xb8a106c20d03cd 0x12dc26547798592 0x1df60c984828ef7))) (q (q (w 0xf4c1ce83950015 0xb4160477f8d36 0x102e20586b6805b 0x1e061938161078d) (w 0x1e0e1ec81c907f9 0x1a62165c0430595 0xfa23c2c2b70842 0x834139478788a6)) (q (w 0x4400382fb0b9e 0x79a106c119048a 0x173e13f8273030e 0x9bc04d81250235) (w 0x16c003802303e2 0x5400984e4800f 0x135c1d540238c1a 0x66c1f2405b8916))))) (q (q (q (q (w 0xe5c00a42af855e 0x8b422543e58722 0x1cbe077872e89af 0x9ca3c4c2b706ad) (w 0x2c011478b83be 0x10c16640238c1a 0xb3e02182ce859b 0x1d2a2aac30d0aa9)) (q (w 0x16a436a474b847a 0x1b562bb86e28b53 0x1c62357c3d70d5d 0xd0c2ed46e381c2) (w 0x1b961e886e48bb7 0x105238cc2410e35 0x118c3a9441587a2 0x1d4e23b87768e37))) (q (q (w 0x1c5237ac4610de9 0x182c38947158ab2 0x1c76208871c8e27 0x1cfa3abc4110ead) (w 0x1bb43b4473f862e 0x836006820c8ed3 0x1a2415b83810e3d 0x1dde38f83e68d13)) (q (w 0x10a23c6c45907cd 0x11223c7c1df086e 0x67c3654791887a 0x58a3c9c24307b2) (w 0x44c13741638742 0x1e56057824a8743 0x78e13f81e304d9 0x7ea039c07309c1)))) (q (q (q (w 0x10e423844e180c2 0x1e6611b829a8f2f 0x19fa3cdc27f04e1 0x10a233fc1130bbe) (w 0x16e40a0828d0426 0x54104868507b6 0x2433f806300ba 0x1b32146c1db001e)) (q (w 0x19fe087800f043a 0x1b4a366c1c90f25 0x7a42e0428d851a 0xa3433f85b88f27) (w 0x9dc149428d83b6 0x85c10c84968b73 0x86432b467f8946 0x1e7e04f825a8f3b))) (q (q (w 0x9e0d6802703f5 0x1832270c1ad09c1 0x16fc11b844d08ee 0x1d0a3d0c31b0642) (w 0x1e0421586570402 0x82c2e8850f0622 0x108c30286090bde 0x17be203841f0832)) (q (w 0x1e82302c1610915 0x8542dc45ef8bde 0xc8423a844d08e2 0xc7e306831b063e) (w 0x18022dcc1b90d81 0xc7e3d085ef063e 0x40a2f7c2770c75 0x1d02304c0bd0ce6)))))))) (q (q (q (q (q (q (q (w 0x6ac36046738432 0x135a052c0a50e83 0x135e18f831b0642 0x174428783110ea1) (w 0xc462bb8601042a 0x135c18882370b7d 0xc8418d831f0896 0xc4423a860c8623)) (q (w 0xc8418d831f088e 0xc6e2e7826e8623 0x121218fc18304b5 0xb141ad43218306) (w 0x2c405e8488890b 0x143e1eb878e89af 0x1b122bbc1950959 0xad43bc45bf8486))) (q (q (w 0xc440b442b5809e 0x206188808082d3 0x193a104c3110411 0xc4411145cf8622) (w 0x876188821c8447 0xf2217ac31105e9 0xc4411343c98622 0x1746188867a844f)) (q (w 0x25a300c3110d09 0xc4400a40978622 0x87e188821e802b 0x179a306c3110d69) (w 0xc4400945e78622 0x2e188800a8027 0x1d62112c3110449 0xc443bf464f8622)))) (q (q (q (w 0x3de18880f68cf7 0xf92342c3110edd 0xc4414643e58622 0xc4631583ac851b) (w 0xff235ac245002d 0x10f404043fd8876 0xfc021836c8d8b 0x131600a84c48eb3)) (q (w 0x1dbe21d8417088d 0xfba3bcc43b0e35 0x2c278477f857a 0xa8a3c7c013002a) (w 0xaf417e8013002a 0x5400b47a1857e 0xf3a3d1c0130016 0x1a141ab47a586f2))) (q (q (w 0x4c15286508d0b 0xe5c1b983e50016 0x1e9e3d083ea87cb 0xf5e21f83d70809) (w 0x1e821f2c39107c9 0x26422444058bc6 0x2c07b4099888e 0x1ea61ca87a081ef)) (q (w 0x139a2f5c1df0bd5 0x1eae0058013002a 0xc23d6c0130a2d 0x9dc14a403181aa) (w 0x1ec61da846a8f5f 0xfb2319c4190c65 0x11ca3d9c2bf0376 0xedc04047b5876a))))) (q (q (q (q (w 0x1a5e15f86968f6f 0x1eb23dcc32305a9 0x11ba3d6c00b002a 0x1a4402447b78f6e) (w 0x123e247804985ae 0x1bca056c1110159 0x14623ddc0d301c6 0x1ef601b803b06be)) (q (w 0x55e0a581570931 0x202050c10b0141 0x42e00681110dbe 0x155a3dfc219052d) (w 0x2140b147c1858a 0x5960b2812a810b 0xb5a3e1c21d03f5 0x6c400b47c5858a))) (q (q (w 0x60c1fb47c78342 0x1f2e04f835e8f93 0xf1226dc4db0869 0x107434447cd811e) (w 0xadc20e82de8d13 0x596087816485bf 0xb8a3e7c2c50be1 0x154171c2b70842)) (q (w 0xc60dd80308fa3 0x1f32056c3430159 0x2340b141bb8116 0x58e12280ac811b) (w 0x2b612280f50159 0x97601b803904b9 0x2b2302c1510c09 0x6dc12940ad819a)))) (q (q (q (w 0x6960d286788f9b 0x914088878b0025 0xd1612283448cf3 0xd2a08dc1410235) (w 0x46c1394141816e 0x100c1cf411b84da 0x100e095806303e6 0x125a3e9c1930491)) (q (w 0x1e1a339c0030ce6 0x98c2c947d5835e 0x60e0c181c48faf 0x1623ecc40907e5) (w 0x484061830503da 0x12a4249810d023e 0x23c124849b092a 0x98c2cb4059878e))) (q (q (w 0x22c0fe8320821b 0x47e149829504ae 0x197a090c1930ce5 0x98c2ce41ed81b6) (w 0xa443b58496860b 0xc86251874304f2 0x82c0638307023e 0x50412582490692)) (q (w 0x172c30585e90a52 0x124e3108617060a 0x47a24ac1ef0ea1 0x47e00f8259013e) (w 0x139402682bf0061 0xa5a018c28d0472 0x159c0ac876100b2 0x47c13b82790062)))))) (q (q (q (q (q (w 0x9242da84950b06 0x17a4294824b0416 0x1e743a140318c16 0xc431044958416) (w 0x47c21583208063 0x14a4125820b0492 0x1894310860b0bd2 0xc1424985cb0062)) (q (w 0x82c33f87428063 0x17541a68536860b 0xcbc2254321853e 0x12c24884ce869b) (w 0x22437b82d30652 0x12e1a783c70206 0xfd2169c4330895 0xc1c17543298406))) (q (q (w 0x177c137449387c6 0x83c22144a98226 0x40c00e804a899f 0x116c31e401d869e) (w 0xa416045df8d52 0x6a60d486868ce7 0xa5237bc15b092d 0x6c426a47518de2)) (q (w 0xfca3cec1ab0342 0xe6c33c47db8542 0x53438047dd8726 0x1f7e134812a8e03) (w 0x13123f0c1b70d81 0x1bda262c0130016 0xd404246f7829a 0x21623083d6806b)))) (q (q (q (w 0x1ed21ebc4630f61 0xe0415c47b188c6 0xad620d82b48573 0x1a046c3130119) (w 0x7fc02c400780ee 0x1e178800680b3 0x13c2090c1970241 0x5437942f18472)) (q (w 0xe41fb441b8016 0x10242fa40398076 0x34c28b46f3881a 0xe5433c47b581c6) (w 0xbc15147e3873a 0x19bc0f68722805f 0x1f9615b842103db 0x16e614686e30b71))) (q (q (w 0x1f9e07180d3002d 0x197602e87df0cb9 0x127a3efc42f0995 0x19e4278449f847a) (w 0x1eea3f4c581051a 0xfac391845307aa 0x1c8e15b84210366 0x9640e181c10d75)) (q (w 0x1428b46bb84ae 0x1b0c2c647eb801a 0xace15983ee8fdb 0x13c23e9c7d30905) (w 0xc3433947ef851a 0x1840db87c2861b 0x21c3184673800a 0x1fce0d082528fe3))))) (q (q (q (q (w 0x94a0c7c1c7031d 0x140c3bd41c78356 0x61210dc6310436 0x9541a482eb07c6) (w 0x132c259848903ae 0xc1c03380bf0166 0x21c08083490e0e 0x1be431840b3852e)) (q (w 0x1a0a059c0b3052e 0x15f42bd80bf88ea 0xac41a441858b06 0x1c34341861c83af) (w 0x614354861b0c4a 0x9ec05942b1847a 0x1c1c18384868167 0x1fc408144878692))) (q (q (w 0x2cc14b86f90207 0x195a059c0b30df6 0x7fc14b448983ae 0x2fc2ec40b38166) (w 0x1c1c183867e8967 0x140e13d86f90692 0x12ce2ee84b30bd1 0x2ce14b85030165)) (q (w 0xd7c26882a10945 0x9ec26c80ef0756 0xe841cd80228a07 0x18842c1856703be) (w 0x1dee1cd80f68df7 0x118c1d88473084a 0x176428c86568fe3 0x9b408787f08feb)))) (q (q (q (w 0x1c4c3fa83a104de 0x9e421787110e2a 0x5340a9823d04ee 0x1c4e059815f02b6) (w 0x1fc637880bf0abd 0x57c389842f0a05 0x122415845038166 0x1dec2ee851d0e16)) (q (w 0xe8413681df0da6 0x1fc411e826f021e 0x57c0ad814d030a 0x1ef402d42b182a6) (w 0x9e4158835909b2 0x57c0ad814d04ee 0x9b437d85030166 0x2cc0a9815f0a06))) (q (q (w 0x1f3202dc23d04ee 0x6ac38c40b381be 0xac614680b309ca 0x17f21d0c38f0cb1) (w 0xc5418b835b017e 0x57c37645038c16 0x9dc28186598bfe 0x894374405b80b6)) (q (w 0x1bee13b80be8dd3 0x11c42d1c4390b45 0x1bbc26c83a708ea 0x1bec02d82770b5a) (w 0x19fc387865689b3 0xd2404783008df7 0xc060af83c70dfa 0x16842d7827904f6))))))) (q (q (q (q (q (q (w 0x136402d84fb0b4e 0x11b41d986c489b3 0x17f227dc47508de 0x16d2387c31506b6) (w 0x1fd202dc05b09b2 0x121c26944d98bfa 0x1654077835d0756 0x1a3c2c784750d06)) (q (w 0xef402d827704f6 0x162418085968e27 0x9ec347858f09ee 0xc0602d871304f2) (w 0x1142387c3170e1d 0xee2119c32f0466 0x1672197c143071e 0xc0402d87138d1e))) (q (q (w 0x14740af86f880b7 0xbf4009841a8603 0x1c66043848c8837 0x1bea3bdc42f0cfd) (w 0x12cc21787110a06 0x57c12e8185042e 0xa54149814d02b6 0x2fc00b418580b6)) (q (w 0x2cc27a829502be 0x8e402d81850da6 0x2fc3784185847a 0x61402d855f052a) (w 0x61621c80f6817f 0x106a259c3930736 0xe4c23584390736 0x8f423183b10a07)))) (q (q (q (w 0x2cc3ee84f48df7 0x17643bd857b051a 0x97411e86fb0bfa 0x16c1498295029a) (w 0x1c2c0bb84028df7 0xa34059805d0c72 0x1dec30084038afa 0x1bec32c85dd0a3e)) (q (w 0x52412e823d068e 0x85414a815f029a 0x18ba37dc05b0526 0x2440ea430f861e) (w 0x7ec20f802700ca 0x1c0c1ee86a90372 0x10e40e6830f01ee 0xec4235823d0ef2))) (q (q (w 0x1dec2a581a508c6 0x157c2a985590de2 0xa4c0a682150df6 0xa2c02d825d052a) (w 0x16c31d40278512 0x8543bd840280cb 0xa541498149029a 0x1942ee851f0c02)) (q (w 0x16c1a383010cb2 0x16c23a8751047a 0x11aa013c0bf004e 0x11d423183b10b46) (w 0x2462d680650b5e 0x16c35c4027804e 0x10742234027804e 0x3de02d8294817f))))) (q (q (q (q (w 0x1a0c38d828b0309 0x2441ac84750726 0x1652048c3590736 0x1a3c2a641858d1e) (w 0x1ae40c240918122 0x165a048c05b0122 0x9c04880650d1e 0xcc41d887a4804f)) (q (w 0x54c07b406588ea 0x1a52013c0270123 0xac42c14185866a 0x53411e82930ef6) (w 0x14a402d80f70b6a 0x2442b385e90c16 0x9e0138713004e 0x16e1a083b506d5))) (q (q (w 0x2040b4822b0cb9 0xe6c1c982fc8123 0x5a61a6808081ef 0x13920d4c1d30351) (w 0x1d7a0e9c0df01a2 0x65c39e419b8336 0xdcc390422b8492 0x9240c9822a8563)) (q (w 0xc060d9849e8457 0xc3e12580b10fa5 0xd361ce83950f45 0x11421b5c42d0c25) (w 0xadc1f744038612 0x2422acc423035e 0x1ea41ab4091835a 0x117422c86ca8b47)))) (q (q (q (w 0x12cc264855c8c5f 0x1a0c38d82770516 0x18ea259c359004e 0x57c14b8219096a) (w 0x1cd436e86148cb3 0x9dc13d80190e32 0xa5407f8101042e 0x183c07785f9052e)) (q (w 0xe9c281465d804e 0xfa2281c60f06ba 0x114c1b581b3083e 0x15e411e86110a06) (w 0x3bc32e81530aba 0x18442bc84b30c1e 0x196401385ab004e 0x15e42ea85150bf2))) (q (q (w 0x12cc2d5436b804e 0x1c0432e44b3804e 0x2f418786b904f2 0x1844259860f0496) (w 0x17e41b586590b26 0x9c2bc85d50a2a 0x196423a861086d7 0x15e42ea85150bf2)) (q (w 0xf921b5c36b004e 0xf961d884630e2e 0x1e1c1f787730f41 0x1c140d9841f0db2) (w 0x9e413d842d085e 0x12ce3d787bf052a 0xa4a281c42f0e29 0x140c32ec279042e)))))) (q (q (q (q (q (w 0x134c1d5835c8a07 0xe6428143ab8936 0x12cc0a9814d02b6 0x9e413d8630829b) (w 0x40414b8295010e 0x54c1cc854a8967 0x15d42bd80ef0966 0xdac1f2814d09e6)) (q (w 0xa5413d822a829b 0xf9614b8219042e 0xd82281c2a106bd 0xeae1d58315062e) (w 0xc3c341c1970491 0x1aa607c8266861f 0x5360a686cb851e 0xc042d1871d0c7d))) (q (q (w 0x101c19d81b30db2 0x169c32c45a381c2 0x127a2d3c5af0b42 0x8f422f85a30312) (w 0x11b421c843b0676 0x10141f7418988c6 0x6341d082748b47 0x6cc2d1463f8022)) (q (w 0x101c0c4863f07ba 0xed421d833b08be 0x118c236843908de 0x181c32c4189847a) (w 0x6221eec61f0bca 0xed420d84070d5a 0x118c236843908de 0xc5433f4189847a)))) (q (q (q (w 0xf740c487db07e6 0x10e41da841b05fe 0x11b423784330876 0x9dc13d85a7047a) (w 0xa5c37c8295042a 0x10b430e418988c6 0xc062d783010b47 0x6260c4815f0de2)) (q (w 0x9dc25a86c90375 0x15bc279863b0dfa 0x62431fc57d0aea 0x168a0c4c36b08c6) (w 0x118c3ac823d0e46 0x5340c445a38676 0x127c11c87c68313 0x17742ff83e48d5b))) (q (q (w 0xf041f2c6f90b2e 0x17fc28e822a8d93 0x8ae0af85970bba 0x11bc1d386c902b6) (w 0x1bee32e827704f6 0x17742ff830f0e01 0x18ec12e82950b2e 0x18fc37d825d8cba)) (q (w 0x6260a6818908c6 0xeaa187c15b0f7d 0x18fe28e861901de 0x1bee150862b0bb1) (w 0x57c37686f90cb2 0x17ee13d85fa8e03 0x197418787010c7d 0x57c259463f8bf6))))) (q (q (q (q (w 0x15d42bd857d01de 0x62431fc63f09e6 0xc2c38f414d829a 0xfe43ad87bb0836) (w 0x8f422f84190b7e 0x16c09f833b0eb2 0x178432c405b88c6 0x1be42d184090dda)) (q (w 0xcec23187590e46 0x1cc21a4189847a 0x6241f940738632 0x16c16183dd059a) (w 0x1be40398463027e 0x16e187865d0bf6 0x49c18587b10835 0x2bc0c684270e3e))) (q (q (w 0x3a405480ff04ea 0x8f422f80f900b6 0x196202dc4630676 0xf4430e85e10c06) (w 0x626206840f07ba 0x17cc2e685ed0cb1 0x2743e382528617 0x3fc00c80af0c92)) (q (w 0xfd412a81c10202 0x72c0b443f9847a 0x106435783ff0836 0x8f428f83f907ba) (w 0x5a623186f90b4e 0x58c0d081b10539 0x58e2a980e1093e 0x1ce40b186ed0cb1)))) (q (q (q (w 0x119c1da83b702d2 0xcec2318371074e 0x58e37c85a70cba 0x118c1b1876d0599) (w 0x109c21e81e682d3 0xd9413a8473031a 0x6240b481630152 0x1cc02d83750616)) (q (w 0x8542d3823d08be 0x118c07c82970df2 0x197418784750676 0x16ba02dc2770bf6) (w 0x16c0af86f10d5a 0x1d4202dc47504ee 0x11d402d863b0602 0x134c1d686c880b7))) (q (q (w 0xf9437c86ed0936 0x9ec13c830f06b2 0x9e413d822b04ba 0x11d402d830f04ba) (w 0x5a202dc36b029a 0xe9c335837106ea 0x9dc25a80e90376 0x57c14b863b0966)) (q (w 0x15bc2ba84750afa 0x118c0a6805b09e6 0x18fa02dc36b0676 0x16e0a6805b08ea) (w 0x2a6162840d07ed 0x11b20a6c42d0b61 0xc420b1c473079a 0x195c24d82a109a6))))))))) (q (q (q (q (q (q (q (q (w 0x1bb41818139011e 0x7fc37c8739078e 0x140a0b4c15f0dfa 0xeb4181865701de) (w 0x1be424d84d3078e 0x57c1e081390dda 0x63606986c08313 0x10640d0c46107f9)) (q (w 0x193c0ec879a8363 0x97624f852c8457 0x1cba01ac1310069 0x57408041318172) (w 0x7c39e4301808e 0x1a6c0d182a48617 0xc3e3f284210fa2 0xdb2188c3a104e1))) (q (q (w 0x131a07ac34301ea 0x10b43b14363885e 0xede230873286cb 0x1a121e6c19b0491) (w 0x3ec18f43dd8722 0x1592185c24b0616 0x151a18fc3990d7e 0x9c2a343e584c6)) (q (w 0xfe607080d70c2a 0x47a1fec11f0495 0x5a431b44278416 0x119e07184f082d3) (w 0x189a259c46308d9 0x192269c5b30506 0xdf416f43c98792 0x1bac1e245038662)))) (q (q (q (w 0x11c41d38323088a 0x193c21e8449089a 0x9c1f244458536 0x634369846687cb) (w 0x189c02d81ab038e 0x151c0a9829504ee 0x17242d9823d04c6 0xf9430a446784be)) (q (w 0xf9612f85c908ce 0x151c0e3805b0c4d 0x97c2e483f9047a 0x98c2d983e50aca) (w 0xfe624884e287cb 0x9e409084930691 0x92c05b8249023e 0x82c30385e50a4a))) (q (q (w 0x1f0a233c3e50b36 0x364293849182ca 0x1fa430084a88927 0x149c030805d00c6) (w 0x192c24940638b02 0xf942cd858100c6 0xf94325859a8927 0xf94124859a8953)) (q (w 0x27434384f089c7 0x138c20f867b0242 0x166c30385e50a4a 0x191c31144e387ca) (w 0x124c32e84a909c6 0x18541f2859b0416 0x7ea233c5b308ce 0x2c4090858100c6))))) (q (q (q (q (w 0x92c13c82150322 0x151c31d86fd0492 0x181c2f2852508ce 0x16cc1f2859b0416) (w 0x18dc3b080588243 0x4842b286ab02b2 0x166c10586070a4a 0x151a02cc62707ca)) (q (w 0xf942cd86bf04ca 0x7b2090c0590b92 0x11120f6c2b70702 0x134c2d98477044e) (w 0x1642e485270c4e 0x76409181f880b3 0x1592091c64f0456 0x1eda02cc12100b2))) (q (q (w 0x1f92090c4630ba2 0x3543f742278702 0x66c263422b819a 0xd8e3e98362888b) (w 0xbc2233c3810fa1 0x1a3c2cd42f1851a 0x166a249c54707ca 0x16430f83e5063e)) (q (w 0xc7e24986150a8e 0x1852110c2210f21 0x124e1f2859b0d86 0x189a254c17b0d25) (w 0x12a429384d38c02 0x16430f831f06fe 0x1e3c3cb86268953 0x16430f84a90722)))) (q (q (q (w 0xc42254c5650926 0xe443c785e703be 0x134c188c0590c3e 0x16430f8527066e) (w 0x134e25485650926 0xe443c786410c4d 0x187c2938145043a 0x12a4269831100b2)) (q (w 0x187a0a2c5650926 0x514313805908ea 0x1641cb861e828b 0x5162b281450926) (w 0xc4620f864b0db1 0xe443c786470c46 0x166c02c861f072e 0x5160a2858107ca))) (q (q (w 0x4412183a104dd 0x9c412283a08953 0x11bc254812704da 0x51424943a188da) (w 0xd9412441458aca 0x149c144809086cb 0x13c4030862702ca 0xc7c115828d0fba)) (q (w 0x2460a280590c3e 0x24411684e105e1 0x166c0a286470b02 0x6bc248409187ca) (w 0x149c2c080630456 0x1b142244063863e 0x59623a82250c8a 0x3cc13a81b50c59)))))) (q (q (q (q (q (w 0x13ec0a384570f0e 0x1dc14583b3021e 0x18c0f5816500fe 0x149c0488623083e) (w 0x187c18f814502e6 0xd8a02cc62700b2 0x18e12580c7016e 0xd8a02cc0590b65)) (q (w 0x3ac05040918282 0x12e424184a70162 0x141c019827d0976 0x118c1c483ba8143) (w 0x31e1c483b8816f 0xa5c14a876b0969 0x144401981710a26 0x1400680170a0e))) (q (q (w 0x2bc0848149001e 0x602079c03d007e 0x1ec03a80f304ca 0xf401f80af0212) (w 0x3ce13184f90496 0x3b6076814f01fd 0x14020a2c47708dd 0x596013814784be)) (q (w 0x1fac1a580c109f2 0x1620b8c00f01e6 0x10442914181858a 0x1ec06384728457) (w 0x9dc1ac843b08c2 0x3cc3f584e50d72 0x31e0078005001a 0x148c13ac0bd0e55)))) (q (q (q (w 0xea428680a105c6 0xf4315835d058a 0x70435c82030086 0x16409880ef04b6) (w 0x140412f84f9018e 0x1fac002800d002e 0x5c4330800f01e6 0x28603a807d00f6)) (q (w 0x22412c82790311 0x2840af8101078e 0x14006801701de 0x28600780f30fd6) (w 0xf04063c15f028d 0x10c01f8369074e 0x3c00b80f30fd6 0x1412098c005001a))) (q (q (w 0xfc006813f0d1e 0x2dc021800f000a 0x146c1b4813109f2 0x1ec021803f0142) (w 0x28600780f30fd6 0x9340af814709f1 0x6600c801b01fe 0x126c25e815f04f9)) (q (w 0x2de28882030066 0x12340ae8089078d 0x96c16885110406 0xe141ae83a90032) (w 0x1fac07780a106b2 0x3c002800d002e 0x6600787eb0d72 0x3bc35c80b704b5))))) (q (q (q (q (w 0x64080815d0752 0x5c3f580ef06ba 0x660078005001a 0x137a044c0c7002d) (w 0x53c0ae85110066 0x96412d820302be 0x1400680170fd6 0x3ec12540b7801e)) (q (w 0x3c3f580b7018f 0x108c11b81d4816f 0x222079c041007a 0x3c3f58005001a) (w 0xfb2044c0b709f2 0x14aa05bc1b907a6 0xe9c1b8813188c6 0xcec021803f0782))) (q (q (w 0x3c002800d002e 0x6604480190a36 0x1fac00c81650a09 0x2260078005001a) (w 0x9c280819101e5 0x22427c80c1049a 0x3400c8505070e 0x3c3f580a1000a)) (q (w 0x602044c2630033 0x21c20382d90832 0x85425a81d5064e 0xf428385110066) (w 0xb140e240f38082 0x404f87cb04b6 0x126424e84b10196 0xa5c3558161092e)))) (q (q (q (w 0x64400f827901e6 0xcc1258249023e 0xd1c07c85070a22 0x144c31483810a1a) (w 0x28400c83770a36 0x3400b808909f2 0x62044c00f000a 0x13e2044c08904ca)) (q (w 0x109c12440a184c2 0x141c28880330496 0x3c00680050a26 0x32424384a481e7) (w 0xd2c07c8511013e 0x2241a48504813f 0x3260078005001a 0x32404f80210695))) (q (q (w 0x141400c80f304b2 0x1400680170112 0xa443b54021801e 0x32418387430cae) (w 0x144c010827904f6 0x5c28385110066 0x9940078005001a 0x98c27c40218032)) (q (w 0x141401080190d86 0x3c00680050112 0x1bbc13084ec8033 0x22621b83fe8043) (w 0x10c01e833105c1 0x1d240448526813f 0x10c020809f0a1a 0xab411585268113))))))) (q (q (q (q (q (q (w 0x108c286409f8e92 0xd241558089013e 0x13a405087eb01ee 0x840078005001a) (w 0x13b2010c019048e 0x144c013808984c6 0x3c00680050042 0xda41d8852a8043)) (q (w 0x51c01384ed06f6 0x10c01f80210a36 0x4c43ac40218032 0x198400c833b06e6) (w 0x1d403e807b0042 0x71c02d852a813f 0xeaa050c00f0dc6 0xa542fd81ff010e))) (q (q (w 0x13a40a982970202 0xcc007800d0142 0x3bc002874b077a 0x840a3809f0a36) (w 0x3435040218032 0x84044409f80f6 0xf401f867c8043 0x2861cc84e88113)) (q (w 0x14006800f09f9 0x1a3c13284ec8193 0x4c6097829481e7 0x1984276837f02f9) (w 0xf401f80c50172 0x2bc03e807b00ea 0x8427c824b0142 0x14006800f0032)))) (q (q (q (w 0x3cc28240a18a02 0x3c002800d0142 0x286280802109f2 0x2261bf80d90111) (w 0xe5c138842505f9 0x27c1c885d702c6 0x4240a4829504ee 0x139433084ed06fe)) (q (w 0x92c36180af0172 0x1401f800d09d2 0x1ec03a803d001e 0x8427c801900fa) (w 0x99a01ec0a10192 0x95435b409f8112 0x316162840d06be 0x1414347868b0a1a))) (q (q (w 0x140068295013e 0x2841478019001e 0x92c057803d023a 0xb6204fc02109f2) (w 0x47c13c8035011a 0x1214162840d0266 0xcc347868b0a1a 0x641de85070a22)) (q (w 0x92401e811d0142 0x8427c824b015e 0x56c13c830a806b 0x2243f586b90bf6) (w 0x92404f80350cc2 0x141c2888033001e 0x6403e807b00ea 0xf4050802109f2))))) (q (q (q (q (w 0xd6231851b0067 0x104042803300b1 0xdec27640338086 0xec428283690d1e) (w 0xd4019851b0562 0xfc006808500b2 0x10c020800f000a 0x14ac01084f90032)) (q (w 0x1600c803d01ee 0x12ca006c23705d9 0x104402c400f8506 0x861f882cc8033) (w 0xb3a019c3f10885 0xf4402c403587e2 0xfe21d8058807b 0x162020c3fb00b1))) (q (q (w 0xfc40e6404387fe 0x1ee1f8831c80eb 0x16203ec41700b1 0x106402c40858826) (w 0x23623280588113 0x16204fc46100b1 0x10dc02c40a187b2 0x3ce21f80588193)) (q (w 0x16207bc2c900b1 0x72c02c413f8392 0x53e3388058828f 0x1620adc40100b1) (w 0x110402c41638d3a 0x5c6357805882cb 0x1620bec6e500b1 0x1d3c02c41818d8e)))) (q (q (q (w 0x72620a80588373 0x1620e5c67500b1 0x1d5c02c41cd8dea 0x95636680588457) (w 0x162130c50f00b1 0x1de402c42b1856a 0xb263b78058856b 0x162166c63300b1)) (q (w 0x1e0c02c42cf8bd6 0x6860d0805885c7 0x162178c73300b1 0xedc02c41b18362) (w 0xbf61f884ce80b3 0xc2e21e828508e1 0x1422073c25101cd 0xc7605780e10496))) (q (q (w 0x39c18e825101c9 0x9c18e850481cf 0x1ac427a431d8a2e 0x3940a987bb08c6) (w 0x2bc272831d09d2 0x145c013850501ce 0x1d0402d40e5800a 0xbe417782f70b52)) (q (w 0x10b42bb40e7800a 0x2f40c883ed09ce 0x142412582490e76 0x12fc14e82a301ce) (w 0x1427282a90986 0xd9a072c0f901ca 0x1c04040e786ea 0x7ec0bb81d904d6)))))) (q (q (q (q (q (w 0x184087860d0d3e 0x88a003c0050612 0x140404177800a 0x88e002865e8103) (w 0x173a104c0050411 0x1410e426b800a 0xbbe00282f4843b 0x25a17ac0050c01)) (q (w 0x1410f4097800a 0xa9e00282a6843f 0xbda17cc0050cd9 0x1415442f7800a) (w 0xa8e00282a28553 0x162a184c0050c19 0x14112431d800a 0xc7e002864e844b))) (q (q (w 0x1ba2193c0050fc9 0x14187434b800a 0xbe002802e861f 0x7b21b1c0050791) (w 0x1409141ed800a 0x48600281208247 0x117a002c005044d 0x46a113c33b011a)) (q (w 0x4600881db051a 0x46e12181e1031d 0x1ad208fc131023d 0x82413741318486) (w 0xc3e1c0830e831f 0x11aa1b8c25f0b2d 0xf40d04385807e 0x191c30e43878032)))) (q (q (q (w 0x6fc31083870713 0xeae0c880048753 0x188423b87910241 0x1ae435d86190106) (w 0x8dc20f82650a86 0x191c30e85ff0bba 0x17ca1d4c2570752 0x4bc1fe43b7881a)) (q (w 0x65c1d485c5052a 0x177428e82590492 0xaa21d4c57d0bfe 0xe242be43bb87aa) (w 0xb2c38187a08713 0x16bc36c83eb0262 0x244308869b02c6 0x6041248191032e))) (q (q (w 0x107c2ff85dd0a3a 0xe242be8621007a 0xcec06783568123 0x68c0da803505f2) (w 0xadc02a832708ce 0x177428e80628263 0xe2c3d042f98bfe 0x1884057846306ae)) (q (w 0x9240c886d90496 0xcec1bb81310042 0x81c21a4327883e 0x1f2c3e984dd07e6) (w 0xb1412481970496 0xd423385f3081a 0x177428e83270c32 0x1582193c2f90c22))))) (q (q (q (q (w 0x64405c86d9069a 0x107c2a182490496 0x24419382f90c22 0x2462be83a90712) (w 0xf9c19f81a3005d 0x107c1e985e30db2 0xc9e18f82ee85f3 0x1a921a6c0910219)) (q (w 0x4fc0d843898842 0xc9c1d040a18142 0xdc20d8c4770ea6 0x16c31040918122) (w 0xd342a180910b8a 0x1f9c3d786d28123 0x2440d586f10d82 0xc9e2d780270c22))) (q (q (w 0xa540ff81350205 0x3fc04881eb052e 0x165c05c851d0bfe 0x40e3788561064e) (w 0x5a09ac4e10121 0x24414683278fc6 0x24411681350b5e 0x40e01386110206)) (q (w 0xa3411c84e1002d 0x177428e83650ac2 0x24411685af0bfe 0x47c12c41358c3a) (w 0x9dc08fc2490496 0x17fc2ee851d026a 0x10343e28618826b 0x18bc153434d8be6)))) (q (q (q (w 0x841a6836d01ea 0x13402a8107020a 0x16bc1c381d5008a 0x40c2a18031045a) (w 0x1e1c1f782ab051e 0x24409a81af083e 0x4160fb8090808b 0x60422582c30f71)) (q (w 0x8b4082807b007e 0xa3c08185430062 0x11420f83ef0556 0x17cc0488135035e) (w 0xa3411c8016808b 0x47c36182770ac2 0x1142ac82bb0c22 0x16bc2ff85dd0a3a))) (q (q (w 0x4d40d7841f07de 0xbd411c40458122 0xedc11541058c72 0x2440d78005020f) (w 0x41e0838090800b 0x15841468105002d 0x184408382bb0d86 0x107c1f78045000a)) (q (w 0xa3c0188135035e 0x8b42d781030a86 0x40c2a1810d0122 0x7dc1078448800b) (w 0xc9a00bc1af083e 0x8a40f4861109c2 0x165c048828d0b8a 0x142e285af04be)))))))) (q (q (q (q (q (q (q (w 0x99435f85428063 0xc42b080050b8a 0x1600285c506e2 0x87a018c7530241) (w 0x87c0fa404583e2 0x40e07187e08123 0x41e15b83810445 0x1382086c44505d5)) (q (w 0xc941e34121845a 0xf04047873e826b 0x138414e41f1878e 0xbcc2b7828d0cf2) (w 0xfca107c55305f6 0xf7210fc3150632 0x1a6401a833b0732 0xe5c15b850306fa))) (q (q (w 0x1a341358064853b 0xd4305833108ea 0xe0c02a833105ca 0x1c240024065883e) (w 0x1c3c1b185bc84d7 0x14f414e85f9004e 0x91c305826b00ca 0x87c20685ed083e)) (q (w 0x87e204821e80cb 0x672032c0650c06 0x6761258249003e 0x4ea098c3810261) (w 0x6e4040413b881e 0xad41658043028e 0x182c01f84750c6a 0x1416880650112)))) (q (q (q (w 0x2c26140438e12 0xcba0a3c0150026 0x5d40c7843d001e 0xc7c185875308ae) (w 0x3e177817908ee 0x120dcc37d0009 0xdfc002417982f2 0xa7623c800484d7)) (q (w 0x120b9c1730009 0x11d400242b58732 0xb0e1cd80048577 0x12177c3970009) (w 0xec40024319865a 0xcb61d78004864f 0x12197c3b30009 0xccc00243318662))) (q (q (w 0xd361e580048667 0x1219bc3370009 0xde400243638706 0xdb61bd800486cb) (w 0x121b8c3730009 0xe4c00243738722 0x5b60b6800486f3 0x120b5c16b0009)) (q (w 0x5ec002417f82fe 0x161e7800482f7 0xce21bdc3bd0771 0xef41cf4339877a) (w 0xdfe1de83a286fb 0x1b5a1c1c3bd08f5 0x11dc185438b883e 0x2fe19580be8617))))) (q (q (q (q (w 0x6c203bc0770695 0x98c29e41b18506 0xc54189813a8657 0x17f418b84848697) (w 0xe4e19884508723 0xe5e23183270e2d 0x58a073c0f701cd 0xc541ad43998366)) (q (w 0x1c5c3054317862e 0x13640468373028e 0x1c40378069062e 0x180c10f82ef05d2) (w 0x1a641b98146843f 0x87c17782b7083a 0x27c2318390843f 0x182c1b981470e2e))) (q (q (w 0x87e10f85ed05de 0x182a1adc1b30db1 0x87e10f870f064e 0x87c1c8c2bb0c15) (w 0x1c241c8421f8e12 0xa9c15881468723 0xc9c1b383410686 0x1c241b2860b02e2)) (q (w 0x23407b815b027e 0x1bc034831709b2 0x1a604282e900e2 0xf400c81b307d1) (w 0x1a42f680430b1e 0x87c1a585f88087 0xb22034c0430c06 0x1a42f6860b0722)))) (q (q (q (w 0x1a4384833080d3 0x1a409d85ec80d3 0x87c2fc83150626 0x12021c0430c06) (w 0x5fc00240698662 0x97c2c7406f8666 0xcaa038c04300ca 0x163c10f85f9004e)) (q (w 0x1c42de804300ca 0x1960b680808087 0x15b2038c1b30cc9 0x7ea09dc52f004e) (w 0x1a042ae413f843a 0x10c25641478ee2 0x5c6021849882b7 0x125a10fc043098d))) (q (q (w 0x10c24542a78086 0xb2602184ca8563 0xbaa174c0430945 0x10c32b42eb8086) (w 0xc5602184de8627 0x1d0a18bc0430969 0x10c0ab432b8086 0xcce021860482af)) (q (w 0xc121a0c0430929 0x10c31843058086 0xd2e021867e8687 0x1aea1c8c0430ded) (w 0x10c244439b8086 0x86e021821a873f 0x19621d0c0430fbd 0x10c23f43a38086)))))) (q (q (q (q (q (w 0x18e02180628753 0x43208fc043023d 0xcec07340438086 0x27c1c2408d811a) (w 0x326064844681cf 0x43617783730045 0x7521c2c6d90f4d 0xc9c237405380a6)) (q (w 0x108c1c943af88c6 0xcc03c83388727 0x1e619b80048067 0x1412172c33105c9) (w 0x4fa059c0b30472 0x15c40ec808100be 0xe3c0a1826d03be 0x11a40d5823d04de))) (q (q (w 0x2960a180a48763 0x5b60b6817f0101 0x15720bfc6e30dbd 0x9dc17a817f0c6e) (w 0x185c139855b03b6 0x29412f85c1047a 0x5243d7855a82ff 0x97c2e080a502fe)) (q (w 0x15c439382f482ff 0x185c1d8832d0ab6 0x8f4052878b02fe 0xa2c0d5813e814b) (w 0x14fa09fc2f500ba 0x157414a815304c6 0x9dc14185c1027e 0x2bc0a986b0827f)))) (q (q (q (w 0x6ac13186c10a7e 0x5fc059855c82ff 0x118c307825f0b82 0x8f409f846f0da6) (w 0x1702052c617014a 0xc9c1b340b384be 0x29605285aa827f 0x185a0bfc22d0d29)) (q (w 0x294131853f00b6 0x8dc22840a58166 0x19400240b38846 0xcc4193806f0616) (w 0x6416d81ca80cb 0x39a037c03f0302 0x84436742db865a 0x192108c3e90892))) (q (q (w 0x1034398406586ca 0x92403180428763 0xece0a08349060e 0x136a1dbc5e90a52) (w 0x81403943b985d2 0x102c1f98691026e 0xb14156848506be 0x9c12f85ca840b)) (q (w 0xe82156c2630a92 0x86429482b10bd2 0x54c14b85fb0cba 0x421dec2630a92) (w 0xef40b4858306e6 0x38c2b380e50b6a 0x185c12880e101a6 0x9461318549055a))))) (q (q (q (q (w 0xef41e4c2b50acd 0x15242f485290746 0x160c156861704c6 0x172c12885b50e82) (w 0x7a430b425184be 0xab21dec395055b 0x16741de8023073a 0x74e146812b03a6)) (q (w 0x9a4089869f0045 0xc7c140830903a6 0x172c104805d04fe 0x10ac3b0804284d3) (w 0xab6323827f8492 0x167218fc5e90a52 0x8e427243bd84a2 0xf2e14681fb00c2))) (q (q (w 0xa34088800709c9 0x48c14781d2800f 0x1c0114045808a 0x7cc02240078226) (w 0xa3c134800704e2 0x82411483ca800f 0x242003c007045e 0x19e42728061035a)) (q (w 0x1c17982fb03be 0xc641604007851a 0x1160da83888047 0x111a048c25d0a7d) (w 0x45c13841238662 0x74e14e8798822f 0x7520abc48302ad 0x4bc1a141f3839e)))) (q (q (q (w 0x8a6074825a8413 0x42a12ec1fd0685 0xbd4144828b02de 0x5c2066c0cd0472) (w 0x202085c219042e 0xb520b5c17b02d6 0x4fa0b7c3070606 0x4fe1b8833b08c6)) (q (w 0x1662134c1390781 0xcdc04d42f3883e 0x1541b182e48137 0xbd6174874c85cb) (w 0xb921c4c2ab0f71 0xcd403b42e58846 0xb9c1ba803480ef 0x98c02d852e85cf))) (q (q (w 0x1e721e5c2830ada 0xf2e2c183cb0472 0xb7a1e7c2630a5d 0xcc40dc8399006a) (w 0xf6615d83ae87a3 0x13242a583cb093d 0x1e3417c87a08797 0xbe620f8455067a)) (q (w 0xfb219ec2c502dd 0x61e0f281870f42 0x113a0f2c29d0725 0x1c437043dd8112) (w 0x98c09d40718ad2 0x13cc1d9413b84be 0x4ee09d85690ade 0x1b521f2c2bb0399))))))) (q (q (q (q (q (q (w 0x1c5c01f82ef07ae 0xf5e23183270576 0x15b21f8c3730da9 0x5c21f9c56904be) (w 0x15e20c1c1830962 0x25c00243fb8276 0xffe3c0834287fb 0x15e2200c27b04b1)) (q (w 0x1c2205c13b06e6 0xadc1f781910492 0xbaa038c3df083a 0xe542a58159026a) (w 0xf7c2b780710ae6 0x1c609d85790816 0x1a6436a82ff05d5 0xf7c2b782b7083a))) (q (q (w 0x4ec2bc840b80e2 0x104e20f86988823 0x15ec19ec40d0679 0x135412280ad00b2) (w 0x61c20982bf06a2 0x10e41e984290a5e 0x4d436a837f02be 0x15bc2c182eb05fe)) (q (w 0x15e403883df0ad6 0x16620885730276 0x15ec165833d0301 0x160c17582bb072e) (w 0x102c2b982ef0daa 0x16403883df0ade 0x1c615d839680b3 0xf3a02cc05907f5)))) (q (q (q (w 0x2b615d81cd0e92 0x2b413b83cb079d 0x9fc2b485830ad6 0x1642bf84f30ade) (w 0x61e13c81f0815b 0x5643558637026a 0x2b62b784f3015a 0x18dc14b842b030d)) (q (w 0xb94297413582b2 0xaec0e6805b006a 0xd0a0c3c2770b06 0xa54045814b0ece) (w 0x15bc09a81870526 0x15cc27980590afe 0xfec2a5857b015a 0x1c417783f0815b))) (q (q (w 0x4d604783a880e3 0x5641e382970606 0x2b42b782d100e2 0x1aaa038c54b07f6) (w 0x9ec13c83d907fe 0x84328418784ee 0x18dc1b883d7064e 0x118c0388573030e)) (q (w 0xfec05684f30a96 0x22c10440718b06 0x964149829503fa 0xd0a056c4f304ae) (w 0x2b413c827b09e6 0x23c1e382b4830f 0x15e40388291030e 0xad2056c0ad0276))))) (q (q (q (q (w 0x15bc279842b0656 0x4ec2bc80710afe 0x12ac02cc0ad00b2 0x3c2a580b90a5e) (w 0x15b42c1824b0ad6 0x1641f9400f80b2 0xe3c0a1837a80b3 0x3e007805880e3)) (q (w 0x166198841d08a1 0xca2011c3310045 0x58415340ad840e 0xdc4328413b82a2) (w 0x546119800e8287 0x11b20c3c231001d 0x10bc1a041f18506 0x12104c65d040f))) (q (q (w 0x6fc12b423182d6 0xf41ef82f30342 0x13dc10483e48343 0x68413b85870b12) (w 0x68621685990b3a 0x11bc074827704b1 0x14c41b682bb06d2 0xc9c09f8593004e)) (q (w 0x16742ca84630042 0x13dc10385870342 0x6862c3865d0b12 0x11bc002809708a1) (w 0xaec1988365064e 0x10bc231865b0682 0x162427b859d085a 0x161c2ca81a10cba)))) (q (q (q (w 0xa5c13d834a800b 0xd41724097852a 0xaec1c8806f0a62 0x10bc2cc82e9012e) (w 0xd6432e859d085a 0x13dc2c480050412 0x3140e6406f8b0e 0x163413b859d0576)) (q (w 0x161c002820900de 0xe82037c4f70b12 0x25e14982190562 0x25c099812f06b9) (w 0x1432e806f052a 0x162c484f70b0e 0x3a037c2c50b85 0x18f4007412f835e))) (q (q (w 0x68601385448267 0x5400580130549 0x69e0d3800e835f 0x45a0e6c23b0895) (w 0xee41d841178502 0x107c3ea42078386 0x8c619882308467 0x3a11dc653001d)) (q (w 0xc9c07340b7816e 0xb143ec40e78576 0xebc1b283fc8503 0x2942c942a5864e) (w 0x116415c8106814b 0x14b4077855e820f 0xb4615083f68573 0x4c20fac1f5001d)))))) (q (q (q (q (q (w 0x76400741318842 0x64c26b83a083b3 0x12a17fc2490496 0x30412686bd0036) (w 0x12e0d2800e8037 0x30621787d3043d 0x3a0d2c1ab001d 0x6dc00741ab845a)) (q (w 0x67e0cf800e836f 0x3a0d6c1ad001d 0x7dc00741fb83f6 0x17e02f800e83ef) (w 0x79a0fcc1f9001d 0x76c00741e783d6 0x186030800e83b7 0x3a0eec1dd001d))) (q (q (w 0x17400741df83be 0x8b6333800e80bb 0x49a10ec21d001d 0xc24007412783d6) (w 0xc262f3800e8607 0x3a194c539001d 0x190c007422f845e 0x62e0f5818a867b)) (q (w 0x8321a0c6a7001d 0x7ac18d420d83d6 0xd46369800e8637 0x3a146c28d001d) (w 0x177c007422b8456 0xd96339800e86bb 0x3a1b4c4e1001d 0xe2c00743718ab2)))) (q (q (q (w 0x71e0e3800e86f7 0x3a02dc1eb00b5 0x98400742cd859a 0xb3e167800e84c3) (w 0x3a110c221001d 0x5c007425584aa 0x416082800e802f 0x3a008c011001d)) (q (w 0x48400741038206 0x6c60f581b08243 0x3a0f5c1eb06d5 0x5fc007436b8f66) (w 0x336066800e82ff 0x3a003c007001d 0x16e4007438b8e82 0x3e119800e871f))) (q (q (w 0x145a0d0c1a10b8d 0x4c005823381ca 0x6860d086128027 0x7761ed81dd0851) (w 0xe462ab80c50abd 0x1d72009c0150025 0xa4c14a82010116 0x9c2f840158812)) (q (w 0xccc1d042018a76 0x3c60788400872f 0xf9c3bb802b0445 0x464202402b87de) (w 0x112a111c2450ba6 0x10ac10f43a18d9e 0xee639d83cd0753 0xf2e12580b90791))))) (q (q (q (q (w 0x185a18cc31908a1 0x1da21e5c3cb0d1e 0x25419c43cd8fa6 0x4bc17682bd0422) (w 0x107c1e6837106f6 0xe0c10a8625017a 0xa5c31d83b90496 0x185c2f48529051e)) (q (w 0x6e1e5873b0036 0x7dc19c82fd0895 0x8ac15e86db045e 0x107c11b837b025e) (w 0x1e00385b48423 0x18242f485290182 0x159c39d801b0b96 0x185a00dc3bd0d7e))) (q (q (w 0x8be01381530792 0x96217ec1a70dfd 0x167400d8277018e 0x6c0a481d304a2) (w 0x31c11785ca818f 0x191c00340c78036 0x57c2e582510b3a 0x6c06381550ace)) (q (w 0xbfc1b88210800f 0x9442ce868f0c2e 0x57c2e585e90a52 0x6c06381550ace) (w 0x1532003c0070c4a 0x994340401b84be 0x4dc17a40c78036 0x846131852c826f)))) (q (q (q (w 0x31e0638551004e 0x13bc06383b30a99 0x6ac1c940c78aa6 0xbd6132852c845f) (w 0x34c07180e50f69 0xe2c12a80dd81ba 0x14b402d856681cb 0x153a02dc55104c6)) (q (w 0x1544063855d01ca 0x7143cf405b80b6 0x6541d484b10336 0x8ac08f856304f2) (w 0x1544125855309de 0x1534124805b0a9a 0x9242a641c580b6 0x158c0c881c884ab))) (q (q (w 0x15340e282550332 0xc44266405b80b6 0x31c2ae82ef06e6 0x92c05e83cc8333) (w 0x1cec0af8295052e 0x10342ab81310a5a 0x157402d855309de 0x2f60cc8551018e)) (q (w 0xa4c14b80ad0275 0x92421781ef05d2 0x154402d855309de 0x155a05ec199017a) (w 0x15742af83d1090a 0x4dc1af4199818e 0xf443e0842f0332 0x31c2ae85530abe)))))))))) (q (q (q (w 0xcc41528058826f 0xaec09b813f0042 0x16c063855d0ace 0xe8a02cc0bd0a9a) (w 0x154402c855309de 0x16605e854d0422 0x2f602c841f06b9 0xc2410e805f03f5)) (q (w 0x76408c81150102 0x456122826d04de 0x8a2000c0010195 0x153c21882230382) (w 0x11641ea82a9013a 0x92c1f482bf003e 0x107c1bd800f0492 0xf7c02d855309de))) (q (q (w 0x16409780c70aba 0x1e5404ec0bd0a9a 0x3740d4804a817b 0x15742a780bd0a9a) (w 0x27402c8551018e 0xebc117839080b3 0x92400a82bb04ee 0x10ac16484b70ace)) (q (w 0x158c2a8805b0aa6 0xc5a04ec54d00b2 0xccc19583c7011e 0x12dc1248015015a) (w 0x153404e842b0592 0x10242a8855309de 0x5602c856300b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,83418980764055177990938628),(1,14499438098204019703812),(2,105565196288045),(3,2080793),(5,128657491853445),(6,140752857989313),(7,16577765420),(8,981887535050678316),(9,1053962173263577153),(10,864790094970978332),(11,1153047410500821036),(12,15638241382),(13,106113341489180),(14,436895895246807060),(16,13423403111),(17,954878033189175392),(19,5704785945),(21,8560320693277451387033),(22,954875284611965077),(23,108312969625746),(24,9445881518898630107280),(25,628945781908712744723743039585),(26,14362927207),(28,6980165639),(30,15369789542),(31,17114718310),(32,9076870068534930620518),(33,22972025781610655969853446),(34,125909249630341),(36,79792941346134117385961476),(37,842272647933091884),(41,8560194570494498078865),(43,900803498022609028),(44,125906967560220),(46,86321394720812),(47,112709673787436),(48,86321126219820),(49,382842255767347206),(50,9445881501855260352608),(52,9445732883617312669792),(55,7896071211305891586112),(56,122609909063777),(57,499924849418960902),(58,95668720124007),(59,110511657197708),(60,9445732883614561083488),(61,11476983911),(62,15638012006),(64,11678236816),(66,128108474212454),(68,1908838),(70,999917329072070758),(72,56523960527012504185045016),(74,8560230599291517042833),(75,19949674379619432308916230),(76,140753462165649),(77,6493974569610130817120),(79,17114783846),(80,17114095718),(81,86871620378773),(82,140751716122676),(84,56630687899686),(89,140751448645825),(91,1058471819668267052),(95,1153052361860161737),(96,2435208933250131083268),(98,56630687899711),(99,10469679132),(100,1153050712794071142),(102,9408681737044121247788),(110,959366237305086017),(114,7859155248043235221548),(115,140202161782880),(118,53328394526740),(120,5839003679),(121,140203773485158),(122,9076770979995400216723),(123,118210990497894),(129,959369537114906668),(130,77075920875439882167803948),(131,1031449123533430937),(133,14610114067294798987270),(134,139653681946720),(138,855786744544649260),(139,986394433816969375),(141,1017916331868324003),(143,297273313695539206),(144,10537181228),(145,1153052362061455456),(147,131403116462125),(151,15369281580),(152,1031441426146336871),(153,1044961022799421484),(154,364833356091244593),(157,14462684238689358585862),(159,1148536116775272544),(160,5704687635),(161,9076798001594171441248),(162,1148553159809441982),(163,954848893110493205),(166,15302344749),(167,7969961829224621981798),(168,1153049061714173996),(171,1338799979950018800216235059494916),(173,19948899503771746941583364),(177,1031441426146426982),(178,1148545463496335462),(180,53330676260889),(181,95668317397088),(182,106114550341728),(183,57179772624966),(184,1783450743219552262),(185,88521223381088),(187,12953460894),(188,106113677893728),(189,88520954880096),(190,125907840344166),(191,140751448645676),(192,140203102093414),(193,30829305676288553679716358),(194,140750978678929),(195,12953460780),(196,3578961118913135583248),(197,128654337433645),(198,959369537115160723),(199,869297544366342288),(205,119989614136321549866778630),(206,1315106070330703906),(207,11074297900),(208,1026937276159164516),(210,12148056108),(211,125905155678252),(213,1450028),(214,11074052140),(215,128657491853511),(216,1148553157863235629),(219,99516876365868),(220,119311307448416),(221,53332622581777),(227,99517748903980),(228,15369273446),(229,127558718357606),(230,1071984268623224977),(231,972869339471618196),(233,106115624075360),(235,6778691661),(236,102816082649132),(237,102815814148140),(238,130857655623724),(239,129205167022124),(241,1058452027854962863),(242,110513872044128),(243,1053937981793255469),(244,5704777781),(245,1148534457574465561),(246,8560320691627378376857),(248,9445881518900173611195),(249,574469466716668229784477794440),(250,792727003912568876),(251,96768433094700),(252,96768432898092),(253,96768030244908),(256,954873082366459969),(258,31435871794170939535073286),(259,3800421134138090209319),(260,436885452101099526),(261,6510092319),(262,120409073803309),(263,8670811984535327440924),(269,2804125800877313474576),(270,11879563308),(271,26575732802),(272,1153061707910078508),(274,1450142),(275,1017931727581364326),(277,15368765484),(278,8449514106052240539692),(279,140750978023468),(280,77379443782593026330927200),(281,729666712316706881),(284,104466155282579),(285,1153049058962710572),(295,29139474128901),(296,2080949),(302,1807979099049630498822),(304,129205166456876),(308,53330542067743),(309,119311307055200),(314,55528894177285),(319,3726539569604747042822),(320,495452590638293065),(326,102815277228076),(334,17248559200),(337,108312768168068),(339,1765436344710070278),(340,124805442584708),(342,454899849805144070),(343,468429891483115525),(344,1841997538375368710),(345,1044961021390299300),(346,14295474272),(348,963856092365029399),(349,17249067104),(352,954875284611965060),(353,13758603360),(355,179227241136199),(356,27381039170),(357,14362935495),(358,140753461100588),(359,1148547110145933356),(360,57181517406246),(361,127557308907631),(365,1153061707037065312),(367,8449581680390435315910),(369,1108016365787439206),(370,110514207400032),(371,574468561203061794159583101031),(372,26374406210),(373,54980682203180),(374,140752857989296),(375,14295867488),(376,1108014715043725414),(377,128105185050676),(378,106113341292568),(379,120407396073604),(380,125908377297074),(382,125907236053036),(383,297266715484692486),(384,436889297707253777),(385,106114751643692),(386,3579010660159579332614),(388,8043699254927503286316),(389,140202632290479),(390,116561655931021),(391,8449626716386238865554),(393,2804202362070039134214),(394,2361466993502127783942),(395,2435262986343344635910),(396,1153049061714428000),(397,70729281732939256534614061),(398,986391133604241540),(399,139644755157021),(400,116558433640501),(403,140202699579488),(404,65893984305373307787018284),(405,3579010660159579357190),(406,140202699612256),(407,140202699120736),(408,14027399264),(409,15089873537195483340806),(411,14026940512),(412,941364485729419361),(414,1153027620230922284),(416,112710948986924),(417,1807988108997664309254),(418,1108009767845453971),(421,22972025835656600814338054),(422,122609573568608),(424,104466155331628),(429,129208187396277),(433,119310501748832),(434,815238404509835308),(436,96767560425516),(437,1031448573777059884),(438,119311441272928),(439,1153061708850094270),(441,14698586208),(444,14698127456),(445,15369535532),(446,119860996178017),(447,119860458913889),(449,141304291393633),(450,8560320698775345209508),(451,140203101831270),(452,941360630995689542),(453,102816485113900),(455,8449451058405632016428),(457,140750978678880),(459,29318886388631754714128390),(460,1031441426146566246),(461,3800326550846112399364),(463,30528513189024783472394246),(464,76775349866228277023473838),(465,3578965623612207472646),(466,125909249663177),(469,1031441426146336805),(470,192420910907422),(471,1153061706769350752),(472,60480052453449),(473,46733673799686),(475,17046347829),(476,454899849805111302),(477,125909316288644),(494,1153052360450637926),(498,140200484061280),(508,3006729),(513,140753059291312),(525,1108014165824995506),(536,247607956756579826726766428164),(538,24562753582),(574,1148553160883159135),(576,963872576986357768),(577,14647012050793696116740),(583,119989724848320537444941828),(590,3219733),(592,1703885825068828578298268649308164),(599,3219749),(610,1053962173263970376),(612,35738288889881),(614,1053962173263609884),(620,7895593814900171063312),(626,139648849559684),(627,1026909785281298532),(634,963859390498111574),(642,954852191243370580),(644,810737003167514676),(649,864780198695960640),(682,108312365498509),(696,1053962173800874068),(712,1053962173263806516),(724,128657491853498),(747,135802438246554),(749,7933059316282608001171),(759,105009870544921),(765,4362330137),(795,53330676531229),(797,53330676531225),(803,6778429485),(805,1351733),(806,75318694191126),(810,9076798002144061595798),(814,4362461229),(817,56631627382820),(820,11878793260),(823,8560320698775009566884),(827,6778691657),(833,3557138437),(836,1031441426146336916),(839,5704687641),(840,468414498119122961),(843,8449581680390569140357),(844,129208187396292),(845,1044961022799683717),(849,7),(852,12886376473),(853,53330676416541),(857,53331682893849),(860,5838979097),(863,3557007385),(864,102816485245076),(865,5704687645),(869,12080128025),(872,1053962173263904832),(876,129208187396260),(877,15772459172),(878,56630687899670),(883,8560262142083443769353),(887,5704491033),(889,125357748199527),(892,2147688455),(893,14361845785),(899,696387),(902,141302545809504),(911,1022435876964696212),(914,959369537115160729),(916,130857454403665),(918,7859258841836089974932),(923,9076770979996407218271),(924,53332622417945),(925,3556974611),(930,125909316518055),(931,47830903496712),(932,56630687899673),(938,12953534516),(944,3557007379),(946,102261359812637),(949,53329602543633),(954,7084364974254185283648),(958,982944340424173133789904551940),(959,1044961021927202980),(960,53331213426705),(962,129207985938633),(963,135805257162916),(964,8449581680390569533588),(969,116561117970485),(970,1220661),(973,869297544165146778),(976,1053968221517553861),(981,1053967671761666148),(982,1053962173263577112),(992,7379400247656378327068),(996,468430990793285667),(997,47833453600787),(999,7822320263809011974215),(1003,116558500888628),(1004,60480052568134),(1005,60480119693379),(1014,900818887225442333),(1017,99517749026964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6ac360804b01b9 0x15742a8854f034a 0x158a00ac015018e 0x5600a8059085a) (w 0xbfc12483ab0a59 0x31c2ae855309de 0xbd200dc0150036 0x542b381810e92)) (q (w 0x36191800c80b3 0x6c16580590aad 0x341df401b86b2 0x153c141846f074e) (w 0x157c231801508ee 0x97c00a400d8036 0x3600685668037 0x11dc1d04059825e))) (q (q (w 0x155411d83e90126 0x61c0fd837b083e 0x1640fb81d900b7 0x3400a854f030e) (w 0x5439d82f4801b 0x16434180c080b3 0x154c277801b0a9a 0x4bc00b805a80b3)) (q (w 0x3402c829d030e 0x194010400d802a 0x6e40344017827e 0x1f6400b855f0f82) (w 0x11c40b68433007e 0x158c063855d0616 0x5e00a8477001a 0x16623b83310165)))) (q (q (q (w 0xd8402c87c107c9 0xe9c193855f0572 0x5e00a8265002e 0x5c02cc2830a9d) (w 0x16400a4017802a 0x16e0a2801480b3 0x7ea032c1b10029 0x1940a8805f03a2)) (q (w 0xed401884cd0a9e 0x11dc02c836f00b6 0xc600a823708c6 0x11c422b807104dd) (w 0x11dc2a7828303e2 0x16600b8031002a 0x12ec07f80b10905 0x4b418a827d02ba))) (q (q (w 0x1ae413a81850102 0x8dc132852d0572 0x154c27781c30382 0x5c00a8477051e) (w 0xfd43ec87c1087a 0x102421980310abe 0x342b18059007e 0x362b3801b0a9a)) (q (w 0x3200ac7650ea9 0x1c2a4401782f2 0x6e15a800c800f 0x1dfc17680330891) (w 0x1b6c20f822b0356 0x9942e583830412 0xecc20f861703da 0x14a431282490322))))) (q (q (q (q (w 0xc6128859d0bd2 0xce2f485290411 0x9dc11c812109c9 0x14a42da811f051a) (w 0x167418f800d0bd2 0xc6019803104a2 0xc601882650b95 0xce30b86db0219)) (q (w 0x3415a86770c2d 0x166128859d063e 0xc3c067833f0e59 0x6ac0f9405b856e) (w 0x92c3238191015e 0x1541b184230492 0x167418f800d02e6 0x17da02fc03104a2))) (q (q (w 0x166018805f00b2 0xc415a83b70c2d 0xca02fc2510b3a 0x64402f800d0d86) (w 0x9442ce80310492 0x1e00380590c4a 0x32018c0d90019 0xb6c003403382e6)) (q (w 0xa540a5809680b3 0xadc17e405f8cba 0xcec1ba878880cb 0xa5c217834a80d3) (w 0x3202fc05f04f6 0x1754104409381c2 0x191c002409d8a2a 0x8740d681f4815b)))) (q (q (q (w 0x2ce20f83ea8163 0x3205ec7930b0d 0xcd40e640c7872a 0x36617382e08197) (w 0x1362070c327000d 0x1b401c80e706be 0xdc01d806700d6 0x65421583e102b6)) (q (w 0x1cec1248275000e 0xe5400940398c8e 0x16840d5820f0682 0x92405c8191001a) (w 0x3e419086470496 0x1be41dc40398072 0x1b9a01dc03902be 0x3a41e281010646))) (q (q (w 0x23407b814f074e 0x19e1ba833b00fa 0xb741e284630e6d 0x11240ea83230706) (w 0x10cc0df84230896 0x198c3ed82d10322 0xa7c1ba80670812 0x103c348818880cf)) (q (w 0x7fc37d80670b9a 0x18ec0af8297042a 0xa8414f85d50072 0xe6013828f0076) (w 0xb7c34c82ef035d 0x6e415b8331083a 0x91c133403b86e6 0x1ae07c828f00cf)))))) (q (q (q (q (q (w 0xd92036c2bb000d 0x8e41378505021e 0x16ac2f7828d047a 0x1c15d8169001a) (w 0x184c01c80a50b26 0x23605085048073 0x334050c27f0019 0x1c2ea85150b56)) (q (w 0x145405040cd8fae 0xda428240a18baa 0x16ac050828d01d3 0x3340d582630b26) (w 0xe630980390a7e 0x28601c86470c25 0x284052809d0575 0xa5a01cc039000e))) (q (q (w 0x175428a865d072e 0x86418b82568143 0xe1c11581bf0142 0xe400385d50a2a) (w 0x60407382ca8143 0x28600380390142 0xbc405580a70211 0xd8c2d58055048a)) (q (w 0x7ac04e853f02d6 0x3cc171850502ca 0x1140428007013e 0x29e0508039007a) (w 0x2ae0be82cf0ae1 0xd1401e80450119 0xe9404f80a70ae2 0x1c01c80a1007a)))) (q (q (q (w 0x69c1a2802e808b 0x1140e480ab0396 0x21401e8007013e 0xbe2d580390142) (w 0x11600382bb0149 0x1f3a042c0b502ad 0x183c01a87cb05ca 0x64c13b84a1075e)) (q (w 0x92c124811f003e 0x175415d81eb0a7e 0x1c28a8045005e 0x64c13c8084806b) (w 0xd402f8085803e 0x14541258249023e 0x75201ac0450baa 0xb04004802500ea))) (q (q (w 0xdec11782210632 0x4bc20f82bb0356 0xbc01c8007006a 0x14fc35f85928013) (w 0xd60f58006804b 0x23c1e1800f08f9 0x1c2ea8515062e 0x9dc00481590072)) (q (w 0x10c40e083f50866 0x1754017803907be 0x2d431b86ab0a2a 0x34124824b0186) (w 0x42a007c0090b26 0x1ec0fa40458efa 0x1542aa822d011b 0xd0c2f8837b0106))))) (q (q (q (q (w 0x644022800f081a 0x9e40a380b50186 0x82c1258249042a 0x3401c86ab0c6e) (w 0x175401780090b26 0x274097400f8a2a 0x22017c0090072 0x414074408f813a)) (q (w 0xbc04781ab051a 0x32007c00f000e 0x14fc0b48035071e 0x3c004803904c6) (w 0x7f409d40098b56 0xba4007c6a304ae 0xa7c18382950526 0x1dac158402f8692))) (q (q (w 0x82c13c832b0666 0xc1c164802f09ee 0xbe00487070692 0xbc35187070765) (w 0xcb4003402f8012 0x9c1b58008806b 0x23e0ef82708073 0x170202dc10700b5)) (q (w 0x107415940098012 0x2860d582ec813b 0x322052c41f06b5 0x8dc0f240a78032) (w 0x4612180108157 0x8c2064c45d05f1 0xdd432a40cd86c6 0x3a6231800681cf)))) (q (q (q (w 0x1a04fc09f000d 0xfc00340f388ee 0x3de21c8006807f 0x1a07fc43d000d) (w 0xed400341018506 0x41e1428006820b 0x1a084c287000d 0xa24003410b8516)) (q (w 0x4661978006821b 0x1a090c471000d 0x11bc003412d88da 0x1e2358006826f) (w 0x32088c1110019 0x494006410f821e 0x44e089800c824b 0x3209dc39d0019))) (q (q (w 0x34400640d781ae 0x4fe0ba800c81a3 0x3206fc0df0019 0x18400640d581aa) (w 0x4a6094800c80c3 0x3202ec05d0019 0xde4006414582ce 0x53e161800c828f)) (q (w 0xdfa006c12b0019 0xa0401f411d823a 0x3fc096412b8866 0x55e1b385c282a3) (w 0x76c008811304e5 0x1f603e812282b7 0x1512091c6b90b85 0x79c08b415d84ca))))))) (q (q (q (q (q (q (w 0x10208bc2fb00fe 0x4c3684165835e 0x16404f81648027 0x41c040416580da) (w 0x3a40a141078212 0x3a4003414381c2 0x54c00d400781c2 0xb61aa802c82cf)) (q (w 0x1fca0b5c35101b9 0x5ac1c54173847e 0x5d60ec826c82d7 0x5e601f80f30259) (w 0x5f602080070595 0x6ec04387470759 0x10ac174831309a2 0x9141218508810f))) (q (q (w 0xafc0de80b28303 0x57c0b340b388b6 0x57e14780270012 0x3dc0964167852a) (w 0xdcc177800b00da 0x17ec2d885a1010e 0x9dc14b81ff0d46 0x8cc11e845702ce)) (q (w 0x1b2c07c823f0482 0x57c14780270012 0x904119845b0072 0x2e36580f9047e) (w 0x8fc12080b30465 0x3e414780270012 0x8f4005814d0d96 0x41c0bc400b8d96)))) (q (q (q (w 0x9741494039813e 0x1aac000408784ae 0x7c0358317033a 0x12bc24e824b0492) (w 0x61058279054e 0xa5a059c10f04dd 0xecc00081610ed6 0x21a000c5210bc2)) (q (w 0x414982950116 0x682000c5210416 0x5d2045c0d70126 0x42c05940d7821a) (w 0xa3c13181a08167 0x57e13b816a829b 0x1c942a28153052a 0x5362d881a5029a))) (q (q (w 0x98c129800b0a89 0xa3c0d2814d0116 0x14841d1801a8117 0xa3c0d0808b0bc2) (w 0x8220a6c2630a8a 0x54c02f41618a42 0x5342f085210a8a 0x202045c2630116)) (q (w 0x43c040414d827e 0x3a40384167831e 0x35a038c121025a 0xd34226416b847a) (w 0x97c2e341758536 0x40409b408b8116 0x56e121815a82f3 0x47c12580850491))))) (q (q (q (q (w 0x30c0224085852e 0x92c124827b016a 0x7a42cc4045823e 0x6c30940b58116) (w 0x148408f4185816a 0x9dc04585990bc2 0x18408780b08313 0xc240ef84e704e2)) (q (w 0x51c0a780b18f56 0x6140c485b106a2 0x2d605a8612830b 0xc0c3d5810f011d) (w 0x171c14d80c70276 0x494138408f816a 0x4fc0a2808103b2 0x16c42e38101011e))) (q (q (w 0x2c2047c5c701e6 0x56c063813b0312 0x23c0458185005e 0x1484031408f8b62) (w 0x22c2cc808f0bc2 0x582058c01b0c26 0x9942e380b10bc2 0x4040e940b1811e)) (q (w 0xbfc2a24017802e 0x23c2f085210162 0x332047c08b0b32 0xec430d40b18232) (w 0x4b40708433007e 0x1f2421840b5826e 0x9241258761003e 0x27c30d86f3058a)))) (q (q (q (w 0x17d40c480b501d2 0x14840458599011e 0x21200fc22f0bc2 0x1484047801f008a) (w 0x1c342f0808b0b32 0x166405c815c803f 0x92c2e3808f0116 0x7e00f808b0b32)) (q (w 0x7a022c10d02a1 0x22c2cc85c70002 0x18dc10c83168003 0x178404780010d56) (w 0x62e3801f0a42 0x166404786bf02b9 0x202000c0010116 0x20200fc2130216))) (q (q (w 0x2c2042c16b0166 0x3dc003407f80fe 0x22c1b980128117 0xfc03e408f85de) (w 0x984177859080fb 0x66c10f40b180b2 0x21611e8084816b 0x6940fd805d0b3e)) (q (w 0x33611785ba8173 0x2e633480b90179 0xd3a05ec03f0599 0x19dc066410b8176) (w 0x33603680090002 0x16dc2c382ad0036 0x48a086c00109fe 0x634289835104ee)))))) (q (q (q (q (q (w 0x23c0d2859f0206 0x334131853500da 0x7c09b40cd821a 0x7e07080e9000e) (w 0x336000842d0199 0x1764021c0430491 0x8142e68042821b 0x10ac11780bd021a)) (q (w 0x26a021c6a30282 0x6ac019805d00a2 0x2cc06b808080a3 0x204087800c8137) (w 0x60402280d500c2 0x10c2c2809b08ae 0x3613180510066 0x3600684090179))) (q (q (w 0x19dc02183930b19 0x1f43f640338356 0x3433b80330812 0x2d2006c00904c6) (w 0x7ea019c2490282 0x10e299808500ba 0xcc29881a50356 0x9c29b84eb03ae)) (q (w 0x19dc11782008067 0x36036800d0012 0x1692028c17b00f1 0xe4c028801f0cee) (w 0xdb407080090356 0x4066800d00da 0xa540a5839e80a3 0x10241fa81c30066)))) (q (q (q (w 0x20c219803f04ee 0x14cc00f8007026e 0x14dc07080e900da 0x144004802709d6) (w 0x1e0668001001a 0x1a006c03f07b9 0x71a003c001085a 0x6c003401f8126)) (q (w 0x176428c82ac8067 0x314348808680a3 0xab4150829f0b9a 0x2f420486a301e2) (w 0x1640d7405180a2 0x50c04582ef0042 0x4019822f00a2 0x2a2028c0cd000e))) (q (q (w 0x840a18595040e 0x16142c680b10856 0x1c0288589045e 0x4056806d0002) (w 0xab4019405184c6 0x14427585370002 0x3741b980108067 0xcc29885330716)) (q (w 0x10b40668051000e 0x1d1c2ca40118002 0xd0c036808f008e 0x1be403580f90b1a) (w 0x1202019c01b02a6 0xd0c036808f008e 0x9e4019815f0b4a 0x13242fd82970df2))))) (q (q (q (q (w 0x6e07c801b02a6 0x6c0d5806d0725 0x440008007085a 0x53c2d44007819a) (w 0xcdc226814701ee 0x4240bb8101053a 0x2008c007020e 0x440038101002a)) (q (w 0x5609585948023 0x6e003829d0679 0x5b407f81750241 0x1c11b829d0036) (w 0x1e0008011085a 0x161c2db84ff0765 0x26a00dc2630023 0x7e4214805d08b6))) (q (q (w 0x1b4419480f70067 0x167c334813b018e 0x6e29a801b0012 0x6c2db84ff0559) (w 0x6e29a82630b0e 0x11e0b9877504a5 0x72028c729078d 0x2405c81550176)) (q (w 0x1aa400d401d800e 0x634025851280b3 0x694334859f0206 0x400d801d00b2) (w 0xd1c04885328037 0x3e148800e803b 0x5643558135078d 0x98c021404b8e0e)))) (q (q (q (w 0x6940d586770096 0x10e004802f0856 0xc4c0b882a1091d 0x82c351808704f2) (w 0x10ac12482af07c6 0x77c019404b8f02 0x4ec063859101ee 0x12c019c1ab0b0a)) (q (w 0x7fc09c821a80b3 0x1aac31b83c10f02 0x98c02c406182b2 0x7202cc42b00c2) (w 0x12c035c531034a 0x12e215806100b2 0xcac18b800f0ed5 0x3e35182e9023e))) (q (q (w 0x7ec0ea8129039d 0x17341c080550846 0xc421581ab001e 0x98c01982490322) (w 0x82c3b583428067 0xa5c31b81ff0d46 0x1dac10d405582b2 0xa5c31b81ff0416)) (q (w 0x10ac019805982b2 0x10ac00740338096 0xcc02c806b0a6e 0x922007c0430856) (w 0x9842c8403387c2 0xcc2c2813b018e 0x142019c40904c6 0xcc0ac803f0356)))))))) (q (q (q (q (q (q (q (w 0x19c019c409080e 0x14607285328097 0xcc028804b0a61 0x4021800f0812) (w 0x99a007c01b000e 0x2400580f9003e 0x3c0038169004e 0x10b4000400f8036)) (q (w 0x822007c00f0037 0xa8a00fc50b0b9a 0x9940074027847e 0x10e35f853a8067) (w 0xa6c09b813d0299 0x1160798101008a 0x1c40b381e1024d 0x115c2eb813f04da))) (q (q (w 0x3cc08080450536 0x97c007404b846e 0x16607d83c680a3 0xf1c16380fd05b1) (w 0x3bc07580030982 0x80c0c14003832a 0xc12d82590602 0xe13a824d01da)) (q (w 0xcf422b813f0135 0x11608080f3008a 0x6c01981870a66 0x13ac1564033801e) (w 0x413285310a6e 0xa019c033001e 0x34207832300b2 0x9d403b839b0b4a)))) (q (q (q (w 0x1684041805d04b2 0xa6c13b8101020e 0x1132001c18701e6 0x20407f818701e6) (w 0xf14191813f028a 0x20407f8121074e 0x5240a2813f0532 0x3c07986a30006)) (q (w 0x1c01980010036 0xc35f80328007 0x61c02285848007 0x36001801b001e) (w 0x5541e3832302fd 0x6c0038033001a 0x5200dc00f01e6 0x40409b812101d2))) (q (q (w 0x163439c8585074e 0xc01980010036 0x3c0798007001a 0x41409b400180a2) (w 0x374289400381d2 0x6dc06f8252800f 0x3e1ef8000801b 0xe200ac22b0001)) (q (w 0x6401f80f30132 0x1400a401b8002 0x11c0058252802b 0xf400c869b0366) (w 0xfc02040338002 0x404f803d0032 0xaf401680328073 0xf400c81b307d6))))) (q (q (q (q (w 0x6c00a80010732 0x58c11382ca805b 0x401e81b30072 0x14c413280148067) (w 0x9040134015805a 0x1a6c0d9803307d6 0x54000803d0032 0x662108000802b)) (q (w 0x2013c2b70001 0x107c000402d8366 0xe609980008067 0x2020c3d30001) (w 0xfbc000404587aa 0x1461f48000808f 0x202cc2bf0001 0x6d40004061857a))) (q (q (w 0x1ae0d1800080cf 0xbaa038c3ed0001 0x19bc0004077801e 0x1f63c3800080f3) (w 0x2040c7850001 0x1a5c00040838f42 0x21e3448000810b 0x2045c37b0001)) (q (w 0x2fc000408f8db2 0x26605080008123 0x201ec03d0001 0x3c179409b8262) (w 0x2860528000801f 0x2052c0a70001 0x32400040a7870a 0x2b605b80008153)))) (q (q (q (w 0x2058c77f0001 0x19400040b3825e 0x1a6034800080cb 0x2015c02b0001) (w 0x724000405b80b6 0x2de36d8000816b 0x201dc03b0001 0xeec000409d813a)) (q (w 0x63a280008173 0x1c2003c0d3000d 0x38c00340718106 0x5432580b4800f) (w 0x11c18681fa802b 0x18c17f853e816b 0x22405980508177 0x16dc004803d00c6))) (q (q (w 0x54017858709fe 0xf402840158036 0x5600a8089005a 0xf401f806d02f9) (w 0x13fc031401b813e 0x2940b2409f8b6e 0x1b400d83310122 0x6e01e803f0112)) (q (w 0xf612080d1038d 0x9200ac0150035 0x31c20d401b8d86 0x2c4047845308b6) (w 0xfe00c80b300f2 0x164203cc79500d1 0x20609d80c70102 0x22635186fb05fd)))))) (q (q (q (q (q (w 0x1e4044804b0a65 0x106a01fc03f0102 0xfa020c45b0082 0x2cc04e403f84be) (w 0x2cc00c805080f3 0x63c03d80528103 0x20422d808984e6 0x2cc03c837d071a)) (q (w 0x14fc17f8019030e 0x5428a85d50b26 0xfe12f803f0b56 0x116c02081130111) (w 0x5400c805108a6 0x1060c380b300f2 0x8d4029818b04e5 0x11408d824302ce))) (q (q (w 0x14e08982fb0032 0x75403a818b0f35 0x45c17b8177009e 0x83417d801900a6) (w 0xbda027c0150226 0x834027806b00ce 0x640478590809f 0x2ea027c04f013a)) (q (w 0x1c1c02780538d46 0x49c065404f868e 0xc6c0f1816704e6 0x14c28481810222) (w 0x1ac00c83470e0e 0x10401f804f00ce 0xa3c0f485848083 0xaa201fc041007e)))) (q (q (q (w 0xf422d8045001a 0x34406f80b8801b 0xfa01ec25300a2 0xc4043403f84be) (w 0x2ac132803e8083 0x13e201811c807f 0x41408480a301cd 0x3a4079804f0006)) (q (w 0x64034803f046e 0x14c437785928007 0xfc001801b8036 0x193406c400384be) (w 0x1acc2ca832301de 0x5401381550d7e 0x9240c88046809f 0xc013804f0a62))) (q (q (w 0xfc00d8019007e 0xe055826504be 0x17403d805703a9 0x2cc0fd805903ee) (w 0x5411b80030116 0x2cc01980b48037 0x14201fc003030e 0xfa022c045033e)) (q (w 0x6c01f404f868e 0x404a401b8066 0x1124028833901fe 0xcc05980990162) (w 0x6c01280f3030e 0xe9c0bc40018006 0x14c407987390b0a 0x602780008037))))) (q (q (q (q (w 0x96000804b0b09 0x12c2d082ff0a65 0x9601280010d46 0x3a401fc7490b29) (w 0xc2c685310036 0x30c060401b802a 0x1d8412585370097 0x9400d86a30d7e)) (q (w 0x29a000c2650002 0x1b74285401b80d6 0x1612012c015006e 0xa7407080e902f2) (w 0xc2c68531007e 0x169201bc0150002 0xc0218003002e 0x50c2d5403f8002))) (q (q (w 0x8429985ad0d1e 0x1d242994043802a 0xc00b8043002a 0x2dc1b987ac8007) (w 0x92435f81910a7e 0xdc01f80030d86 0x414e80330632 0x612f8265046e)) (q (w 0xbfc2c3400384ce 0x5e00085b709fe 0xe201bc02d04a5 0x31c041400d801a) (w 0x2cc045808f0073 0x1a3c2c3403f8066 0xfc0048033001a 0x161a006c0010a6a)))) (q (q (q (w 0x435f859f031a 0x14d402c80450a26 0x22c0598033001a 0x42c004403f8002) (w 0x14d404582ab007e 0x11a006c001001a 0x5c050802d0072 0x3401980010a6a)) (q (w 0x1d241a981568073 0x2a401380210b76 0x1ce41d3804700fa 0x40198017005a) (w 0x3429a8039002a 0x1d2400a40398002 0x842dd81430b86 0x429a80390076))) (q (q (w 0x116c01e4039802a 0xcc00b802d00a2 0x3401c80090dde 0x1c2006c0010a6a) (w 0x19405680070e3e 0x69401383730372 0xe2404c40078002 0x6402340178116)) (q (w 0x12c1254019804e 0xdc00140278ec2 0xc049800d0016 0xc016801c8017) (w 0x340b4801d8016 0x18dc0af8532806f 0xdc001801d001a 0xc01680188073))))))) (q (q (q (q (q (w 0xc9413483128033 0xf1c31b82170432 0x56400c853b052e 0xe401b84eb0a6e) (w 0x4da00cc00d003a 0xc64009803500fa 0xc01680330142 0x132413b8297042a)) (q (w 0x2c006815300da 0x5a005c0010032 0x50c2a082c500da 0xc003853b0042) (w 0x1c29d840d002a 0x5400c800b0006 0x52c0628096800f 0x7400a805f0cba))) (q (q (w 0x8429d81430a82 0x13ac29b80070076 0x54006800b0032 0xcc1558046800f) (w 0x24001802d0692 0x3e4001c001000e 0x176c037816e800f 0x116c2cf831d00ee)) (q (w 0x16402886d10a26 0x2cc058808f008a 0x103401985b70116 0x400a809b0b76) (w 0x644053400b8006 0x3d406382490172 0x3a419d8377010a 0x54001809b0042)))) (q (q (q (w 0x65c3e580c0801b 0x170c16282490496 0x16ec27f85b7001a 0x5400080030136) (w 0x161c019800b004e 0x3600085b709fe 0xa8c04180f703b9 0x21407a80c706ae)) (q (w 0x84074833b06ee 0x4e00a800300b6 0x16b413b811509e9 0x2cc08f804500b2) (w 0x14642ec80330116 0x31c26240178b2a 0x22c0598061016e 0xec200cc00300b6))) (q (q (w 0xaac16a832305a6 0x103401981ab0116 0x5c00c8015058a 0x3402a800d0026) (w 0x2e400d82a28027 0x21407a80c706ae 0x84074833b06ee 0x5e00a80030082)) (q (w 0x6628c85d90609 0xa7c3ed869100e5 0x1034105865d0412 0x93a00dc015058a) (w 0x1c16b8049032e 0x64012801a800f 0xcc00b801f085e 0x3400980030082))))) (q (q (q (q (w 0x660008004802f 0x6435581ef0491 0x360068013002e 0x62005c0550015) (w 0xc4057800b0496 0xa005c003001a 0x2e005800d84c6 0xac05980b70105)) (q (w 0x4e001800b04d6 0x2dc05380830e3d 0xc005837304d6 0x92400c40178066) (w 0xcc00b80130322 0x1422005c00b06e6 0x3e00c800f008a 0x36c00787950015))) (q (q (w 0x34001800b019e 0x2c00080088017 0x2c01780108013 0x752007c0090002) (w 0x2cc0268029011a 0x262008c003002a 0x3c008802300da 0x2c01981ab0116)) (q (w 0x24000809f001f 0x46000800f000a 0x10d2004c0630011 0x1f6c32e800707f2) (w 0xa8414f85cd081a 0x1e00a86a30012 0x1b403f82250725 0x4401780070006)))) (q (w 0x2c000800f000a 0x1a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h27 h28 h30 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h110 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1139 7),Z2644,Z4119⟩,⟨(R u71 (R Z333 u69 69) 71),Z1582,Z3319,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3910,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z808,Z2264,Z4012,Z808⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1212 120),(R u84 Z2689 84),(R Z4152 u63 63)⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),(R u37 (R u1 Z1672 1) 37),Z3412,(R (R (R Z410 u25 25) u41 41) u137 137)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u101 (R u71 Z2000 71) 101),Z3927,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z892 84),(R (R u110 Z2378 110) u126 126),(R Z4051 u29 29),(R u84 Z892 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1271 121),Z2850,(R u71 (R u65 Z126 65) 71)⟩,⟨Z456,Z1760,Z3644,Z456⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3952,(R u71 Z745 71)⟩,⟨(R u27 Z932 27),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4070,(R u27 Z932 27)⟩⟩,⟨⟨Z290,(R u92 Z1432 92),(R u121 Z3036 121),Z290⟩,⟨Z485,Z1867,Z3824,Z485⟩,⟨Z778,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3973,Z778⟩,⟨Z1060,(R u54 Z2554 54),Z4091,Z1060⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),(R u60 Z2649 60),Z4123⟩,⟨(R u7 Z341 7),Z1594,Z3327,(R u7 Z341 7)⟩,⟨Z594,(R u110 (R u101 Z1933 101) 110),Z3914,Z594⟩,⟨(R u65 Z847 65),(R u110 (R u101 Z2304 101) 110),Z4020,(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1219 84),(R (R Z2748 u118 118) u125 125),(R u65 Z68 65)⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1704 65) 101),Z3446,(R u65 Z424 65)⟩,⟨(R u110 Z693 110),(R Z2034 u56 56),(R Z3937 u63 63),(R u110 Z693 110)⟩,⟨Z899,Z2389,(R Z4055 u29 29),Z899⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u120 (R Z2907 u118 118) 120),(R Z162 u20 20)⟩,⟨Z461,Z1799,Z3666,Z461⟩,⟨Z758,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),(R Z3959 u63 63),Z758⟩,⟨(R u84 Z947 84),(R u110 Z2465 110),Z4074,(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z306 7),Z1487,Z3257,(R u7 Z306 7)⟩,⟨Z493,(R u37 Z1873 37),Z3868,Z493⟩,⟨Z788,Z2218,Z3999,Z788⟩,⟨(R Z1075 u69 69),(R (R Z2589 u118 118) u122 122),(R Z4101 u63 63),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),(R u120 Z2674 120),Z4133⟩,⟨(R u71 Z361 71),Z1614,Z3359,(R u71 Z361 71)⟩,⟨Z631,Z1958,Z3919,Z631⟩,⟨Z864,(R u110 Z2356 110),Z4024,Z864⟩⟩,⟨⟨Z87,(R u120 Z1223 120),(R (R u54 (R Z2776 u53 53) 54) u56 56),Z87⟩,⟨Z443,Z1729,Z3501,Z443⟩,⟨(R u7 Z713 7),(R u120 Z2054 120),Z3942,(R u7 Z713 7)⟩,⟨(R u84 Z904 84),Z2414,(R Z4059 u29 29),(R u84 Z904 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u92 Z1317 92),(R u120 (R Z2911 u118 118) 120),(R u84 Z184 84)⟩,⟨Z472,Z1818,Z3752,Z472⟩,⟨Z768,(R u110 Z2148 110),Z3965,Z768⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u121 Z2516 121),Z4082,(R u92 (R u84 Z1011 84) 92)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1497 u94 94) u125 125),(R Z3261 u125 125),(R u7 Z316 7)⟩,⟨(R u27 Z512 27),(R u101 Z1891 101),Z3898,(R u27 Z512 27)⟩,⟨Z796,Z2222,Z4004,Z796⟩,⟨Z1103,Z2594,Z4105,Z1103⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1196,(R u120 (R u84 Z2680 84) 120),Z4140⟩,⟨(R u71 Z370 71),(R u92 Z1638 92),Z3385,(R u71 Z370 71)⟩,⟨Z644,(R u37 (R u7 Z1974 7) 37),Z3923,Z644⟩,⟨Z882,(R u110 Z2368 110),Z4028,Z882⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 (R u84 Z1227 84) 120),(R u120 Z2834 120),(R u7 (R u1 Z100 1) 7)⟩,⟨Z452,Z1753,Z3608,Z452⟩,⟨(R u7 Z725 7),Z2059,Z3947,(R u7 Z725 7)⟩,⟨Z908,Z2430,Z4066,Z908⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R u121 Z2942 121),(R Z270 u5 5)⟩,⟨Z479,(R (R Z1843 u44 44) u164 164),Z3810,Z479⟩,⟨Z774,Z2170,Z3969,Z774⟩,⟨Z1051,(R u121 Z2529 121),Z4087,Z1051⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1558 27),(R u120 Z3310 120),(R u71 Z321 71)⟩,⟨Z546,(R u101 Z1899 101),Z3904,Z546⟩,⟨Z800,Z2254,Z4008,Z800⟩,⟨(R (R Z1126 u94 94) u118 118),Z2636,Z4114,(R (R Z1126 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1146 7),Z2645,Z4120⟩,⟨Z334,Z1583,Z3321,Z334⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u54 (R u37 Z1908 37) 54),Z3911,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z814 1),Z2267,(R Z4016 u63 63),(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1213 84),(R u120 (R u84 Z2692 84) 120),Z4153⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1692 65) 101),Z3413,(R u65 Z415 65)⟩,⟨Z680,Z2011,Z3928,Z680⟩,⟨(R u84 Z894 84),(R (R u110 Z2379 110) u126 126),(R Z4052 u29 29),(R u84 Z894 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1279 121),Z2858,(R u71 (R u65 Z127 65) 71)⟩,⟨Z457,Z1765,Z3661,Z457⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z3953,(R u71 Z746 71)⟩,⟨(R u27 Z935 27),(R (R (R Z2459 u46 46) u64 64) u176 176),Z4071,(R u27 Z935 27)⟩⟩,⟨⟨Z293,(R u92 (R u84 Z1434 84) 92),(R u121 Z3037 121),Z293⟩,⟨Z486,Z1868,Z3825,Z486⟩,⟨Z780,Z2201,Z3974,Z780⟩,⟨Z1064,(R u54 Z2560 54),Z4092,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),Z2650,(R Z4130 u63 63)⟩,⟨(R u7 Z342 7),Z1595,Z3328,(R u7 Z342 7)⟩,⟨(R (R (R Z623 u5 5) u29 29) u45 45),(R u110 (R u101 Z1936 101) 110),Z3915,(R (R (R Z623 u5 5) u29 29) u45 45)⟩,⟨(R u65 Z849 65),(R u110 (R u101 Z2307 101) 110),Z4021,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1220 84),(R u62 (R u54 Z2770 54) 62),(R u65 Z69 65)⟩,⟨(R u65 Z428 65),Z1712,Z3469,(R u65 Z428 65)⟩,⟨(R Z699 u94 94),(R u120 Z2049 120),(R Z3938 u63 63),(R Z699 u94 94)⟩,⟨(R u84 Z901 84),(R (R Z2406 u45 45) u63 63),(R Z4056 u29 29),(R u84 Z901 84)⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R u120 (R Z2908 u118 118) 120),(R Z164 u20 20)⟩,⟨Z462,Z1813,Z3670,Z462⟩,⟨Z761,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z3961,Z761⟩,⟨(R u84 Z950 84),Z2470,(R Z4078 u63 63),(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z311 7),Z1490,(R Z3258 u125 125),(R u7 Z311 7)⟩,⟨(R u27 Z496 27),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3895,(R u27 Z496 27)⟩,⟨Z791,Z2219,(R Z4001 u29 29),Z791⟩,⟨Z1076,(R Z2591 u122 122),(R Z4102 u63 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1175 71),Z2676,Z4134⟩,⟨(R u71 Z364 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3372,(R u71 Z364 71)⟩,⟨Z635,(R u37 (R u7 Z1962 7) 37),Z3920,Z635⟩,⟨Z869,(R u110 Z2359 110),Z4025,Z869⟩⟩,⟨⟨Z88,(R u120 Z1224 120),Z2806,Z88⟩,⟨Z444,Z1750,Z3525,Z444⟩,⟨(R u7 Z714 7),Z2055,(R Z3944 u29 29),(R u7 Z714 7)⟩,⟨(R u84 Z905 84),Z2418,(R Z4060 u29 29),(R u84 Z905 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1339 u94 94) u122 122),(R u121 Z2936 121),(R u84 Z186 84)⟩,⟨Z476,Z1831,Z3754,Z476⟩,⟨Z770,(R u110 Z2154 110),Z3966,Z770⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u121 Z2519 121),Z4083,(R u92 (R u84 Z1014 84) 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u94 94) u125 125),(R Z3263 u125 125),(R u7 (R Z317 u5 5) 7)⟩,⟨Z520,(R u101 Z1892 101),Z3901,Z520⟩,⟨Z797,Z2250,Z4005,Z797⟩,⟨Z1108,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4107,Z1108⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1205 u20 20) u56 56),(R u84 Z2683 84),Z4141⟩,⟨Z386,(R Z1656 u94 94),Z3386,Z386⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1988 71) 101),Z3924,(R Z647 u69 69)⟩,⟨Z884,(R u110 Z2370 110),Z4029,Z884⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1228 120),(R u120 Z2837 120),(R u7 (R u1 Z101 1) 7)⟩,⟨Z453,Z1754,Z3609,Z453⟩,⟨(R u71 Z739 71),(R u121 Z2093 121),Z3948,(R u71 Z739 71)⟩,⟨Z909,Z2432,Z4067,Z909⟩⟩,⟨⟨Z285,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u121 Z2943 121),Z285⟩,⟨Z481,Z1845,Z3820,Z481⟩,⟨Z775,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3970,Z775⟩,⟨Z1054,(R u121 Z2532 121),Z4088,Z1054⟩⟩,⟨⟨(R u71 Z327 71),(R u27 Z1559 27),(R (R Z3313 u124 124) u126 126),(R u71 Z327 71)⟩,⟨Z547,(R u101 Z1901 101),(R Z3907 u29 29),Z547⟩,⟨Z802,Z2256,Z4009,Z802⟩,⟨(R (R Z1128 u94 94) u118 118),Z2641,Z4115,(R (R Z1128 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1148 7),Z2646,Z4121⟩,⟨(R u7 Z339 7),Z1588,Z3322,(R u7 Z339 7)⟩,⟨(R u92 Z580 92),(R u37 Z1909 37),Z3912,(R u92 Z580 92)⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R Z2274 u124 124),(R Z4018 u29 29),(R (R (R Z833 u25 25) u49 49) u145 145)⟩⟩,⟨⟨(R u65 Z65 65),(R u120 (R u84 Z1215 84) 120),(R u101 Z2742 101),(R Z4157 u63 63)⟩,⟨(R u65 Z418 65),(R u101 (R u65 Z1698 65) 101),Z3417,(R u65 Z418 65)⟩,⟨(R u110 Z682 110),Z2022,Z3929,(R u110 Z682 110)⟩,⟨Z895,(R (R u110 Z2381 110) u126 126),(R Z4053 u29 29),Z895⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R u120 Z2904 120),Z141⟩,⟨Z459,Z1773,Z3663,Z459⟩,⟨(R u71 Z751 71),(R u121 Z2109 121),Z3954,(R u71 Z751 71)⟩,⟨(R Z940 u20 20),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4072,(R Z940 u20 20)⟩⟩,⟨⟨(R Z295 u69 69),(R u92 (R u84 Z1437 84) 92),(R u121 Z3039 121),(R Z295 u69 69)⟩,⟨Z487,Z1869,Z3854,Z487⟩,⟨Z785,Z2203,Z3975,Z785⟩,⟨Z1067,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4093,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1169 71),(R u60 Z2655 60),(R Z4131 u63 63)⟩,⟨(R u7 Z343 7),(R Z1604 u91 91),Z3351,(R u7 Z343 7)⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),(R u101 Z1938 101),Z3916,(R (R (R Z625 u5 5) u29 29) u45 45)⟩,⟨(R u65 Z856 65),(R u110 (R u101 Z2311 101) 110),Z4022,(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 (R u84 Z1221 84) 120),(R u62 (R u54 Z2771 54) 62),(R u65 Z70 65)⟩,⟨Z436,Z1726,Z3488,Z436⟩,⟨Z705,(R u120 Z2051 120),Z3939,Z705⟩,⟨(R u84 Z902 84),(R (R Z2408 u45 45) u63 63),(R Z4057 u29 29),(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u120 (R Z2909 u118 118) 120),(R u84 Z181 84)⟩,⟨Z467,Z1814,Z3689,Z467⟩,⟨Z764,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3962,Z764⟩,⟨(R Z969 u91 91),Z2471,Z4079,(R Z969 u91 91)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z1495 u94 94) u125 125),(R Z3259 u125 125),(R u7 Z312 7)⟩,⟨(R u27 Z499 27),(R u101 Z1889 101),Z3896,(R u27 Z499 27)⟩,⟨Z794,Z2220,Z4002,Z794⟩,⟨Z1088,(R (R Z2592 u118 118) u122 122),Z4103,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,(R u84 Z2677 84),Z4135⟩,⟨(R u71 Z367 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3382,(R u71 Z367 71)⟩,⟨Z637,(R u37 (R u7 Z1971 7) 37),Z3921,Z637⟩,⟨Z873,(R u110 Z2362 110),Z4026,Z873⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1225 84),(R (R (R Z2830 u53 53) u56 56) u63 63),(R u7 (R u1 Z89 1) 7)⟩,⟨Z446,Z1751,Z3545,Z446⟩,⟨(R u7 Z722 7),(R u120 Z2056 120),Z3945,(R u7 Z722 7)⟩,⟨(R u84 Z906 84),Z2420,(R (R Z4064 u29 29) u63 63),(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u27 Z1358 27),(R u121 Z2937 121),(R u84 Z187 84)⟩,⟨Z477,(R (R Z1839 u44 44) u164 164),Z3756,Z477⟩,⟨Z771,(R u110 Z2161 110),Z3967,Z771⟩,⟨(R u84 Z1019 84),(R u121 Z2523 121),Z4085,(R u84 Z1019 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z1499 u125 125),(R u120 Z3298 120),(R u71 Z319 71)⟩,⟨Z523,(R u101 Z1895 101),Z3902,Z523⟩,⟨Z798,Z2251,Z4006,Z798⟩,⟨(R Z1123 u94 94),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4108,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1209 84),(R u120 Z2685 120),Z4147⟩,⟨Z387,Z1659,Z3388,Z387⟩,⟨Z652,(R u101 (R u71 Z1997 71) 101),Z3925,Z652⟩,⟨(R Z887 u20 20),(R u110 Z2373 110),(R Z4033 u63 63),(R Z887 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1268 121),(R u120 Z2841 120),(R u71 (R u65 Z115 65) 71)⟩,⟨Z454,Z1755,Z3610,Z454⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),Z3949,(R u71 Z740 71)⟩,⟨Z910,Z2435,Z4068,Z910⟩⟩,⟨⟨Z287,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2944 121),Z287⟩,⟨Z482,Z1851,Z3821,Z482⟩,⟨Z776,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3971,Z776⟩,⟨Z1056,Z2537,Z4089,Z1056⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1577 u29 29) u63 63),Z3317,(R u71 Z328 71)⟩,⟨Z551,(R u101 (R Z1904 u69 69) 101),(R Z3908 u29 29),Z551⟩,⟨Z803,Z2260,Z4010,Z803⟩,⟨(R u7 Z1135 7),Z2642,Z4116,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1149 7),Z2647,Z4122⟩,⟨(R u7 Z340 7),Z1589,Z3324,(R u7 Z340 7)⟩,⟨(R u92 Z592 92),(R u54 (R u37 Z1911 37) 54),Z3913,(R u92 Z592 92)⟩,⟨(R u65 Z843 65),(R Z2275 u124 124),Z4019,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1217 120),(R u101 Z2745 101),(R Z4161 u63 63)⟩,⟨(R u65 Z422 65),(R u101 (R u65 Z1703 65) 101),Z3443,(R u65 Z422 65)⟩,⟨(R u110 Z685 110),Z2029,Z3930,(R u110 Z685 110)⟩,⟨Z897,Z2382,(R Z4054 u29 29),Z897⟩⟩,⟨⟨Z159,Z1288,(R u120 (R Z2906 u118 118) 120),Z159⟩,⟨Z460,Z1791,Z3665,Z460⟩,⟨Z754,Z2117,Z3955,Z754⟩,⟨(R u84 Z944 84),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4073,(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z303 7),(R (R u92 (R Z1443 u91 91) 92) u124 124),Z3245,(R u7 Z303 7)⟩,⟨Z490,Z1870,Z3866,Z490⟩,⟨Z787,Z2217,(R Z3979 u63 63),Z787⟩,⟨(R Z1072 u69 69),(R (R Z2588 u118 118) u122 122),Z4094,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1171 71),(R u60 Z2661 60),Z4132⟩,⟨(R u7 Z344 7),Z1606,Z3353,(R u7 Z344 7)⟩,⟨Z628,(R u110 (R u101 Z1940 101) 110),Z3918,Z628⟩,⟨Z859,(R u101 Z2317 101),Z4023,Z859⟩⟩,⟨⟨(R u65 Z71 65),Z1222,(R u62 (R u54 Z2773 54) 62),(R u65 Z71 65)⟩,⟨Z440,Z1728,Z3489,Z440⟩,⟨(R u7 Z710 7),(R u120 Z2053 120),Z3941,(R u7 Z710 7)⟩,⟨(R u84 Z903 84),Z2411,(R Z4058 u29 29),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u120 Z2910 120),(R u84 Z183 84)⟩,⟨Z470,Z1817,Z3696,Z470⟩,⟨Z765,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R Z3964 u29 29),Z765⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2486,Z4080,(R u92 (R u84 Z1004 84) 92)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1496 u94 94) u125 125),(R Z3260 u125 125),(R u7 Z315 7)⟩,⟨(R u27 Z503 27),(R u101 Z1890 101),Z3897,(R u27 Z503 27)⟩,⟨Z795,Z2221,Z4003,Z795⟩,⟨(R u54 Z1089 54),(R (R Z2593 u118 118) u122 122),Z4104,(R u54 Z1089 54)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1184,(R u120 Z2679 120),(R Z4139 u63 63)⟩,⟨(R u71 Z368 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3384,(R u71 Z368 71)⟩,⟨Z641,(R u37 (R u7 Z1973 7) 37),Z3922,Z641⟩,⟨Z881,(R u110 Z2366 110),Z4027,Z881⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 (R u84 Z1226 84) 120),(R u120 Z2833 120),(R u7 (R u1 Z99 1) 7)⟩,⟨Z450,Z1752,Z3551,Z450⟩,⟨(R u7 Z723 7),(R u120 Z2057 120),Z3946,(R u7 Z723 7)⟩,⟨Z907,Z2427,Z4065,Z907⟩⟩,⟨⟨Z189,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R u121 Z2938 121),Z189⟩,⟨Z478,(R (R Z1842 u44 44) u164 164),Z3757,Z478⟩,⟨Z772,(R Z2167 u122 122),Z3968,Z772⟩,⟨(R (R (R Z1047 u5 5) u29 29) u53 53),(R u121 Z2525 121),Z4086,(R (R (R Z1047 u5 5) u29 29) u53 53)⟩⟩,⟨⟨(R u71 Z320 71),Z1553,(R u120 Z3299 120),(R u71 Z320 71)⟩,⟨(R Z540 u91 91),(R u101 Z1898 101),Z3903,(R Z540 u91 91)⟩,⟨Z799,Z2253,Z4007,Z799⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z4113 u63 63),(R (R Z1124 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1210,(R u120 (R u84 Z2686 84) 120),Z4148⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1666 1) 37),Z3390,(R u1 Z389 1)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u101 (R u71 Z1999 71) 101),Z3926,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z891 84),(R (R u110 Z2376 110) u126 126),(R Z4050 u29 29),(R u84 Z891 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1270 121),Z2843,(R u71 (R u65 Z125 65) 71)⟩,⟨Z455,Z1758,Z3613,Z455⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3951,(R u71 Z742 71)⟩,⟨Z917,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4069,Z917⟩⟩,⟨⟨Z289,(R u92 (R u84 Z1431 84) 92),(R (R (R u121 Z2945 121) u122 122) u125 125),Z289⟩,⟨Z483,Z1865,Z3823,Z483⟩,⟨Z777,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3972,Z777⟩,⟨Z1058,Z2541,Z4090,Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1581,Z3318,(R u71 Z330 71)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1905,Z3909,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z804,Z2262,Z4011,Z804⟩,⟨(R u7 Z1137 7),Z2643,Z4118,(R u7 Z1137 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
