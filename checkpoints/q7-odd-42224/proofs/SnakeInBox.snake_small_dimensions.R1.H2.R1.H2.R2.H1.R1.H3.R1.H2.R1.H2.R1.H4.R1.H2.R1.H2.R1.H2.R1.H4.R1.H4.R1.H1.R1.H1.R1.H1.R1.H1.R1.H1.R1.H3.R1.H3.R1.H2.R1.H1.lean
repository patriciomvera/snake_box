import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2294277 : Store4 := (node (node (node (node (node (lf 155653) (lf 132504104607913) (lf 130857454854310) (lf 3473785)) (node (lf 15944596496403) (lf 35738356260897) (lf 3080313) (lf 136352327729216)) (node (lf 6375596059) (lf 16174948553) (lf 3244315) (lf 6375596059)) (node (lf 127005875298467) (lf 12765570287955625000986) (lf 3539273) (lf 127005875298467))) (node (node (lf 11074183301) (lf 12953510041) (lf 7449976939) (lf 109961363914776)) (node (lf 30238650343447) (lf 5704818693) (lf 17248952545) (lf 30238650343447)) (node (lf 53328528777241) (lf 1531270608053633044) (lf 3408169) (lf 53328528777241)) (node (lf 7181017131) (lf 1810589) (lf 3359063) (lf 7181017131))) (node (node (lf 24740957921293) (lf 1414164371881672730) (lf 7584211047) (lf 109962437656616)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 3416479) (lf 1261021641035644936)) (node (lf 7084274890716363292816) (lf 122060287959190) (lf 3424567) (lf 7084274890716363292816)) (node (lf 7449468971) (lf 53332555735073) (lf 3490145) (lf 7449468971))) (node (node (lf 3288604689) (lf 4362592287) (lf 13577312605488510795824) (lf 1966192)) (node (lf 1286173) (lf 1712269) (lf 3326223) (lf 1286173)) (node (lf 3020234789) (lf 123709622493337) (lf 3506497) (lf 3020234789)) (node (lf 62125695672361) (lf 7315677253) (lf 3309935) (lf 62125695672361)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 136905372803303) (lf 3219847)) (node (lf 46731190542357) (lf 11806208975238779502624) (lf 1941693) (lf 117661971955796)) (node (lf 14966595743) (lf 5839167571) (lf 3522847) (lf 14966595743)) (node (lf 26940786663461) (lf 51133398294557) (lf 3260747) (lf 26940786663461))) (node (node (lf 22541666164741) (lf 16711606425) (lf 1941613) (lf 92369446043676)) (node (lf 10256632915856673923090) (lf 1630279) (lf 141303956250817) (lf 10256632915856673923090)) (node (lf 35736342700049) (lf 120960776315028) (lf 3522857) (lf 35736342700049)) (node (lf 1417261) (lf 53332690001951) (lf 3539287) (lf 1417261))) (node (node (lf 10537279629) (lf 4362575917) (lf 7449960495) (lf 1409068)) (node (lf 10268893333) (lf 1477224663142137864) (lf 3547567) (lf 10268893333)) (node (lf 3422855203) (lf 123709622509781) (lf 3359035) (lf 3422855203)) (node (lf 16040468655) (lf 1585320401323032608) (lf 3391845) (lf 16040468655))) (node (node (lf 10805715081) (lf 4362592303) (lf 9445818464107210014896) (lf 116560447045686)) (node (lf 51131384602653) (lf 1941725) (lf 3277077) (lf 51131384602653)) (node (lf 92370051022980) (lf 136904298930377) (lf 3195205) (lf 92370051022980)) (node (lf 35737416572945) (lf 195720318304324) (lf 3441009) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 136904835915945) (lf 3408255)) (node (lf 117108525670547) (lf 12953559217) (lf 25636487262) (lf 136353804124246)) (node (lf 1318945) (lf 5839151123) (lf 3457315) (lf 1318945)) (node (lf 1333091880732508196) (lf 15101305045) (lf 3244369) (lf 1333091880732508196))) (node (node (lf 40133852274697) (lf 16711491737) (lf 7584194605) (lf 109961632350236)) (node (lf 118209782210711) (lf 179227241136199) (lf 3195139) (lf 118209782210711)) (node (lf 87045020344130017658339344) (lf 52232641372183) (lf 3326251) (lf 87045020344130017658339344)) (node (lf 59926403915789) (lf 6376054815) (lf 3211615) (lf 59926403915789))) (node (node (lf 385055) (lf 1423172670715166748) (lf 16108085422) (lf 131952938975276)) (node (lf 14563877001) (lf 8560226109437932765320) (lf 3326217) (lf 14563877001)) (node (lf 87650737709102135901454371) (lf 123709622509769) (lf 3522875) (lf 87650737709102135901454371)) (node (lf 26941189365801) (lf 9445746397716005126304) (lf 3424615) (lf 26941189365801))) (node (node (lf 1812111379) (lf 516151) (lf 811059) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3326231) (lf 8117414157133615939732)) (node (lf 30239724216359) (lf 9150593986187843240136) (lf 3260743) (lf 30239724216359)) (node (lf 91880723694654925561987088) (lf 1892455) (lf 3391859) (lf 91880723694654925561987088)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 132506789159081) (lf 3539327)) (node (lf 1237015) (lf 1613893) (lf 210014103650366) (lf 1237015)) (node (lf 53328528793625) (lf 46734814781461) (lf 3260711) (lf 53328528793625)) (node (lf 15637749925) (lf 15101304989) (lf 3375445) (lf 15637749925))) (node (node (lf 9740205152083120300036) (lf 136351657033880) (lf 1941677) (lf 136349911810076)) (node (lf 18143619768329) (lf 15436792007) (lf 3285391) (lf 18143619768329)) (node (lf 106113677893785) (lf 1540282755446259734) (lf 3309873) (lf 106113677893785)) (node (lf 8707709976289488486540) (lf 1843297) (lf 3375457) (lf 8707709976289488486540))) (node (node (lf 11678236816) (lf 12684992669) (lf 62129856946225) (lf 1736788)) (node (lf 6107144219) (lf 22146793562) (lf 3211535) (lf 6107144219)) (node (lf 24741763391523) (lf 119311441666201) (lf 3375425) (lf 24741763391523)) (node (lf 62125695688745) (lf 876643) (lf 3178861) (lf 62125695688745))) (node (node (lf 10134659219) (lf 4228309023) (lf 3080313) (lf 117660629778496)) (node (lf 4228128799) (lf 62128917192721) (lf 3473689) (lf 4228128799)) (node (lf 10846928735012546469922) (lf 6241869907) (lf 3408201) (lf 10846928735012546469922)) (node (lf 106114751766697) (lf 1612349146650951718) (lf 3375481) (lf 106114751766697))))) (node (node (node (node (lf 286725) (lf 132504104607889) (lf 127558852591782) (lf 3506553)) (node (lf 46730922074131) (lf 11806208975238779502624) (lf 17249018073) (lf 116561655005256)) (node (lf 4228112407) (lf 16175079633) (lf 3277083) (lf 4228112407)) (node (lf 127005875364007) (lf 1810525) (lf 3162443) (lf 127005875364007))) (node (node (lf 13221666949) (lf 16711688375) (lf 7315742763) (lf 116558433779736)) (node (lf 47830836387863) (lf 1459212463588810756) (lf 17248952513) (lf 47830836387863)) (node (lf 35736342732817) (lf 1531274456545656852) (lf 3424553) (lf 35736342732817)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3424599) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 1414163271698956314) (lf 62129856897071) (lf 116559507521576)) (node (lf 1261025489527685128) (lf 1477224663142154308) (lf 3449251) (lf 1261025489527685128)) (node (lf 8265006124671624741008) (lf 118761685827734) (lf 3473719) (lf 8265006124671624741008)) (node (lf 7449468967) (lf 1585320401457348688) (lf 3514795) (lf 7449468967))) (node (node (lf 5436088337) (lf 532543) (lf 1657386792661942320) (lf 2031736)) (node (lf 51129237069845) (lf 1810629) (lf 3457297) (lf 51129237069845)) (node (lf 2751766533) (lf 136903762026697) (lf 3522881) (lf 2751766533)) (node (lf 35737416605713) (lf 7315677221) (lf 3342703) (lf 35737416605713)))) (node (node (node (lf 1335429) (lf 417827) (lf 132506789404873) (lf 3416479)) (node (lf 46730922074117) (lf 1441187619047604256) (lf 1810621) (lf 123159530176596)) (node (lf 12819095707) (lf 6107603027) (lf 3178785) (lf 12819095707)) (node (lf 22542605918217) (lf 53332555767837) (lf 3342667) (lf 22542605918217))) (node (node (lf 40133852209157) (lf 12953395353) (lf 7584194667) (lf 1277980)) (node (lf 10256777031044749778962) (lf 56630687899719) (lf 1157561459784024256) (lf 10256777031044749778962)) (node (lf 53328528744465) (lf 120960574849172) (lf 3162411) (lf 53328528744465)) (node (lf 33538393350181) (lf 6510338079) (lf 3359067) (lf 33538393350181))) (node (node (lf 10537246853) (lf 4362575901) (lf 7449927727) (lf 100067101294636)) (node (lf 14563877013) (lf 128107668906183) (lf 3383707) (lf 14563877013)) (node (lf 6644080675) (lf 119311441764553) (lf 3391803) (lf 6644080675)) (node (lf 16040452267) (lf 141302345441441) (lf 3457381) (lf 16040452267))) (node (node (lf 11879456905) (lf 4362592287) (lf 9445818464107209818288) (lf 117659958689846)) (node (lf 85837127663781805736280084) (lf 1810573) (lf 3211543) (lf 85837127663781805736280084)) (node (lf 1368103) (lf 123709622395033) (lf 3227973) (lf 1368103)) (node (lf 62126769446953) (lf 195720318304292) (lf 3457393) (lf 62126769446953)))) (node (node (node (lf 4630585349) (lf 1396149973036711974) (lf 128108608430249) (lf 3441023)) (node (lf 117108525703317) (lf 12953559201) (lf 25636487230) (lf 131956831289446)) (node (lf 18144022470681) (lf 12470404365078758055954) (lf 3309861) (lf 18144022470681)) (node (lf 1333088032240467976) (lf 15101305045) (lf 3342673) (lf 1333088032240467976))) (node (node (lf 40134926016521) (lf 105565331456152) (lf 1639371844329750572) (lf 116558702215196)) (node (lf 819742003801809042) (lf 127008023060679) (lf 3227907) (lf 819742003801809042)) (node (lf 87046200935750735069642768) (lf 1540282755446358086) (lf 3522861) (lf 87046200935750735069642768)) (node (lf 90673421184014633310388236) (lf 12913153249393756520478) (lf 3277151) (lf 90673421184014633310388236))) (node (node (lf 148437157003280) (lf 106115557073053) (lf 16040902830) (lf 1490998)) (node (lf 1269787) (lf 8560262142083443769480) (lf 3195149) (lf 1269787)) (node (lf 11476967587) (lf 136904298930391) (lf 3178813) (lf 11476967587)) (node (lf 35737416622125) (lf 9445746397715736690848) (lf 3457383) (lf 35737416622125))) (node (node (lf 1812127763) (lf 516143) (lf 679987) (lf 136351656640566)) (node (lf 8117414157133615939724) (lf 62128917192777) (lf 3375385) (lf 8117414157133615939724)) (node (lf 56628003282983) (lf 8265118743802991411352) (lf 3293511) (lf 56628003282983)) (node (lf 91882494582086001678942224) (lf 1612349146651181126) (lf 3424627) (lf 91882494582086001678942224)))) (node (node (node (lf 4630814725) (lf 12282290327) (lf 136904835670185) (lf 92369177608216)) (node (lf 17044108140563) (lf 5704851525) (lf 17249018097) (lf 17044108140563)) (node (lf 53330676293663) (lf 51132995510293) (lf 3309863) (lf 53330676293663)) (node (lf 15637815465) (lf 1810645) (lf 3391829) (lf 15637815465))) (node (node (lf 110511187370117) (lf 136352328122520) (lf 1957999) (lf 1376296)) (node (lf 18143619751945) (lf 1646665) (lf 3293443) (lf 18143619751945)) (node (lf 123708011454621) (lf 122610110881991) (lf 3326257) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 53332690051153) (lf 3408225) (lf 8707709976289488437388))) (node (node (lf 2214731785) (lf 105565801250972) (lf 62129856716849) (lf 1753174)) (node (lf 10404368998033204142098) (lf 1712325) (lf 3244303) (lf 10404368998033204142098)) (node (lf 2751766563) (lf 136903762043033) (lf 3408193) (lf 2751766563)) (node (lf 62126769446959) (lf 811043) (lf 3211631) (lf 62126769446959))) (node (node (lf 10403094675) (lf 106115691372719) (lf 3080313) (lf 123158187999296)) (node (lf 6375612447) (lf 1513262256791027728) (lf 3490073) (lf 6375612447)) (node (lf 10847144907794660253730) (lf 6241869851) (lf 3424585) (lf 10847144907794660253730)) (node (lf 132503030833321) (lf 131407277777063) (lf 3408249) (lf 132503030833321))))) (node (node (node (node (lf 286739) (lf 450611) (lf 1071984270166769830) (lf 3539321)) (node (lf 46731190509587) (lf 1441187619047702576) (lf 16712016089) (lf 117661166649416)) (node (lf 6375596055) (lf 132506252353737) (lf 3326235) (lf 6375596055)) (node (lf 819750800968704162) (lf 53332555817045) (lf 3195211) (lf 819750800968704162))) (node (node (lf 13221798021) (lf 12282306713) (lf 7449960547) (lf 126454038577176)) (node (lf 47832447000599) (lf 14295834821) (lf 17248821441) (lf 47832447000599)) (node (lf 53328528777233) (lf 120960776315076) (lf 3457321) (lf 53328528777233)) (node (lf 96218878664867) (lf 6510338139) (lf 3473751) (lf 96218878664867))) (node (node (lf 1206980094371930116) (lf 1414164371210584090) (lf 7584210991) (lf 117659019165736)) (node (lf 1261025489527668744) (lf 1477220814650114056) (lf 3482023) (lf 1261025489527668744)) (node (lf 2617548835) (lf 999917878962077846) (lf 3506487) (lf 2617548835)) (node (lf 7449600047) (lf 1585320401457348640) (lf 3539297) (lf 7449600047))) (node (node (lf 5436219409) (lf 35738356211759) (lf 1657386792527724592) (lf 105565330604086)) (node (lf 33537319477269) (lf 1941701) (lf 3490065) (lf 33537319477269)) (node (lf 3020201989) (lf 119311307448473) (lf 3547567) (lf 3020201989)) (node (lf 62126769446957) (lf 6644342821) (lf 3375473) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 417811) (lf 132506789404841) (lf 3359103)) (node (lf 46731190509573) (lf 1441187618913386528) (lf 140753327849660) (lf 136353669906516)) (node (lf 14966579355) (lf 5704933395) (lf 3277089) (lf 14966579355)) (node (lf 26940786663433) (lf 1567305453124927516) (lf 3178833) (lf 26940786663433))) (node (node (lf 40134925950981) (lf 16711688361) (lf 62129722712109) (lf 100066027552796)) (node (lf 10256777044239291965458) (lf 179226167279687) (lf 3162371) (lf 10256777044239291965458)) (node (lf 53330676293657) (lf 990910679573102740) (lf 3195179) (lf 53330676293657)) (node (lf 59926672416805) (lf 6376087639) (lf 3178845) (lf 59926672416805))) (node (node (lf 11611119757) (lf 4094009373) (lf 13503521126143666995246) (lf 105564659515436)) (node (lf 10805780617) (lf 128107668971721) (lf 3178761) (lf 10805780617)) (node (lf 2886000675) (lf 136903762043093) (lf 3440955) (lf 2886000675)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 3539301) (lf 16040452263))) (node (node (lf 11879587985) (lf 4228309039) (lf 9445818463007429755056) (lf 123157516910646)) (node (lf 85837127663781805736230924) (lf 1941645) (lf 3227927) (lf 85837127663781805736230924)) (node (lf 30239321546787) (lf 136904298930329) (lf 3211591) (lf 30239321546787)) (node (lf 62125695639569) (lf 195719646969892) (lf 3482023) (lf 62125695639569)))) (node (node (node (lf 4630618117) (lf 1396149973036711958) (lf 136905372803273) (lf 3473791)) (node (lf 117108525670533) (lf 17248559281) (lf 25636356158) (lf 117108525670533)) (node (lf 35736342749213) (lf 1744981) (lf 3211559) (lf 35736342749213)) (node (lf 1333091880732508168) (lf 123709890928797) (lf 3277139) (lf 1333091880732508168))) (node (node (lf 40134926082057) (lf 136352328237224) (lf 1974509) (lf 117658213859356)) (node (lf 1253401) (lf 14362935495) (lf 3252619) (lf 1253401)) (node (lf 87046201075363972919820304) (lf 1540282755446358038) (lf 3178801) (lf 87046201075363972919820304)) (node (lf 90673421238059478307602444) (lf 15034212510) (lf 3318163) (lf 90673421238059478307602444))) (node (node (lf 1433745) (lf 12953559213) (lf 1974385) (lf 1572928)) (node (lf 2080612379) (lf 8560262142083443753096) (lf 3326221) (lf 2080612379)) (node (lf 93469629776035) (lf 123709622509721) (lf 3195197) (lf 93469629776035)) (node (lf 62125695688749) (lf 9445746396616225063072) (lf 3506535) (lf 62125695688749))) (node (node (lf 3422740499) (lf 516127) (lf 203416228479026) (lf 109964048269376)) (node (lf 8117414157133615890572) (lf 53331750363153) (lf 3408153) (lf 8117414157133615890572)) (node (lf 56628540153895) (lf 9150593986187843240088) (lf 3342663) (lf 56628540153895)) (node (lf 106114751783081) (lf 1612349146651181094) (lf 3539315) (lf 106114751783081)))) (node (node (node (lf 78582687194285503361908741) (lf 104465886920854) (lf 1117020816129196200) (lf 1245208)) (node (lf 30238247673875) (lf 46734143692805) (lf 17249018081) (lf 30238247673875)) (node (lf 18143888220177) (lf 1531274456545771588) (lf 3326247) (lf 18143888220177)) (node (lf 3154485291) (lf 14832803997) (lf 3473749) (lf 3154485291))) (node (node (lf 756688309946753156) (lf 1414164371881738282) (lf 7584211051) (lf 100066832859176)) (node (lf 10330320810210796666888) (lf 44535120453701) (lf 3326211) (lf 10330320810210796666888)) (node (lf 123705863905425) (lf 122060287959238) (lf 3359031) (lf 123705863905425)) (node (lf 1433647) (lf 53332690051105) (lf 3440993) (lf 1433647))) (node (node (lf 3288473609) (lf 1564735) (lf 1657386792662171728) (lf 1835104)) (node (lf 87421711769747) (lf 1810641) (lf 3260687) (lf 87421711769747)) (node (lf 3020202019) (lf 123709622493385) (lf 3440961) (lf 3020202019)) (node (lf 35737416605737) (lf 7181492323) (lf 3244399) (lf 35737416605737))) (node (node (lf 84672462880915) (lf 106115691372703) (lf 3080313) (lf 126456722931776)) (node (lf 2080595991) (lf 1513271052884049936) (lf 3522841) (lf 2080595991)) (node (lf 10847144912193109418018) (lf 6376087635) (lf 3457353) (lf 10847144912193109418018)) (node (lf 132504104607917) (lf 131407143297191) (lf 3424633) (lf 132504104607917))))) (node (node (node (node (lf 141839281831940) (lf 3691405347) (lf 130857387475110) (lf 3187075)) (node (lf 15944596496389) (lf 1441187619047702560) (lf 140754200363224) (lf 131954818023496)) (node (lf 86441664369572614550798358) (lf 132505178546321) (lf 3391773) (lf 86441664369572614550798358)) (node (lf 1384489) (lf 53332555816989) (lf 3244363) (lf 1384489))) (node (node (lf 1122313) (lf 16711606441) (lf 7449960491) (lf 136349643374616)) (node (lf 47832446984211) (lf 13490495621) (lf 141303956250849) (lf 47832446984211)) (node (lf 53330676293661) (lf 990910679573102740) (lf 3506473) (lf 53330676293661)) (node (lf 11678343330) (lf 6510338135) (lf 3490135) (lf 11678343330))) (node (node (lf 1206988890464952324) (lf 1548349) (lf 7449960551) (lf 136350717116456)) (node (lf 88520954929301) (lf 1477224663142154248) (lf 3522821) (lf 88520954929301)) (node (lf 2885984291) (lf 122060220711062) (lf 3522871) (lf 2885984291)) (node (lf 11879702695) (lf 1585320401457250336) (lf 3375461) (lf 11879702695))) (node (node (lf 82209907429036952849055752) (lf 4362592311) (lf 9445818464107210014928) (lf 109963377180726)) (node (lf 51129505521685) (lf 1613965) (lf 3358995) (lf 51129505521685)) (node (lf 10773096719422698307588) (lf 136903762026649) (lf 3178821) (lf 10773096719422698307588)) (node (lf 62125695672337) (lf 7315431461) (lf 3408241) (lf 62125695672337)))) (node (node (node (lf 10872832132) (lf 1499191) (lf 136904835915977) (lf 3383707)) (node (lf 10182728842672787832836) (lf 12953575613) (lf 7449862207) (lf 131955757547606)) (node (lf 14966579351) (lf 6107619411) (lf 3359011) (lf 14966579351)) (node (lf 26940786647049) (lf 1567303803656110108) (lf 3211601) (lf 26940786647049))) (node (node (lf 22541666230281) (lf 16711688345) (lf 7315742765) (lf 105563585773596)) (node (lf 118209782161559) (lf 179227241021511) (lf 3187075) (lf 118209782161559)) (node (lf 53330676293649) (lf 1761367) (lf 3309867) (lf 53330676293649)) (node (lf 59927477755949) (lf 6376087583) (lf 3277149) (lf 59927477755949))) (node (node (lf 385041) (lf 35738221912093) (lf 132507192058031) (lf 109962706092076)) (node (lf 14563942553) (lf 8560262142083443769540) (lf 3211529) (lf 14563942553)) (node (lf 6644097059) (lf 119311441764505) (lf 3506491) (lf 6644097059)) (node (lf 1450033) (lf 9445746397716005191840) (lf 3359079) (lf 1450033))) (node (node (lf 1543675923) (lf 4228309023) (lf 811091) (lf 126456051843126)) (node (lf 103914654638229) (lf 1062970472298741900) (lf 3277079) (lf 103914654638229)) (node (lf 56627600613411) (lf 136903761928345) (lf 3227975) (lf 56627600613411)) (node (lf 62126769446929) (lf 195720318058532) (lf 3359091) (lf 62126769446929)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 136905372803241) (lf 3506559)) (node (lf 702645114753925252) (lf 9445602264933595480224) (lf 210014103650366) (lf 702645114753925252)) (node (lf 35736342749209) (lf 51132995624981) (lf 3227943) (lf 35736342749209)) (node (lf 1333091880732491784) (lf 1843421) (lf 3342675) (lf 1333091880732491784))) (node (node (lf 9740205143287027277828) (lf 136352328237208) (lf 16175177901) (lf 123155772080156)) (node (lf 18143619768341) (lf 15436677319) (lf 3260675) (lf 18143619768341)) (node (lf 123705863954585) (lf 1540278906820018198) (lf 3260721) (lf 123705863954585)) (node (lf 8707655931444491223180) (lf 14967029918) (lf 3342687) (lf 8707655931444491223180))) (node (node (lf 1433759) (lf 12953559197) (lf 62129856946257) (lf 1638472)) (node (lf 1946378259) (lf 876635) (lf 3162383) (lf 1946378259)) (node (lf 1351717) (lf 136903762043081) (lf 3350935) (lf 1351717)) (node (lf 35737416622121) (lf 843875) (lf 3539303) (lf 35737416622121))) (node (node (lf 82814444134824463330082835) (lf 4228309039) (lf 2039929) (lf 116561118134336)) (node (lf 2214846487) (lf 62127843385361) (lf 3424537) (lf 2214846487)) (node (lf 56628540203047) (lf 6376104027) (lf 3375433) (lf 56628540203047)) (node (lf 132503030849705) (lf 1612345298024710182) (lf 3252619) (lf 132503030849705)))) (node (node (node (lf 13221568645) (lf 12953510057) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 47830433718291) (lf 4899512325) (lf 17249018049) (lf 47830433718291)) (node (lf 35736342732825) (lf 1531274456545771540) (lf 3375401) (lf 35736342732825)) (node (lf 3020251171) (lf 14832803997) (lf 3539285) (lf 3020251171))) (node (node (lf 1155085) (lf 1414164371881738266) (lf 62129856929839) (lf 105564391079976)) (node (lf 1261025489527685140) (lf 40136939708425) (lf 3350935) (lf 1261025489527685140)) (node (lf 123708011454617) (lf 999917878962077846) (lf 3408183) (lf 123708011454617)) (node (lf 7449485359) (lf 53332689952801) (lf 3473761) (lf 7449485359))) (node (node (lf 5435957257) (lf 4362592311) (lf 1657386792662171696) (lf 1884262)) (node (lf 10604470418) (lf 1941713) (lf 3293455) (lf 10604470418)) (node (lf 24741763391493) (lf 136904298930389) (lf 3473729) (lf 24741763391493)) (node (lf 26941055115281) (lf 6913024035) (lf 3285391) (lf 26941055115281))) (node (node (lf 1220629) (lf 1581121) (lf 3080313) (lf 131954281152576)) (node (lf 4228112411) (lf 1513271053890756624) (lf 3195163) (lf 4228112411)) (node (lf 127005875314855) (lf 6376087579) (lf 3490121) (lf 127005875314855)) (node (lf 106114751733905) (lf 130857454854342) (lf 3449251) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p2294277 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf6c28044bd8aae12f229dc5570a7514762ab851c8a0b155c28244f18aae13c226ac55709a913462ab84d080a716d402940078b6a001a2b9c5b50ae512de2ef84b68a2f17dc28b44ed8bee13b22b7c5f70add15a6304871c8963182425845658c1215a22aac6090aa9134e30484d2898f181c263452b8c0e14aa083c565020d00762b2801c8a53159429445338aca14ca272c5ff09c915ee2ff857a89c7182c271454b8c16152a26bc5c309ad15f62e185a68a23170c2bf44db8bda136a033c5ed00cd143e2f685ea8a1317b42e944e78bda15f21c0c60f07010546307815080ef183c03b44758bea11d2272c5f308e9138e2f88474870316ac1c043138b2e0c4a26fc59506250546287815089b714440a841078a12041a03bc4e700ed019e271806689af1394033405389be014a263c4d700a512ee26d8052803b131c00e40078976001a25bc4b7000d12f625e800681ab093406a478187221e023d9c3570e151c8e10287228f6311043d7c3d707e91eb615983fe8f570c24052833489bb13740294733800e1ccc27544b18962001a3d4c29b058917be04c83428bb710ec1fa45858c02172c1f745518aca15422a4c60f0a91140630785ee8967036c00384b30a010b6616c844d0b0a18242ed45378d9a17e2298c5370bbe143225fc1a305b212fc29847a786aa0d023d2c3b1075a1b623d1c3190639142e2858052857b0f0c15e83328f4310ec203413180a604c4285c4d70c0e142a1a2c2b3068913762ef84dc86630cc41fb479f84ba0a5a2d1c3090b4611f218cc46f06320fb2361c2e908d90b7621d849284fb0b8c16e82ce84f710ec36141ff84fa09ec02c41f583fe07d23cec309066d1e6e04c83a3068112b630384ad000d15ae2fb856a8dcf029406045a38dce0c72261c0a502420cd41e284c30b4514f629e80c2836f06a412d41a7834e06da2c5c58b05b11c061eb87390eca0faa2fec2f309021c042fe47998b7a0f223cbc3dd07be1a723cac0a1013a1a8a3b1c29b0ec51e4e17982c88f2302643c7c3a3068d1e3605282148f170aac1fb478983e214d629a805289ef17fc27b44fd8c0a0314264c4c909f9136626c80528f0f0aac3c2c3d707e51e0e1b382348f030f5416d83248eff043406f470d881e121a292c70d0a49131626285248efb014c2c6860709ad1dee357847e8ef317e423f477788f21a6c39a42df85be0b742464775861211fc373831e8e1f064438785248ee71a940cb45238bfe148a3b8c0890ead1dbe36a83c88edb065c14586a58d4a148a3b5c1eb05e604b4164828b0ed31a942bd4767806a065a376c2f30791172612585c88b0f161c16c45c9823e0a1a2cdc6ed0b36172437a46d387161b4c3ac46b78d6e166a3b2c6f30a411d8e1eb83e88ec30a6c1f7475f825a02fa3aec29b0deb1bd41f646ff85361bfa3adc38b0eb30a6c191475782421d5601a80c48ea7095424f848c8ea30804236474f883211b23a6c43909191626124828489730b6425c85888e9702643854749809a06ea3a3c17104da084a3a2c2a506960c923a1c481017e180c27dc5c309f51d0635284f68e7f10ec15484068e7b0bcc163473b82ea084a39cc17503211cde0ba8192865b0e4c1af832c8b43183c2d0458384ce0a12257c4af0b060b6239ac3d707d51cce30484b08e6307bc397c2f908c90ae615c841305691cb602e805b05151cae210842507d11ca608683b48e4f0c2419a4725858a017c161472384e20852390c44108b91c7e15983468e3b161416c44bf897e162a306c3a70929132e265860d09291c6e20a84868e330c141b583d48e2f024c38ac39f0651141e30585068e2710dc24646fb83f61bea388c3cd07aa04240a045718bbe15c2387c47b0e1b1314300470b85660d0a384c56305191c1e1eb83ec8de30f5c3784705893a19ea34dc69b0b9107d60fa80588e07179c379c60b0b911bae37986ea89830fbc2e484c10bce1192380c3c90987130c2de46ff86120c8237ec4c30bfa11f2359c28b0ac71acc2b146fb886e11b237cc2b308051bde27584ff8c1213fa37ac46f06411b4e1e486d30b351bce373847e83f31bcc0fc81fb0cfd1bce32682010ca11bc61f686ef8b921bb626085fb08fd1bae1c583228a5b182429646e986421b9e34f85fa845708ac32a46e58462198a371c6550dc308ac31d46df8caa127c33145198bbe146236ec6cd0b711b6e13884948a7b14f430784f28db3014c16c84d90c12161236bc39306511b562b085c18b861702369c60b0b75179636685e48d731ae430646c18ac61b0424a45d18bfe17422a3c4c90a8d1b4609382868d9f0e2c09383c48d9b183c30646cb8ba217fc30946c98bfe17f2363c3a707891b1608f828c8d870e8c24846c18992186235fc6130a8317fc2a046bd8c2617fc2d146bb825a0a2a35cc60f0ab11ade30584f48bdf17bc23a44cd80a600e426b860709991ad62ba84e180a612fc27046b388fe132430246b1825a0a1a0a9c1bb0372054c0d346af8d5617e22e3c5c70b9f183c2e746ad8ab21aae307853c8d5311fc14386a78bfa1a962ff855c81ab03b4075804301ae0354351c00700a612c430484d8896b001c259c4b50965172e2f685ca8d4313242b1469f8c16166a34ec00705b212cc2fb85868d37182c2fd453589ae181c29a469982ea0fd434bc47104251a560bb844307e9) (q (ReplayFast.packedGroup 6 0x195c1b9803505360ee40cb85210a4e131434f86f30a22157c19083ed05920a34041808b07b6018c17f84bd0b251ed62fa824704b218ac08f808904c60a1c2ac855d0d9a13dc3e287550cba0da432b47038bea091c3e184150cae00d43da864904b218ac3b8865d06061c0a3e1c5f5048e121c1a983570cba195c01a87710c56096432487b583ba05843b987b48ee302241c587c30ee117362e683ec8f8713d434f87588b7f114406a85bf0ca61ece11186548b7f18740f587b30b7e091c32d87c30ab2157436685230f9219743e683690cae00d40cb8195028a098c3268493092a070c21e83ad02fa15a428a47cd879e1f2e1d1826309291f263e185590d9a1ecc3e3c65b0f8b098c30647c3848e07ac3da47bd82c20faa2dfc1eb091a10a4131865b0e9a19242c485590abe1b34287860d092a19741d185bf07a11ece0f587b3048e1ed42ae857b03d6098c326865f0f7a195c01a86b90cba0d4c1ea82f105360b223dac263050918de096811f0c6d1ece0f5848d0852098c3a6864904921624326855f0cbe143c3de86570d72119432e82f10e070d4c1ea46b983d604b437b828a88a3126c33080d508a21b7a336c70308bd02c605883b50679114630e81eb08a21ae424e865d0cb6098c1d386c10cd91ae63d981eb0cbe110413184930d7219b23d9c1eb093a19743da86f70cae103c3d947b584c619b237bc5610b8215742bd84f70ded1ece1ab821b8566100c10d83428cdb127414585f7825a1972228c1eb093a19b40968263051615642ae85610d9a13dc2bd85c10bfe17dc337866708a218343354451881e126c15981cd87fe100c0e684508e7b095c07a470189221af419944c183c210c417984c08cff12f4328c3850b15193613182850d7217fa305c2f50b29181e21e85688bff110424945f3897615bc15745ed82ea0f5c1fb45bf85e2119206ac0d50cc5165e12a87128a5f014c26e852f0a06068c06d82448b2b0e941d586d8833f00bc09580c480cf04ac03340d58bda035430e4151833e0f7c0a841b58052064a020c1df008206d20d8c4350ca1057e090859682270c3418f40d584e21f0c32a86490cb2057c10285950cba06c433085f5048e095c31580d507aa0c1408941b18c9207840d8878d0be6196a0d8c64903c2150c2a0850f0c2612541d183cf07a20354178825703611656324865902be16fc33085f5048e095c31580d50b2a0224090838b082a181c2ff80c48beb10d424645bf8cb219240af820503c21f042fa878d0e761c8c109865b0cbe026404e80a102da1ecc32b803504220bcc3158257091a10a423285e90a1e15ec2df873d0256177a2fac6490cb2150c2a2854109ce13ec2e08613092a124c1d583a5074e10f432d860b0bee1c042fa460b82561b622f9c35307aa0f3c21882f1074611942f28494836317cc246415f840a127c305849b0cee193433f81e10f82057c3e2878d0e761c8c10986790cfa026404e816d0f6619d401a82f30f6a16fc262850f00ce065c0d884648b7f0bcc2df84f90c2a0f243aa8493070a022c21e869c8f8b150c2a2854109ce13ec2e086130bee12542498675074e10ec22086790cfa0acc20783fe82bf08143e081e1023204ac27087c50f1a1cec391826d0cf2177c33e80990172057c3d986750e7a065c29485808f8b1504309849509260e9421e858a8f8719543a9c4390ea51ed601a8723014209b42ef808b018a1ed439e47c182e2111410986bf09251efe21887608f7b103c3ddc357090d1dae01a876a8f73124c12281c1084e1ede02985e108991ed627384f8805b0bcc016829d05911e6604c87228e3b0aa419f4705800e14bc0d1470186ae195a37bc12d0bed19ee03980db0dee02aa307c7b30cad182621d87ac8bef00d4179875505920c6c1e445f3885211922f6c27f041e08ca2c4c1dd0b110846090838b04221dc2136c271040a09b439145978112031405f8029005e09b61368212898700d439e426d82e217da06ac6090c5603541b483570cb60c2432e838b074e130a06ac0890bda196c1a9865d0be604841c58089018a13cc27a84f90a92141c26280ed0082056406a826d0b2d182e24f87048beb17d432b4609849a18aa303c20509e613d435585490a0e084c2cb80ed02da010406a45ff84e2009c2cc86ab0bfe1c8a2ccc5990b720c8c1e4829905e20b522ffc02f0052081435585490426165c2fbc16d0f2917d6243840f082a19840f084310cbe058438045958c56044e0448595022617b605285ed09e603042f9c0350cad17b605285ec8b2b022424f849d093619d433d867f071604843ab821185e613dc3cc41138112195c01a82110242044c08e865d07aa16542f8c0c109e617b635587228bd70784232459585e217ac13885948bd700d428f857702b20b2414e879502e207440ca4595806a081404486ab0a92165c39d85df058e160429481590b2a010c14e815f0039084632b80350112031427a869f04221d6c32e415982da05640c94211811200d406284f909ce13cc2a486ab07aa0bc4164829d0e4600d426280a10bd609b410881950326077c0ac87948bd708142cb873b09ce0b1c2ef81df0082019a2efc6b50561174e0cf823c8b2b08142ca87948b87126c2dac409090d16ae02082f509ad169e0b081968b2f08142cac19d04790ba617482e5065515fe1ec85008aaf) (ReplayFast.packedGroup 6 0x1afc3c6481f8cae103c32f481d840a09c439d881b8d7e17fa40cc53708f9205e1ec87bc902b14dc24a40f781ee04141e2481384160f6c2714811841a0c34271480f838606fc0c8480d837e0b62405c3d907d11d1e102874681ab081405080d49013161c403c3db096920161548346900715a43ff87e50db11fee0eb826905091fae0c084008f731bcc34f82a102c61bd23bec2050a65181e13884928a6709c412244498892124a26ac1e902520a321c6c1190142030a1bbc3db0ff5000e001863a852f11f4353828484df00c406241d181b608fa0d9c2ad07ed06760148163032d06560cb81450329057e0be819481ab09bc10a409b8106026c3a140b788560f9c2c584bd061a020c190404188be11940e1877d05f5000e32c861d0006035405b847d0c0a1a84020808902be0a5c315415f891a10d4330404583be065a020c47d0c0a1a840228247052e18ac381865504aa192423e8605099204742fc85fb0d3e0e04366815f0de614a429981610dea067415084d909ae010208ec02f023a03120cec27303a2124c0e181908083058436685490e6a0fac020819c808b11f42fd869f0c0a13242fc86cd02be1bcc2998549091a10a40228381087206c40b0824d0dea1cd41f5804105420676238846f07b215a42ab84d901ae09cc3dc4045891a10a421c81b108fa17ec34f8605099217e4366815f0de614a429981610dea1cd41f582a108de0f6c1ec831f008a0e34248849504e209cc22685dd0bc6145c270817d03be0642022c385033e15a42c584d909aa07440ce8045036502de24086050d4202dc03f80890c5604d414bc25704b21954136c7e30c9104d624682ed01e902de24085f90d9a1f9c300850f0bf61a7c30284c904da057c26c80b706ee097413181350caa095412b86490c5607843034135891a10a432a8135039e0a5a303c3810fd604d21bbc49509260ddc303413589c2164c26c846508be0bec21e87550ad20e0409a40b7890217e436687e70c0a13240af826d0bf61a7c05b4801887219223ffc27904ee13623fec3ab09291fee0ad83ea8007000c30e47ef824a0f223f4c4650fd20be426c46d184961b421c6c377071a0c7a3f6c1910022065221fc4b1096a136421f85868fc7098c2c4475f837e124a359c385078916c61ef83f68b5f07ac35945578b1612f41058556871b12e42d7838c87cb0ddc26384dd0b5a16cc1d98309071a0c7a136c47d0c0a132401780c500c601840cf804f0bf61a7c2fc86cd02be18042878529032a118c0cb8441028a09b42398205041a0c840be801b09621452136c1450d9a1aac1f285150b6209b40be44d7885e15a2252c0e9063d0e0618580d907120ddc1c0426d84e21e34130c49506ee0eca05bc6f30fde136201fc11704c20a1a001c0d508fa17e430286030d561a843f1800300fe022404586530c5609c4391826d0ff602dc32a84a50946095c32e866101ea00fc26b400388fa18142648003005e067c06281290caa14be252865c800711f42fc86cd0c0a13240af85fb0d3e1a842a486ab0006098c2e4875f0b12125424982050e461cec1098377013a05c40b6852f09b210f427f80db0f71057e07d87d1017d000e23e8605099217e436686010a1e17ec34f85490d56194c32a820504e21c8c13684a5094612542498213013a000c32e866106ee10f40b8815f0a5e1fb426c47e381aa11f430286a1041e1f8c13185c90b1218ac32482590ebe01fc02680f48ebf11f430286a104c61fec2fc86cd092a13243fc875e8ff707a4094828a8ff3045c08280be8ebf11f42fd869f0bf21b34131849506ee181424984c90d4211dc3af865d094219843f387f5887a1b621bbc30b06ee0c7a3afc26304fe1b342a483b9025a1f143af84ab051611540eb84dd09de02b4106830d00e614041eb87b88fc71f8c06a47f386160e141d283808e671ccc05647d1820a1f4207dc0f901f6125209ac50b02691f8e23e85fb0de61a7c30284c90bf21b3430187f50caa1294251865d0cc21fdc3f387e300fe0224041808b0c56095c07a803f09ae1fcc26c44d7805e07b417c84d68fc71f540cf87e309b11fde1d587d08feb11f42fd86f30d3e17e43668655094a128c32e8661023204ac3f384d90fde020c04587f389621fc6105815b07b60c6428047ef8faa1f8a3f6c1e10fd21fae21685688fd3181c22f47e784e61f9622284928fc71f8c239820b041a0c8415084b08fc71f841f2c15b02c612c4186850107ca0c823f0c7d70ad1035606a863a8f4310ec2004519892605ac3d0425f84be081414385590d5615243668723042608f411f87dd092a124c04e80a1038605341bf80db02f6146428147df85360c823eec2630bfd1bde0f5812d0dee0a3206ac0d50cc51f6e22084908fb30f1c22d84968faf10ac1ec83ea8fab0c2c1c2831e8fa710f4215845e8fa309d424a47cf874612523dac0270189035606a86588e07098c2e440b181620d0a2dfc33309220aa421d83fe88a31564366849686e709a413584ba81ab035430e84510b7e194c3d986610bea091c381865b06120dcc20a84090cae197c01a829b07ae0aac16285770b0215e42d085cf0d421a7c379833707ee0c841f680b703120a321b9c65b0cc217d412384870f6a19240ee816106e60da432e812d051a1f362ac87c98d9a1f123e1c2fd095e16321b9c65b0612))) (q (q (ReplayFast.packedGroup 6 0x16c2854049809201f2067c8190f89032e23e85f900971b34306865a8093120430286a106e2033c065804906b20adc02583470e5209921b8c1bd0c550d960ee828c809308940248654824b049443c404980921972135c1e906e5034e08a8123097501d62b9851a809323541f8820f016a012415d835906ca18ec32d8659074e0c2423e85f90c0a180c2d086cd0d4217041408727055e15b42ba84f100ea09ac08d812f01a61fec2f9426b878a0e142b440758d9a20b4306842504d601d42804281874e2122024c04911aa18ac12ec2630483120435386d0837b098c36840df87161a7c3ad87a3010a02340ad84b481bb12ec1b981d70515034e140860c8093012446a8659069e01f6240865b0f9217e2024c8d50092012e12c847d0c0a1a84136863a8093032c46a80cf08ee0c541b880af0092214400680df04c9012646a847d0bf21b342a480cf08ee0c541b880af07e2012c03e80d301ba1fcc1d080f505da0134024848d00b212ac0de818308aa087412e849311b60b64213824091b70924324404b819e003c1d0804b01e91e8e14d86f30d3e1e8c3ac48d9853a0c7246bc11b07890af61c583a7057a18320bfc17f081a100a46ac2290cc51a9624982d90ff61a9440742bd8612184430b869f0afa0af2469c2630f9b1f343684265874203c2101c20308d9076e13281db05092346208841b056d0ae620382b90801228e1a588a2919f0bf41e1407980f2025a466c4350602119a465c2b70679232608180c2918f0794096828c909b04b44268286918b059c1584023864a008c19447ef87260a9419247658eca0fb2269c4d30515169617c87ee8a2700442664167897a15d2003c0070a26059a0bec5a502f9129607284a491871b343ed483b86120e9c41d48c18222000a45fc1eb0c99134e2698462917b217c26c48bb82ea086245cc47b0bf21aac44fc205113d22de0b087768b0b0a6c2c2847e916b1bcc3b148b38412027410b48b180620b22457c36906a60ad2456c2f308b91cd608180be8cdb19b439a48ab8f361252454c661114f07ac31d48a58cc217fc32f48a3854a0e7419248a186b60dbc15a489f84e2084a44ec08b0f71044e041811283b307b40ec85949137115c22283c9078604ac2ca4899874a124422b83c28a4b120429287668cdb110433644c18536130244bc29b10cd22562518893874217d2448c495038a1242447c12b005e030a085c06f0185037e08580de911b137427780ac911700dc444c4d10ae9142e2858132908b05842d384310eca1d8241bc0b310891e860b587a08983058426045ab824a16aa00fc415003d05461058150894f129c41b41b1887206c22cbc4a30b2d11d63c6854708e901a60ba806887e7195c1f9865a910f1574145456782fe159a418c3a7074a20c2442c17f082610020eac43103aa117a058c34d0161220e36684929103095c1d0848c90ff095432443f388820fca43ec0890eb521ee17a812f079121e617a83c68f170f5c3c5487785ea0b2243ac29f0d3921b621d886c84f70acc3d6827b067909a6134844b092520ee093838b107521ce138860c90e309c42ff486f8ffe1ff426c483b90760f120e8c4dd0a060742165c4010596101a193c09306ca0c9a36bc3490dad05a6004800d02d121b60bf841108010fce15583a707e611bc380486b88fa099c40a440588260acc2024869849a08fa433c32108de0fa234dc4710d3611fa1c3c387074a0f12431c8630429202617983c28df30f64404456788261be2256c4ad0ace0a8a34dc69b07d5205e27d860308f5169628b84ba866f017402f8464853305c40b686a280d70a641924069814a0aac034833708e611bc10b881707ed01a62d485a50a8e142410b847107ed007e1b484a7060a0b3c169801f007a01a403586c3104d1b7624a86dd0789219605282ab0f39218e04c834090c3030442fc083011612c242ec6cd1059216e1b1871a90b311143fa485785e61c8241dc83b0b750af62e082bd0639215622087848f0f11043c3485380fe0ca241bc415106d21460c0821c907f0bcc1e340b386860cf408780790165179624b85e5107d213e22d8492909b1b541e3482384d211140ed8823092d212e220882c90930c24199484784d2076c14540a98856161a03ac075015117462e886130bfd21161cd832890870be436c41c988da119c0e484528f7710543dd48418daa0a2a41fc2f308c520f6218845e8e1b0d8c386483b8d3e0c7a41cc3a707851b4e366849087e70fcc2e88613105916f604481210da5042608483b6891f04b40f5803505e6031427c84f70a1e15742de84630516123c1e3483786d2121a415c49d105520d634a87948a8b0aac2a24833869a0cf41a1810f07691dce3b9828c89a7143c2af4409869a0cf207fc56d055903ae25384870812105415b404781d603b407f804709a61362418c2ad105f15bc2c346b587ea0fcc0b986b50559205e2848542805300a404380c48ef710bc40b40a38146027c35145d7840e082425845d5814a1dec10c45458baa11c4237873b0a8a0cca2eac17507ee175c2ea85470afa1cec2398332905b0e9c24845bf8b421b342df482b86a6121a35bc3210d6e0302414c3e908de0c72413c4a7060a0da41ea48258112047c3aa45458afa1512411c5e508c5094e31582530c911b160f586c4904309c435fc2050c1a) (ReplayFast.packedGroup 6 0x1e6c43540af84ce11ec2fc8605066214a4241402d8caa14e401680af04c61c5c32d87cd0c5514e601680af0e2e0124329826708a20d9c2ac44518da218aa17ac18905e900b60168654868f2164249402d805a18ea15ec309061a02aa06fc2590e2500b606f80af005a033c32c8451074e0e8c093838b068e0af4133865f0cb6046c454828b0ab2158416285c10dda195a15ec26702ea0af4368434788a2126c2e1865f074e196c2438415068d114613386c10da10dc622081eb0516134c2ac82f90d9a0dc2097c1eb08821144145402d805a18aa047c4410bfe206c3658698805b196406f80cf015e00b4047820504ce04bc35585590fc6132e4248661068b126c449412f8e76046a047c3a70cb6081413387c103d60eac1d2808f0d5615042ac86130516124c09787f4811f207413380b50e4602641d1833f0552197c1a281eb0cae0bcc14d82c30b0215e4350808f077a0a2a1a3c3a307e2232a016c0df019e099c0578205092a18642a3873b005a046e32f85c30cc100b613384950c32151c3918099040a1cec3a386170afa144435081eb0516046c09783470cb60a043ed802d0be50d1e0f5865f0c1e099c1ad82f30bca046c0978823087a13843288809099616e20c7c6bd092d037e0578049031e199431f834704e20384340804908fa17e436685cf0d56199424a83a3074e19e429c867d058a037a29cc17511761a5c04c871d07ed0d1e0c780490c7e19940578271068d0f060ba87ae868f1a0433b804908fa180c28885fb0bf21aac33280b5068e0e8c1d583a70cf20f0433e82c50cea023c14d83bb05860b2401987470bbd0d1e1a386808a3305d444f425d80ca014c427853903e5063e0c7866284830e9c367418f831e0974133824084bb012412e867284cb0e9423e86050d4217e436684930bfe0dc42238265025e078c14543c187ae05d4197873b1176082404c80ab067e13ac15485d707ee171c1dfc1630f910d9e35586cd11561c8a162c6cd0d560b1217ac47b0bf61bcc2fc86cd08e2081c104869b09260fb42108874858b0acc1a28099058900062fc86ab0c0617042fd869f10f6000426c82150bae11cc46c418f8cc6033c0c780cb84ce032a0c7c63b0cc6033c1978267015e02d423e85f90e521aac366818f0cbe0acc3a582c58a3208620c7c659019e099c23e85f90d56180c28886050d421b3405a832f0bf61a9432b829b011e063c24982c502d61cfa132c4330eed033e0248652815f1974057834f06ce012406786650d0213a433c423582ea1e2a067c049015e0d9c1a78235062a099406782f504ce1f321adc1eb108220fa17ac26704821a42132c62d04ca1f2c31a40e381c60c7215ec6ad113d02be057865c853b07a4091828a831707741278284815f08d402480af0cca18fc33b862f03160d6c1b786790cea09c415e418b80921994138868108fa17e436680df06b20f0206fc681009219dc23e86030a2217ec34f85f90d5618bc1c586650cea037c26583bf05361e8c18e82c908e6062c10940df8cee19d414e847d0c0617042fd869f0bf21aac1c583c507920eac17a829b0eb60c7404280de853b023414e86ea81bf11cc14c8212815f08d402480af0c7a190c31482670716049c323835b01be1912323c63d04ce090432340af846a02bc1ad862b04c61acc3e686888d671b442b085c10d9e0e9c32d40df874e1b72057c2350cc6037c13380ae81bf012433986690c5a11f4093838b0c0a17ec30186a10b821b3c1d583a70cd60d64333887b01be0372274c4810bf21b344394235846a01243c140cf8ce6033c33544b78e0e1fb21e0c60d0cf1059e0b382ae858b0b14161818d07820a2a0c7c219092a02641d18805031d000630185c10001023e14d869f0f461d6418e815b02c60c3425b84e9011d1a9635286a788fa198a352c6b30cbd000643d80f709b212ec3e284ed000202aa11ac2350cb9151644f87a10925142e031850a8663173c3558175099622ec34b83308907173c355826702ea1cec26588bb0d32081c1048105089602ac27584ef0d4e12c211ac049046a0d6c1b788a10906121432a863b0cb21514131865707e2205412386a5109309643244815912607322a2c54504ce194a2a2c65b0ca60e9c32f85450cad08d602482348fdb0a6c37987a307da0e141ec83db0d2e161c24981c30a2e05ea3edc213042a029c14c47cb874e21aa352c1dd02c2130414285590ab61b3437987a30ef60e1435247c985420fb20c7c29b05860b141df83bb0516063c3d147c58bf61a7c2fc86ab0962175c186821500de0c7a3c7c3ab074a0a6c37983ed0f460f641de84930ad20a2c40781e909b11ca613386b28e4f0a6c38346b38c0a14a42fc86cd0b9e1aac0ba873b11761a64104849508960eac05584eb09de175c353c4dd03d21fb22ecc4e70c0114de23d85370fb50126114865d009219521a0c103066901260248662815f11f4302862b0d421b42024c47d0bf21b343e385f9009202bc36687cb068109ae3fd80d3050e09ac1464433895e1764219454d874a1aca272c4e50a99012611280488c7305141fb43f387e61982319c24b0c5515ce143828500c2074c28544f18b82180a1b9c3a7068d0dc62498269088e16521a3c81508f9012602488d484cb18e41b3863280fb1e3c24a40498caa197402480af00f90126024865c80b7)) (q (ReplayFast.packedGroup 6 0xc4c3308011035615642ae85610d9a13dc2e0854d0862035413f80010c3a022c041812d008e098c097863b01da0c4c3308011035615642b085c10196157c28781e501b60be4230843d0ca2057425e40db84fe000430e812d008e098c097863b01da0c4c3308011035615642b085c10a9a1b3409340cb8a9a0cc412e401184fe000430e812f0c76011c13180ed0626198409680cb01b60e1400885590aba1b3427b80d589aa09bc09340118c7604b4145884703de049c30c86150992151c28780c50022051c06a8372828f1b6442c84cd085622b206dc12d033d032e13f804700021874131812f0c7603b41898661035e04b4041808b01960e1418b80071026156c2dd861104c9032e09683310196156436682fc819704b436e83a507560cc4041884709b213fc42f80db0416051c122854f0a96170430880ca84bb09741a341af825a02241c5819f851a1122097c27f0002011c131861d033e18ac0978161109104be13f80010c3a098c0cf862b030e0d140978660833f0384044838b08a2067c0d7448388fa18143508483035704b435881ab0515120e09686030b82153430286a1051613242fc86cd018a1cb4132849507560902224c12d06621b741d28449068e16e2224c12d066206bc42386ed04ca186426485130189108631082a9058d011e13f804686cb17e430286030d9a1a842e080ca8397072c0a941e988fa18143508702835f15842e0812d051a06ba0cfc12d033e07a427b8886866307bc17c876f05150bf636e83a5024d06be1e4854d0ab2156c2ae86cd0d3e13dc0d7428d87561b720d7c0c506460b0409381ae84bf11f43d185fa84831d7c19840cb84ba032a0d7c2fd0b1e16342b48449098d011e2be865d008e06bc1b2826301db091c31d812d04be18ac076866104821b5414340ed871602240968455050e156c2ae85610a0e1a7c27b85c101da0a34191425f848e18ec09680e11092108433081e5118e097c32685590ca6197c366886d09251086096849b050e089c2ac85610ca61aac2a486cd0b82081406a8723113e027424987c70a9a08fc11e81c30f76036c0d086570a061414328887b09b90d96131836484830e2c044812d0a9a090412e83c90dda196c17c865706ae106c1a384f30f6a16621b2c65d0afa011c31d81af062619840968365070a10842dc85c50d9a1a8414581ef024d108632e857d008e18ec0d7831306ca0e14330848309aa18643508547025a089c32980d50841120e32e857d008e18ec0d7831306ca0e14330812d05e620fc1d5829b084215642ae86cd0af622c409344218516211c13281ef0db2184437987d686e7089c32943658cc20d942dc85bb0d9a0dcc15d84d486e71e8c32b4365825a153412e83c507921bb41d183a705f2195c32d8357044e194c1a3855904ca1864102854710c50d1e36683468627126c1a28417044e18ac32980891076099c32d87bb0cae21f42de859f05e21a8437d8482851b005402f41af8cba15f4096866308fa180c2e0854d0c0a1a842fc86cd035e19841318265851607bc18941af8cba15f4331847d0c06170430286a10bf21b34023812d051a098c31d865708321154331865d051606bc32f83730b26196a0d7c6a90a9a1ddc13281af092e1084219428d8cba198c23e85fb0de61e8c14d83ed0b360f6c1ec808b010619fa023c57d0cba04b40c3836509a2091c02388a90cc20a3437b85590d9a135632b86610f8e098c2ff8493114a207c3044047848e04b424d85350c5602241c58047104a195c3dd883b0cb5011e04484f509ee141c34f855d01da0c8c14682870ff6135400a81dd008d14d624d884903ba098c2c485590aba1b3429187c70f761d9c32b44d186ca15f432e85350c560e2c2d7826309a219722d7c089093620ec3b8865b0f76195a29ac3650afa19741a282630cc2061c097c8a9025a1aec35c85590cae1684097865f103e073415482b30502196a268c661030e22a409686bb0ab2158436685c10a9a0f2417c812686cb15f432e812d0cc6098c2d786610cba13443314113848e0d9442440dd88fa180c2e085fb0d3e181426486a10bf2173c09680890716209408e883b0d9e02fc089825d0cae037432d83a3013215bc276871f055a02b42f6865e89a311f430285290d4217e436685fb0a6a134432b83730cbe196c205859385ba1eb22bec0010c3914e621082d88a6b1e3c24a44d188fa17e43668265092912de27085950b26233a02fc3230792031402f82c105fa00e41b8c4d10b25049e249812709290d661868500825f0dc409743318a6a07ca189c28b068e0eac3ec412787562162067c3a5092901263ce856d055d000632e80010ca900b625e8312800300b411880490002033c19886530cc6099c1ac862b024e1aa21acc001019e1c5a198c7170c65033e000834f0092194c32d87cb0cc50006000823100590006016822b019e000433187cb040a196c23e85f90d56099c19882148197032c249425d8756235a065c28b079206fc12e40018cb200b4115802d0dca033c06583590cae0cbc067826708fa17e436686ab0bf600b40c380b5053612dc14d826708fa17e436686ab0c0614442fd86f30c0a1a8444f87f710d6124c0a281c30e560004305865105921cb427044838c92120c31544b78de612da241c127049e0a1a016c02d0cb9023e133808e8663) (ReplayFast.packedGroup 6 0x102206ac1dd0ee503360f584c30ed21aea064c34d106d021e0438662811f10dc0a440878c3a021c118827f000212741c980cb0452194c06a863b011e197c08d870d0192195a065c247048903260f582670b0615642af80cb0d56152436682650a1e1f4c102889f047e08f424a816d06fe12fa047c27f00021274114863b0ca60e4c06a8175011e198407580c90cb6227c2a18509046a195c20a8719060a033416940c98dae03241a14087810e196206ac36d000102ce36b882b11a202ca065c43102c2156c2ae855f0de6148c28783ef032e0b04232407d80fa156406e8287050a04540e984e100a616dc2f1851b019618642a38551025d032e2498495089a0b5c2138425076608f418484e480fb081435585490d9a227c11e84930386109c097844d0a3a178a015c263029e021c23e80110bf218142fd83b90d9a1a843f38495024e1c0c03e802b022e0354270885f0b6e204c184815e80570c5422a814f016a098c043847d0c0a1a8400887030c560e64065818700fa022c2fc86cd092610ec30185110bf61bcc34f86ab0226197c14581e508b2116c0158657110a194c071889f0cb605ac20240cb9152032a03ec14f08fa181435081270bf21b342fd869f099200441dc807c81c71aac052878d1106086410385d7088a038a0a7c14f0aba1b2423e8086829f1154131801f0022198c134814f032a11ec2fc86cd0d56227c3918495092622940b58099074610ec3d382b8832b065431d414f8436187c102801f0c4e098c0ca80110772076c30d847b0bf217ec30186010d561b34288850f113e1c8c3f387dd02d61f44312814f03de093c145414f8d9a014c26e851b09de17fc15e817b029e138a127c50b00b6118c21d8401080e104c210419583b600441dc826303d609a4043847b0bf218142fd86010d561b3413286a10a52143c14580fb0a16016c2328197032a081439183e3049e138c27582bc83b7021c125856304d2098c14381db04ba09a404382630ef21aac2a486cd01a6145c3ee812f840a04bc44f425d810e00441dc826303d611ec2fc86050bf61b3413286a10d3e0a1414e828b01ca03a408a825c84d3086c32942658d9a1f92080c6cd02021252130c65f080a195a12ec4e10b6e1dd4130421b8436089430e421b810e158c13188a7051618ec008821b114e021c10783b904c611ec2fc86050bf6180436685290a1e17fc3f380fb0a16016c2328197032a051c28a824f82c60f8c40884b084371874112824b04c6021c4538296810f007c331401d810e007206dc1e101b5078e21e889a803b0a7c00e41af8696086a0cfc2770f8103ae45780ea80fb12543fc807c82bf0c2c1d941298bae0852093c12903de0a2a03ec493092a11141f2401f80fa004400f819f093a197c2088227090e20ac32988af0cb6099c052815e80fb00440d7807d024e129c32b41278022007c03e84171056089c329825d0cb501f6008849d003e093c415841b11a2089c33086530cae1104093864900fa18ac42481e2849f093c32d830907ae194c133820508e90976052886504b316a42a38722849f089c00f41af803e067e118861c81c714540bd40d5822e0352015c29b0ec20b241f4886700560f6c041800680fb098c2e485590d561b34391809900f901ce2ff86cb0f0d007e31d801100e60da4071801f01d6067a071c01100e612740d780e2848b123421c88da81c712741b482bb0cc222fc0714037806e0dc417d40e3903e121a039c073048a195c0718633048e0d12071c011093a098c22a824f0996192431580e303c5093e131829b006a00441dc81dd02c2169c28f85210a4e148c34f86f30a2215743ae82c905061fc442f81290b1e0bfa071c29b04fe0384044882504b613cc27a81a90a921a7c37983210702038c2398433084608f2122c65700e6000c00841e3872e1d32021c8250e821c0a001c49d0cc222a40d78035016a0c54021862b0732000c088877302c21924424874c80e701cc30e801106da170c32f82450cae004424e829b049e078c1238649086e0e5c246424f82ea099c14d83d703c6081444f853f0a86152c37988110a1208f43b183ed077e0f040e0842302b61c12122c2290ca5078e1eb81dd02c21d9439c41498732096424640738292198432986570022127403981af848e06ac324863307321d320d5c1a911b501ce1338072833f0c141b4841505a6033413e8826803f0da4075801e82bf1c8c2a0861305ba0ffa0a5c0690cb50526114861c828f06540af4073840a07ac14285590ab6157c35585490d9a1bcc28787d3113e1d1c391823d047e124c24a816d0fa20dfc0398147086212fa0a3c76108ca058c17b843e825f08f40a6817a808720943a086c4803b010c0b2802b003a1732071c3e910ce11c423780e3047d049e0938431116a179a093c1e51079013e0278132822720642ff40ed8d0a18c432784790bf2181436686a1092609a424a84470f4a0376127812303c60a2206dc161086219b2008c0110cb9035609484d88197230414540478d561b342a2401184fe0004023861d0022198c065826308fa181435085f9025a06ac241808301160d9400383170292052c28040cb84fe000430e80110cc611f430286a1025a011c0ab818701ba18ac0898263051606ac0e788a90c9210dc3a4401184fe000430e812d008e098c097863b01da)))) (q (q (q (ReplayFast.packedGroup 6 0xae1c2831b0055018623f86af0f19016e3cb83f5084e136a027c15b0961012e0b08190807f03e439a402b8df20fb2008c04b000611f42fd869f0c0a1a842fc86cd0a9200441dc802b00b6098c01f8285050e124c0278061037e01b400688bc80db0f9424a405b83d2000a025c24b002200ac02d400180021962021c00303ca0a5a000c02b0002012c021805b8492013e33084a10c56023c32440438096098c043804f000600041dc805b08fa00ac2fc86050d9a1a84021405b8096098c0018001077211f42fc86050d9a1a84036404b8496098c043804f000600ac025847d0bf2181436686a1012d012e039805b04c6021c027861d00020ee4057804b016200ac102807c81631284070800308f618143508285050e073c08880b3060a106405840b3800611ec2fc86cd0d560fc40d482b7092a03b41d183550f320cfa057c4a10772012c320836b060a02ba058c6c30e3102be001847b0bf2181436686a1050e0444058404b800600ac14d847b016618142fd86030d421a7c3798511050e032c0254097850a0a1c09181150481016e0438652809f000c23d85f90d9a124c001847b0bf21b3424a83a3087600041dc86050d4214a4066861d01aa016c015804f012e1982027c00308f617e435586cd0e8e02bc30185110bf61bcc015829b009e1cac22685dd0bc615bc15887250e461f44270405b82c207740c8828b032e05c407d805a81ab000c23d86050d4200ac338862d09420e6406f87e30c950336000861d000611ec2fc86cd0ca602bc249843b000611ec2fc80d50c0a1a840c586cd00560ee424a83a3019a025c06e80e2812f128432b836b060a0f4c088828b039e025a071c693022e1a3c1b582c481bb000c23d85f90d9a125430286a1053a17ec379869f00560c241d884a50516075c02984d90bc211341ec83bf0bae138a066c00308f617e435586050d420a742fd86f300561fec143811509ba014c26c85b30bc2113416b83d907660efc066404f800611ec2fd86f3053617e436684930e56125405786050d4200ac1d683b10972203416c850d009e0a2a057c0af00050356001847b0c0a1a8414e802b053602cc0eb847b0bf21b342fd86f30d56124c24a872b089a178c2708105075e085417a8218819b175c3ed40878c3a000c131800108fa01cc04382250c7502c63e783d280970454091829b0096074c2ef80cc810f128430286a1010e18ac1cc80df04d9021e30286a10bf21b34015818b010e092c05840878c0a1a8400184a10bf2180c28885fb0de61a7c2e783b90cae0a6c05980870496075c14d8003053a00ac143826b022a15bc06582b1019b038c16140cb85361bfc07385a2810f061c23b83f1083a021a059c5fb0d3e1814350828505160394074832281630c141b584a1050a0a1c0e7811107a60e8c24b843b012f06c42354087839e0f5c3b18727085206242ed846880e700ac330406d8ae603ec143404b8ec606b4393404389260a1414381bf00c203ec0f985310265000613f80010022188a00fc35d0fdd000e3318003003e021c05a8043032a089c036883305660aa4039865f0ca61984133804a803f000c00f8097010e02c4133865d0d7e196a058c0b30ca5007e059801f010e19a4344826701621afc09340b3844e010e04380b504fe010c119404b8ba22152021c1950096000c021863b010e02c4001804b0166098c32e866103d61aec2ac86cd1149012e31d8003032a01cc33082630196021c0f586bb00961562065c0b10cb902ce24d87ba8163000c0ca809786d21fba039c49b10b5010e20781ae8007000c331400d8416174a001c087016a000c0ca804300da0d341138833056e170c15482630cae198432e865305e60d9c00685770c560b0c1cf806a80db0d3411380b28087000c0438043044e196c32e88210ca5010e0ca800304c6021c24e835f044e01b40218417090d01b62088486808701b4021866680db01b4102878d0cb501b62a086131149010e338866b00e619ba006c20505e6172412585590aba213435585490d9a15ec1d2889f0e4608f424982c3013a053421e8874800718ec0658087016a09fc001800d00860d342e18233056e02c2021c00d00061154043811b0cba04b432c804301a90036001849b0196021c05a827f06a6007c00686588007021c0658263000619840368657069a025c38a807f091e197204bc63703d60a2c2b085c10cba033441f82a901b901b608b8661006a00ac0f5868b0d7604b4179876b0abe1db41ad84d307ce143c1d583a50e622162001c0cb010e02d413f849d06a6000c006c6d70726008c192878105ca0b9c16d848d01de025c388825b001a05a402a806d034d000e32c8003022f1a0c01586868197098c04386570c76045c06584550bee196c32e88d301ab052412480d4819700d408b849b08aa007c32c835f0726032c088811f079e0e8c24a86190d421f8c0a4c4cb0c55032e1c9849b029e032c14341178292198408b863a829318ec01a81950cc20e4c1af849d03d6052408883cf0746125430c86a101960a120cac01f0cb1057e29e8722829f0e4c1af855d09ee214c062414987260d7c24e828b0ab2157436684f7092a03141d1807f079a0b6c1964127803e1a2a08dc01f0d05045e32d865d074e04b41ad40d58c7600d40b080d481d70b9c19540e3898e163417f40dd8746) (ReplayFast.packedGroup 6 0xd41cd8649086207840b085a70a421bcc0354255860a1874176865904d209542468317087218ec18d864884ab1964182861d04aa1924116863b063700d40f08844862f11dc001822d0ca90c4e23b84a905d10c1623b8003045e1952176c47700061b7a15ac477056a0ba60018654856b195c15a84a90e350b960318891096d0b7e2eb87fe856b08b431d8661056a088c40e8652856b09fc40f84770dbe121a151c813096909361be8379078507361d2849083830e1418e40e7863a0c34185869c81af10bc14d82c080a70a24066400d849a21a400680d6802b039c02980150cad01ce0f3872e802b01cc32c80530caa228c00f81cd0946070400a40e1916e18ea00ac649039a007c15280e111460e7c19584a300fe196c30e866109d210c4329801502c20a5e10f863a839b228c00f82a5073e123421a82e9064a0254048800f08fa17e436681c10cb613a44168653087606040e641c188fa17e4366865b10961982039c65900a6198c0398655073e095c24f81c080e70d8c122867504ae01ca032c441055a15d414b872108be019427082790bfd0a5e21688310921070e34484e90cd1014e32c805301cf095c32a405385760a8c32a807300a6024c1cf80eb01cd01ce16d839f093e12341728073056a0fcc0e140538caa0a8c32482df00a61874331863b02c20a5a029c2df0cc6187402982be85bf198416dc39f094617d20e1c39f093e12341728325086a12140e142a38caa14bc09d839f091a0b7c17482ed053a02443bf80f283d300c43c44047808e11f20e2c11904f20a8a0dac1a70f21017609084790bf2181435585cf099214a40148175078217b445982ad0ada06d425885d7038a056c10b805d03d107e622a81f9083211a2159c28906510a8e05081010756041a104c2a30032004c06241c1891a0b94192413d88be04f422e41af84120d6209bc34b026d04ce20f8132827b01943c44131874a1534448806303ba04c209bc1a7035e0cf408782b280f30c9416d828c804b0e9c0e04023804601e41944021804a008202cc13d026e0162109c3b70539029e18880a70669018e1e28063078507a605280a109761e542b781e8836b175c0948213013a05b4258416382c606d2181c79510c2136200bc29b07d2225c1f7880b08de0f6c00b8085063a12f41c4858a85831a7c379831d06460c2c186808d0632057434e42498d3e1bcc414417b8f860f22016c02d0a01044e0b2829f07d903660f081610862025c23d86fd0bf218142fd85e90c2603e429486f308ca065c1f782f305f2004c151856510dd035e06b80d90d39025e23d86fd0c0a17ec2f485290de610c40b081e1032e0fbc232833700260b0404b40438492098c021405388f217e436687e70fee180428786ab0bf610c410282710db621cc391811304260e9404e87e903c2079c26e805309be146c409817a82670ad409942ff83f61d3a0e5c1cb03710bf61c784af0b590bde355851884f7093c24340e5883209ea033c2a3007f15ac2c34015874e11ec2fd86f30c0a13242fc86cd0b4218041f583ef112200fc23783db066603942f98013002a079c17c806685eb08bc30e42e78446194a16ec2210ca50b66136828c85a70a442364047808e17e215ec52f05790b2e32a822d0cc50b16110861c857f087c329429783c21492010c02107360caa135c26d04d60a5a0edc1a703b50af6134848c84f709bc236405b84f604fc1464005800a016a097c271025d039e09c80e685730ee41ba41438772050a15bc3b909550ace1dc83b4853b0f4432e4297879a1972146c3d50cb904f609e865c826f04dc32e413f827e1972144c3490cb90a1e1e5865c85070d5432e427d86a2197213dc36b0cb909be182865c84db0c0c32e426b87221972134c3970cb9099e1ca865c84cb0d8432e425d86da197212dc4a10cb9093e1a9865c848b0d7c32e413b82761972120c35d0cb9007e00f865c846b00d416385d908fd08ce1b4865c84631b4c2fc404784e2011a01fc03f0ff908a63788737057e17b204bc2a3012e0bea0e9c18903a5089e0b087be84370a9419542158dd211fa0f9c34b035d071e0e3818483df05842c241e9855a16c20f2c6650c5a225433841dd875603ec1e241db86960cf2023c0470cbd075e2da865e82ff05fc32f41d58ace197a0e9c27b0cbd0736165865e83930fc40e441c3839a197a0e0c5bf0cbd06c63f5865e835f1c2c32f41838306197a0d6c3fd0cbd06060c0865e834f0acc32f4195889e197a0c8c3fb0cbd062e206865e8313104c32f417187e210720b4c40b0cbd059e203865e829f100432f414d8806197a099c3ff0cbd049e1f8845282470fc415b405d8e1e01740c9411f806a1cda03ac2af00ea05ea00dc77700360fa208dc84302560f22008c0a102321d0a000c0110001045e2f780c0822b0be40f68464820b177c2614103869e0ca207cc27704c903b642c81d481d3203c16c40e781261cf2072c3350666027c0b340e38bbe05d444640e1873a0a9419340dd873617d2055c2170426040c05540d5888605cc1fc40cd84e20d9a065c3d705361d9439b40c9806204ac06140b386760ad2058c89d0de61a7c3d1875d010600aa057c0c9069a16d415b40978ad61642047c3a7067101ae03583ee810f09cc11e81c1092501f6052872280e70d34192404b83c2012a036c0f91191)) (q (ReplayFast.packedGroup 6 0xe8c059861d014e05fc11d40a780d2054406f816702d6031c05340df80d2054421d80f6818f21ac32940a78cf2199413885d480b3096c00e843500e20e6c136801500d211b4235818b032a08ec132805880e3196400e80a6802b005400e801f0047029c32c401580d200740a8825b04d210d413681c902e2039401180df002a11f42fc86cd00e2049c0cd846a80e3096c21a826d03ee11ac21d82630925008e12d8123003a09a421a848d00d2039432c802304da07240b881b700e211ac093805500ae0422011c28905660d0c16c80ef018e008a084c01d04b6042413281410425039600e8315014f000432a40638542155a00ec01d0319016e1ec842f07d5007612d8069086a00740c3806304d2123412b828f05220a4c315826d05b2016c0b0829d08da11ac30e8239074610ec23f85f90c0a17ec36685290d3e1bcc24c80450ef609cc13a86d9014e1964120828902e20edc0c8810f0439029e044838080c709a40d2405b84b609a40d2813f00b60b6414182650442196c32b86590ca607bc14d8309040a09c4217821508fe023403185f8803b10d412d826904da0af444081a5048e18ac31d820101ca11b432b818b07ae1b8430e801d043e194c23f8271040a17e42a480a7034200320c6c0690cc5054600186808127024c31540c1899a0302062c12b066e031209dc2670c55035609d862a80330e1400c400587ae17ec37983bf0bf2173c300881306ee082c0b7815b06160544002843280db1b342e784410f6203540e6817308c61c840f6818d085617fc03686d8813f027c04080be821309b41358109051902161868085063d00ae3eb86f507da00ac1ed80e6802b06a400a41b985fe19220d9c1cb0c91037e06f8648834b165c324419f8e9a19220afc1a50c91054e0a9864882b306e4324404d809a19220a5c1bb0c91052621b864880e307ec32440638a920032022c02f0089006618583a501ee11e422285f90bf6180c36687f30d3e17040ee87d50382018c25d801900e20a8a02cc05905b101961eb84410bf218042e786cd0a1e215434a81cd055a01942ba856f0a7602a422e845f05f207c206bc479053617ec16086f301ae202a08bc4310bd5041e37787be820b11940df845c820301a435340f7846211e206ac5cf1186110417982f9074e0eac35a83dd0b2a20c406a40e3905e0ac2065c6cd075609e407b810101f6041a024c0a510be0122064c3a706121c0202dc26f00b502c61d48340815f10ac24086030a22181429485f90d9a0bcc01a82c907ce1d9c22c81d90921029e102827104790286448806309b101ae056873309de0f7c0b78571036501a623b80030caa07f40358661062601a40eb822d044618ec11786530c3a00d405380af0cb6093c3b8862b0192028404e80cb033e02c2065c29b0a7e15e444f87470f5221dc07140c988ee000c32a806b0cc20c4c034822d0c76029c0fe822f0c3a075c057865b049e088c32980350e4617c429f85430116020c05884e702b623143d440af83fa029c14d847700061954116863b045e187401a82230ca6029418486b70116020c05787ab075a0c2410282710df211d2057c477000619541118653045e18740528258814f07f423b80030caa01ac330831300d208b431d822f0c3a00d4111865303ae1964122834d0cb60e9c05280af0352029c0618121002a18aa053c16109e613d427c85a10de61314053833502b211bc187877b10ea0fb2057c06b0cc20c4c23b80030caa01a41118653045e18740eb834d0cb602940fe822d0c7600d40af806b0cc20c4c03481d7048a11dc0018655045e1874090862b04a60b6a034c06b0cc20c4c0fe82bb08ee000c32a80c9082e18ec182861d00d219641118653015e052a034c06b0cc2032420b863b0196058403440cb83fa0c1430e806b0cc2032420b863b006a11dc00186550446032c3294069820a0c1430e808903fa01ac33080c9082e18ec01a82bb024611dc00186550446121432980690cb6045c03586610192105c31d82f709e50416035814881930324182861c819301ac330831308ee000c32a82230ca607f4082827b0192196a082c0b500d61984189847700061954111865303fa0aec082865b015e08b432c863b0ee200d431580cb033f05841298344820b11dc00186550446194c0fe80c980d20412035c0c900d607f2064c4770006195417a8477000619540648105845a18ea064c1fd006a0414064865905e611dc00186550536130416485770b0215e411186ab0a921b3426480b1113a194c3038219071a056c36d820501f210f404e8705074a12cc2994105819219640fe847700060844165863a819311dc001865505ce0324410865a819308cc1a6832f03fa11dc0018655044608b4329863b040a00d440e8227019a067c064838d0aee0412119c34d03fa11dc001865501320d0c1548223045a194c31d84c3019a15da113c34d016a13e427384c3055220da10cc035019203041c6808b01060a6410c82df042d07f632b82b503fa0d8c1ab82330c3a196432d83a7044e194c05282590f55089e23b80030f6507f632b836f056904d60fe864880d711dc174826900d6091432c824f0cb60c2412e861d05da04d43ef859d045a172c31d82270ea6192209ac07f011218ac12b813b026901ae182861d04aa0c6c03583170c750c6e1cd875280d7) (ReplayFast.packedGroup 6 0x4632b818d09d2000c00680110cb2196c09b806508f500460c6800d086211e42fc86050c02132428780730c760064016815d02ca08ac30e81c501da0042016c18d001a10c423c85fb0de60064300850f00e617e436687d70fc2200c028886e80430d3c06640158d9a1aac36d81b50e450036053818d000619543308027002a11ec2fc86050bf6180c2e786cd099214a437985c1004218740908387001a194c016863b01c2058402c877b0076135c378858700ce13ac01a8757018601bc3e88042805b000c10f8654801b008430e818d00061954330802708f61814294801509d2003431d8161023e0172006c18d00061954330802708f6180c2e080150042187409083870bf61bcc2fc854907ae061c016805b007e044c1388205001900b60c684e900061954330802708f6180c2e080150042187409083870bf61a7c30284c90bf21aac1eb815d02ca01143918205013a00b2022c1210716022402f403f80061954013847b0bf61bcc30284c900b602cc01f80468043000c32a82dd016a063400186550cc2009c23d86050a5217e42e784e9004218ec0b081750bda1ce4378822903260ab40ef801311150086001822a802b19840c680030caa042400a84a3004e03741eb865908f218142fd85290de6008431d81610ef61ef4393842901f602f430e80450c0617042fc86cd0b9e077402584b7074e112c35a40bd8caa128c00a810901ba196401383d708f217ec37987bd085203ec0b087270c0617042fc86cd0b9e02d411081310ca6135c27480ff0bd9008600186550cc2128c084818d002a009c06e865908f217ec379869f016605740b280bd00420afa05ec16502ba0a6c3b18429085e03ec07340218006195433080150212128c06e865908f2008416b83a5070a012a010c01509d2000c32a80270212128c06e865908f217e42e783d7035e12c434e856d088e0082059c201004e005423c86030b8217ec37985f90b9e128c3bb872700b610a432b80fb083211b423482f108760f0c4188784813301a40b5826080231e54008407b899a0c0a008c01110be133c26c80390719004600880c080d30a6c17980e50f260b0c01882b10bbe15bc054810480b30584044838b0ee2048424086050bf6180c264869f0de6170408e87d500b605ea02bc0fd009a031a02ac0a508fe1abc10b404b8bf21b3430185c103ba0b92005c12100161202023c2090de1010e05684b5055605bc02c81928077205c0144021855a1e12001c001007610d400a800308f617e436687c70006005423d86050d4206f41cd81030c3a00840d582630d610086131804d0736044413f861d025a0a2c0e7815302b2052c02a805702be00840a1800f01e601ec063403b800611ec2fc86cd000211dc13f866100d2010c3ee81110132011c15b803b02460254048861d0096003a04cc66100862002034c0030cc211ec30286a10bf21b342a486ab0496098c3f387dd0e061aa414280d30c3a22a40f58517044a04bc32940478736123201ec09903e500ee1cd848d065203ac14380c6806722e43294027804e0c04019402780121224251803302d20b4c004401d89160022005c4f10d8d002601981690946002c0138009003a0c0421a88cd0166123409a819505c60b4401e8221030a053200ec03302d2128c180843501ea02cc246846705c60072005c00b0066128c0b48301086a03d405980ef026a119c00e82cf05a2034401e401d8876035c0198169002a01a415481a7035a0072013c0d70066128c0b4801500d2003c01d80e9060210d407a82a70166119c21d814d0552007600e802703860324023866a804f1a343488673074e0a04138818e803b00cc03480d702d2005411081ff0c3a087415c8121003a026416a8027017a13ec301810081d30c040b48015094601a421a82a7026a11b423381c7035a088415c82ce807700cc25180d702d200540d38301086a03d415382d1004e00ec0c6861d003a048427e847c81af128c06e40338946035c06e8015031a128c22a887f0212195c23f85f90c0a17ec30186cd0a521bcc21a87f7027218ec3bd8125074a03a424982730db200cc0ef85aa81d3058422a80e8824b11fc30185c10bf21b3407b8891024a1eda09cc18b040211a421d8607057d04d60c5875081eb042407a848c81f70e0c1c581090919035e00a818d0cb2195c21a809b10fe04241c580d68137128c246838305d603d412f80d702ae04d40a5404b800611dc13f80b5046e098c05a800308ee09fc0c0823b020217e430286cd0d42124c2e4843b029e062c0cc819b0cc20554021815f0222200402681528083058423f86050a520114300850f0bf6227437985f90d9a10c43df81e10096045c1bb82fb0082164407d809b0969049e3fb843103c21f9c00c87e882470994049813b0651040e049810281e703cc31540f181e218aa088c8490c55025604a862a821f04e4315410984ae18aa048c0910c550136026862a81fb0e7431540f5874218aa077c2e3091902860ee80a080370f5c00d40e181c20632072c30b03810006000865881bf03f433d4087810e0742063c0f50c5502ce1838202814f005433040718306053a02cc3df0c7100760448658802b096c00e843500e20e6c02c80150222073c246824700d205443848654802b007412d8071073609b400f801500d20a3414e82650512))) (q (q (ReplayFast.packedGroup 6 0x6e009821f001a094c1cd848d034a004c322804d0e8a107c14a81b300e2054a009c18d000a001c009801508f217e435586cd0fee0074300850f0a92003413f801b0fce045426c855504a2194c00a87f70db609c41028723074a0274043401b801a006a00ec007003a10ac00a84790c0617042fc86cd0002194c36d8607074a0bf40f1401d802a004c23c85f90d9a1aac006825304fe079436d85190c0e1d1c1d285388027000432c801d000e005400884790c0617042fc86cd00261f9c3fb842b1132046c36c401d803a004e003801104fe005423c86010a1e00342fc86cd0fee1f9c09e843d0882180c288865309d21b6c1d183a500261fa40f48008803b005400884790bf21b34000842b05fa033c1388652802300540068011003719841cd81a48033005423c860509920e8c1d383bd0032004c2b680350eaa042c2584019802a0e8c1d383bb056208d4009c65b03b6195a005c0010df212b41f44009802a0bcc07182c6800f1874002800d04a6043c0498056800b1964000c315000219540c68015062a001c00884790c0617042fd869f0bf2173c0068019041e00141c580850036198443f80090442187400981210112002c1e28743075601aa002c00d04a60064107818d002a0c54003801108f2180c2e08605099217e436685cf0bf60b1444e86610012069400987f707ae00141c18811097a12c40508575074e1ccc156888f07ee05cc26c4019801a0c540c680070cc2005400881a5003a194c0ba8032800f063400a84790bf21b3401587f70032083c01186010a1e180c2e085fb0c0a1324003802f004a0be409580c5078e1d0c05483e3074e13b400f4025831a005423c85f90d9a1fdc3f38019004a18042878315000200343c487d30db100be0c6801508f217ec34f85f90d9a1fdc3f380190056083c01186010a1e180c2e086f30c0a13243eb87e10dea1b6442184eb025603141e3874307c20e9c00fc8110159001e012863b031a005423c85f90d9a003401587f70046180428786030a2217ec34f85cf0116020c00f8007028a204c3d8830900d2196c0ea8656803f008c041808b002a063400c84790bf61bcc34f801f0bf100ae0c6801508f217e436687f7004a008c300850f0c0614442fd869f0ca618ec27486071172196c21d8441013100960c6801508f2181426486010a1e17e4011806d003217ec44e86f30d3e14a436687e70fee00ac01687e1004a056c05b830d041a04542bf86d8805b145426c802f03da051a015c18d002a11e42fc86cd0fee00642fd8023113a180428786ab11721c8c04e816d002a0a6425a80a90229008e30e8315000219541108022804b013c3f040238c3a0c5400086550dc200540c684790bf61a7c012838b0032006c30185c10b4a021437985f90d56181432984e90046032c07c86a2804b0c5400086550c3a088418a80010caa0094370861c804b194c00a818d08f217e436687e70a921aac18a8001001a13a410288b90c0e1b6c138872302da10f41d280df0efa08fc0d182510a56154a011c02302b61f84275402382da081c055401f8fae0c64031802a802b0054134800d10fe14bc0cf401b811a1ee200ac0150045005e0018654802b000c32a800d10fe14bc1cd819e802319640c680010c76198400886550027003443f814901350046330822b0caa00340a481a50946009c1c183d70c3a040432b85f90c0607e40dc85cf0b8210ec178878507ea20e41e482ad025604642b7821f097605dc329400d800600340c680110caa0054009863b02c2041c04b40138006195415f80110006195400a80170cb20634009861d090217e4355805300fa196a009c015002e004c32c40178a5e00340c6843108f20a6c2fc85fb04921b3434f86f30706219c00b807f0212035406380f105c20a741d1810d092a07d43cf4015801a063423f82f30c02143c08b863b057e00340c682f3086211fc300850f08ba10f4082807310ae180c2e085110c0a17e427480150c3a07142ef84d909760b0c163829f0b2a1b642eb83c7078609341bd80bb0172140403b8806802b00340c6847f0c02143c17981170dc1004e132813f0a5e0e6c03c4011800600340c680110caa005404b80130ca600340c680410589004e00681e102c2063421880d908f2010437e86050bf617a429486f3022e065c00983ee802b195c0088015003e196200ac63b0006195415f80030cae0044006818d08621b8c30e847b0bf2181430085a10992143c00d802502ba059400a865b014a01243ce86e7055e0cdc4448038804b006c0c6800d08f617ec37985f90d9a168431d865708621a6c1f583db004a196c0308055014a09dc03a879c804b09f40e9401b831a003423d86010a1e17ec3798605099217e42e786ab086211041eb877700361a5422f845d02ba079c17d883500f6163c13c812880270cdc00980368023003400880db0cae009432c802d007704dc32d402d831a003406d816108620e9c23d85f90bf6180407b85a10d9a1bcc28784450c1a00b41f54025801a063423c85f90c021b3428781268023195c008800d031a10c431d8653044a187423e85f90c0216842e786cd0a1e1fdc3f380730976145c012815d02ca05e43d881d50be6196c051808e804b0634006847d0bf61bcc2fc84310eee0fac0c481d508de009432d402d80e611bc19980b10be5) (ReplayFast.packedGroup 4 0x20fc00c85fc8017005400381210cae002c040809f017e00f432d400f802a11f430284c9000e0484300850f0bf201b430185c1015e195c00783a710ba115c1e3400f80760052004c2970002196432a861d002a11f430286010a1e180c2e085110bf21b34006887f0ca6071400480d710e21982004c0150ca613a432d800702420e1c01381370cc2195c179800908ba216421e801c80130054274842b001200c44014007802e06340008659000e0054006839b034a11e42fc86050c021324287800f002201b43304011801a004c1cd81a5000e005423c86050a52003c300850f0c0614442fd86f30bf21b342d0820f0fee00441bb86610fce045401684e102fa15d40b184b100360e9c05183110669006e00a82b10cb6130c09b865680230034009839b034a001c007820f04fe1984215801508f217e436687e70fee180c2e086050a5215242fd800d005a14b42aa8569039a226422c837906f6067440984b1034609441068242801f001c00a800d08f2180428786030b8217e436685cf04fe000400887e70fee003c22087850a6e073409e842b1062165417e812b0dd9003e00a800d08f217e4366847700360cbc416843b1002004c006839b034a087c099804d054a086c1778325012a024416681b1001d006e00684771002006a00ec3370011)) (q (ReplayFast.packedGroup 1 0x13a4010865a8003000432c86550c3a002400a847d0c0a132400381210052180c2e083870c02143c2fd86f30bf2003443f80d70cc201b400783770016) (ReplayFast.packedGroup 0 0xc68003000a195400082210002005423c85f90ca6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294277 : (runProg 6 (evenMask 217) (s2294277,get4 s2294277 0) p2294277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h26 h28 h29 h44 h50 h52 h58 h59 h64 h90 h92 h125 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u63 := (R (R (R Z4033 u26 26) u90 90) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2294277 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1226,(R (R Z2642 u113 113) u123 123),Z3862⟩,⟨Z441,Z1609,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4076⟩,⟨(R u7 Z720 7),(R u102 Z2049 102),Z3445,(R u7 Z720 7)⟩,⟨Z958,(R Z2299 u61 61),Z3660,Z958⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1426 92),(R u37 Z2703 37),Z3948⟩,⟨Z499,(R u50 Z1732 50),(R u126 Z3304 126),Z499⟩,⟨Z771,(R (R Z2141 u44 44) u58 58),Z3509,Z771⟩,⟨(R u29 Z1032 29),(R u126 (R u102 Z2375 102) 126),Z3716,(R u29 Z1032 29)⟩⟩,⟨⟨Z261,(R (R u29 Z1471 29) u61 61),(R u63 Z2811 63),Z3987⟩,⟨(R (R Z570 u28 28) u44 44),Z1831,Z3331,(R (R Z570 u28 28) u44 44)⟩,⟨Z805,(R (R Z2219 u105 105) u123 123),Z3575,Z805⟩,⟨(R u7 Z1145 7),Z2450,Z3762,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z342 7),(R u29 Z1556 29),(R Z2883 u64 64),(R (R Z4030 u26 26) u90 90)⟩,⟨Z652,(R u102 (R u101 Z1935 101) 102),Z3390,Z652⟩,⟨(R u50 Z877 50),Z2262,Z3618,(R u50 Z877 50)⟩,⟨Z1195,(R u50 Z2547 50),Z3824,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),Z2678,Z3868⟩,⟨Z453,(R Z1630 u64 64),(R u126 (R u125 Z3193 125) 126),Z4132⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),Z3467,(R u71 Z740 71)⟩,⟨Z971,Z2336,Z3666,Z971⟩⟩,⟨⟨Z155,(R u92 Z1430 92),Z2753,Z3960⟩,⟨(R Z514 u3 3),Z1765,Z3308,(R Z514 u3 3)⟩,⟨Z775,(R (R Z2166 u105 105) u122 122),Z3515,Z775⟩,⟨Z1076,Z2389,Z3724,Z1076⟩⟩,⟨⟨(R u102 Z288 102),(R u29 Z1502 29),(R u63 Z2821 63),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u92 Z575 92),(R (R Z1844 u44 44) u52 52),Z3339,(R u92 Z575 92)⟩,⟨(R u1 Z819 1),Z2250,Z3589,(R u1 Z819 1)⟩,⟨(R u71 Z1165 71),(R (R Z2461 u44 44) u64 64),Z3776,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u63 Z1562 63),Z2907,Z4041⟩,⟨Z668,(R u102 (R u101 Z1939 101) 102),Z3417,Z668⟩,⟨(R (R Z914 u90 90) u114 114),Z2266,Z3633,(R (R Z914 u90 90) u114 114)⟩,⟨Z1199,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3828,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2682,Z3882⟩,⟨Z473,(R u92 Z1643 92),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4144⟩,⟨Z758,(R u57 Z2080 57),Z3483,Z758⟩,⟨(R (R Z992 u28 28) u52 52),(R u102 Z2366 102),Z3691,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z159,(R u92 Z1440 92),(R u50 Z2766 50),Z3968⟩,⟨Z538,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3319,Z538⟩,⟨Z779,Z2188,Z3525,Z779⟩,⟨Z1095,(R u63 Z2401 63),Z3752,Z1095⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1526 u26 26) u62 62),(R (R (R Z2856 u103 103) u117 117) u127 127),Z4013⟩,⟨(R u92 Z592 92),Z1867,Z3359,(R u92 Z592 92)⟩,⟨Z833,Z2254,Z3596,Z833⟩,⟨Z1183,Z2485,Z3787,Z1183⟩⟩,⟨⟨(R u1 Z392 1),(R u63 (R u29 Z1566 29) 63),(R u57 Z2927 57),Z4046⟩,⟨Z701,Z2011,Z3430,Z701⟩,⟨Z922,Z2270,Z3647,Z922⟩,⟨Z1203,Z2594,Z3835,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),Z2692,Z3886⟩,⟨Z493,Z1712,(R u63 (R (R Z3237 u59 59) u61 61) 63),Z493⟩,⟨Z765,Z2126,Z3503,Z765⟩,⟨(R u92 Z1011 92),(R u126 Z2371 126),Z3707,(R u92 Z1011 92)⟩⟩,⟨⟨(R Z164 u3 3),(R u92 (R Z1444 u90 90) 92),(R u126 (R u102 Z2799 102) 126),Z3977⟩,⟨Z551,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3324,Z551⟩,⟨Z796,(R (R Z2195 u44 44) u59 59),Z3550,Z796⟩,⟨Z1126,Z2435,Z3758,Z1126⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u126 Z1546 126),Z2863,(R (R Z4025 u26 26) u90 90)⟩,⟨(R u29 Z609 29),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3384,(R u29 Z609 29)⟩,⟨Z865,Z2258,Z3614,Z865⟩,⟨Z1189,(R u57 (R u50 Z2493 50) 57),Z3810,Z1189⟩⟩,⟨⟨(R u65 Z415 65),(R u63 Z1572 63),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4071⟩,⟨(R u7 Z713 7),Z2031,Z3436,(R u7 Z713 7)⟩,⟨(R Z938 u3 3),(R u37 Z2281 37),Z3653,(R Z938 u3 3)⟩,⟨Z1219,(R (R Z2619 u52 52) u59 59),Z3858,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1228,(R (R Z2644 u113 113) u123 123),Z3863⟩,⟨Z444,(R Z1627 u28 28),(R u92 Z3097 92),Z4105⟩,⟨(R u7 Z722 7),(R u102 Z2051 102),Z3446,(R u7 Z722 7)⟩,⟨Z961,Z2329,Z3661,Z961⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1427 92),(R u37 Z2710 37),Z3951⟩,⟨Z500,(R (R Z1734 u33 33) u38 38),(R u126 Z3305 126),Z500⟩,⟨Z772,(R (R Z2143 u44 44) u58 58),Z3510,Z772⟩,⟨(R Z1046 u5 5),Z2382,Z3719,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,(R (R u29 Z1472 29) u61 61),Z2813,Z3990⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1839 u44 44) u52 52),Z3333,(R (R Z571 u28 28) u44 44)⟩,⟨Z809,(R (R Z2220 u105 105) u123 123),Z3577,Z809⟩,⟨(R u7 Z1148 7),(R (R Z2456 u44 44) u64 64),Z3763,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z343 7),(R u63 (R u29 Z1557 29) 63),(R (R Z2884 u52 52) u64 64),(R (R Z4031 u26 26) u90 90)⟩,⟨Z659,(R u102 (R u101 Z1936 101) 102),Z3395,Z659⟩,⟨(R u50 Z880 50),Z2263,Z3619,(R u50 Z880 50)⟩,⟨Z1196,(R u50 Z2548 50),Z3825,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 (R u29 Z1253 29) 57),Z2679,Z3875⟩,⟨Z455,(R (R Z1631 u28 28) u64 64),(R u126 (R u125 Z3194 125) 126),Z4133⟩,⟨(R u71 Z745 71),(R u57 Z2070 57),Z3469,(R u71 Z745 71)⟩,⟨Z973,Z2342,Z3670,Z973⟩⟩,⟨⟨Z156,(R u92 Z1437 92),(R u50 Z2754 50),(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z515 u3 3),Z1773,(R Z3315 u127 127),(R Z515 u3 3)⟩,⟨Z776,(R (R Z2168 u105 105) u122 122),Z3517,Z776⟩,⟨Z1087,(R u63 Z2392 63),Z3733,Z1087⟩⟩,⟨⟨(R u102 Z291 102),(R u29 Z1503 29),(R u63 Z2824 63),Z4000⟩,⟨(R u92 Z588 92),Z1852,Z3341,(R u92 Z588 92)⟩,⟨(R u1 Z821 1),Z2251,Z3591,(R u1 Z821 1)⟩,⟨(R u71 Z1171 71),Z2480,Z3780,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u63 Z1563 63),Z2909,Z4042⟩,⟨Z675,(R u102 (R u101 Z1940 101) 102),Z3424,Z675⟩,⟨Z917,Z2267,Z3635,Z917⟩,⟨Z1200,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3829,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u59 59),Z2683,Z3883⟩,⟨Z479,(R u92 Z1644 92),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4158⟩,⟨Z759,(R Z2086 u33 33),Z3495,Z759⟩,⟨(R (R Z994 u28 28) u52 52),(R u126 Z2367 126),Z3696,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z160,(R u92 (R Z1441 u90 90) 92),(R (R Z2777 u38 38) u62 62),Z3971⟩,⟨(R Z540 u67 67),Z1799,Z3321,(R Z540 u67 67)⟩,⟨Z780,(R (R Z2191 u44 44) u59 59),Z3534,Z780⟩,⟨Z1099,(R Z2404 u39 39),Z3754,Z1099⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1540,(R (R (R Z2858 u103 103) u117 117) u127 127),(R (R Z4017 u26 26) u90 90)⟩,⟨Z599,Z1869,Z3373,Z599⟩,⟨(R u65 Z843 65),Z2255,Z3598,(R u65 Z843 65)⟩,⟨Z1184,Z2486,Z3789,Z1184⟩⟩,⟨⟨(R u1 Z398 1),(R u63 (R u29 Z1568 29) 63),(R u57 Z2928 57),Z4047⟩,⟨Z702,Z2028,Z3432,Z702⟩,⟨Z924,Z2271,Z3649,Z924⟩,⟨Z1205,(R (R Z2615 u52 52) u59 59),Z3837,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1375 92),Z2693,Z3940⟩,⟨Z494,(R u50 Z1726 50),(R u126 Z3301 126),Z494⟩,⟨Z768,Z2135,Z3505,Z768⟩,⟨(R u92 Z1014 92),(R u126 (R u102 Z2372 102) 126),Z3708,(R u92 Z1014 92)⟩⟩,⟨⟨Z182,(R u92 (R Z1446 u90 90) 92),Z2806,(R (R Z3981 u26 26) u90 90)⟩,⟨Z557,Z1818,Z3325,Z557⟩,⟨Z800,Z2201,Z3551,Z800⟩,⟨Z1128,Z2437,Z3759,Z1128⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1547 u90 90) u93 93),Z2869,(R (R Z4026 u26 26) u90 90)⟩,⟨(R Z621 u5 5),(R u102 (R u101 Z1932 101) 102),Z3385,(R Z621 u5 5)⟩,⟨(R u50 Z868 50),Z2259,Z3615,(R u50 Z868 50)⟩,⟨Z1191,(R u57 (R u50 Z2497 50) 57),Z3820,Z1191⟩⟩,⟨⟨(R u65 Z418 65),Z1584,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4072⟩,⟨(R u7 Z714 7),(R (R Z2033 u38 38) u39 39),Z3437,(R u7 Z714 7)⟩,⟨(R Z940 u3 3),(R u37 Z2285 37),Z3654,(R Z940 u3 3)⟩,⟨Z1221,Z2627,Z3859,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u29 Z1248 29) 57),(R Z2645 u123 123),Z3864⟩,⟨Z447,(R (R Z1628 u28 28) u64 64),(R u92 Z3098 92),Z4106⟩,⟨(R u7 Z723 7),Z2054,Z3449,(R u7 Z723 7)⟩,⟨(R Z964 u67 67),Z2330,Z3663,(R Z964 u67 67)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1428 92),(R u37 Z2712 37),Z3955⟩,⟨Z503,(R u102 Z1749 102),(R u126 Z3306 126),Z503⟩,⟨Z773,(R (R Z2164 u105 105) u122 122),Z3512,Z773⟩,⟨Z1050,(R u63 Z2385 63),Z3721,Z1050⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R (R u29 Z1473 29) u61 61),(R u63 Z2815 63),Z3991⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),Z3335,(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z814 1),(R Z2221 u123 123),Z3578,(R u1 Z814 1)⟩,⟨(R u7 Z1149 7),(R (R Z2458 u44 44) u64 64),Z3764,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1558,(R (R Z2885 u52 52) u64 64),Z4035⟩,⟨Z664,(R u102 (R u101 Z1937 101) 102),Z3397,Z664⟩,⟨(R u50 Z883 50),Z2264,Z3620,(R u50 Z883 50)⟩,⟨Z1197,(R u50 Z2551 50),Z3826,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u29 Z1254 29) 57),Z2680,Z3880⟩,⟨Z458,(R (R Z1632 u28 28) u64 64),(R u126 (R Z3210 u122 122) 126),Z4137⟩,⟨(R u71 Z746 71),(R u57 Z2074 57),Z3472,(R u71 Z746 71)⟩,⟨Z976,(R (R Z2353 u38 38) u62 62),Z3689,Z976⟩⟩,⟨⟨Z157,(R u92 Z1438 92),Z2757,Z3963⟩,⟨(R Z519 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3317,(R Z519 u3 3)⟩,⟨Z777,(R Z2169 u122 122),Z3519,Z777⟩,⟨Z1089,(R u63 Z2394 63),Z3742,Z1089⟩⟩,⟨⟨(R u102 Z293 102),(R u29 Z1508 29),(R Z2829 u39 39),Z4002⟩,⟨(R u92 Z589 92),Z1861,Z3351,(R u92 Z589 92)⟩,⟨(R u1 Z823 1),Z2252,Z3593,(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),Z2482,Z3783,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u29 Z1564 29),Z2911,Z4043⟩,⟨Z678,(R u102 (R u101 Z1941 101) 102),Z3425,Z678⟩,⟨Z919,Z2268,Z3644,Z919⟩,⟨Z1201,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3830,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1364 u28 28) u59 59),Z2690,Z3884⟩,⟨Z484,(R u92 Z1650 92),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z484⟩,⟨Z761,Z2117,Z3500,Z761⟩,⟨(R (R Z995 u28 28) u52 52),Z2368,Z3703,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z161,(R u92 (R Z1442 u90 90) 92),(R u126 (R u102 Z2793 102) 126),Z3972⟩,⟨Z546,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3322,Z546⟩,⟨Z782,(R (R Z2193 u44 44) u59 59),Z3545,Z782⟩,⟨Z1102,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3756,Z1102⟩⟩,⟨⟨(R u71 Z321 71),(R u126 Z1541 126),Z2859,(R (R Z4019 u26 26) u90 90)⟩,⟨(R u29 Z602 29),Z1870,Z3380,(R u29 Z602 29)⟩,⟨(R (R Z859 u89 89) u113 113),Z2256,Z3599,(R (R Z859 u89 89) u113 113)⟩,⟨Z1186,Z2487,Z3791,Z1186⟩⟩,⟨⟨(R u1 Z401 1),(R u63 (R u29 Z1569 29) 63),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4067⟩,⟨Z704,Z2029,Z3433,Z704⟩,⟨Z926,Z2272,Z3651,Z926⟩,⟨Z1213,(R (R Z2616 u52 52) u59 59),Z3841,Z1213⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1393 u89 89) u123 123),(R Z2697 u114 114),(R (R Z3942 u26 26) u90 90)⟩,⟨Z496,Z1727,(R u126 Z3302 126),Z496⟩,⟨Z769,(R (R Z2138 u44 44) u58 58),Z3506,Z769⟩,⟨(R u29 Z1025 29),(R u102 Z2373 102),Z3712,(R u29 Z1025 29)⟩⟩,⟨⟨(R Z188 u67 67),(R (R u29 Z1469 29) u61 61),(R u63 Z2808 63),Z3982⟩,⟨(R Z567 u28 28),Z1819,Z3327,(R Z567 u28 28)⟩,⟨Z802,(R (R Z2217 u105 105) u123 123),Z3572,Z802⟩,⟨Z1129,Z2439,Z3760,Z1129⟩⟩,⟨⟨(R u7 Z340 7),Z1553,(R (R Z2880 u52 52) u64 64),(R (R Z4027 u26 26) u90 90)⟩,⟨Z626,(R u102 (R u101 Z1933 101) 102),Z3386,Z626⟩,⟨(R u50 Z871 50),Z2260,Z3616,(R u50 Z871 50)⟩,⟨Z1193,(R u57 Z2499 57),Z3821,Z1193⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1585,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4074⟩,⟨(R u7 Z716 7),(R (R Z2034 u38 38) u39 39),Z3439,(R u7 Z716 7)⟩,⟨(R Z943 u3 3),(R u37 Z2287 37),Z3656,(R Z943 u3 3)⟩,⟨Z1223,Z2639,Z3860,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1250 57),(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨Z451,(R (R Z1629 u28 28) u64 64),(R (R Z3099 u122 122) u123 123),Z4110⟩,⟨Z728,Z2056,Z3452,Z728⟩,⟨Z970,Z2333,Z3665,Z970⟩⟩,⟨⟨Z141,(R u92 Z1429 92),(R u37 Z2716 37),Z3957⟩,⟨Z509,(R u102 Z1751 102),Z3307,Z509⟩,⟨Z774,(R Z2165 u105 105),Z3514,Z774⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u63 Z2388 63),Z3722,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z1500,(R u63 Z2817 63),Z3996⟩,⟨Z573,(R (R Z1843 u44 44) u52 52),Z3338,Z573⟩,⟨(R u1 Z817 1),(R (R Z2222 u105 105) u123 123),Z3579,(R u1 Z817 1)⟩,⟨(R u71 Z1161 71),(R (R Z2460 u44 44) u64 64),Z3775,(R u71 Z1161 71)⟩⟩,⟨⟨Z360,(R u63 Z1560 63),Z2906,Z4038⟩,⟨Z665,(R u102 (R u101 Z1938 101) 102),Z3401,Z665⟩,⟨(R Z885 u26 26),Z2265,Z3632,(R Z885 u26 26)⟩,⟨Z1198,(R u50 Z2560 50),Z3827,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1341,Z2681,Z3881⟩,⟨(R Z461 u26 26),(R u92 Z1633 92),(R u63 Z3231 63),Z4143⟩,⟨(R u71 Z749 71),(R u57 Z2076 57),Z3477,(R u71 Z749 71)⟩,⟨Z982,(R (R Z2354 u38 38) u62 62),Z3690,Z982⟩⟩,⟨⟨Z158,(R u92 Z1439 92),(R u50 Z2760 50),Z3965⟩,⟨Z529,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3318,Z529⟩,⟨Z778,Z2170,Z3524,Z778⟩,⟨Z1091,(R u63 Z2398 63),Z3746,Z1091⟩⟩,⟨⟨(R u7 Z305 7),Z1514,Z2839,Z4005⟩,⟨(R u92 Z591 92),Z1865,Z3352,(R u92 Z591 92)⟩,⟨(R u1 Z827 1),Z2253,Z3595,(R u1 Z827 1)⟩,⟨Z1182,Z2484,Z3784,Z1182⟩⟩,⟨⟨(R u1 Z389 1),(R u29 Z1565 29),(R u57 Z2926 57),Z4045⟩,⟨Z690,(R u102 Z1957 102),Z3427,Z690⟩,⟨Z921,Z2269,Z3645,Z921⟩,⟨Z1202,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3833,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),Z2691,Z3885⟩,⟨(R Z487 u90 90),Z1656,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z487 u90 90)⟩,⟨Z764,Z2124,Z3501,Z764⟩,⟨(R (R Z996 u28 28) u52 52),(R u126 (R u102 Z2369 102) 126),Z3706,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R Z163 u3 3),(R u92 (R Z1443 u90 90) 92),(R u126 Z2794 126),Z3973⟩,⟨Z547,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3323,Z547⟩,⟨Z791,(R (R Z2194 u44 44) u59 59),Z3548,Z791⟩,⟨Z1125,(R (R (R Z2434 u103 103) u109 109) u127 127),Z3757,Z1125⟩⟩,⟨⟨(R u71 Z330 71),(R u126 Z1542 126),Z2862,(R (R Z4022 u26 26) u90 90)⟩,⟨(R u29 Z605 29),(R u37 Z1885 37),Z3382,(R u29 Z605 29)⟩,⟨Z864,Z2257,Z3613,Z864⟩,⟨Z1187,(R u57 (R u50 Z2490 50) 57),Z3792,Z1187⟩⟩,⟨⟨Z410,(R u63 Z1571 63),Z3052,Z4070⟩,⟨(R u7 Z710 7),Z2030,Z3434,(R u7 Z710 7)⟩,⟨Z935,(R u37 Z2278 37),Z3652,Z935⟩,⟨Z1215,(R (R Z2618 u52 52) u59 59),Z3854,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1425 92),(R Z2699 u114 114),Z3943⟩,⟨Z497,(R u50 Z1728 50),(R u126 Z3303 126),Z497⟩,⟨Z770,(R (R Z2140 u44 44) u58 58),Z3508,Z770⟩,⟨(R u29 Z1028 29),(R u126 Z2374 126),Z3715,(R u29 Z1028 29)⟩⟩,⟨⟨Z247,(R (R u29 Z1470 29) u61 61),Z2810,Z3984⟩,⟨(R (R Z569 u28 28) u44 44),Z1822,Z3328,(R (R Z569 u28 28) u44 44)⟩,⟨Z803,(R Z2218 u105 105),Z3574,Z803⟩,⟨(R u7 Z1139 7),Z2444,Z3761,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u29 Z1554 29),(R (R Z2881 u52 52) u64 64),(R (R Z4029 u26 26) u90 90)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u102 (R u101 Z1934 101) 102),Z3388,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z876,Z2261,Z3617,Z876⟩,⟨Z1194,(R u57 Z2503 57),Z3823,Z1194⟩⟩,⟨⟨Z440,Z1606,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4075⟩,⟨(R u7 Z719 7),(R (R Z2035 u38 38) u39 39),Z3443,(R u7 Z719 7)⟩,⟨Z952,(R u37 Z2291 37),Z3658,Z952⟩,⟨Z1225,(R (R Z2641 u113 113) u123 123),Z3861,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294277 ok2294277)
