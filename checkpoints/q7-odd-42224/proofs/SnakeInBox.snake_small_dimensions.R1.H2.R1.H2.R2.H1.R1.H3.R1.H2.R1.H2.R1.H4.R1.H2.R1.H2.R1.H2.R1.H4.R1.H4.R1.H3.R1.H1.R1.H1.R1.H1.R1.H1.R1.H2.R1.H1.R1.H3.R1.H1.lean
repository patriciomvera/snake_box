import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 116559507521576) (lf 10671579287) (lf 10671579287)) (lf 104465887019174) (lf 68725718491165)) (node (node (lf 1155085) (lf 3178801) (lf 1155085) (lf 1155085)) (node (lf 95119098552483) (lf 13893107776) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 1062977070778040484)) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (lf 58826892337187) (lf 876621) (lf 130307900350637)) (node (node (lf 10330320810210796666888) (lf 12885426183) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416572945) (lf 12544200349672429617172) (lf 974951))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53330676293661) (lf 14362705964) (lf 53330676293661) (lf 53330676293661)) (lf 855786745484361882) (lf 139103053652125)) (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 6641602578041397330052) (lf 15435874371) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744801) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (lf 1053944579064422562) (lf 6241787981) (lf 62129856929839)) (node (node (lf 32437673631771) (lf 16107044871) (lf 32437673631771) (lf 32437673631771)) (lf 132503030800529) (lf 1777753) (lf 1007675))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (node (lf 106113677861009) (lf 15302295604) (lf 106113677861009) (lf 106113677861009)) (lf 35738221977645) (lf 53332690051105)) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (node (lf 127005875314855) (lf 16107823216) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 15638241449)) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1062946280693907596) (lf 778319) (lf 62129856946257)) (node (node (lf 51129237069845) (lf 14362542104) (lf 51129237069845) (lf 51129237069845)) (lf 12550840499) (lf 15101272217) (lf 139105067180253))) (node (node (node (lf 22541129293829) (lf 3260711) (lf 22541129293829) (lf 22541129293829)) (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 9445746397715736690848)) (node (node (lf 1204243) (lf 3277139) (lf 1204243) (lf 1204243)) (node (lf 10920688686960707141640) (lf 131956428636256) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8486466157489704943750) (lf 16040943787)) (node (node (lf 100615985488019) (lf 3473791) (lf 100615985488019) (lf 100615985488019)) (lf 11745452199) (lf 6107603027) (lf 974931)) (node (node (lf 990879889489035404) (lf 116558702215196) (lf 990879889489035404) (lf 990879889489035404)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 17249050849)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 855784546461073558) (lf 123709890978005)) (node (node (lf 42334217805837) (lf 3391797) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 15302393920) (lf 125905692565667) (lf 125905692565667)) (lf 864796144030826654) (lf 1892455)) (node (node (lf 15944596496389) (lf 3490145) (lf 15944596496389) (lf 15944596496389)) (lf 10994736881380318609451) (lf 1695949) (lf 132507057823917)) (node (node (lf 10330573015638421454856) (lf 1597575) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 91882494582086001678942224) (lf 990910679573217428) (lf 17181769944))) (node (node (node (lf 1409392645) (lf 3490065) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293649) (lf 131952938975276) (lf 53330676293649) (lf 53330676293649)) (lf 1126002723126591642) (lf 9298167940976811278492)) (node (node (lf 9961593105864873607174) (lf 3178813) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (lf 140750441922720) (lf 197919140266024)) (node (node (lf 86321931657349) (lf 3260783) (lf 86321931657349) (lf 86321931657349)) (lf 90673421184014633310388236) (lf 7315628109) (lf 7449960551)) (node (node (lf 10404368998033204142098) (lf 85772107743256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8855301943827497287824) (lf 119311441764505) (lf 16980598971))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624773776) (lf 102266795671606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311917) (lf 12986944728738600517712)) (node (node (lf 5436088337) (lf 3162443) (lf 5436088337) (lf 5436088337)) (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (lf 15369609413) (lf 1908905)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3288719403) (lf 1827023) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736230924) (lf 131951596797976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282388643) (lf 6241869851) (lf 139105000063196))) (node (node (node (lf 9740061023700435124228) (lf 3424553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15235080355) (lf 12482895930) (lf 15235080355) (lf 15235080355)) (lf 4362592287) (lf 15504023779)) (node (node (lf 1812127763) (lf 3473749) (lf 1812127763) (lf 1812127763)) (node (lf 97318121824393) (lf 16913301628) (lf 97318121824393) (lf 97318121824393)) (lf 14564253833) (lf 68727060930667)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16040452263) (lf 14698586323) (lf 1007667)) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (lf 99517749035156) (lf 68725718605909) (lf 17248821441)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 100067101294636) (lf 35736342749213) (lf 35736342749213)) (lf 94905178124558541550665754) (lf 139103053766813)) (node (node (lf 86321394720901) (lf 3522869) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692598437) (lf 14227767363) (lf 125905692598437) (lf 125905692598437)) (lf 35738356162593) (lf 128108608643239)) (node (node (lf 46730922074117) (lf 3359079) (lf 46730922074117) (lf 46730922074117)) (lf 129204361732267) (lf 1794255) (lf 139104127590605)) (node (node (lf 88520954929289) (lf 1753095) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 119311441748167) (lf 17181769944))) (node (node (node (lf 4630683653) (lf 3277079) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 6510338079)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 56628540153895) (lf 1753167) (lf 56628540153895) (lf 56628540153895)) (lf 565315) (lf 16175145191)) (node (node (lf 117108257235077) (lf 3375473) (lf 117108257235077) (lf 117108257235077)) (lf 130303739125925) (lf 14832738501) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 3557187619) (lf 14564384921) (lf 2072701))) (node (node (node (lf 319495) (lf 3359007) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 12214460470) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 12986944727638820388896)) (node (node (lf 10805715085) (lf 3293515) (lf 10805715085) (lf 10805715085)) (node (lf 8486322024707362447494) (lf 138552693194836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125908377247941) (lf 7315742763)) (node (node (lf 10256524826167014998022) (lf 3441021) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7449468971) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 88521223348365) (lf 98966515908636) (lf 88521223348365) (lf 88521223348365)) (lf 1482805) (lf 14967087323) (lf 7986733119))) (node (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741763391523) (lf 123157785346106) (lf 24741763391523) (lf 24741763391523)) (lf 4228341807) (lf 15504007331)) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (lf 8560081976655523119240) (lf 972891882010476680) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 11275395112) (lf 18143619768341) (lf 18143619768341)) (lf 35737416622121) (lf 14698569875) (lf 13651140118577370775602)) (node (node (lf 6375596059) (lf 98967321215016) (lf 6375596059) (lf 6375596059)) (lf 30239992635415) (lf 68725987057749) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 18143888220177) (lf 13087637548) (lf 18143888220177) (lf 18143888220177)) (lf 105015911276699) (lf 123709890863261)) (node (node (lf 95118293049477) (lf 3473719) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517413499013) (lf 15033172035) (lf 99517413499013) (lf 99517413499013)) (lf 11806208975238779502624) (lf 1071984270166999238)) (node (node (lf 46732801122309) (lf 3539303) (lf 46732801122309) (lf 46732801122309)) (lf 102816082649251) (lf 1925339) (lf 8855504637150434525356)) (node (node (lf 972861642219094152) (lf 1867783) (lf 972861642219094152) (lf 972861642219094152)) (lf 132503030833321) (lf 999917878962176150) (lf 8389615707))) (node (node (node (lf 11074084997) (lf 3424537) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 13893009460) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 1004422578034032798)) (node (node (lf 927837191354318982) (lf 3473729) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 88859811120685952352403462) (lf 1867855) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1614019) (lf 15638257833)) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (lf 130304007577741) (lf 15906480269) (lf 1080995317645164718)) (node (node (lf 981871590655615122) (lf 13087473688) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691405331) (lf 1777877) (lf 14020088513050138345532))) (node (node (node (lf 1368199) (lf 3522851) (lf 1368199) (lf 1368199)) (node (lf 6644097059) (lf 123157516910646) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 141302345474209)) (node (node (lf 11879587985) (lf 3244369) (lf 11879587985) (lf 11879587985)) (node (lf 22542605918217) (lf 16107880560) (lf 22542605918217) (lf 22542605918217)) (lf 8412670172895966150788) (lf 16040960235)) (node (node (lf 118207768879251) (lf 3359103) (lf 118207768879251) (lf 118207768879251)) (lf 11879702699) (lf 15101206673) (lf 8892402629997261095088)) (node (node (lf 720662262378037388) (lf 10469531676) (lf 720662262378037388) (lf 720662262378037388)) (lf 11363464594523139899412) (lf 14967070931) (lf 1720442135784439870))) (node (node (node (lf 10268844169) (lf 3391789) (lf 10268844169) (lf 10268844169)) (node (lf 24741763391493) (lf 138550948364346) (lf 24741763391493) (lf 24741763391493)) (lf 106115691405495) (lf 130307497681061)) (node (node (lf 12013756563) (lf 3277151) (lf 12013756563) (lf 12013756563)) (lf 1400875) (lf 1044953874766004360) (lf 132507057873125)) (node (node (lf 48929945346057) (lf 12080701492) (lf 48929945346057) (lf 48929945346057)) (lf 62125695672361) (lf 12544200349672429731908) (lf 1859795)) (node (node (lf 10805829787) (lf 11274838056) (lf 10805829787) (lf 10805829787)) (lf 11437512780695877238806) (lf 68725987057693) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 14362673192) (lf 12819095707) (lf 12819095707)) (lf 104465887019158) (lf 105180088500219139439820828)) (node (node (lf 24740957921293) (lf 3309873) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517145063587) (lf 116561118134336) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 1044961022799544484)) (node (node (lf 29139004465171) (lf 3408225) (lf 29139004465171) (lf 29139004465171)) (lf 58827831877675) (lf 876611) (lf 139104127639725)) (node (node (lf 84628054144109948558278664) (lf 12886007872) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 62126769446953) (lf 121510330785989) (lf 974903))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 123156845821996) (lf 35736342700049) (lf 35736342700049)) (lf 1126004372998078634) (lf 9298167940976811344076)) (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 8412490009117514285188) (lf 15436636262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197630113) (lf 1908841)) (node (node (lf 99516339626131) (lf 3162479) (lf 99516339626131) (lf 99516339626131)) (lf 1417261) (lf 5436448781) (lf 7584211047)) (node (node (lf 32437539397651) (lf 16107233392) (lf 32437539397651) (lf 32437539397651)) (lf 7084346957107568115856) (lf 53332287332377) (lf 8255266875))) (node (node (node (lf 11074183301) (lf 3244315) (lf 11074183301) (lf 11074183301)) (node (lf 123705863905425) (lf 126455917625396) (lf 123705863905425) (lf 123705863905425)) (lf 35738221977629) (lf 53332690018385)) (node (node (lf 3288473609) (lf 3227973) (lf 3288473609) (lf 3288473609)) (node (lf 100617059360931) (lf 16912449615) (lf 100617059360931) (lf 100617059360931)) (lf 46734412128261) (lf 15638241449)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1062944631225090188) (lf 909391) (lf 62129856913489)) (node (node (lf 85835946946058649289785356) (lf 123155503644696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12148170915) (lf 1777817) (lf 141304224653533))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (lf 35738356211743) (lf 7181492323)) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 10920940892388331929636) (lf 138553498501216) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14564253893) (lf 15772442795)) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (lf 12819226795) (lf 5704933395) (lf 974899)) (node (node (lf 1302559) (lf 14362574876) (lf 1302559) (lf 1302559)) (lf 1387141674136010772) (lf 1810525) (lf 17249050817)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 131952670539816) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 123709890977949)) (node (node (lf 9887797112474236461060) (lf 3424565) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 125906229436579) (lf 126456722931776) (lf 125906229436579) (lf 125906229436579)) (lf 860289795624386718) (lf 108203214782563847118798918)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (lf 10994736881380318601250) (lf 1679555) (lf 139104396091597)) (node (node (lf 10330573015638421438472) (lf 1695879) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 97318524526761) (lf 972894631594852500) (lf 2097384))) (node (node (node (lf 2483134469) (lf 3195157) (lf 2483134469) (lf 2483134469)) (node (lf 87046200935750735069642768) (lf 138550008840236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224227823600260169882) (lf 9298167940976408625308)) (node (node (lf 1302673) (lf 3195197) (lf 1302673) (lf 1302673)) (node (lf 30239321546787) (lf 16913031292) (lf 30239321546787) (lf 30239321546787)) (lf 1153027620231053472) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 90673421238059478307602444) (lf 14027432133) (lf 7449960495)) (node (node (lf 10404369013426366930962) (lf 92369177608216) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1466419) (lf 15101272279) (lf 16846250171))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624741008) (lf 105565330604086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311901) (lf 12986944728738600517664)) (node (node (lf 5436219409) (lf 3195211) (lf 5436219409) (lf 5436219409)) (node (lf 6715398561535624495238) (lf 15302557780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15369674949) (lf 1925227)) (node (node (lf 17044108140563) (lf 3375485) (lf 17044108140563) (lf 17044108140563)) (lf 3288719399) (lf 1958095) (lf 13577312605488510992432)) (node (node (lf 88521223397525) (lf 138548666662936) (lf 88521223397525) (lf 88521223397525)) (lf 12282388627) (lf 6376087579) (lf 140754468831452))) (node (node (node (lf 84122371432581) (lf 3457321) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235113123) (lf 13893058618) (lf 15235113123) (lf 15235113123)) (lf 34638576148527) (lf 15772459235)) (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (node (lf 128104984289447) (lf 131956831289446) (lf 128104984289447) (lf 128104984289447)) (lf 15637995657) (lf 62129722712109)) (node (node (lf 7896026202252887867526) (lf 10469212167) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16040583343) (lf 14295916691) (lf 811091)) (node (node (lf 6375612447) (lf 131951865233436) (lf 6375612447) (lf 6375612447)) (lf 99517749035156) (lf 51133398294557) (lf 1157563658807279808)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (node (lf 35736342749209) (lf 102266124582956) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124558541550600218) (lf 123709890928845)) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517145063557) (lf 14228676692) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779502624) (lf 128108608413863)) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (lf 102815948431523) (lf 1925327) (lf 139104127590573)) (node (node (lf 720660063086346376) (lf 1753223) (lf 720660063086346376) (lf 720660063086346376)) (lf 132503030849705) (lf 119311441748119) (lf 2056315))) (node (node (node (lf 4630814725) (lf 3326231) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 12080144436) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311931) (lf 12913153249393756454942)) (node (node (lf 1433735) (lf 3375425) (lf 1433735) (lf 1433735)) (node (lf 30239724199971) (lf 1753295) (lf 30239724199971) (lf 30239724199971)) (lf 581699) (lf 132506789404841)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (lf 130303739125901) (lf 15906480325) (lf 131407411994799)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 3557187603) (lf 14564384921) (lf 1711436586065690716))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 13893025846) (lf 2885984291) (lf 2885984291)) (lf 68723570745373) (lf 141302345490593)) (node (node (lf 10805715081) (lf 3342667) (lf 10805715081) (lf 10805715081)) (node (lf 8486322024707295297670) (lf 15034138720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111747289221) (lf 7449960547)) (node (node (lf 10256632915856606773254) (lf 3473789) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228243495) (lf 12396716465226540220432) (lf 141303419363565)) (node (node (lf 121506840682645) (lf 100066027552796) (lf 121506840682645) (lf 121506840682645)) (lf 33538661834789) (lf 14832853203) (lf 7449862207))) (node (node (node (lf 10268778629) (lf 3260715) (lf 10268778629) (lf 10268778629)) (node (lf 29139809902627) (lf 15302344762) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 15772442787)) (node (node (lf 14161191059) (lf 3244381) (lf 14161191059) (lf 14161191059)) (lf 1044928033423917192) (lf 1044949476048404616) (lf 62129722466349)) (node (node (lf 13745439023113) (lf 11543085063) (lf 13745439023113) (lf 13745439023113)) (lf 62125695688745) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 11437260579116744491030) (lf 53332555767837) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 11543371820) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 139103053717709)) (node (node (lf 112711552966797) (lf 3506487) (lf 112711552966797) (lf 112711552966797)) (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047604256) (lf 1071984270166999206)) (node (node (lf 83417800140907063963435012) (lf 3211625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 129205167055019) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 972865490711134344) (lf 1867911) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751766673) (lf 972895731106496662) (lf 8389615675))) (node (node (node (lf 13221568645) (lf 3473689) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (lf 33539064438813) (lf 1843297)) (node (node (lf 1187857) (lf 3506497) (lf 1187857) (lf 1187857)) (node (lf 100616656707747) (lf 1867983) (lf 100616656707747) (lf 100616656707747)) (lf 1630403) (lf 16175145189)) (node (node (lf 117110136283269) (lf 3539313) (lf 117110136283269) (lf 117110136283269)) (lf 130303739076749) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 10201194520) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840803) (lf 14564368537) (lf 1711436585126035516))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 6644129827) (lf 15302311990) (lf 6644129827) (lf 6644129827)) (lf 35738356244535) (lf 8302034753247350751392)) (node (node (lf 14027071633) (lf 3260753) (lf 14027071633) (lf 14027071633)) (node (lf 26940786663433) (lf 16913186940) (lf 26940786663433) (lf 26940786663433)) (lf 1630279) (lf 15906726115)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (lf 11879702695) (lf 16174948497) (lf 9445818464107209818288)) (node (node (lf 990879889489084564) (lf 13087506460) (lf 990879889489084564) (lf 990879889489084564)) (lf 1387141674136125476) (lf 16846151899) (lf 1720442135247568958))) (node (node (node (lf 11342585993) (lf 3457325) (lf 11342585993) (lf 11342585993)) (node (lf 29139809902597) (lf 12885450816) (lf 29139809902597) (lf 29139809902597)) (lf 106115691405487) (lf 130307766132901)) (node (node (lf 7748434236364146507923) (lf 3293535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32438747504683) (lf 647245) (lf 139104396091627)) (node (node (lf 18143619751945) (lf 12214255623) (lf 18143619751945) (lf 18143619751945)) (lf 35737416605713) (lf 12544200349672429731860) (lf 1859763)) (node (node (lf 10805829783) (lf 13087604776) (lf 10805829783) (lf 10805829783)) (lf 11437512784544503480342) (lf 68725718556749) (lf 3293443))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 100617260679318) (lf 105181121531399715726917660)) (node (node (lf 42334217707533) (lf 3326257) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905424130211) (lf 14362869824) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309471) (lf 1062975421309026468)) (node (node (lf 46731190509587) (lf 3440993) (lf 46731190509587) (lf 46731190509587)) (lf 58827831861283) (lf 876635) (lf 139104396091621)) (node (node (lf 10330573015638421454868) (lf 1597447) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 62125695639569) (lf 121510599237781) (lf 7986798647))) (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 53328528744465) (lf 15302230060) (lf 53328528744465) (lf 53328528744465)) (lf 1126004372998078618) (lf 8265136760400524181660)) (node (node (lf 647185) (lf 3473723) (lf 647185) (lf 647185)) (node (lf 8412526037914533249156) (lf 16107044931) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115624206496) (lf 62129454243881)) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (lf 90671650296583557193433100) (lf 6241755205) (lf 62129856897071)) (node (node (lf 50031738724379) (lf 16912449543) (lf 50031738724379) (lf 50031738724379)) (lf 8855234388183685070992) (lf 14564384981) (lf 16980599019))) (node (node (node (lf 13221666949) (lf 3277083) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 131953475846196) (lf 123708011454609) (lf 123708011454609)) (lf 68723839311925) (lf 53332690018337)) (node (node (lf 5435957257) (lf 3227975) (lf 5435957257) (lf 5435957257)) (node (lf 127005338427555) (lf 16913129596) (lf 127005338427555) (lf 127005338427555)) (lf 1459208065340948484) (lf 1974505)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1062946280693858444) (lf 1712335) (lf 62129856716849)) (node (node (lf 85837127537679366701088780) (lf 15302066200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12148170899) (lf 1794139) (lf 140754468946156))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 22541666230281) (lf 22541666230281)) (node (lf 15235063971) (lf 12482797626) (lf 15235063971) (lf 15235063971)) (lf 4362592311) (lf 7181459491)) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (node (lf 10920940892388331929608) (lf 15436906598) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 13356277897) (lf 9224444023324234498218)) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (lf 16040452267) (lf 12470404363979179180050) (lf 1007715)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (lf 12148162724) (lf 53332555817045) (lf 17248952545)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94902964506261946789871642) (lf 139103053766869)) (node (node (lf 9887797121270329483268) (lf 3473717) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99517413531813) (lf 131954281152576) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 108203214782563847118798886)) (node (node (lf 46731190542357) (lf 3539297) (lf 46731190542357) (lf 46731190542357)) (lf 96218878664867) (lf 1794253) (lf 139104396091565)) (node (node (lf 84122774184073) (lf 14227767303) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783085) (lf 990909030104334484) (lf 2097368))) (node (node (node (lf 4630618117) (lf 3211543) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 100067638165556) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026805) (lf 1826911)) (node (node (lf 1433745) (lf 3277117) (lf 1433745) (lf 1433745)) (node (lf 30239724216359) (lf 14227767375) (lf 30239724216359) (lf 30239724216359)) (lf 140750441808032) (lf 15638257893)) (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (lf 97318390292645) (lf 14832771277) (lf 7449927727)) (node (node (lf 10404369013426501148690) (lf 94568200896536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691421747) (lf 123709622509721) (lf 16846119099))) (node (node (node (lf 73735) (lf 3490077) (lf 73735) (lf 73735)) (node (lf 8265006124671490523280) (lf 12214362166) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33538661785629) (lf 12986944728738600452128)) (node (node (lf 82209907429036952849055752) (lf 3244363) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8486285992611741450374) (lf 126458065109076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295801989) (lf 7449976939)) (node (node (lf 30238247673875) (lf 3391869) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 88521223397517) (lf 92369446043676) (lf 88521223397517) (lf 88521223397517)) (lf 12550824099) (lf 8255135771) (lf 8255299679))) (node (node (node (lf 92918464454789) (lf 3522857) (lf 92918464454789) (lf 92918464454789)) (node (lf 8338730055520019054755) (lf 116560715481146) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148511) (lf 15369789603)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (node (lf 792726454291169416) (lf 138553901154406) (lf 792726454291169416) (lf 792726454291169416)) (lf 14564237449) (lf 68726792478765)) (node (node (lf 7896026205551422750854) (lf 10470088732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8781505959783715651750) (lf 14698602707) (lf 811059)) (node (node (lf 2080595991) (lf 138548935098396) (lf 2080595991) (lf 2080595991)) (lf 12148048020) (lf 68725718605853) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 53328528793625) (lf 105564659515436) (lf 53328528793625) (lf 53328528793625)) (lf 94905178115550791936065562) (lf 139103322218709)) (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229469349) (lf 1753155) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702576) (lf 131407143526599)) (node (node (lf 29139004465157) (lf 3424615) (lf 29139004465157) (lf 29139004465157)) (lf 129204227498147) (lf 1794243) (lf 130307497500845)) (node (node (lf 7969714099905612644488) (lf 15033171975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766697) (lf 119311441649815) (lf 1024123))) (node (node (node (lf 78582687194285503361908741) (lf 3375385) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 123710025162911)) (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (node (lf 56628540203047) (lf 15033172047) (lf 56628540203047) (lf 56628540203047)) (lf 680003) (lf 1908967)) (node (node (lf 99516339626117) (lf 3441009) (lf 99516339626117) (lf 99516339626117)) (lf 97318390243469) (lf 15906611405) (lf 1080995317913796814)) (node (node (lf 102815008776339) (lf 105563317338136) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 15101272277) (lf 1711436586065690684))) (node (node (node (lf 1122439) (lf 3391779) (lf 1122439) (lf 1122439)) (node (lf 6644080675) (lf 116560447045686) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 123709890961569)) (node (node (lf 11879456905) (lf 3178833) (lf 11879456905) (lf 11879456905)) (node (lf 1384489) (lf 1867990) (lf 1384489) (lf 1384489)) (lf 125907840311429) (lf 7449960491)) (node (node (lf 87421443301523) (lf 3506557) (lf 87421443301523) (lf 87421443301523)) (lf 7449468967) (lf 16174948557) (lf 141303419363505)) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (lf 29140480991253) (lf 16846135515) (lf 1720442135784570974))) (node (node (node (lf 11342520453) (lf 3309867) (lf 11342520453) (lf 11342520453)) (node (lf 29140078338083) (lf 126456320278586) (lf 29140078338083) (lf 29140078338083)) (lf 4228309039) (lf 8634112179769926238370)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 1044931881915957384) (lf 1044953874094915720) (lf 68726792233005)) (node (node (lf 48929945346069) (lf 11543830572) (lf 48929945346069) (lf 48929945346069)) (lf 62126769446959) (lf 1744981) (lf 2056403)) (node (node (lf 6375858207) (lf 102265856147496) (lf 6375858207) (lf 6375858207)) (lf 11437512784544503578662) (lf 68725987057741) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 13892943916) (lf 53328528777241) (lf 53328528777241)) (lf 138001528610987) (lf 121510330736797)) (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125905692565637) (lf 1867843) (lf 125905692565637) (lf 125905692565637)) (lf 1441187618913386528) (lf 1044962122311188646)) (node (node (lf 86321931657363) (lf 3228009) (lf 86321931657363) (lf 86321931657363)) (lf 129205167022243) (lf 1679437) (lf 62129856929895)) (node (node (lf 972865490711117960) (lf 15435874311) (lf 972865490711117960) (lf 972865490711117960)) (lf 132503030833297) (lf 999917878962077846) (lf 1007723))) (node (node (node (lf 10000375941) (lf 3490073) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 14362771508) (lf 106113677893777) (lf 106113677893777)) (lf 68723570860077) (lf 53332690051161)) (node (node (lf 1140957193) (lf 3522881) (lf 1140957193) (lf 1140957193)) (node (lf 127004935774371) (lf 15435874383) (lf 127004935774371) (lf 127004935774371)) (lf 1728707) (lf 16175145189)) (node (node (lf 6641530511650192507012) (lf 3359091) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 792728653582860428) (lf 663631) (lf 1974385)) (node (node (lf 1286173) (lf 13892780056) (lf 1286173) (lf 1286173)) (lf 3959840787) (lf 14564368537) (lf 141304224768237))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 87650737709102135901454371) (lf 126456051843126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244527) (lf 9445746397716005191840)) (node (node (lf 14027202705) (lf 3342673) (lf 14027202705) (lf 14027202705)) (node (lf 26940786647049) (lf 15302656096) (lf 26940786647049) (lf 26940786647049)) (lf 1468216364241534982) (lf 15906726059)) (node (node (lf 118208171548823) (lf 3408255) (lf 118208171548823) (lf 118208171548823)) (lf 12819243183) (lf 8855446076609906966672) (lf 1007735)) (node (node (lf 990879889489084556) (lf 10469629980) (lf 990879889489084556) (lf 990879889489084556)) (lf 1387141674136125460) (lf 14967070875) (lf 1720439936224313406))) (node (node (node (lf 11342651529) (lf 3522861) (lf 11342651529) (lf 11342651529)) (node (lf 29140078338053) (lf 13087801408) (lf 29140078338053) (lf 29140078338053)) (lf 106115691405471) (lf 128108474179749)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 58827026571307) (lf 630851) (lf 132507057873069)) (node (node (lf 48930482233365) (lf 12214919222) (lf 48930482233365) (lf 48930482233365)) (lf 62126769446957) (lf 12544182333624451366932) (lf 1728691)) (node (node (lf 12819112095) (lf 11274936360) (lf 12819112095) (lf 12819112095)) (lf 105015642841255) (lf 51132995575837) (lf 3326211))))) (node (node (node (node (node (lf 286739) (lf 3522821) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 15302197288) (lf 12819095703) (lf 12819095703)) (lf 104465886920854) (lf 105181121517887267174711324)) (node (node (lf 24740957888517) (lf 3375413) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517413499043) (lf 123158187999296) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3473761) (lf 46732801122323) (lf 46732801122323)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 132507057823949)) (node (node (lf 10330573011789929414664) (lf 1105987) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 62126769446929) (lf 990910679573217476) (lf 17248887001))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293657) (lf 126455380754476) (lf 53330676293657) (lf 53330676293657)) (lf 1126004372998013082) (lf 9298167940976811344028)) (node (node (lf 385055) (lf 3522875) (lf 385055) (lf 385055)) (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140750441922736) (lf 197919610052710)) (node (node (lf 117110136283283) (lf 3244399) (lf 117110136283283) (lf 117110136283283)) (lf 90673421238059478307651620) (lf 5167947789) (lf 7584210991)) (node (node (lf 10404224882845128286226) (lf 16912539772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827497320592) (lf 14564384981) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3326235) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 138550545711156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738221912093) (lf 53332689952801)) (node (node (lf 3288604689) (lf 3342663) (lf 3288604689) (lf 3288604689)) (node (lf 127005875298467) (lf 14363033684) (lf 127005875298467) (lf 127005875298467)) (lf 14295867589) (lf 16175145129)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1433647) (lf 1695943) (lf 62129722499121)) (node (node (lf 85837127663781805736280084) (lf 126454038577176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550856883) (lf 6376104027) (lf 140754468946140))) (node (node (node (lf 9739988966106397196292) (lf 3375401) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476983971) (lf 13087752250) (lf 11476983971) (lf 11476983971)) (lf 4362592303) (lf 13060772241828601151522)) (node (node (lf 3422724115) (lf 3424597) (lf 3422724115) (lf 3422724115)) (node (lf 10920940892388331913224) (lf 16107995248) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15638077639) (lf 1941613)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819226791) (lf 14430150867) (lf 1007699)) (node (node (lf 2214846487) (lf 15302098972) (lf 2214846487) (lf 2214846487)) (lf 12148162708) (lf 68725987057755) (lf 17248952513)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 98967589650476) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665770) (lf 121510733455517)) (node (node (lf 9887797121271134789636) (lf 3506485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 95119098552453) (lf 138551351017536) (lf 95119098552453) (lf 95119098552453)) (lf 35738356260913) (lf 108203214782563847118569510)) (node (node (lf 29138736029701) (lf 3228003) (lf 29138736029701) (lf 29138736029701)) (lf 102816082665643) (lf 1925325) (lf 132507057627309)) (node (node (lf 119307280507029) (lf 14228185172) (lf 119307280507029) (lf 119307280507029)) (lf 132503030849709) (lf 990910679573102740) (lf 1900760))) (node (node (node (lf 2483200005) (lf 3227927) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 6510338139)) (node (node (lf 1695889) (lf 3326269) (lf 1695889) (lf 1695889)) (node (lf 56628003282983) (lf 14228774996) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 15638257893)) (node (node (lf 99516071190661) (lf 3342703) (lf 99516071190661) (lf 99516071190661)) (lf 97318390292621) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 102815008792731) (lf 98966247473176) (lf 102815008792731) (lf 102815008792731)) (lf 3959857203) (lf 1777879) (lf 1135045110511911098))) (node (node (node (lf 188423) (lf 3522845) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 13087719478) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 12986944728738332016672)) (node (node (lf 9731940489) (lf 3260747) (lf 9731940489) (lf 9731940489)) (node (lf 8486322021408760414342) (lf 131955623329876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15369543813) (lf 7315742819)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 121506840682651) (lf 94568469331996) (lf 121506840682651) (lf 121506840682651)) (lf 12550824083) (lf 104576584825608357357961242) (lf 7986864191))) (node (node (node (lf 9731907717) (lf 3195179) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 14362820666) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 15772475619)) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 1044931881915957412) (lf 138554572243056) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1044953874766020804) (lf 68727060930637)) (node (node (lf 1253401) (lf 11274616839) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 14430134419) (lf 679987)) (node (node (lf 4228112411) (lf 94569274638376) (lf 4228112411) (lf 4228112411)) (lf 1499191) (lf 53332555767885) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 11543273516) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124557991190806554) (lf 123709890928797)) (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905424130181) (lf 1753283) (lf 125905424130181) (lf 125905424130181)) (lf 1441187619047702560) (lf 127008828350631)) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (lf 129205167038635) (lf 1925315) (lf 139104127393965)) (node (node (lf 972865490711134356) (lf 15033491552) (lf 972865490711134356) (lf 972865490711134356)) (lf 97318390276241) (lf 999917878962176198) (lf 8389615723))) (node (node (node (lf 10000343173) (lf 3408153) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 12080242740) (lf 88521223381137) (lf 88521223381137)) (lf 33539064504349) (lf 1008928926708908190)) (node (node (lf 1695903) (lf 3440961) (lf 1695903) (lf 1695903)) (node (lf 88859811084653856798556166) (lf 15034081376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 811075) (lf 15638257833)) (node (node (lf 117108525670533) (lf 3457393) (lf 117108525670533) (lf 117108525670533)) (lf 130304007577765) (lf 14832738445) (lf 1080995317913600174)) (node (node (lf 120409073868947) (lf 10201096216) (lf 120409073868947) (lf 120409073868947)) (lf 3691405347) (lf 15101272277) (lf 1711436586065559612))) (node (node (node (lf 1237127) (lf 3424547) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 14362787894) (lf 2886000675) (lf 2886000675)) (lf 95509714830349899516968988) (lf 141302345474257)) (node (node (lf 14026940553) (lf 3211601) (lf 14026940553) (lf 14026940553)) (node (lf 26940786663461) (lf 15436791910) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182341) (lf 109412288176133265261609002)) (node (node (lf 100615582834835) (lf 3539325) (lf 100615582834835) (lf 100615582834835)) (lf 91277957943850287122169894) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 121506572181645) (lf 105563585773596) (lf 121506572181645) (lf 121506572181645)) (lf 33538661720085) (lf 14832853147) (lf 1720442135784570942))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (lf 4228309023) (lf 128108474425541)) (node (node (lf 14161207443) (lf 3211615) (lf 14161207443) (lf 14161207443)) (lf 1044931881915941000) (lf 1044953874766020744) (lf 13429734148749316948012)) (node (node (lf 48930482233367) (lf 12080021511) (lf 48930482233367) (lf 48930482233367)) (lf 35737416605737) (lf 51132995624981) (lf 2056371)) (node (node (lf 86441664369572614550798358) (lf 105564391079976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11437512784544503578646) (lf 53332555702301) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 35736342732817) (lf 116559775957036) (lf 35736342732817) (lf 35736342732817)) (lf 138001528610971) (lf 139103053717661)) (node (node (lf 139271) (lf 3359035) (lf 139271) (lf 139271)) (node (lf 125906229436549) (lf 1867971) (lf 125906229436549) (lf 125906229436549)) (lf 141300197744817) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 3391851) (lf 99516071190675) (lf 99516071190675)) (lf 1053937981860438178) (lf 5436448837) (lf 7584211051)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 106114751733905) (lf 999917328870719638) (lf 1007707))) (node (node (node (lf 11074117765) (lf 3522841) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 53332690051153)) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (node (lf 100617059377319) (lf 16107044943) (lf 100617059377319) (lf 100617059377319)) (lf 1859779) (lf 1908965)) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1062946280693907620) (lf 647239) (lf 62129856946281)) (node (node (lf 51129505521691) (lf 116558433779736) (lf 51129505521691) (lf 51129505521691)) (lf 12282405043) (lf 1843417) (lf 141304224768221))) (node (node (node (lf 13745036271621) (lf 3227943) (lf 13745036271621) (lf 13745036271621)) (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 9445746397716005126304)) (node (node (lf 7674638256168252833928) (lf 3227987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 57727112224777) (lf 126458870415456) (lf 57727112224777) (lf 57727112224777)) (lf 15503909063) (lf 16846282987)) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (lf 16040468655) (lf 1728595) (lf 974947)) (node (node (lf 990878240020267148) (lf 13892812828) (lf 990878240020267148) (lf 990878240020267148)) (lf 1387137825643986964) (lf 14698569883) (lf 17249050865))) (node (node (node (lf 6198790635083801870468) (lf 3457327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10773096719422698307588) (lf 12885549120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691372719) (lf 1062977070778040516)) (node (node (lf 29138736029715) (lf 3342687) (lf 29138736029715) (lf 29138736029715)) (lf 32438613270563) (lf 745549) (lf 139104127639781)) (node (node (lf 48930482233353) (lf 12483354682) (lf 48930482233353) (lf 48930482233353)) (lf 62125695672337) (lf 12544200348022960848916) (lf 137454121795762)) (node (node (lf 14966595743) (lf 13892911144) (lf 14966595743) (lf 14966595743)) (lf 855784546461073558) (lf 68725718556701) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a609c83e6994f03bc0dd4ca5916e225c631486b8d6a1e22401c80310d5328e3f1878a994303b41f34869928a21a264fc29b07d51aae355868096eb2dd43284b0b8fbe2c2a64ec1630809326e2188c9a919b23342834c9b8436125a64cc86b127220ea641c7a50ee61e2c34c869d0fbe320a64bc15f0b35325615482e29927168c113818498eb03d463a4c918b661e3a647c5bf191b1afc3c44c8b8b821e32644c7e30f95321e0af8402990b09bc1ef4c8386d21cda640c1130af906460c882ec85770aec2004c7f84f20b9a63ec42f0929233e47a87f98a0e1fe44674c7b81360d1263cc2ad08d60fd263bc775098e16942c34c75840206ea639c90b107931c6267868298df1014200814908b206142498b09961220e2635c43518d531b618b834298d70ebc5964b39877e1012119c233167131a60af840498cf19a426f86af0d39319635a8c3898c71e1415883f498c32c6424a4c5f809e01441fc4b958ed21d8c5ca4c5d8e361c8c4f486ad0d3530363bf842b0ad2303262dc42308421eb4606c2010371302e60587c50a6230325bbc22716ee1ed262cc11307c5315e22783da98ab14d436e851a98a71b0414b82f298a3036405c4c4f8cd2132c3578682989b119424a4c4b96463102624cb0d12951b7e36f877e87270e4c05c48c98262162a3f7c7ef1192141a623c3af085a0f6a622c9490fe1310e1c385510ea131063ca87b4987f2c8c3da4c3d928a254261dc6d90e6e0dac1b2842298171f2c3e386fb0e16302a61cc4df17ba1de434e424d8f06119439186a515e9091e12380ab04991f7606180c10935081610285dd0c6d1f6e3ee875d0fb530de3d0840e986b1d8c3b487d898670da41af82f498632544473c94511cd30be3c1846f07ed30b63b487b697ff018405c884d835e12142124061861e213202fc06117fe017c4d585c318571e3c35f8a069853132c33f4c278cda1a02612c8cb0a0d21362418422900b20144264bfd8d922ff2611c29507d130861df83e6983f292421a8a10983b0c4c2144c1b825a306630f85670b11305e1e3848508051ffe3ff88d288fb11ec23e4c1583f22fde212842903fa2fda609c38b01712e863648ba098231b143c44c0f8996163a606c7a518171e9c28d45c98b9617243264c09888210b45094c0796c6252a602c2f504be0bda601c5f10ca1300615f80b897ff2f4c364805f17fb2f5c3c74bfb888a272a5fcc441088a28aa5fbc36301712fd62228be497e72e9c24e4bf1941a2fbe3f1878c97db19a433f4beb850e0faa5f4c29b17cf1c4c3404849929e21225f2c49d17c72e9c1f14be187320bda5efc29507c92f7626f859a97b71e6c3db4bd98b721e3a5e1c32b17861ed25ebc5af13812f56265868297a7170c5e8c6c90f1d2f3e0108bcd897212ec27a447d88fa02e25e5c2bf08fe101a5e4c90b12a92f1e1ae8bc583fa02e2427c809109d2f0e4a9887b927221ea5e0c39101712efe14183e4977b0f0c1f24bbb8e1a1f125dcc3c3176f0a1c1f24bb58ad216225d9c4f709ea14ac26c4bb18b861e3a5d7c5c317512eb641688419292210243cc94f10f12eae1e2811f07cd2ea635f878e974f2be445a4ba5905a21be4a4886e963b2c744244ba387820f925d0c5c30f212e7e3ef879095272a4c0104b9d8fc61e425cdc98f155e02e2533ca6712fe00825ccc29507d921ce422892b10e52e5e51887e3148d21864958860972b2d9424a4b938d5a1e225c8c95909312e3e22d8b10971b2d8c4804b8b878a0f9a433cb0d10cd2e262d3878c970f11bc3ec4b85830a224e449895b10691c76392871d170702a4283881d1292232a5c0c401080a081c0b4480b9126202c5bfc8b3092d2df630b858896f71aec3c44b798d5a1e2a5bbcb1909392dd645d8909921624225b9c7870cfa162a5b8c5bd0f1d2536325894d129e240a5b7c5670b352db658b893296d71d2c3ea8b6996c624c25b3c3c5024e0f9a5b2c9590fad2d2624d89599692256248ac94512292276404889c96c7256c4ac4b6182760fb25afc915128a257a5aec3bf08052d6e3d4877e96b3080407a816696af1c8c3a54b55843612725a9c62d0fa92d464af8897928a225a5a7c3bf0582100434e869f0cde0dac39b4b4d8b4e1e3a5a5c5690efd2d264ad88b2912320244484b478ace165a5a2c8891687253c41b4b4191d6223a59fc1210ad6162259ec5ff0f6d2cee13782f69673090c05c4b379016157c49ec93d0ee1203605480691036251c4064b3582720faa599c7850d1a1db41fc4b31812a0d12463c8c7104b02a43ff8824965f17e43254b2d84ee0f6a595c26705a52c9e35d8b2696531c2414d8680964f1c243404b2581fa0f9a591c80112a123ae40288ea96430ebc1ee4321868a0d0413083209637089c58d4b1f9632125a58ec94f11692c6e24b87b7163322d458bc94f12992c562de878c962715c43bf491192b62442588c78506ee0ac424983f5161f22cc586c95b11252c2e363878a9613251445b4b07801a02a43f8894910391fd600687f38fea1fca582c3ad07b922f640488bc9607253c4724b01801a141c3f9894311992006400888a95ff1e6c3da4afd836610a257dc89307ed2be64a7888895ef206c4a388808837106c1a046b38d660b0417a45178a2e008257ac2b10d1a1db41fa45f78a9e17dc3284af38996161a578c37d0929) (q (ReplayFast.packedGroup 6 0xe6c4c44155879e15ac0aa81b501f5262623e80b9035e10824a4c949130f0f3421449858efa16324adc3ad07ed253e1d683f492931eb428a8947079e10a24a3c1b70a2925165578313062e00544a1c01d121525063be83cd127f12e42c642a586820cf437e8709003e00541524939803a245a49bc0b1179924ae1da8b8e8043268c0104929932e24a2491c9a71245247e4b4891e923b25f448e49179306245a487c979121d242e4c78a9291fb264c48548fb933e23f2478c96d11f523be4cd88f091c325c447748b192ea238228dc98b0a35012e02588b08977016c25d44af930e12ba3a9c36b0ea514fe02c8b2a89c3151c27040538a7e12cc029451b9312146a00fc01f0a35005600a851a803b007428d4021954e0082494ca9b0041248e5558020923f26e4010491d949e008248bca7d0041243e51a802092172a5c01048fd9546008247dc9db004123c654f802091df27ec01048e194320082458c9850041145628a8020897712ec01044af895e008225ec4bd0041142e2858020897312e401044bf897e00823fec8b10ff922be45888ae910b22c4442486591622192423c8b1108d20ce4588832902722c4409450791fa141a054c8fd0151003647e800c91bf23f447d47f792561fda46dc92b1251234649588da8ccf250c333456592861592462c9431239217e4a1885e905f250c41748bf92862312455c94918491fc64a487f091432524455482b929220aa40bc949102d201e4a3880690ff251c491425d917e097201ac8bf006921b645f886c90fb22fc43e4823928a208a428c94f10a11b5e4a786d69053253c414481f929e207a42cc94f1141206e485881a86af24e41ab40cd9272033242bc939126d215649c89168b9f256c2e741f792b607da3b8c9410ee1214649f87708daf247c36b4667921e199a2e7c8ef0b9d20a647885ce8acb237c2b2482791c21592283c8d10a0d0d5e43f835684bb216412e482390ae097240fc85504b907de42881f6819b209c066481b90520332054c8230151201e40d80a88ff7207c0544035900e00d2006c7fb00191fde3fb800c8ffb1ff400647538db21d4c39b4c15809e32e25ffc3c717fd21de2a18876981712e4605454b8a9630ea5e6c0b718292e3e2178b8e97672f345d9480d809a2032636c3c7080531962d78c64985f1c0c6364061878e01825f5c3c317d51cbe1da8c2e8573014415c42b780a20ada2b2c4b50ac9199e25b86668aa714f42a944c589621312319c5430e5d13762a0863280d301340344067809a019a029c05309b9054e027815282a3013c0a84cbf8fca32fa03fc05500fd15762a2855c82d3015c0b4416d80ae05b20b3c05702cd2cae1b08b2a85a3016416842cd80b20b32165c05905950b4e02c82d28c6f152431b4573897a15ca39ac54b0e691cde2a587368e73152c39c4675897e19d231cc5490c71138625d84e08e77152c39d42cf80b20b3a0b5c05702d508162a4820496b3015c5ac4d438b3e2aca6a0ccbb0f6d34fe26f86989a7b20c4213c427015134ee0a88c45801a31144164cef8bfe33ba69cc3b3076209ec3fa47f18fe2003269bc0fd03b5229e45f88a6913f256c44f4bc781b22f1a69ac397017124f64ad893c871f0e741c780b89a670c4c21148cb8f56108a3f9c1a9001a1fcc42148778a0e1cbc465894912491ffe18385070ffe21da698c62d0b2d34be0d48007060d34b60b284029a57004c0a24d29996a0f72693c5350a6e0d02692cb2307c530c661887b6987b057c2ce43ff987a02e41e3805700b20ffa61eca6b1879348e1e38d218f560c5c211475b8a5a14d43ad4d1f89823476384868690a702a440d894710a52bee4ad8afa99df114408b8cee9a37057431a859c8cc315242a286609a330ac4391868e9a2f1e543db4d1589be1672410c2a90562319c513442792562082210c4270eee1082689c3ad18c517562ea85d70849136625c84d89a2301740cc4d0f82b21662686c54b0a8e1a7a600c4030802056c6004d0b857e1002445c79511153426298852d09dd341e3be85989a0b04a40ce4d03890211fc05c4d01898213ba67fc277140d33f602c805b0d3d2f061cf8bc099f7057c0cd4cf981fa0f7267bc7670af133d63b0857a99e71bc4573462b8d7a19fa313c62b0a1a189a678c7630ec2337a677c88b07b933b60a48598987b25fc05c488b911630f43db4ceb829218b42cc4ce985020c4c19e4ce7862609b2672c7950fb11fb64a387ed0019230e4a188c29023250c4084ce38b861b2403e84f898ab1dd425e87c70f8a174c62a4ce18b3616742b6863699bf0f7466ecb410af52e7e3638b9e99b71e6c2fc87b691a7234c2834cd987820faa66bc78f19ab1e345a1c6c50fd522262d181130be2062c5a1888899a7062c5a283dc99a30ebc21683dc87f30eb41fc4ccf8c3e1622666c5670b4a16225e2c40508060d9c5e24ccb8b3213a42cf4bdb88722f6a664c77d07d5331e1f4877d0b15331648286509987170c364807d09e933062f8857a997f1b1465ec5bf0f2132ee3b3857a9973053c0a68b0696430eb41ef48e588722c82444c88911ca32de1ef8cb58ede15ea618cc310af532ce3f48cb18b561e32657c6c10d052f261cd838d01712bde57b80a8907f0874328483d979220f241cc94510712026404883e903b20740544cad968a062a655c13307cd) (ReplayFast.packedGroup 6 0x35e600f801d123d35ae6b589d514f2043410d8d750fc21f7c5388a770b4617cc2328383093622cc45a88b711762c344888b031072242412685810316194453a84c100ba15345378d7789be13c26bac7c70f961e943d387171ae7007c00e8a669ad70ed422d8d6b13da35bc3f087df1ae327944f582270f060e0c24d88b3161a318c39783f513c630944f44d6f8f8e1f2c3d287a70e2e35b600f801d11e135ae22d83b5193622cc5868c630f1a32e461c4d6989be062c0c2805d029213d45ee84c10abe15f265cc21b08b6326c45b8839076a22cc5868c631176242445a8b030fc233d42d18ad319722b7a67ac10d0316061403180651ad217cc32885810a7a12c45ce8cf507e935a654c8ab5173a2e3a690ca6d137e27841da845b193622cc5868c631a4135563e387cb0f4a1e9c38b8943803e250a534ca691aaa359e2d78a029aab29a46aa8d658b5e28826aaca691aaa358e2d78a569aab29a45eb8757081a35525cec2ad17393586237878308760ed4586889f16c62cac20887d9084e069447c84dc9aab35646aa8d5f8fc616bc5424d598b5e2b6a6aac5af07493526531848b14f1207e57185ab15b50e961d28a84881b1e8c2d085bf0b5e278c1bb810d0436127445988b5116e22ec44f8b03107224240c5818500c601945378a9515622b4c1da845b081a3534155827105fe207a5f8c3b50f061e8461b84110fb20bfc2e587f294d31d5c5348d591aaa2fc46a48a6117de292a6a4cd490b461e346ad8a8f0fd22b8a6adc7e30fc22a1a5f8cbf113ed35565158bef142935266a48d549ab3272c5f789b49a93352421d89d717de27b217dc2fb160d35566a4878d1ab227b45548ac3151e04343f487e715c62bbc2f9821d06f2356c6aa8d5d8d7e2ba26adc18b1076200c172878e9ab31f8c3f08a7b14fe275c543810d0be608742358d551aaf1afc544446b88d62a126aac46f0f0601746a98b0d1a9a1cba6a9c8e3120235462c086510982153427c4d4d80ca018c1da8b0d113e0fd45958b9d85563052235c46f0f060ed4235818b029220d45868c6307ea2e7454542e58d460b941588aaa9a93298c5f78a78998b20e4662446b830e20d4586872e881b04342f985810962194429e804f1a9a11ac2064a698eae1e8c5348a1114c227cc4d889d31aa2168c52c87e11a9135461bb821b093a22ec48488b7107222d4424810d030a062c031814912f6293452b8d490fc229642f9864b038e18b431880e90b32054c2b784bd105a093c3f84d49991a296a534c7a314d235244e789d5135227344f68377076a116c2d1849513ca22cc3f08b0d0f12318c35a89e89a932f344d58a0d0b4635225e6cbcd1456284c4d683b508b6326c2d188b314462c343f08d4f98c61e2435a8a26979b0ddc5e689b3076a116c24a88b3161a318c4e38cb913812f362d1892b14f229c43f08c8d14e524ae1bb821b093a22cc586845b12562f3261dcc3b0b392f361da8bcd18732b6c65c8aec979b0ed42d1872f02922aac3c487e115a62b7c5e68c3895571ad435f8ae48f471e8c4e7842f13a929a653489cf13aa27341bb83b508b612544598b0d18c6278c65c89e894d329a44f789f513fa25bc4fc89ab141a0ed422d8c9b021a086c45988b5116e2c3444f8849160620e40c2818b029e35446a7840d101a0bfc1598aaa9a9f021c6a74d518106353e0e485f31a9328143f08c8d140d29a653489ad139626cc4db896713760ddc1da845b092a22cc45d8b0d113e2d8c4848c631656271c5888d47138627242f982210bee194432587830f4230dc318862f0fae154436a8b8294d3043410d8a651456284c1da845b193622cc45b8b0d1072318c0c581851442289c02e81490d6a351c5ee84df18ca1de42b784bd1766097c16286990d021b6439b4a6588ca086c0868377093a22dc41c818b00ca018c0268185116a2c0c459889f161a29945548ac314f210341da8d4894cb043410d8377093a22dc41c818503160194031804d116a2c0c4598b0d104629941db82ab171d29965348a65029a043460a87ed055a23045c7876f0af615f42fe84c49047086c0868377093a22dc41c818b00ca018c0c288bb121222d458188b3113e2c341da892b1656353c155827105fe0fd43af88229a9f053c0a68d4d15361f843c486b5157a2a8460a4d4d821a17cc32885810a7a12c460a47a38862111c50945cd85fe30da206c14d021a0ed43fe8c1505f6103420785cd0ece1e8c2bd85fd11a5352e584818a9a930aac13882ff07ea207e3af881e9a8f1f7c358878896231f845c989c48eaf29b451d8ad114aa3514588448b8fc60e963e58ca3095212b43ab835d091602ac1d24d458b5e2b1a690cacd158e32e63c1872f07ea30960a48b9d85523192588ca1f13c228044df8c2500360f145888a83173a1f8c1f287cb0cf60a8a588c43b076a116c64d821b11662c445868acd158e15bc5ee8c3b82921cba612c13f12160f0c1f34bcd85522e3e3c183f496570ed415682fb15570fd43ae840e954f27f44fc8b069547025419e4a9f8eea162254dca99156a26545834a9788f212945e4815b18d92a4e1ca84a494fb0c4c465801e949f0f3c690801c946b156406f4a19875a256c1ee8af9112927ee3d685e093b719ac3bf49b9879e0f3428a498f87620ecc3fa49478f5a251c212498b835e121421041b5871a))) (q (q (ReplayFast.packedGroup 6 0x2c3461d822708b632d41c1849b076a318c3c187a107ea0aa42a44cb5948a2ee432f80208a9322cc5b187d70e3616bc51e8ad717721a6c47e877b0a9130ee51f8bb91252197e1e2854982460f9a2a3c7df0fc20c8c65a865f156615242a38c3a996b116c44a889911362c3444b88591606200c63988b312be25b422d83b5037a0fbc3c187a10fae1f642a1862d196a089c2d186310c5e126c1c083710706291456c89a10152109c43a88451972105c36a8307049e0084091856f03b62d642cc4cb9835203940a68184996b150c3d0845b132a2b841c187270e3e126c1098223100e02a421388c110ea23e426e83b509fe171c2e58417060e000c155825305c205fc0bd897f898a16024b6cac912da2b3a32fc45b076a318c3ef87e10f061e8439783f502920aa44bf8bd7044e126c1c1865e97af0ed422d878307ea0aa4397814918c62f365698b2b98ca2b7a4bfc8b316c61f5c3ec871b0c5a25fc3e487730eea166456b8b118d6a1a6a4bfc7030e2e1c4c4bf8ad49603153c5c1497f8b3a166402d856d0ade007c25e465f95b2319457545458f8e1f2c3ba87a50f4e1c5c38687130a8a0b9628882e48a8b116c2a485450a8e2b0432f8383156e089c24d88b3161a1cbc0a48d4285cb007400f88ee805b02bc17289d514d629b44d9821b021a00b428887e10fbe29c453b85f30b4611941c1849b116622d445b88bb161a2c0c41c8909196a33d2172c0af076a116c17289b712ce26f44d4802d0862008c28887df13921e0c3d08383189a22cc586889f16c61cbc1fa84110fb207cc330c0e9055634ea172c0af05ca1f7c3f0845b076a0c8c330802d004625a465c8d7092d3116c1da898d15222ab44f0843119361e0c3d088b3161a227c5b1872f017e0fd461b87d7029a028c15587578daa00360068875060d19865578cb913bd0b9605782e50b4219842a48545155e277c32f8d6e85cb02bc1728661805a14463e387cb0f4a1e9c38b801485cb2abc4ef8661156e168c6b740af815e0b942888757145d14462888757135d14462888a0f0eaf04d40f0803f07d9144622d87ff11662d8c44f8b0d12fe22e2172c7a305ca27545098a6d136610345e68a6485cb1e8c0578023076a116c17287e10fbe14444d689bf136e259c4dd89a9138627245eb87ff179a08843c187a1116622ec4118b0d113e24240d181a507ea30dc2fb82ab06062c02288c7e10f4614444e78a1f1ade35945e6451188b60ed43ef87e112ea22cc5868c6316c6227c3d187830e5e317c1fa8149029a053c154851119722b1c6328acc85cb116c1da82e5135a2f5c3ff88b3161a318c43589c685cb116c1da82e5139e326c6b288b3161a353a172c45b0ffe22cc5b18b0d0f061e8439787d70a860b942068d4485cb116c1da87ff11662c3463188b710d20ddc3d187890d6a0b945508d4c8a2327645f840af8eae25a428480af016e144451c809d03c2077409181ba92d32c446be81bd076a116c59589ad136e259c3ff88b3161a2d8c4b487e11b0d25a622d87ff11662d8c44f8b0d085e0ed40de87c70f961e4c37388230e5e25a407481ed04f22fc2595cb2b162131f63ef8ba58d621e2a595c45b18fa1f843ef8ba492ff116c2178b2b076a318c3c187a10e5e317c3eb87d9029a053c4bf4c7d88b61f1c3e587930f4a1e9c3c18c7d161a225c459895f0ffe1f643168d890e1614bc32f89749b13007400f88b098fb1e0c22d83b518c61cbc62f83f5029a053c1568d650ffe22cc45c889f16c61f5c4bf87d8962331f40de89ad13660ddc21783b508b612544598b0d16c6318c4e38b111b0f270c3c187a10e5e1f6441181f30c5e03a46c2c1a9175a054263ec78d0fc21f7c63e8a1314e229dc1bb82270f06119424d88b3161a24445b1824d14ea1ad46908769186a1f5c3168a6f0e36360e26f8d818d3235fe3bc85969a430fd41fb8c2514dd31f622d8ba592ea22cc45c8b0d113e2d8c22d83b518c61e0c3d0872f18be0fd43eb87d9029205340a782a9055a25fc534ca2118ca289a4bfc5430f4206f41bb842f104630dc0cf85cb060607740d48081108a210446d842711ee18cc0328223019a154426e49758ffe288c514896d844e0e0c24d496986ee10bc4118495033e22d40ee887901020caa411c377085e1254208885911691ffe1bb8c7c8eaf0fbc3ab8a690f4625d44bf896d12d2116c206892b104502fe2378783076a1cbc5ce83f4805b2e942d087ff139626cc4d789bf136e259c4dd89a9076a116c2188d7b0fc21f7c5dc89c31392247c2f982210f061e841c18c4d01c20f1445988b511760f9c586889f10922c0c48480fd07ea10440e485810ca20ab415581a1017e00b458347ff8b421ffc6ac8d211afb16bc5374d218b4234843f08d6f0b5e278a6b7c45b076a086c64d88b3116a22dc45d8b0d160620e44848cf49a4335bc22d83b50436326c45988b5116e22ec5868b03107224246904d6b8b5e28f2690c5a10b7e33d23ffc32314da2a445568ad113c20ed422d84310436326c6aa88b311761f843ef8b0d113e2d8c4848ac9159e17dc3c187a1186e0fd420887d706a21b5415581a50ffd2e9669083231ad6272c4d989a9076a116c2188d7b0fbe27243c187a1070631344598b0d113e2d8c39783f50822103c3eb82ad0556068c0d086d5060e2e940a84d7b8f8e1f2c3d287a70e2e) (ReplayFast.packedGroup 6 0x17dc32083a4807f2e5c22b80fd021a0fb44f680af007e078222bca8f076a11bc3f38aef0f4225a43f48ae30b461e0c22b887506f22b0c55489a51132226c44b885718e6257c21a87d90fae1c7c56d85490de6153c3a886a3115316bc3c74457951e1fa4571846f0f061f9c57783b515862aa44d2845710eb318c39783f515b630945764457876a11bc3d089690b461e0c44d8b0d112e31cc206895f086a1f6431888070152109c4548875108a115c5eb4215805a0fbc10a8a630fc6151c6a448db802a35ca450c70d0f9517de054842710ea211418381a9082d15263178631170510d60328225031510362f9821d12d2168c3c1883511c6240465c85f70c96194444b862f12be1f5c38f86310aa22e0a1ecc18b030a019460a4215805a103410a846f114229ec1da878311b623e450f827707b22254631872f129e2b1c6128acc87b323e450f8435155e0f4457c885907b2152408589e091f32abc2888d5491b71e843c183b517e232d4443888f161a227c5b18c7311d62424631872f129e1f643eb8149055231745348783129e0ab4397814f029a0ed463187a1086a30dc20883030c66236c2e588f9108a137465c81a898bf2874514870b191131765f887a10f060ed465a888716c61f642a08b0d129e0aa4397814f0292318c3eb8c5f111a21ec447890911d631cc44f87cb0f8e1b9c3b98a69086a09dc1bc84110656067c04081dd18ba020c65c8d6098bb31744f34cb98b4618ec10e8cf4996b31ac50e87cb0f8e28943d287a70e22322600a8d8897e3322438187170e260b963e387a715760b9253fc01d11dd29ee4508a83022629fc53d83b50f0611ac50a843504ee31ac50c8887111a2c346a6880318c62a2c3c586b10d462a341bc82e6874b158c2bd421588de08541d24a7594721f2c3e386fb0e1629d21d2c8a107de26041d24a758f4e299600f801d002a243a4c0c5af0f1924e600f801d002a245a450c3b50fc61f7c54687830f4229d444b895f0fb21f5c316871b0e462a1454585af09be1ad46c04215914211bc10a48a194622e5c51c8c890f8e144438187170f4e007c00e890e842b0c8c19b87e3042a2a0a19bc7cb0f8e1ddc23584ad066e0f92235c7c70f4e1f2c38b87031502144400f8938842b1f8c6ad87df14f629fc2d18a8d0f061e84450821508d60ed43d089690f0629fc53d898114ea1e843c185a3076a225444d889714ca2164639895f108a10443ec81f10b9632e210ac3b50f4225a43c18a7f1302087410a8225084e02a4422887514ea2f5e3d08895112e21644af8411186e1f643eb85cb0daa34ba450c3b50fc61f7c54687a112d21e0c6ad85a314fe29ec4c088a117ae115c235c10d1abe17cc235805d00c6019405f8b0d112e354c4af86b50fae1c8c5454bd7876a1e844b487830b4629fc53d8981115a299453acc630e5e0fd45428c251515299644d88971212257c3ec87d70c6218bc38f84270ff215444b6c5ef0ca1228610e8215044a115c450881c92d31e0c156872707ea2d443eb440d87de26d43f1840d091515263e587c70f261e943d38411033e076c0ee803d0a7200740a1440d937a1522016c02d075a103456889cb14f2044c216845b19a2221c57c8b0d116a318c24a849715b62bb41c1822715de2b8c35888738fca16ac3c4440d875a103453689b314ea151c6048a1312560ddc57c88b51899151e5358cb4881b0eb4216845b081a21cc2a3892b131a2a445568a1f0ffe09dc45983d9161a227c5b1810b021e2fc22a3c45b110e2be458688b518c61ffc24b84951442289c11383831446151c5144873885a26b43ff8545916a2be4596440d885a0eb4191840d0a8a21cc49589e102160f6413d89689257044c1ee487388b6221c57c8b0d116a318c64d8497092a278c4f48227070627944f585478b56351a2a2c40d0646116c21683ad037a15143f087df0a8e25b43c187a111662c3444f8b630e5e253c61b84110fb21f5c0a6814f055a0aac36a85cb104706a443983068a8f116c21683ad02260f744438af9161a22d424b822717ad103622d842d075a26fc20689a9022e0f744438af9161a22d46318497092a271c1108383138627243f08ba4881b26f422d842d075a15243ef89c90f420e0c62688b3116a227c57c841107ba067c69b402d805a2b444e58a79148e151c515842f104627b4206892b14c9208e56d85af037a208c4e54bf18e5e05345f8482388b60ed43ff88b3161a2d8c69d87830f421cbc41187d9029a053c2e581a909ba211c47f4d3b88b61ffc4598b0d116e20e445a8b0316c6227c2178ad1044e168c1da8c6315da2b6c5618aa9134a2b4435a8d69020204445f8cbf1014202fa690c6b5187316bc3c4492d8f421f5c20b83510daa02a449686328a8f116c1da89cb0a8e27b464d88b3161a318c61c45479a7602bc0918bb9124502be0ed83e701f20f0c491402d815e00b42a38a6b136629d465ac5111ae929d63f087df14e229dc113878308ca0e0c24d88b3161a24445b1824d14ea348435a8769186a1f5c3168a6f0e3616bc6c145478a8e26bc65a8d3b813204d40f04cb59772197c48f45498a2235ea2a3c45b0a8a1f843ef8547004602640f080fd026a28cc51b8a3b147e291411385a30706126c45988b7161a20e405f80650315151e3ef87e108b6151c3c38c3b044e32d41c1849b1166)) (q (ReplayFast.packedGroup 6 0x117424a4dd18e261f226e7c21303e606126e6c5610b8e15ea6e5c11319a137061128dc08b9f15842f2862f0b9d37262b18c45988a054a6e3c807103a23043f885630af615f429284c49b8b07a40f587d89b87150c2a087d4896f12d425b893c9b8301941c28551103536463d086311b2136b63d084710e4e1f5a016c02d1b6527fe4ff8dac9b7f1c6c34d4dbd8e5e224c6494daf93de2ee46d783c511c236ee09a8db985320fb26d7c3e507ce0a646d748618f421e0c22d83b5092e22cc586889f16c61cbc1fa8c37082236ac3ec87d7029a053c1aa82570b9606a415b8861108936de0898d8f885a363a206c7df081936d61df842f0862353c1f389ef139a010c0918bb911c136ce5018db19152281a6d7c12311c136b600a801f003a23826d5c4611ab500b60168d989b531f9c2064da795da36962df82149b470efc21784311a9e0f9c51589ed05320a1c09189229b432bb46cfc64115b5367645a84949b3336645744d9b8026050a6ccc8a915b5365e39187810fa9365632787450fb5364e2b085e50af5191e3a786470fb5364623987d8997310b41c18cb919a118ae264862a9b131324357867e96d71a943918b6a9af702d405583a896d32da43a5448b8f4a1bfc3e4402d805a122a6b2c6b51599329e5d383da983f11843ff4943802a250a604c46119352fc662e8aca891729b44df848b11b735143c6448b8fc61f843ef8a8315922b3c11384610706126c4598b631ab60b96563809d8c822b32016c02d17e2027446d82e5091511362d78ad8866f12b4254848117910b965f8833711b60b9422683791aca1e32226cbf10226236c19b873d05ca35ec65e844d111a215c3c586a318121e342d78d86889b0f8c1ef8c1f075e1f2c3e38a6314261e943d3844d0e3212a44ea85390902078465381dc9af7236c35f878a98131f2c3738b5692730524204446b950224e2172c8db08d61afc3e587030e2e0b92235cca308d50cde46d8d89066e35ec60483770d8a28a2604cc090d7e32f462c8af9116a125423086c514ed0cde46d833706ee35ec6b287889b1f334457c88b508c2125a6bdcd7b0f9535b600a8d6c9af71c3438187170f8e2b043d38511003a007c010433791b60cda65ec27714490cde0898d7b044e0cdc65e4d8b911e23ac6404d899b161afc6c48a729b1b013c02681869b170e0c46d81131af6089c6c48cbd997a29c26c4c383066f044c19b4d7b9ab2151c6bd4d5999a210b45f948db82261f8c3f087df11b629dc5468ae108c233442168227174e125a46dc7e311b635620b2c1650b35236e3f0811307060cdc46d8a709afb22cc5b187da91b7236c35f8a7291b7044c1c182271af6236c5394d7b9812284c6b5c27717c929ae23384690ff5236e53587130f921dcc3d287a70cfe132446d433799a210b465c409d813a0cdc24549758aa61fbc46a448b8f1626043628ad8866f027401683371ad61e3219bc97509161cf419b878b077e1f2c3e38d4f07ce1e943d3867b00861c6415185390036097c09f840518ea0772245ca2d14960cdc245497592ea35f43c6497597e225d46bd4a658e221bfc51cca3914c925d64c089749b0f1ad456b4975947a1f1c3bb83831a9e1e343c583e704de1a8c0218975116e21a417182a91b07100420282071b0303b40b4497588c20e0c39e85bf12e930ee113821b13c925d624d8c9b12ea089c61d89e49af7295c1c187cb0f8e1e943d38a530e2e28442178cb51a422972529ca53003e005400e891c813b1f7c04e8d7595b235ce4548ae6813b02746b0cd6114dd35c65818ab69ac322a45394d5f84be0b3204ec7e3005a02746acca850fc635564548a8882cb059431b85969a9319045424ca18246245a55bc5a3021a17cc2bd409d97e235246ac8a3d013a35bc55b4c8386ce0b3255bc4611abe1a9456b47bd8cd21ab4340409d8706356404e8ad4816f3284202409d88c228f46aa88b710721f84356878f0cd20efc6a783e7013a0a2c14f8ab70f7a24a204ec7e30d5a1e3c33483bf1a9e0f9c145829b053e03f46498149080610141b38059090e02dc0558203013a04fc3dec0f30efe1ef464184e30cfd027609181dd0a1602726acc6411ab216bc3c78d611adf09bc6a74d698036004c09f4d618d4611846afcd59077e0e0c3f08d55116622dc5b1883910d20b8c15484050292356c56f8b251925356e3d0803e91531afc4544d598706290c3c087230f4211843eb89591aab1f7c3f089750936326c1138a3f13ca0efc61d813507cd354e267867e9a9f0efc1f24d4d85360f926a4c3830fc2296411387a108c2126c4598b63007e297452b86b50fbe34dc52d4d438d321a7469dc3690e6d34de26f866918ce1a641b4873705961b6412f868099eb10b41c18cf49a5f17942f788d299eb311c65ccaf9116a118424a4cb58f421184635c49512b200fa62ec6690d5a2f9a5f8ca7b13812f5e39387fa94f716bc534c78f0d7e271247cc641138d21d64e086418b5e085635a878e807f1e0439187d6805b00b410a8ad1139629e401f80ae88af16bc646440d8d8a1e2a057cd590f1900fe54787e90fce2b8c577803f15862aa44d2840d112a02bc57c8c6a881b11bc3c183b510e902be08983b508de1e844b485a30f06225444d8b0d112e2be442c8b0318e610344af83df086a1f643eb827304f618c4317871f07b2) (ReplayFast.packedGroup 6 0xac423287830f2a0eb4222894f1d123bec44a895712ca2be43da87b70fae339459685290e52171c2834efb875a22f4448889d1df61252782c12d0b1d301e603803e99231adc6484f038d821e3a780c239025a065a77fc7990f6d3bf63db87b50a52179c4664efb87ea0b5c1ed4ef98dce1ef277bc6ad0f1d3bd61c08ef384521272778c4651d121c8c1c18b94995b042c10d8cad07c53bbe1f183db021e263a776c81d0ff61fc4775c98f01fe0f72662ccc503153ba6360878a99bb044c66e895712a222444738d2899bb044c61687b712561d9c66e4c4f8996313c2c7826f01fa0f8a773c6a50e4a1d3a772c6c917b13b8e37487970f693b86393871f170534e61f18d3907b925364a687b69dbf2d8c6724edd8cde1cda76dc03700860bca76cc77b08012cbe10e8b2e9daf1adc34f4ed586d6121a747ce8f12053b4e2d78bd09da316ac3c74ecf8b3210141b3820b090d3b36358878e9d9704cc14d8e789d9318ec3f54dc58d8a1e3a0bec94b12ae2d8c45e88911c5238cc765827b04e605f41ee8763131e1fec5358dc5092d05f607f817d0fea3b22765c3e307b6043c0be898f1d9329ac24b4ec78bf2345a762c44909293b0e3e48ec18ee61a025c2cb8512b53afe2cd859704123af607681669d773a4470a4eb9807e1d943454eb78e8a2c043ce87d69d6b16742cd8ce10efa082c6964eb3851a0f9240ac5af09c1022e403881501153ac624d8e730e993abe2ca869c9d4f1e747534ead88ce0dd424d4eab8ace161a754c723007e1f6c3ce85489d4f1e7c5c14ea582560f9a751c66f0efd3a86098858b0076066274fc60d0b113a763cf87d49d3713342c34e99899a2322580c55116013a5e35b878a9d2b126c587895a9d27088408b849d1d232e9c1ee4a138b722bca2a3c54714253a3e581857a828f089c24d4141828200440a34e8d847a0e7c2564e8b8b4e306250cc113143132564018c949d130e0c2328ca518993a1e35f867e9d0b135c021868698171c143e28c0b0ee619fa741c5310d0d3a066318b0f093539fe5a8803e8c2b18543f087c699330b9c64c81889cfb0a2414e85169cf30fa466383c5078639e273dc6691cb139e626b84b888c7118c73bc217092d299e2198a669ceb066c0cc8237028939ce42b88b89c1b125c5d38e0c9b47368c2168a469943328450a45558b4e2d1a29dc5550a75352e0878be5093a00946a543a186c20e82738ce6f124634ce1e68d329cdf0f3c0d884248743099c18f439387420e4a736c3ad08ca0fda735c28d174539a61468d4e9ccf010c09f41ef838e07240f7808d102e2072463c68d0d160abc4634e6598e624240c28ceb0c95231e46380529cc71a3c42a88988213018c084818a9cc30f241e584b887730edc1dc87f09c13132c34187790b152db66208b6d0e95381e41c890494cf1114224844b145e284c4ea8e0705320a1c5338e091715397e1df83e71a9e0a1c71d4e5d8872383472dcb2317b5396634e869906d30da41654e57882203a472ac40f08221b440d4884711a5394e35f8e518b7e1e3a727c7e9191d393614d829f0516392e4e7865f116138d64f481351c6939264e981351239391e09183ea9c8b0efc1f44b5587062d52601c5a30aa20894601471d8ea21d2c2a8854f0e3932861df8d4f07ce010c1438ca09c871ad45214dd9877e353c1f38299050e3762720c5a319812c6e2f88b1a9c7f0ed42378c6316a2356a715cab51c5538f626f8ad29c6b27a409188fa88bf38a471a41f383ce07cc32541e588be079424b4e3b826a048c485443f8f3610fc59e41e583ca104271cc34f10ed319e56c8c6715d531e61da8c7888db0ed40a7846c8e430dcc3904e3792d627645c14e359c662e0c1098469092d38ce1b88467092938c646688bf00a538be33882c70d35381e1f283ed078a0f0c703492184e61fc237bc46f0fad141e37b8507124138b639587d69c57265454c8b829c530e04111849c919f12946968bc88c07233c3014e2783da1042712c9e5024604d4494425b927a096c20b4e238bf61bbc3d94e21877e30841f2829f05360a2c4588123139d387e1e2891c9c3b12d425885788afb15f42624d8d9b1a37545c14e1b95722a744cc8b8298ff018c63f4b9d87ea2e741fb4e198cda12fa183c6d5060d37fe6ff869a8e431c843a5446d88da0fda562cac5003e005400e89229c2f18b43ec4e15844e125a6bcc461070610b424a4aaf8a9a196a4a1caaf128526f63d387a5137a00546bc4a7f9c2a29fa560c70d0e2e2b0270ac7050e222b06560801f002a00740104a7f95ce2aec385801f002a29fa6f3c70d1bcd384e5148705144938463d287a71471383e0a484029c1b0ebc495447788ee11d440e4e0b931e2332704c1231c0f04d45334e0584f6380e3fa8a6a9c030194111818a9af326f43d287a71af137fe154826f05c537f62188dfb8442125a6eec28718f6007a6e6cdcd0af614946ee4df9824604d448f4df794460a6c56e4df5869e1f5a6f9c4b7076a29326f8c5e50c9537be027804d031137b62a986509bd714f42a1874e9bd3148428f85809bcf1c4c5734de591b2378e46184c49bc312f425f877e9bbf14f42a0864e8afb018c01982e68a4b15ec292857c9bbb1fe447a86049bb7318c4964dd9824600826ebcdcd09b9375625a84b10af934de3578d369ba731cc0c5445d86e2)))) (q (q (q (ReplayFast.packedGroup 6 0x34c1784e6d8f0639b26dfc2a91b7d1cc618b86fd0e621b924fdc1b313f53ade3bc867e9c6314f475b4dcd9baa3732259c4b31c61372625a8dc88b2b1adc2ca4011802e00426e3cdd51b8d1c766f5871c9b9b15046e641f59bbe07d2749c4431d253b863b08f2c9603150c7704af58a7a2c02104c05104111e163c28af496d71e045b545498a821522718c5411c613b9e3bc8f969b93013c6e44e3793ba38da76ec2d500592a9e4b78aa694fb0f3453e4bc59ef22f1271dc3731dcd36263878f1892830f3c4a040118f5a0042355c6690d55173e3cf85ce8e0f19a46c4462b8e0e18aa6d1c4331b45317e5608c5e926f02ac49b4e139e8a3b726fcc1391c75379e0958df895831c0c5604c899bce384a50eca1d1911055609081549e571eac795481580b62052270c05b09c13eb611487fa946b025451a4fab84ce0b327d4c7df17753e9e097829307d13e9618b842899b71c0c3e2492187ba0f6c08a89209017202c4a7445b8f36116c66d4fa396120612309c0ab00ee05b40cd46098c12184c00f4f398996162a4a3c5a30be2111466e45d9916e126a0dbc20b0bb218da008c1b7079e006c0088519128e3ce42144491873e12427d0c71306893e7e23c83c7080138c63178e309f3b026c19046778aaa19dc2e881648cef2d342d385670aaa05942c385db0cee135c7308b4a97033de45c04f9b9a0634b405c4f99878e0afc24184009f2f161c2c4804501da12fa7cac0f508053e4e31087ca9f2319045014f8f9152280a7c6c77d0b2d3e2e03682f69f13129c25483911e2d3e1e00980371db6011417b868306b619a41694f858ade058c2cf45958b2a1e3a7c1c1b103bd3e062d389c0840f101410384009eff279c09a8f58999315ac6648f7d85060a4c25e4f7b962e178c3dd4f7980ae01642024e47878a391a1d3c2ef03060e9a7bbc39700da0a3c17b42bb87920aea7bac0ed08053dce7698a3c9ee313045818c808d3f1a7c61843e18b460ebc1f04f6f9da623f2279c6f1188108062a6805d09e503d607a820087c3044c2f883e09edb22a45694f6b8f2216bc5694f698f02119c39687d68e9b1b9c3a64f678a5e1572747c2210be63a3a7b2cba314cd3d8e32f8f5712522efe1e18bbe9eaf04d47ab4f619da62b6a7afced314ad3d767728ac69eb70a5456e4f5991de048c4f34d6d8f5235b27aac9d30cbe3d541e1891d1c923d5e14983ec9eab274c32f83e507ce0a0c7244f539da62b627a8cae30fbe2b827a7c53309b13d3656887df159d3d2e541837d143d3d26544837d14492d3e4f188a913cd1a7e3b783e081ef1b243c782c105ea13a434f80f7169d3d1e7a387e70fc62bba7a3ca8d0fbe2a3a7a2c7e50fd22a327a1ca890fce2b9a359caeb0fce2a2a1f0c6b307c13d06252836d1e2d3cfe48b87e700413cf62c48587024e12e279dc6e31e730d8c18f44778f0611dc40e86310fb13cde1be89c89d1f3a3c3254edd950e1f9c5704ed78de2284276aced31565383654287e715b135064e08ac70b462b4a69ac5a117a1124603d82f6869308a4248840f04a60d245834201840205a266dc3b50866318c62487b6995b0f2416384048ca7194c629c197006e066a359c88f100223ac4a88d408cb70f2425d4639885a3832153c6390cb5060e17780d505e502de16086b71d2e1e3c05b864103060a9c3598401080e1dec1d583c9078e1a7425d8d6109d2170c7728da505e60bd4619816904de0a3c3aa80ab074e1f8c62989e315ba28f421b86df07c220044a88cdb15b51b7e08b810b137d1ace35b878f054e3a5c160836b0d2a1a7402d84e90b860bcc17a8b810eaa3b5234ace9705821adc34a8edd169e1d5417a42a785821adc34d8cfd0ef6170c5c04183816e1adc3c782c11a1a004400b801b07961014200820703063b5c34d84e90cd20bcc17a82a706ba34d20c1c2c10796100422c840502ae081c0a480170c8202dc35b878f0b423a5c68680f70fca1f9c3ef83930d6601744f1818313862a1c51f844305de09bc6564183947a270479a821d0216060c41b8839162e22dc36f4f3588a2110c54746df843a125c7638a8e81ef0f2c200836b080a03dc76e86df0e6d32761e58c9c9dab0f241e3849f09763b5414780ab074d165616086b71dae1a6c2ca877b08092d3e02a82c10d6e343476b869d0ee61dec338840508023784103836b00da02e205bc6b70f1e0b0468683bf080a100402b8207016e3cd42ca8ed70d3a0dac3b98671169e02e46f0839300da1aca79ac2c1077e101402b86b717622e0205bc3bf058202da6b6c3c10849277e4ef8d6c9e6711147974f318d6e1e3a797c383092931460fc8c509e5b157c3b38e170bc13cae3d487ad15893ca61b1836704d93c9e1458bbc9e4b15c407785e09e47284413b89f29e4332ec3d94827919a209c3ce893c9e3f0e7c1c88d0301723c760ad84069dff057c2d48b6e8bdb17b477f434d82b6066a0fac34d0ca2192c06581f50ff5040e08183dc9e37188438587c89e2f08f478b4f19873231ea78bc22f01713c56013880c8f2f1e5c37687b49e27089c24e4f118be2168c66e4209855a0aac58341678412059a579c61715e52e363ec8b8d0c953afe2b385a70aaa2dbc75f82090b12174431b4f0f82722df25b4cb690fad3c3608081110fe13c2e2f48b829e1300fc3918b689e0f3bec4ab87b69d13) (ReplayFast.packedGroup 6 0x4c60e801f130e06bc1af8fea854b3ca418980190026307400f8987035e304c8028a071e520c4c00c82a5050e0cf40da83130032004c60e8f2907f61d4a152cf29062600640098c1d003e261c0d78c130dfa0fec1528019002630741898f29200a3fb41ec8a88854b28d41fd86e70032004c60e8a7d08b203741898f29200a2c4451882a51ffa2a2a588ca350032004c60e8f29062629f422c80dd200a0f6423c8a4114b62b9468987951cfd28d600c8013183a007c37e8a3487f700640098c1d003e1bf41fd8a359e520c4c8028ae687f700640098c1d003e3ca41898987035e304c80283fb140d1d56572900314810fee79483130032004c60e801f130e06bc60990050dfa11ec7f680dd091a1b9c53e84591ffa2b921f9c3fb0ec60fca1d4c33d04da0d6c1d44737917a051a23dc2a50032004c60e83131e5240141e68bb714810a961af83d90ce2037400c8013183a0c4c7949005079a0a9413783431512296c3738445075a3ed423d42a5854a1cdc1af8019002630741898f29200a03743aa844515ce296c1d683db100222dc7da8f328eab0f6400c8013183a0c4c7948753a00a2a22152cce707a23ca418980190026307455182a50f56007c387834304be1d5239bc019002630741898f29200a339c503447b867a09b41b782a9092a22cc45a8b0d162e3f7c1fa435f8ce23fd400c8013183a0c4c1e6801b13160b1c23d838f06bd139e3ca8b651e6511ee00c8013183a0c4c1e68671058e09b41438ce71e520a941a0847b09be1a842a5873706d6100223dc47b09ce0f341898671058e09b4143898b1fea3ca400c8013183a006c2b9877f0ea6120c20f80b903be08dc0a144e7862600640098c1d1a4e073c7f4447b86263ca41a082c70ce203743d88ff50032004c60e84e71a4e11ec00f87ab0db22ffc71786a109d628d2273c0190026307418983cd0ce20b1c136828719ce3ca4152834113163fd400d81dd03c2050c3a98483083e02e42a58e2f0d4210140c684e701bd1d4e163840087b30f6400c83131e5206d41a08fe50ce212b42528753162111ee693862287b300640098c1d062606d46738f29067a0a1c152826f200a3fd41a08f4f0dce3f941e680dd049e083c11f82391e2e08f47b3807f068e11ec210893501ea10241ec4889822617c42d187b312ae254444888e7196d0f666a08a3d15a6280c4e08ac70226222454a80630be23c845588a57106e0f62809c4df14793fae1898f29068200640098c1d1fd629f2805cfeb08451d5613286b10d361d543c540dd81ba1cf480540dd8032004c60e83131e52401406e8ff915d140465768c6515b5403e2d98adaa01b14d40ee40dd8032004c60e83131e52401406e8ae886bf1ad434d869d06be137c2b9877f0e6f1eac39b4d77961a2d8c73684d999d61f6206ec7a90f920c4c00c8f29068206d43d4834305020f34211835d0752037406a82651fea004c60e90050036188426c801f0dca1ce43bf8573126b16bc6bb4647916e24d4323849aa01700640098c1d06263ca48028ae915ce1ea45608aa3050e0d0a804c44514953ca600c8013183a026c7948a7c99cf0af46734c13803233a41cb8c129ffb1e54784838315113fd62dc8019002630741e68ffd1fea1dd418984231e52401456a4e89957e29145528e891519401e55f8a45154a3a265758e8914bd13c627c84f10d6a1382802c2891fee0d0a801cf3311662d8c3ca803ea00329141c189f095470f3418984230852080c7948019002630741c78aa305493ffe502838315c13ff62b385a71fe93fee7fd849a9fef1c047fb4ffb844e12545fd89ae9e530c4c00c8013183a0f3404d8095003e11f433989870f56080c5ff84891e520dac19d86e495470c4c00c8013183a0f341408ce91546026c00f8673130e3ca410180b89ff31c5c381801e854b0d0438782a49fef1c5400f4ff58032004c60e83cd1fce007c3398ff38f561dfa7f8ca45007e290a7f7ca4115722a7452d8ae51d122a227f5c35d1fd53fb65038ae50d4a2b9a7f5c1b509113fa64c3801e9fcf131c30e85869fcb097c13382c5154626227f1c10b04362f927f0c7c50a6a1f1a7efc75d0f693f762378b8e985b2be458b8c2d07b93f6e1e083e69fb3183430d8a52822b04544c74fd78e261e9c3e44c1d83661eb44dc8c1c9fab044c2bd4fd382020e927e8c38506e615227e7c5b90b151b8615e86b904da0bbc34d83910dc21cda7e6c47b08413f260de865f1f920f9c7248f2714b53f2e2af857a9f9306f432f8fc71c3e0a7c52d4fc787da0f941e18e489cbb17c472e4fc584fa263a385c70b14a53f0e0d981dc9897312c1f14e1f8786387a7e0c22500ca0622790cb03162e3c827dfcb03196d1af635e8680930f1eac4c34fbd879e2472465c7ad0366109236ec6dd11953eee3e28f1b0c221bec5294fb98df61f12687c56f1a1d3ede213883102a53ed62328a5a9dbf385476f88b29f67271455c8a9d13322ba4503844502fa1eda215c3c70ace2dbc2aa816500ae08143d68b4b0ba210ac1358ee698232b3c7a68c1080030004031810f02a606027d8c4451ddd0d8e103840104da0d8c24347af9bc2145c28a87ae9b47368c65a4faf8d8a2f62429c27b04e61fd2115c8530455373638f8dcc9f2f0a1c14c89229e5b30d46314ce7879a19c41408ce69127062444983fa9e33)) (q (ReplayFast.packedGroup 6 0x13ee6ce830995b62bb456881f789be15520d5c51d1ac23cac28084ff09f61e043b181ed120224345b1889110121f6c1ef8def0c6603fc492892f108221bc41281ab061207dc15481490f02404464487c50fbe319c573425d844e1d8c1ed888f1002242445b8e150fa207b632585210c9d069e1c0838306e2089c3b181a707b6223c4008c73121222dc6f78ddf1c2a11a43e888070c9e23542a941a787020e0c1b88377044e1e0c3c087610ec61114221842d091e069c1ef8887111e2d8c63988eb121237bc0c28ddf03da141412e8c810ebe18c46f187fa90ff16bc68a48298f521f223afc64f1bca154a12ec25d0c6207cc32786070aa6234447a425d9bbe109c40388f511aa181c6f641ed9bbe07b431885490ff60024417815283db193c3ed85530c6621fc46a41a79ac21e043af876301fa044c07f8e1b0bc62eec3658e5103da192c480890d16c620243ed8def034e18cc16d8927124a1fd4437825c83db18bc31885491c6e269430f898c834f1e043b0875d1bde06242a4864b1202240c5b187db1c7218cc414892503da21040d34e51952a27645488e8b15512eee5dd8e2f95a227b430e860f15892eee3d489df1e9a287c5dd8ace93bf187c306861b13bd386e6fd87a90f8e3d343ef8ccd15b137ee56d8ccd15a136763d48d7f99121f22184c75f0ec613f428087f104bb0c2412e4d0d912222f43b18e1507b638a4719846904f609cc7764ce788c2339a674c3c708092d1e338877909be16945ee8b4702ca015c2e88ee699cf10b424b4ce3877e2f7a619c6b716e130763f08cb08ba7174c24d4c138fc21e32578c44115e13016114838709392f1e149893089db13b417b473986fa1ce2583c251160d2ede37787ba971f04d404c81de96e703f447246018dde18043dd4b658de21ed2040c0811b812c4611c84a495771b9c1944115822a0f8a559c12b18412a8e429898f020e0f72540ce7f1a2529f655988a9157528d65c88d5a931704cc2de8b711cf22dcc4c4c28b053e15ac25e4987870632d2323c95f0c8d24c609783ec8ea71c8c35283790e731bc45b6473382560fb2165c26705951bf62208b950a8a1252370c4410de60d4a350c795126224cc5b18b170faa171c3db45d39ce61d3a2c8c4431bf514e61e08ea48a5f0a6c66c45139afe1a82284c229104913c615883f289d30a3c01e834488f70ed47ee43fb9a9e399c61043a9888a31021cfc37b17050d7e1d68465171d0d4e1bb8277064d0b466268b1918810af63108611003d09b61e6873d04da3d843d48353057a14242898a810fc61f143e38ee90e320c4c1ca8429039e12b215ec019057a1ea439e835f05a218843e4871115110d7e3d483cd0e7a19cc18e842306be1b9437f8a88857b1f8c15e435386a63d821b5c61113f50d4e76a835286bf0dac39c43538e7a12341af82d1079a1ea4339877f0a320d4a1afc7a9177e0f342868fe10c421f843e485390a6614bc1a9877f04d209941358423085206bc1af85870f0e2f621afc48d0032004c00d86c919c6050c0f0824b178e3c621a9c01b1dca3b4c2b942d183d21ea41e6801f0366184421487c904ce0c6438c82850d820e9a15ece8d08fa3e22140c3ad07b509b639e82810ce20af435b869d0d3634341e6801b05a21ea43c7877f0b8616445c0854b04d90b4635b8e510e7a0a04152c7eb1d2d0a0635b878f0ce20af434e869b1a1a0f3400c84e90dc230146198261073e2622136c671079a1dd43e485d30c42007c18e89870dca1ccc21181af091107a623d80d584da0d7c06e831304da006479482a513160fec287873505021d4c16884591a661e4c2108013183a4014609851d1fea0f3406a81e90a6a1bf41a140d580320c4c0098c1d1e524014136898b18260a941fd87531fea143c39a828105a211646998773079a006c137834307523d3c29a852f01aa03640f0814318da057c0c784f083d33fb45038ae706de2a24520844508b2006451a81e101fa2fd41f181e9111a2004401895105ce0b8c3db8ee301820d4c70d85e9159528d6628835b08011d56565811313891d4e00c83131e520a94136898b07f60b4422c83cd067a1bf612f840087f70e3c387834085a33ca4189826d1316304c152850f01ba00640098c1d200a1cd414082d106bf0a1c6a742d1940e2a243aa8ae6850311e4140426d854a143c7fa801900260c4c794801b04da06d41a0833d1a4e1c3c29782870e6a0a0423e823d01be078403c814285030c4c7948019036a0cf412f8f4084db0a9400c8013183a0c4c794900504da0b441af8bc707f60a046098343035e40321fdc0191e52004c60e8313200a09b450343d9974e2c121afcce9140d0b461368019002630741898f29200a10840d78c13140d09b606e8313079a006416a835f07f60b441ec8d3308421dcc0d7826d071e0a1c74443fb86be0a9400c8013183a0c4c794900507f60d021ecc35f054a00640098c1d06263ca480283d906860fee3878ae687b300645e3836f08b20d7c06e8013183a0c4c7949005050e2b9c551841f03ba07642f180fd151229042228c2d1b390d7e16a801906263ca41e6873d06be0a1c19e8d7b05a209b43b9900a85a30d6c168435f81ba00640098c1d06263ca48028fee854b00640098c1d06263ca400f8a7d0ce6261c3d581af054a0d04372838f06ba1ce415283130032) (ReplayFast.packedGroup 6 0x201607883cd123913fe44583da800313fc3c08ae50c8200043c08ad70a431ad45ec44ff80021e0427f88a915ad13fe3568bd880031e04000844d95ae0b664548ae48003000429041ab84de3be2000c001089a1cf43b0876302260b6433486ad09fe168c0d58d430d321b643de867f04de13046c583de835706ac356866902261d843b184df15b6390477b88ed09c62244642868289ff0b640008e4f09fd000600087810d673524545444d80021e042268a8b150a2a0c2d78113151a1d843b18d47151e2a245c98e130b4617c47208cf111da113c4488a1507be1c2422fc26f0f7911360008781089a1acc22f444d900a113477b8ae6900b1f9c5d247ef9d5e10123e7cb4107bd14f60d587e308bf260456b41ab8fc61ad43c541a781d206a45d6815282fb1aec439400180021e040d58abd1542267456b8adf02fa2b3422f81a682fb16ac2b38cbf15d605f45728af313d106ae0d58445000213fc29e8a9513222ac456a86b50b7e19a465f8ad902fa117c4f18ac70c2e313c61488010dce25441d4453d800214f427f445f835611143ae87631256200445b89511a2e3b8c711845e8a7b1ad476844ff95a62b742d78ef688bf17a422f41ab80021e0427f8aed103e06aa27fc0010f0213fc56f87e1191e2b9227fc00109fe14162d785bf15a513fe000864115a61f8443544fb9b6e35820f7c7e11a4106ae77b8ae8834f32fc575417d8ec6042c2218e9116a900063c081a70b42168c0008165842a2b32000c17d034e168c2d0863b0f061e0427f85e3000206ac0b2856715b6187c4f141ab8a32183471741658356141430f8adb02ca2bb2000c2270ec6042c2218ebb0fa200041ee846704ee09ec447880118e6201448488b70392193424e8e290a4614f416e81ef009e0602000c7630216110c75d87d108d2089c3c183df09f6223c1bb8383070231cc402890903921934291855311b2235c417881700020232282c1ab13d2278c0b2c4df02c913fe27f87810f06069c2d085a302fa089c3ba85690ad6159c56b8adb1a8e2b641c187cf09f6141456a47cf94fa2b6c221842d08821f244f18d6114421c5c38180dd002a23f227fc781142610ae57282d98c822b520bec445034e168c2d082270c761e0c3c0816f02fa0b642f184ff100222dc6738e151ac2116452d8ae515aa2b2c26f842a89ff1d8c3e783dc85b31ec416a875d1f6505f622281a70b461e043ae82d9157a2a844ce8ad7159a05f42b383d79a2e178c50942d9834e168477b41a7844e1e040b7875d0ec6069c13784ff05b20f5c420844516ee127437388b515f20f7407e87cf0f7a1fba420c2d909fe1e044208ae515ae2b34468c5671425210616c84ff034e089c31d87830f0205bc2828a5b15d22b5456587cf0ace363c6b083c70f522d1c3bf450584ee09bc16a86ad0cd21ef434185330a021cf46d087130dfe287c7918a1d1a86135c3d38b4b00b63982280cc8914561c2457743d785b213fc0d3827704de1e040b7838305ba140407e87cf0fde0f5c3de8c891bf50f5e0d3826f04ee13fc16c838305ba14041eb80fd0f0205bc3e787ef0a0a2b646668ace8fdf2b5c6668acc8f9f03f43aa8721999a2b52282c27704de1aac37387090752286c50b89731a1a255a280c2270f021d8c6c78cd31ac211146ce8aed14562bbc57487090d550b6627f81a704ee09bc11387810ec236dc08989471ac20b641c182dd031620dc5818c81098221ba16cc2271b6e35844a3811309fe069c139827b04ee09bc3c087610a0217bc2f28505116a22dc45c88bb160620e442b89091baa32046f78185031610d46ef84c1098a0b7c16c88c111861fbc3f68a6b0296371c39583570da21c844374505844e36dc6b08947022613fc0d3827304f609dc13787810ec2126c23384690a0a2434481890710122c0c42b8def031610d464082df1b8e13046f5886e8a0b089c24d87d108d2119c3e785010bde36dc6b08947022613fc0d3827304f609dc13787811bbe193c42088ed11d2202442b85049083044c3c0876119021304420886f9b3a2bb45158aef15d21ac468e48418aa2371c4ce8641132114161138def031610d440382df11aa154c3a586e710523682280c2270ec23f5447688e7117a241428044ff834e089c3b085e30a0a21040898fd511da239c45e8809120a062c32582dd09fd14160d382270ec6042c22185049083089c2f1886f0f022102437c75d088a25343db87d1163d141666983dd05ba1412398c84503510b8e3d58aed14562bbc337873084bb1f7c4f541ab94c2295430f89d2834f089c0d581a709f6111412e810b022603f43c082e310833684172861f13c61d7e32089e88a4319045634505911e200448488b70a03192c27fc7d1093513ee3b18ca709390b8e3c082e3199a0272171cac715aa16e4607425d844e06ac0d387830f021d8c6ac83df17ca2fd46b0888f111a20042208c7311d6242440188b71bde061421a8ddf0936119c23487d114d6192c417885f0bc6054c00382b905c61a8c6e38da10f521f2412e8b4d0613287c6e88aca84bb2b543898a2083571d8c031810f03162d141ef41a787020e0c1b88377044e1e040d3851d04ba1114221842d091e358479581ab0c5a13ec07e81130612386a27dc51d1e561e043b0876307be223c475852509f60c261848c890f8a3d343ef861f13d5))) (q (q (ReplayFast.packedGroup 6 0x39dc71987951a2e1ed42fa85e70a0e2e0c1148f1689cb2dbc2b381958b3216242c585d109ca18dc0ff81949fbb032c3274fb393be2782133c3c704cd3eb6221822108b212142418497017222cc45a80bb16c6212457c81c907ba0f8c0158769186a263c7b486310ff50d2621683af117a22444538349092d191632284969be318bc6f84c978efa196c64b4f1788823c5a124c1fd0492121a70bc2830526242a49fc4bd127d167e2af87671c2e167a7cdc7d71ed21ca42a44f898eca1f34346418f877e0f9c1f2818f1672097c77c4f678fbe3ea438687a50f4e1f2c3108cd29ec318446694f4f8e120e3c1a24c83878e33a4641840292b325646734d2995f22c0c6944f479f5227aa701c37712ca2d8c7014e9186ee3a4278fc3c7084610041b0c3611f5537ee2de89758b662b1a372c3170dc9117624a8497070208aa116c22d03b107963d083af085a339c22e81e504561184063849484cf099c78f435388820d4a382c49b03da193c1c089748d7b01546fd44098e0a1af2133c40904ce108a7a0c2211bfa125c21b8a2e9e0b3c147a08a0f088e27427a0cf290886273a79ac61103b53ca6220837709293c7e204842306c20b3278cc29912513c5e1bb849c9e0b125424b83770442273a77cc3bf1ef21ea46108ef3823e04bc6f04ee795b623f4224829914413b56094890e843f0e0453542118422087c3fd411590a60452768c64b03da17944554e7788d239da08ac11507b53ad63fd8a6b06e2126a1a4cc4719a2125413d83489d1b27c42228a0c819f085c325406b890a1ea405c806b019e3a346f04eaf8f521f12751c71f1a5d3a5e08e812912453a4624a88b3116a2d8c57c8c351659380e45e8ef31c053a360d881d89c0709dc1bb888711662cb41f1849501cf039c1d881191c0535ae1bb8d6a974f09dc5d34e8b8f2a11142f887b712ae22444a58b6307b60f8c07383b102321fc43fa881d14d618c46724349820e0d225d3cc47174e307a451c7a1075e10b423084111146227c42c8801116625741ed8e33092e36444298fac9caf22cc6fe4e279c4e395a4a6c78f0f1a1ac43f547d1844e1d742d185f116361f444a64e89879615bc0b187ef01f539fe3d28ea2983304e460c42c780360b1a739ce510cbe0f9c09a88fc9ccf049c09d8de09ca3000451e4e1b836203ea04bc09703c1232600a801f1c350b2628d82c889af135c4644e4f85822f2417a4e418a62188a342c29d0d0938e61208231017138de3c18a5e9c5f1e045764be785222f9a70dc01d123d384e00a801d003e23ba266c4cd0b1537b630f8f04849302b41244c9d8e06327203cc0791bd90d2610b83489bf701e405c4ded846e06726f5c7810f0629726f2c78314ad378e3c189b09bbb170c79841bf837e10426e2c2211b1d1a4e6348693192d36760af8d9d169935666b18d670b6637125fdcbfb136900066ac80010f022b92000c0011b43170c10a4d9d8ace3bfc75086930cb631a26c5cf7911d135666ac88a91acf1e0456b4d638f02271a6accef70b860006000887493ab041c4294437886e110c21689d49a9331cc0c24a6f95b610e45374d45802e003c00c89a7128e245a690ca83088a2b42686ca83085a29b2681c6110c42294a21bca63086e275a0fdc41705f20cf2068c1db03be07ec068824a99e3159c2d28fe68cb70f2c32d45e18ada1782670c015003a007c47e4cd3803a005400f8928994f1c5c64ecc01003a00544774c85802a0a82268c4d709a2319e28d801d003e12e262ac66d0efd134e30e84d2858f0b1c5c04c5180ae016c2cd4c4f80ae01642034c318c22250a607c37d1e25302e30d846a8da31b4428345838ef2160c342416782ce165a53ec4cb1d6e284a15eca7d057907a653e81e881ab29f406a4bc194fa2f02600ca7d1ff12ffe53e8ff68c1329f43044bf794fa401206eca7d01b92fd653e8ff497e729f46284bc994fa3c7a5e2ca7d1f352eee53e8eb4975b29f478b4ba594fa302a1c9ca7d07252e4e53e8ddc919f29f4467433794fa0cda00aca7d0029007653e801c8a2329f42884a4f94fa293a5a3ca7d179106d653e81b4803f29f400f4a9794fa2a5a5a2ca7d1a052d0653e8c0087ff29f41ff438f94fa0e3a579ca7d178927d653e8ce0925f29f462a423394fa08ca483ca7d17ed23a653e8bfe88fb29f423e40b994fa02e2439caed088a2a2a26ac71509a921ae8048a608fdf08142cc476397f22a3c2278a148d2b1c5434a44d3826e134c2c74695853a135626a868689f73cd44f6844513ad0b2653e8d23149e00546f042078226324a07bc0370b1d000600087831ac621ca000c78110d621cc2df820700020b0407b88730b5e044c43985a10ec21d745698adb0be2251c6188a8508723e7c6b04207800221cc35b8bd91a89000653e80f710e6168400087610eba280c5028a0d0b4e280408985f1186211142288439089e27dc4e689f513de0f1c7cf84791ef20b2478b88ce81ef21cc3d888e90d6e1e2c3ef8bd901ee3d3456c8f511e8e081c11384fa81ef21cc2d780f6840f0b0464e85950d6e0f1c7cc86950fdd03de53e887311d21adc65182c10f161f7c5ec8d450ec62b4c54280f7044e36dc46c8d6114420f1c7cc83971ef2081c05c48e990e600046b348d988820df45f9892a911719a42458d4290e71e0410a886b80022824420ced315ad) (ReplayFast.packedGroup 6 0x28f2818c7df1e361f1c3e286110df628e2815c883204f1904521488388ca1c8c3ed896512c2227442a824c8e3b01ac38e888315a93f7e3d4811d079e06c47378429062e0c3c7ef81d903b6026c308801c9e4728a43ef87c70f8a184437d8c5e910701ac38e88829547184473d4883974a1ea4232888303d2374441086210c2239ec010845f0d7e2a8a73dc3cf03623e9400e4aa3897639ec47d488388ca3e9c510471d8e0a1c743d488831f522b9c232845f1545380e0d9801495471904572488388ca3e9c512471d974a119438e81e91042008420488fb08bf117c68948218f523744308862101320a7461780148e3b11947d38a2908122084513894f08bf1c8c44b895f0fb5039e0358a5513a6170c701806b01ce335a1a4c7950be21edc4ab88bd1c6622443fd8aa31d15039e52b902b145a18c431783491d9e1f4c3d48fbb14be296c1c18ecf08ce2944526897b1106284479180e71276102452e86a50e3a1d3c3758af486932944526897b204e35843d08ba7069228444b28a5b0e262e9452f8dab19ea117c52e502794ae2944526897b08161ea47dd8a5f1e52409c508502f8c822972794c3831e522f8c2a286fd116a04641d8898f0e4e1c7c43c902990e2233418586e09c07170c0358cd714ae40ac51690291d9e1ea47dd8a5f14b60e0c767846708d22944526897b110610245088f2314ba110470180e70e461a946cb893b0f3a1e7c816caf50e9d40ae0958bb107da0f9c32086c50782387c52e8a5f1ac20a644c3842f142140a652b8a51149a25ec7d38e3114223584813c88314b540963d483170662340c3e44fbb8fbe3eec3e34cdf8ac6337a5d2c7df174938c63d087d906922592441c7130f5207a438287c9123a340c14e8099185d02a606580a91c62220c1c45023823e04bc47043d98886045c1ec8496a0433f6c6b0501f9766011c27a501d96c62c3480e4ced87561df467683f6a03b137c68a8ff78292144e1f983f705521da461a87d70c5a1c6c28941b79a2a2f74102877d036d1cb606286508813137c35786691a6e0da42044705823a3fda324c7d90fb61d9c3ce879f0e5a1c8c38282170c913bce1e087a91de60f9a80dcb0f08f540663d88ae11ea22e9635d8ba497d31abc3348be8a02f0ddc22384949d1f1e847478d61202b03f47ed4b1f88962c7a808c2211bfa126c6b0837707061ea450f8fa9159d40367828fa92001142610b8508963f2c7c68b4cf799ee1f5a805c04f00a20fca804c4451df540167ed8a669ffb255c45e8fdc9e2f10b477d40e7888222f44488f1707b60f8c11480e69fef0f3c0ac8e1a94db197c1f383ed07820f0c536890b0ffe0a6450f4f078f2a11142f88f068a8b11042a28f289fcf1e7443b4fdf83fa1222708c6211c21192611488251d4e34bc324851f0af13f761bb8ec49e6b06cc79a43698d3a1a6412f83689f6719ec3e24fad87822d6a7d5c7c71fc21f1430886fb13fd3e9e2208e909c83031c7ee4049813207840ec80490bae3902796cb0d16c63cb277cc29f05162382767c46508c2292270dc56f1c35333e1878faa80d7170c5e8806a85070efc03e8ccf026606641f48fa700ae0a0c7be84b90b15333e08f815703312f863638be09723132c36184f4816704b4667405980ae016405880b3189e33a42434b4393ca17fc7f589571a2d01ae03585c30f1e1afc56e406b8b861e3c3c68b430b8601ac5598cab0ae62e447678a8499570efc6554b918b8601ac3c687df15661e3c2b98d610d6a2e44767c78f02be3ff45ae824989d609240cd4b919722280a73ac431085e38825c8c46115ae2b644f18dab070608842188b908ae70efc7d98ef90f5239d400d8d4f04ca09842b944e58b86335a035c06b0b86355c3c7406b80d62c542728faf0fd51b9633786e49a5704b430f85890ad22b0454f44e580d6170c2728b7119ab1afc56a4c2b892e22cc45a8b6315f230d41ed4a9f825a2a7a272c15f0ace139475081211fce3b3a035c5c30f1e170c0358cd49693006c695406b8b8630ac2e1878f0d6a2d2456b878d0fbe3f7c0358a3d078e3de43d489e3158e2ac44c88a95022e17cc7d68f1e9fbf358451e842d130e2b62035ca3d0f523c7c22c806b01fa04a408e8be31ff22882035c3c71ef21ea44268f1f090602e411b878f0d4601ac0ce8ff71442017445b837704ee21a41734b498f1a1f7c3c7815f1cea3f7c7fe8d6101fa13ac3d084610336083c6c7900116923fc27fec15f17753fe61e387a903d23de46f0406b878e1ea40f4884d00c23de478f80b9046e01ac0ce4ff79442307c6b087a91e3e11647948a3c981718346054ff5877e057c73b8bbb195a047c09784ba9f670efc77c87a907ca006c009867104c23ecc2b9c77f0852177c2b94feb917a224408a4be3888209dc5f18f289f67057c5dd8cad09750d2623083489cff110c5688e7f12ae3b1a73fc891117a2ab44c68a91022908b62ba8e7f1f6616220dbc1b70849087e0d7822c822b110c1088103822a0ecc08142119c66084424b821f09393b3e0af8567192e3b3c2014fe9983e28827f3c7a9078e057c2b38ce91ef237841348b5a9fcb112c58f8ec69ceb0f1c0af8f79190633a4201801b00260b0c12f848501721af41f28e749fbf057c5dd8e77033201cc32d4e7782be06640cb80d315e52a7e30f8a9f0f9113960af84e496df)) (q (ReplayFast.packedGroup 6 0x10dc4f587a11df640dc4b287d6832b11942b382210886125c45988b5161a2be47368b05029203f40ca859a845b306c2b389cf13d2135c1168121026223c2116c56709ae33342c5822d13be0f3c4788041008e30ba26bc67116bd0c1e23286471a2622545868af911663c1418387df0e1a1e2475786bb1e82279a183c9eb13422a9455f811483ef07dc7678a5b0f52159c26b83071fb23334090880518aa2472183c7a90cd6276c5af8fbc83ef306c4e9844304420c1c52e8a790c5a07da53ccfa7185628441378c5d14b50c1e5268c1b13a6110c4bd8497116a2be408188711166227c5288feb12ca159c53c862d1a1e3a6448e824f16262d7c6b087a1075e2e9c20787d71ed20c1a5afc3cd16b52c4e3368a5a94f33e9c3ec87050f42297c6448d610fbe3aba53ac2211fc929b65ee84df1fed249e7ee8c1f14f1117e369845e81cf039c48acd5515091d7e3af801b1de5039e0738db2914717cc1108b8d0ece3a3a44ccb011d4e1f5a3a1c7db0fb21e7c58043a59cda30941af41ad9b2a126a0ccc56302a1059608383a481cf170c073819919ae05943168743158e228c44c878f035a3592451c465202222cc5868e6d1a26052468a8acc8e870594232822107b222640d6864d8f1e361c3c786b505b106b63168465037a0ac43698a4515b2343c0d6859d00b61d7c6b0901b1bf906b60de814900ae13c43af8b0d1cae35820b2c465035a40444598f2d02c906b60d688991146193410a8aea8c9b06b42f98465044205bc1c1849b116622d445b88bb161a2d8c5818869121230d43ed87d90c9a0fdc1fa85430e3e1d0c3b387a10f3e15442a781490552358481583c107ce0f9407e826f0afe0b9c258802711a6204c03348a388ca0ac479688830cce22cc5228d61202e0f04514878587ce2ee408f812f004106b62328221075a110c7498c2b05ae202a0ccc0e70b8601ac52a81990c5a18bc3188a571a1e335c4be8221037a06b4516878d0fbe297c1c1875f1ac210c4767849911662d8c6ad902e8ebf1ea41e08ef307ca0994130877f084610a42b681b9840606e22e9c723070618c424d85d3116615442a7891116c6231c3b28f9a835b17cc526897b0442110c08b8d8f1ad6358450887a91f52297c1c18e9317ca12741d883b304f622d43fb8849108a06b40e3419980d6170c66b8199145a1d7c22c8ecf0f520f041f3842307ca047c097826112391d7e3af821514b91d7e3af889914bd1d7e4be822107061c8c3ed8965117a126421884471ac228445dc8ef28e0b0e0c3918d7d093506662f98a51149a25ec1108443022e3fac6c78d6b121a25946b08a110c9a1ea47d48a5f070615447498be507620ecc7028c3481cf170c07381990e0a335c4f184650f1a1f7c4f586d30ebd1dc60978db88da71b4c3b8876918c51c160cc89e101ce11942e1870513a21e144f685f119ca25944ae88bd162e3f7468b89cf14ce0f041f383e5023e04bc14388f08f0b278c3c687df0f091c164f18465075a27842a289cf13ba27644b58e311ac21c144f687a91f521e164f588830ebd06660cc84e48ee31c8c352803f0da62d7c3c2471d8cd21404340867f053a0a2425c470588ca3c1a333c7a108f62d443ec424d879e2c4a0ccc0e708ca170c3d88199049a35843d0866712ca1f643eb862d158e1c1451d903718211c160958ea514da2c3c6764667876a119445e889d18c62b346a38acf1af228ec0958a6c849b06643d880e70b8601ac3d4871d0c5a2b1c1268f4d159e1f1c7f087c50c221bec4a1424d8a7228ec1d684650c8e2b342a28a1f03d2137c35a903d0b2d066607385c3033218b4333824d1ac21c143b88ad911331f7c3c64771876a11946878771161a22cc60f889902563a941f6878d07861f7c0108299145122665078a450fbe3ea4411ce1114e91dc66768c631d4a40d2382cd611c7e1c1410a8ad68e0b358423283830c5a343c4548705161a22cc24d820f148204ac75283ed033a0f0c7c6803909751c1671f862d08ca1cbc67681491d4a18b468a8a42849b199c0cc80e708ca1ea429c9031147a291412686d3204d093629c87a9206228f412690268da7225c4af889910aa0ac43528f89007d093652284650d12318c1268769122a257c7f84667833218c4317854101ce11940b783ad0e0a35843d08f1712ca1f5c81b882320161cbc23d8c7918c60aac3338771096a158c6c288a28ccf1b4c3198667124d208e21687a108ca0eb42a28895161a2be442c88b319a20a04208840f1c66041c13986d5104540de21687a108ca0eb42a28d7919ea25a438f88b304e609ec586889f096e402c3978411081e03a4006470588ca0eb42a287a9206e1c1456c8fa914411c163d48465075a15143829039207540f63bc8e58a0772b9c7d48a24a0732e9451481e91042008281bc465075a15140359037144207a47ef88fd10422b5281bc64708ca0eb42a2806b0e0a40dc320864715c940de2049033944e07a441088fa8c8f0e0c2328d130e461a9444b86468333039c23285c30e3a35841da87a10fb2259444e872f18c605248198f17206a04ac1f6865f07ce06641e180391b4223ea81aca431a8e2912819c4650f421f644b2889d08f60aa43978149076a318c45e83831af2126c1079033205740ac51e50338256065a815cc6514851c7607387a90e3a14e48188a452056) (ReplayFast.packedGroup 6 0x26a422089ad085a358406ec0dd13891c5e31087170f9129b65e889aa81bb1ea43d880dd1ba2208431086111cf6247a531c5ef1131277e36482f693132be47df4931804a044c032892f84e6371a490c0251faa19446e480c504e620323fcc1131b26089c7ea80cf0ece1fe247ac7dd031523063ce8b0d16c60fd43eb8729056d22162328887111e20045868b6318e622dc1fa818b09360d2c3ee82db100e3a9c44087d716020e220d6c227100222dc24d888f1212221c5b185e50bde168c3ec87db0f3a0d3c0d68d8c90ef1fc4407806883eb07d441782b382a60ecc15947f98a121f5a303c98f07b512d625a860711ea1fe43ce87d90fae18c4395842690670094418c251182920b63ce86739a5e20cc0a945438ede0ec41d98c81004e1fb446084c48a5718843088943128a1c0c1a044b58f3e18bc3ec4463896a12c45488c81136d117e027898d040e259a1afc6bf0d0e1a042678e18818f00bc4ad80e3018d09562658cc71312162a063c495092e253c063834b160d01ae03580b31da62b4a0f9c72312222d8c75c41958f8e06547f08f60832b1ec45708f511f7105462b48e9e80d701ac05985bd17a101e613e82750fe101ae035807901662b1c2d9878d0f1e1b1c3f5406b8a5602cc03c845f00d620c42328d990be2111443b411b91522ba2035c0b300d620b444140318be2345c4aa8909019e25444738e1d08ca1e544a58b630fae08dc4ab88bd161a402c62684e5069e046c40e876f07723304018857880d701e403580b306be117c232816f075a118c3ca85f102a2111468b82b309fe252c4a88955161a2d8c0ca86730a86239c484900b1cda08dc6608255023207ca231c07900d602cc1af8f0315d10d7e2d985a102de295c807888302a317c423283ad088a26441598ab1152a345c4a5895712aa2c345b188bd11222424736835f09ca118c582811902a1220e51e8bbf178e2eac47e48779a2e19164a5895716c622f43228ce480f301e44168ac680f301e4295c82d150901e622f8465016601ac29585a11e6201e411083d910633dcc5df8bab178e3dba03cc0790b2f3b4c4f140798b422e7c76985a109c201e2295c45f08ca02cc2958bbf17562f1c25d883111e2228c31688fd0b663e342ce859707ca015c7be483197562efc5e384bb02560fb42e1807d0d920a545d9452b88be1194059852b04420f647b9452b8b8620b44f180b3173e3cc4270806b00f301f43648cc309ee14ac03c855c905b3b4c059482b8cd61bfc340478984a20ada0d6c5e5014e18c40d6411b87ea046c1fb46d3885a1e841d68465161a227c5b18e6d082236443ec80e90b963612339c55f0ece13622a1c3ad166e08b2067c631019d142624d8651069e02a2159c10719bd05460f98151056634f20d6c7db046e34bc0d688850a121c8c24d8e41071106b62f787db046e34bc43b850903591396114849b019619420cccbbf1756242c70b8930823708dc08d857b0ece06643eb883106aa109a08dc23701c6054441688311056109c08d8355006233da0f9c7fd0fee1fc44188151014e02840f984770f3a34ba11bc5430a821f6a03cc23700f20474309445f80d63d7c05944378442111c24b40b38b8602cc66b413188822cb2073c465026102ce05980e715b905564f28e250cbe3c641f640e781662a1c502806b14b211942e180e71dee2b7c098c6d31105039e3d88ae11ea22dea059c4e501662a1407380b300d6292c2e18567086e11bc5318155024204c4490891682ab159c666860d0c3611ac3398e99122e055431b8d0e886f02cc4fb806b0b86039c3238a311836159c525878901fa04840988917125e298c21b87a109b2221c1f18a8904de09dc3368a150e26117a497c56712432d7c3368a888f1302cc2e180e70ace162c2658a8888bf1ef43408a8b0d76117c54644d9961a2d8c26c895a8ce719cc5af45838efa15ac77c83e88a67252c3db44d39fb63b3a059c5c30166335a0fbcbf50efa1dd42b4856b097a108c2698317002906565548795096d02ce03580b313e6039c2e18a031836191c4e6819513e102ce0fb80e700d602cc2998d611d9e295c2c18a3d02662fac1f68b670dcb0a6447e45838b062b5c35a8b708b070ed46318b0d11663fa2299ca3d02663f6a059c1f701ce170c03589df016614cc6b0842d0f42119477d896513c61f5c110903710162b641588d4715ad14ce6b0842d0f420eb423285451df625943eb8a21206e34aa059c0b30f520eb4232816f0a66278c11084430b22202c77d88b3116a01441588965161a2be47368b0507b6038c07e826f0b061624306861b0f121b943898c9c8f1318c40a88a95124220b2372c7db0e3633843728ad68b071ea43be85690ad606e418b892f0b061f246e88ca68b0715a430d87c30b06384a0dcc423037210a2299c3ad08ca14ca059c3ad08ca02cc299c545144102ce6f687a90c3e1f2429980b30ad21e24381851a93bf07dc0358a56900b3ea452f478981662a7c5fa8fdf0ad212f438b8703002907de07385c303ee191e2b38c510266162c1f68b6707ce011c1e184b883ef039c2e18c1b0ace01ac0fb8a2d08ca0c1c4598b0d16c6135c5368a42860f27441838f4089af2c347968ceb09e10c1e3d489d10442403424d422d88ca35da0fbc06b0b86039c0fb83ad08ca306c2a28307032a27a41168d471ac2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c16b800506ad0b5e0278b8512f5001611385a3022600145268dd5075a2e140a788e311da2c3445e889110120fd4756849b1642062c16b880c86af08dc11385a30e86110411385a302262be4581809707a60c641ab8b85029a053c3c4c789116622dc586883907ea062c128802510ed1e262d181131b2608dc1138ead14c61e221abc5a302261ea4113887b116e22e445d88391212324c0c5811590ca00942d18113022a20cc129825106ea1c9c1ab487b86321ea43c488658bc6374452d4789844e3ab411b85a302261fe42bd8581121a1d9c01988090fb2062c318880c863308dc1c1827b0296051c5878b9c8453003c1138db71ac21ea409885a3022601ac1f783190f1208a44b2895d12c622f44048b0312123ab424d8c930316118c1b7838300ba09b413788330bc637444ef8a069067089c2d18ddf019e24823c4c3c70176362a114c23707de089c2d18113045200246ea88ed11ce22f440489051d5a126c6498d950c623eda114c237044e168c1148743916a240c6f885cf8b9e167e2f7854f0ca108a657c8b0304510c6622f8839116e264424d83831da625ba114c5a3022608dc1138db71ac20f1c1f7813103d21ea404b826f029608a402c88e9012a0e5c5988c2f0dce1c4c18586750efe157c7ea85250dd62102185c6b705820bba114c5a302261ea411485e31ba2281a114c57b0abe1d9c3bf803f141219a4503414b8b46044c6c98237044e0e0c13d8273028e22dc45c88bb1072215c4848c930316045416f85e30bde20a437386d30e96052c11441318882089c6db8d610f523c8c2208a1b142e089c6db8d610b46044c098831914220eb45c2830b15f2167c1ef8965117a202444e8ead0936062c1fa80c310650c2e11385a3116a20dc47a830a8b3f044c2d18227170a05241d68a21029e286c4b98a1715f22c0c1ef8d930b3e178c2f788290dce1b4c05183870aa2126c75888b30e461c7c5868d2f07ea21943c446d39602226436987428b3f168c2bd87670b3e00fc26f8a26863327bc39e8973142e089c6db8d610f52168c08983c7109a01647cc80b901760c2c581826d04de0e9c513831912ca22f4404849b03160dbc02e82f70d823d2218cca1b12e6285c11385a30632178c2f788290dce1baa1d3c6b705820e9a375c7231d521f6c369c3750c7e3ac22e7cead093622643188d94863315ec3b38a21007e1f5c5458a268617286c4b98a17116a240c4ae8ead093637c46ca8631113202a44b6426d844e168c0898af9160626241ef80970bde259440482178a86062a098c441143625cc50b82271b6e35842d181130706051c45988b5116e22e445d8b0d16c62be4581883910ae2424649818b086a018c04b83d3197a09cc16f8131173a2842098c5a307de04542f1882909161b9c388874b143a1c8c00890330c82288208ac0cf1b9215ea04bcd9307be32dc3b48c350bde1f5c00cc6311601003e0358a79001e11944d884611ac20f1c3d4845912ce26dc4dd8425033e0064691809713521b7c11085f3038e27044258849100222d408a830a812f1ea438b81b3119100662308d610f5211944d883c708b210940cf89ad003226a436f82210be6071c6b58849135622d424e8b0b1e6d00664d6845908ca26c42308d61078e1ea421187b1109a085c73789c9003226ac7cc826d08060c7c0b486e30efe164c78189c480331ea423289b1078e116421281b31cde21340de819f08460be44b389b713760f4409880230232050c48f8d6b00320c7418c820f057a232404b80b8826309dc1be80dd180a22cc45a85cf10f22be419386e107b61bac70540dd84ee0df4233846914d6263c098888d10f60c94370808a801f003c53c806b01ba26cc41589a90da627243ef8fa90e1a1f2c31089bc90571b7c6e246d3837a1b4c137882b138a1c4c36086811d8619ac3108611119120ae13789ab138a261c38987bd138d1b4e3d08c4719ea270444389ab16c61b4c54f89b081bb003c53c806b12ce26dc4dd87a91f52272406e89a90dbe08842f98591116622d45b1884915f22c0c0e483e307ba00ac3b4876f07620ecc61a87d70afe1ff4317871f0a4e234a06ec06b01ba003e0358a79135a20ac0078a6d13652a7e01f87d7138e2a2e38d859494db2e9c4d58a6d16162722536c7a106fa2bc465a88b3138e2d8c3eb89c10da61c6c2ca89b0801f01ac53c89ad001e26a4415c6df17c61bee4e0830b9da626aa007c7a9081626b410b89c9001e1684185827714d90c2e57888b515f222cc5b18967136e26ec1ed8769186a00fc31789c71e523cc44d5400f935a1ea410b89c915e222d457c837d12ce26dc4dd800f1a520f741f183b107662e5413e82298ffa3a8a10bc7df1e361f1c3e286110df5003e4d687b101fa085c1378277135627145d286c1139209b400786210c2220ac46440918cd61a02007c7a90f92122c38888c90366004479a81df123e0104048800f0d061dec4834217823203f43d48967136e26ec185820f042e08a479a887113921f7c3e28f1b0df71bec464487186fa2bc445a8af907b6263c5eb8b9486171ea42058967136e125c61588b3116a22ec3178b6310f22be4581890907b61da43b783b1131e1f5c4388a8b0f8e1f243ef86e713920df438f872706160c9a545c9b71376178c31086110ca215e4464851f0d96233253cc06b0886) (ReplayFast.packedGroup 6 0x7a403780d312520b5c73d4097932e1ea44748095078e1c5c0f480970bc61f246e8870319a60b5c2b680db0efe19d471e86b509ed025e4cb87a911d202541e3871703d2025c1ef826f185e334c30881b305ae15b46e88ee101b61dfc2bf8675098224d204bc7690ede00fc2bf8adf098238f435a84f4804b2c0c57c80050882288c221842d1ac21ea403589c302262a6455a826d14b20eb4590809712ca22f4404889d1cda0fd40a68251004a088c0fa899515322ad42c08033173a04c2012cead0936062c1c380251829025e0898af916422c0c4f287a90e2e265c4ca8ab5012e2e14736820f0446084c44d8c73030e0bdc2f187c90e06334c0d982d706330264199894885ef0094089857b0ece1f5c39389311019025e08989e50f521c5c0a48ad303ea2c0c3d481e90af6025c3b380990fb224a431683cf1cf6386c3088f2484db00142208a23088627942168d610f521c5c03589c30226265c474809504da259445e82b3041e0b5c6698703185e20a413785e313110b5e3088fc285671cf424d836f1ffe2b741488fa084db1104511844313ca265c2168d610f5223a404a87170226025c0fac5e30147374456e4097960626242bd826f0abe1d9c61787d919a618b41b5400f905e0aca002c005001e089c2d1811300d6025c4b2895d11222024581845f1926062c23181491606168c08980a31a5224ac2f785428147089c23284591b6e3584221844104d9025e002846908ca116400782271b6e35843d485a3022601ac051809705ae097469488b5106e240c24e845f03ea324a12ec5e30be609743e342d78f52168c08982d7106e324c0a48c6d06ad0b5e3d4811315f234a449585e307561f2421286dd036629fa04bc0a3000a11a42328459001e089c6db8d610b46044c035809705ae22d441b8903180a117c6498ddf14d6052441782f7056717cc15942d78f52168c0898af9160634a44958c5908c6364c2f185f30bde0eac3b4876d0ede1f244b589dd0846320437382f90066263c0a5c2d71199025e051800508ce11a42328459001e089c6db8d610f52168c0898e6f012e22d441b89031e2630146078c930316377c1c18149029607a40b4891d0046203204bc0a3001e089c2d1811300d62be45818d29012e24ac23185ef181e22dc41c845f042d028e002846508b2003c1138db71ac21ea4221844101460c647a389ce86331ea418c83579f76297a18cc7a9078e05a42128a2903661f7c78d8fb91439028e00284410886119422c800f044e36dc6b08113014620dc649814904db09b417bcc6d13a509b622c87a91cde1194136814b98da2842051c005091e1104221846708d2119422c800f044e36dc6b087a90b46044c0358b0308c6025c4e983c7014615440a5883b1072215c48286510c9e178c3e9874d0f91052e7078c928147089c6db8d610f520f1c21289dd12d62c0c2d181130296028c4e682c988063b4c07a4097800a119422c800f044e36dc6b0809712f605a44b94097801e089c6db8d61000a11643d48e6f00d6168c581846308ca044c04b80a50176154416481e90e2e05a448e802301320bdc1378c2f1a06294c0d9842503ba1df412581ff13f50bde5818d9315f21ea44c483df0bc617bc1d587690eda263c3e48423119a1b9c17c82d78e3e1b5a164cb030f52044c50883c708460b2411385a30af619442af890d0efe20243718c93074224e2164c5e30f921b7413fc3a10801025e1138db71ac211643d48e6f08ce11a4232809704db07a40b4891d10423ed20b4c7a90e2e07a41e38d23084a06cc164414b9606364c57c87a913120f7c2f185ef07561da43b687c91602108c6e186e705f21b5c5c14097844e36dc6b087a91cde2c0c2d181131436284441283c70846213417c8097014627bc2018ed302d1028e2d1811304f624ba04bcb031b262be44c483df0bc617bc69787690eda1f2458086e70dad0016007806b000a017e11385a30226125c75d88b3116a22dc3b4876f075a0ec41d98b6315f22c0c41c87d919023164231845f192618c40198c44800b003c1138db71ac21ea42d1811308861104002896b13b2273c7d489eb00be25944ae88bd1012126c1c3826d04de126c1c189cd031601741b782f70d82279a02fc2271b6e35843d489cf1f5227ac4ec89dd12d6168c02f88b51206126c6f883870b9d017e1138db71ac21ea44e78fa913d627644ee896b0b46044c57c8b031b26025c4e983ad170a0534590814b01460e1c2a8849b116622dc45d8b0d107224241fa818b086a1944128805f0bde1fd43f888cd10ba23020a5c1130b46089c5c2814f029a0eb418c878882631fb442d827e812f27ac11385a30226025c1c3849b116e20e421a8114812f0fbc2d1811316062be44f589d912d6089c6db8d61012e052c08ac59713990016220800f044e36dc6b087a90262001408a903a84532bdc1c441158f521c5c81c8aa31ba1001600782271b6e358409885a3022601ac11482d7000a25944ae896312c222f4404889d16062424756849b1926062c2318ddf018609b41e98025022a20c41fa4115844e168c089818b19261ea408a4005801e044c2d18227045236dc6b0813100d608dc00283870aa2126c45a88b7117222ec581883910ae24242318d93086a19442f185ef10521b9c75887510e461c7c46688c50d51001611b81130b46)) (q (ReplayFast.packedGroup 6 0x1ac00289e1006620ac6b0403393c22b244df82270f5200cc22c846514aa0f1c212819f00c20c8c042844302162d5445a8849038e178c18440618f520f1c212819f0846110c0858227143e303c6b588b51402212456581c71f320aec2f1848b063d00ce4f084430216089c2c888b515f20f8c01980611402028c4f08591116a2be44598b63088602dc03783dc80c32ab4548898d00c22b34069c0db0e0900ce4f08591116a2be4221810b044e287c7a58d6b140200cc051cb0514a900ce4f08591116a2be422180b707ba2b343918b94800b000c002803308b211942308a5502d23582019c005037a000c564806b137e089c0198d611a1a1e8467388b316c636ac3eb8ac7159a1c6c0518a0110c2165452a40a39592089c67388b316c636ac5668cf500c309bc5f8403380062b1c0358003159200143d4803300c2295438b89bf01460dbc3d4832315960c2438982910c22251419f40a39592089c24d8e95116605245868b630d920e942d78acd0e461f6c3168acb0b321de45f3406194aa0eb44df822714020e0c74082e4806700143d4871700060f1c030884d173602540198a01072e14ac3e48703128606cc16b842901a60cc44ef4033800a000c3d483c7109a01845cd80950e2e01ac4df80a31a8200cc06e87a9064609bc6178c31061103761c18ac900d626fc0a388b515f222cc5b183df0ed200fc17240a387062b240a388b710721ea41e3884d00c22e6c05d81bd044e2ab4548898d0f62028c5638033030a05242d781b7159a036e35285d2806703f401940a3917624244598b6303da12d4325403383d216bc744890b10422b2a002c00300d626fc50f8f4b000a1164232846108d2119c52a8d61078e1ea44268425084606cc019808585922802019c2f908822b2460788b510f206f41138aad131a09dc6b583530dc20c9408786e7011620a405d862117360c6c4a1400580d6000c4df8a1f08822b2460788b316c63d2c0de8227000a35843d08cb50fae2b1c38d808514aa00cc16a8860810b2b1c5668595174e2802002c06b000626fc50f84411592303c45a8af911662c347a5800514aa39b45828175137e110460788b3161a39b40b982271a96053c0a683ad158e202c45d88b515f22d8c5568a91131a0a0413a87f50fee0e94566803f056a1d943ce879f182a209c57a8085103500ce52a83ad14022f8c7408acd08121d52002c7a9081601ac00189bf15920f1c426800514023e645cd80bb1a6a287c2208c0f11662d8c7a582271a9600cc6378ebb058201be3b4803f159900ce50f8441181e22d457c88b316c6089c5568a91131a03fc01983d5186a18c4438403396c6287c2208f4b0e7a2ab4548898d07b609bc13a83a70fea1fdc5668723007e1d943cf88270de6153c7584005943e11045648c0f116a2be443c8f4b155a2a444c682770dfa1c7c39385451d223bbc1d8862f2051000e00280030f6200ae7a88ae10d8a3daa012c7b11ea21ea40ca400380d600144e1899707a21cf4012845908ca118452c8d61078e1ea42128423033e0be4019800302d205044f28c3b005616846a08e8917a23ffc7f1826f15ba1c4c1af402b8226265454c8ab5005620dc70781848057044c4248af91a52070c4958c590bc617ac2fe802b0ed21db41d883b30f921fd4373814a800711642328a5908c2358401987a9078e10940cf846708d2044c511837d0006279461d8fe311b2127413a827d076622d454d88490106070a001ca2306fa11642328a5908c2358401987a9078e108c17c84670226265454c8ab5037a01bc2d08bd1140a09dc6b583e3044605fc4468a6b01ba200c42f800318fe0b8435282b880df11846b087a908b2119452c83c7084a06cc51180330846044c4ca8a99156a01bc45a849d044629ac04b888f11d609fc3d484230dba1b8c414877f0bc63f2a04bc92b1f8a3162037c1131a52178c3e48add0dfe1c446694033888611044f281691445009603580051386265455a802500de00cc5388dcb0c721e841d788870446084c44f8b63082236b43ec85cb104a23fc26e406f93ca30ec1ec849714b222cc45a8b6315f224ac62c876904de00fc56f80b7140a09dc5118c5d15b900ce08980330b4201bc51180a3100222dc24b809702ee286452c40a38f521c5c62c826f014618447eb8adc80df2f8c5e88a04806706f43d487b101b6288c38b806f037a044c4ca8a990f622be45818d29125631643b783b1076609bc6408525014600cc2e287f511e6181206dc11306fa2bc445988b516c62be4581892b0ede30d46e68b94804b01ac00289c3088611042168a231ac20094037c8b5112a01ba04bc5a10f521c5c0f4873d132e23a45e88095026101be4f287a90e2e265c0378a59075a025c107822301b618440d982d706321f2206dc7a903d2265c54c8ab519a639ec06d8517140a008c5ce40978f521cf424d8fff012e036e3d481e9132e334c73d80a3051e145a037c9e50f521c5c0f4899711d2025406d82b2804b00142208a23088627942168d610f521c5c03589c302262be458180251a8201bc52c8b2104de025c051c7a903d2265c6698e7b185e026428b40978c22028a037c5a10882288c22189e5085a35843d4871703d21cf4089899711d20254037809712ca22f45e881319ffe126c06dc20f05ae334c73d8add1042145a037c0950f52) (ReplayFast.packedGroup 6 0x1aec38486810ee6010202fc9e5187601262ff8b1e808323a41ce8b30801f11143ca888710022d8c45b89510fae125c7198e290752345c109881d0a521b342f488aa800f000c002803300d6251c1138d4515de36dc6b0804100be11642328a61078e001c50686c71f320aec2018149040e20dc41c8af9116e2b6c62c849d1a5a058c137836f01723e2c491400788d211944a38ac3134a168c089800713da17cc69488b5106e08440078206800f251c08982271ad6001c51540418006001401982271b6e35844a38aef1a8a0f4422084fb0ec6010422c846514c20f1c69180071d1a1b1c1cc80791f323ddc2008e7105823cac39d870f0aae1d62003c459044e36dc6b0894708ca298469183c715de001c1378ae90a021aec34087731ce2109426a8e02800f251c2328a61044e36dc6b08aef0b46044c00380bb086a23a441b8f2b15f22c0c4c4870f01360f7c2f1876f1902130429d4007928e1194233846908b2089c6db8d61158626942d18a6b105e001c57789a51552044c3b7898f15d2140401180630d7639c40c58773106e3dc433f4007844e168c08980068083000c27d80050066089c6db8d610ec607a4220894715de2b0c4d28aa91a8a168c08983d100d6010474686c70732012413783d300c221ac0a0806d1ff601bc1148347069e0d2c4a788951136225c5818c731212257c0c587f90fae01742f1876705e2320416984c10d1221ba037c1130b46089c4a38aef0d8e0e64137806d170a052456d87dd031620d441c8b0d120a0fd472082a90c5a0bc457485010d021de4665406d916622dc586883907ea062c154805d05e1018627d876300f201ec5f04049928e2bbc36382271b6e35840f48ac3134a2aa42d1811300de298403c8f770176248c070804900da029c4a38aa9134a2b0c03785a302260f447fd834f00c20f7c443888f16c631cc47589090fae081c41687f880c3089c2d181130ed21dbc3eb896512ba2024581818b0a4a150a024c9471552269456185a302260124318806107be223c63988eb121206b4067406f82262c844438b6300dd01e60f488e91f323cac05c8d89182e0a3c0b089228093251c56189a502260f443fd8807105e22041c48ffb116a22dc57c883916420f7c10383b302a50106220894715de2b0c4d28aa9044e168c08983d100f2010405383711ff622cc45a88b7161a2d8c5818839040e062c03186c5009209bc1e98273173a37245748d1f190101265818d9315f226241ef85ef0ed2263c3eb872b1199010608985a3044e36dc6b0894715de01040f18631071e0504530804904de2ba428086bb16621a043b988e88093044c05180488283053c5c240a3916622d45b18af9186a0f7a024c9471586269455482270b46044c0248061844e168c0898769186a2e344b2895d0bde2024581821680930f7c443888f16c623ac48487d90fb6364c32481ed1fcd01061e881130b4601e41138db71ac207a44a38aef1586269455487fb00c209bc4298ae90a02038435d8d1d0d02248c022803b00821dcc3bd8049126e3d3a030c3d10226168c03c894715862aa41138061075a2c84443888f161a31cc5ce808580c6062a03cc381086a2c247fd4061928e269455482270b46044c030806d916a22dc57c8b03131220e41ef85ef042d01864a38a6107a23fec1b7806115d2089c6db8d61128e2bbc35d806d15da1c743348e6f0c563caa036c947134a2b0c3fd882f044e168c089806d000f0f7c4478c7311d6081c0c580631b8e001c0a9406d934a2aa41138769131e008c0318e7103163cac41a851d16c63e6c61a4061928e089c6db8d6115de121424180b900c22bb41718ae915de1ac42418485017202541e387090e3a19a45f6841b068210743bf857101e62b1429881de80c3251c1138db71ac21a2457480950d761c241a083170e76156c3ac403380d6270c4e58bfb139200cc22c846508d2119c4d880610d8e016403684611ac101b615d89c112ce26dc4dd83c71f32100c696816301720e4c48f80bb00da2cec74540618be2345c4ab88bd12ce26dc4dd89ab1dea0182019c5f11a2e2554484895111ce255c45e894b16c61e544b389b7137633943eb863100660b54322849502ca13941a78e8b103a201c4408079071100ce2f88d1712962d8c672863112aa24244ab88bd12ce26dc4dd89ab1c6619142728060800b000c002846908ce00cc042873d0fd62b8c0518445132a2a6455a873d140a3ffc057827304f604c41d48957117a22447148eec8263111408986ef0dd2037445a8e291dda2e0c40085e912a2345a06ecaf9185a0f742f48e0a815f11143ca811318b22f94400822312a2345c7118ee31e1500ce002800308d2119c01980858e7a1fac03589bb136e259c4e189cb17f617c468b8957117a02144d58c0500c3018474540859dd22712030c27b06910016001806100d6001439e87eb15c6021450280a39dd22b72042c4451e5e139c45a8add0e462be458b8adf18b206ac1d4406180d6000c03040338e7a1fac019406f8226089c2d18b85029e0eb4447880111d6242445b8d930ff217bc44240618e7a1fac0028033928e02ba002c9bb136e259c4e189cb17f61e542f889c11a2e252c4ab8b0d16c622f444887d70fb200fc797871b0c62271c4d5859513622c14063828080071ec400180051e9a236a002c0031592))) (q (q (ReplayFast.packedGroup 6 0x20320b0cc211a9e010c80a82270b46377c325862d009e385402889ef0536281a028c40b0f620dc41c18427115a11540de813f003603b40798ce919063eb463e86971f0a2b62027c5a30ca237c445988b5116e2d8c581883902c10136027804d00a2224a0f6c2270c62033c0a78b8d12021da457d41df93e606b61c18186818b0f0411385a3093622cc45a88b711762d8c58188391212033c32881ad018a2c940c541c385ce0b8415882ab1e1a246c35341ad8b4619446f883c1164a05862d18def046e160465d8de9096205820d5c18702fe06564f78fa91415061e4028a1082e70ab4170817307e50606508902513a505fe1dc8b9c82ef1ea41e084230f920be455d4175888e127458e81c682cb1f1c3d48546811b20244278109011a07120b0c00501b505060a08df50451052e06785090fae05063d0879d0f3e115445788d281d7377c32787d90aa61e7476888d681b7154c46b88d51156201c3ce8e2c814f000c05380d19ee627c2007c027001d029e01a8003147e029c4e885f3081a01e422c846508c228b46b087a9148228fc11382d50be640040868a3d0d7e291416a8a3f0b4616bc3208a4304ce1a940a48c99030a017441b8839160624146a84079800601e451f40a7806a000c51f806d014e178c068845908ca11845168d610f5220a41e384250366299452040d18bc629141138a37146625dc0698a431c860336809888b1481029e0018a3f006a01b403c845908ca11845168d61078e1ea47378425084606cc52080a392f21afc53287c906be18841308a39121e1b8c6a94079948a0b5480082270b4628dc5198977028e22cc45a88bb16c62c0c4848df10ca2192c2a6854f0aa2036c0028a3d1486390c3b385af09be34042bc406d8fbe208c818403580d600d420689c8806b01ac00189af006a116423289b1077e2d7420083e707ca03b412f8043123d00d6035803514f63502030c0e7138d00d603586fb006a01ac4e2806b000626bc03082d50e7a353c4d880e7138e34dc4e0406180d6270c4b389b713760a2c6f389a90442228c06d804191f2270201ac06b138a000c03589af006a2e644d54035800601ac4d780351a9e0fac4d8877b078a0f0c073891f138e1ab46384035853e0a2c5c5891e8067018c01a40198d7e1a02001c0031229003e2d18651031603146f4855300d2204c46e4007829a1ff2002c7d700321f62001c06b000600144df8ac9131a2a445568d2115a2089c3ca800708b21194230846908ce29546b083c7001e2b3c019826f008228047cc8059080605240308a1f04ea09f45658f030b4201b45358eed0fea223c07f8d4880db35841e3840301760dec1ff8b7702c21b9c1af4061878e100c0a48be100ba01844f0810b1d8e20f40c04061878e348c6c488cb12850106137846514aa11846b0845905aa39fc13b89e11596287c35d87090d561a043b9804100ae099a019c9bf15920f446908ad1000e119452a84611ac20f1c233846908b22ab4548898d006628047cc840300c2200445b89511e263b1c1d48d1706de278437385e30bea179c03c8a1f00da13a404bc0ed028501e63cb839e80db2ab44c68229017603440d783fe80c3119452a846108b226fc5568a91131a3ec453580bb07fe34b4563403388d211945688795044e2ab4548898d1cfe00cc443888f10022d8c63988b712a23bd41d48d1716de29ac2f386cf0d9a20bc3ea863d00c206140a980eb076624f2030c10f01fe263c2b2893c80671e541138fb107c62064535810f1c520e0403288b3116a22e45bb8b63162e345c77e85f50f2e1b3404787d50c7e0332007c005000601ac4df8ac91a422b443ca8aad1522263439e87eb001e00cc1c1827b1e262ddc45a86e915f22c5c77e8eeb10a5003e3ca8aad152226340078383006728047748aca801f3c4c5bb88b50dd22be458b8fb11df9001e3ca8aad1522263470a8edf116622d43178b6315f22c5c3eb83a91a2e1b3429488d3119a3ec413780070a0e09d413e87fd131e03fc75d40078dce1e5401f8acd0f7a2b2a002c003000a00cc0898007156a2a644ca8ae315c21114007845908ca1184234846714b235841e3806d04de01e450284030292025c511827504fa2b7478185a119ba17ec0518837030a088c0308eec81472c5c3cb80dc812f0f1c2018149088a044c5f0805d012e279461d85ff030230b441b4097878e348c6c488cb19a501e61378445132e265454c8ab504ee2b7451186bb0e121a043b98041168501b62328a5908c235841e38459088a044c62c888f18e601841118be50186383c0c04061888a20044a88d170bd20ea4294888716c6119c2348795132a2ad44128e2b11fe1b3426e87d4801f11143ca8ae1132e265454c8ab50226017c0078a050d8e01846e58c59160a35841378a5900da288c1cc830b15be01bc24b84950446084c1148f6912ba2c5c1d486e700823b0456e406f888a1e5445988b516c62c5c61687d7075217a42fd87290a0d01b6222811300c224ac1d88c590f2a265454c8ab5012e09f456e8f030b4233742f485fb119a1e5c4a5895716c622f44048ce50fae125c24a8dcf069e088c7764061888a1e54443880116c622dc4a887d7092e12541d48d17069e088c10985290d9a17a4715400f80be11144cb899515322ad40898be3001e288c6e58c59160a35841378a5915ba) (ReplayFast.packedGroup 6 0x126c756838312de27cc4f789f913fa0ed46de814f029a2fac0028a0302922e0c21387fb12ca211445381a9082e0c143fa802311c20f142b780fb0b5e1fba06dc5e31ac205943d483c10fbe1f2406d80cf84ba28a406781e907d6391c070c1350041036e2f18d610f521f2437383c10be6089c2d1819501b6126c45988b716c620e46f78185040e03840a482370bca17bc2f98227042e053c07386d315422a5412cc5af036d085e1e08a1113a625f40f48123026a3782103c2270b46036c24d88b7107237bc4598b63161a081a06dcd61078217cc06d838301c3085c5df8e6b01c20f9210bc9cd13de07a4091813511c106561e08c211a9e052c0218e4d032a0e0c24d88b7107206140a4840504be3d620cac9cd13de048c7fc40c380d6000c01a80a7004e17942f785f3044e168c07e8111020230841088195093622cc45b8b0d113e2d8c41c82371bde081c3d08d911be61f5c00281ab0185081e11b8c210bca17bc2f985e3044e35840b287a907821f7c3e483eb0dce033c0ef821707ee053c10386d2842f1da40028207942e14bc54e41df9422274c5f5833b05323e0c48e419581fa08446108577022217942f785e301b606540d6cd7f03571ddc1f341958f420dd41c189fd12de27cc4fc83b5000a25944ae889d10a21cbc1fa82591829036e10885f30bc635840b287a907821f7c3e483eb019e0e0c4e689ef03d20cec14c8f8311c1033e3d4825d14520cc457e8ac0804f089c2d1802701b6061c3ee80cf09c9061e45b88bb10722424396818a81b7168c1138033013e03f40868c210422012c0328381093622d445b8b0310d202a470e81c28153077c0c3404b939a27bc50587df1f521c343e587a70f4a18844ff4033870e15445ba849a804f00cc6b082270b4602a4604802712e601344b5897b18422ee432f81350095009e0198d61044e02a4604849b0b461e845c686310a82081c06d8901121a240c5868b6310122c0c3eb818b030a16041a7802709621fec408882f032a06ac11480bf035a077e3d387a518be07d20d5c027070601a20cac3ef1fa6054a06dc033040e358411380a91812168c3d08b8d0c5a036c0a58f551b7a05240b0cbbf0b2e3d5c32f84bb11fa16bc2ce414b84222efc6a78e6901c3010c72540db8b46089c3288033040e3584054849b0f422e3431885410f62036c070814b13e608a41a7834b0fae2d4423d414b844e02a4604849b0b461e845c686310c5e15041b88825084e237442281950eee1e9c3d28c5f03ea0ed46de814d035205840a581aa82c305841f241ab8b46089c3d08b8d035613f42a941958c621504113849b06e2109c4228c090c5e168c0ef83b51b7a05340d481950297018c0c58835161a227c5b18dda81c33024113849b1c2a168c3d08b8d0c5e15041c1859f13e627e40a58dbd12ca25740a688091606085c0c580270b01036e11380a91812126c70a85a30f422e34318862f0a820fbc6da80591cea0e0c75a882f04da1e9c3d28c5f01c2054c6498835106e2d8c58185811bd212c406d40e19842353c02180e1027e03142068dd8818b0a8c51482bd018909b66a78c21077e09b400d825f050e09945c0840514521dfc3ef85930f1909b602182a31bc23ea4133c12313d5081e6b082270152302424d85a30f422e34318862f0a8203f4088810118420844133890112062c3444f8b6316061f5c1a78207084e0e0c42289f3154e06a41da847b04ae105a133c5a3044e03f4610810102223584054849b06de302470a87a1171a18c42a087b1042e06543bb87a70f4a0fac62f816103ea099c11489cd13de27fc1a38f9c84cf0ed408081110b46089c3d08b8d0c6218bc2a08371084e21140d481ab0016140c70e85f7114e23b20d5c3b50c6215043d080bf112a225c42c895f125a3e6c28e8e12832b065413382270936077c1b78c090c6218bc2a08371084e207442281a90355099e50b8fa9154906ae1da85410f4206ac44a8859082e0be481d8c89174a058419f8a28842f194424d87a1171a18c4317854106ea0e0c2cf87450e8e209455389f90296234c332895d060a1b5a054c5a30f422e34318862f0a8222cc45a88b711762c3444f8b63160620e448487d71bde013c07e810d02220404054820704232efc1f683e705260a341e288b0840f308406187a70f4a387462f81f5017e273450589ff0fbe3e4a0fac9d314be340c062c7df0f95030e3d08187076a11ec1aa881d0356002c28185f681531e845c6862f0b3e38740024033844e168c062901500a202a401980cb01863312067ce07031502a63d489731cd63ea44b783831341014631880cf171a240c5818cba8067031480a83c10f5201441f38033177e39ac1f28043116203bc0798d6d08523cec7d64033844e168c0ef8033120224344818b0d16c6202458182370316160465d84b103e900ce11385a31bbe37c4328803313de27e47d48a0b06ea02a44b2895d10122c0c0c58f150b0107d601387d7069e1fec40e881102fe01a2019c5a306e20e0c412881d11ba154c27e8de90a3e148c47188ed00662c340d54161974a0a6c5144051818a0f043d48c211a9e01640218051177e3acc6f080ed01de03cc67484291f5a1b8c1d040519842353c0219015044e168c0b08901121a240c5b188bd10122c0c11b8e150316160465d8027171a1f5c3168051069e)) (q (ReplayFast.packedGroup 6 0x2b72005cbb902a900262f9810d08c2089c2d1800b1935001601a82270b46029c002800908b211942308d611ada067c008810d0be6111c0ba81c706fa0ddc42588491072239c481818b001e1602019cc2101de009a008c3c10f52108c6b68fdb01de009c724826107c9002611385a3001204342f984370017061c0274009844e168c0088d610f4210bc24b88b3116a22dc45d889f16c62c0c41c8909046e36446f8800907de0efc6108d4f01fa06140a481a7080a1044209825f0ede0ef418181fb0ce615ea004c2270b4610bc24b88bb121237c445b88391bde1e844598b630fae364411b889f161a002c00483b50e5e11ec61b841106aa0c0c025814d035221144238427030e02940198d2e8097089c21784971166227c0058009076a30dc1818b0d08f6095c3d08b630822168c45d89091be222dc41c8def1b2208dc08881010352023c421804b0fea00ce4fc8ed3152900260048a5f0f4e1e9438581f48017089c2d1842f092e22ec4848df1116e20e43d088b316c61f5c6c88237116a2c0c6d6859f0e3e00cc00580a510c23d544f940338b46089c2178497117624242cf837d116e20e46f788b510f222cc088808f006619440458741065500462d187a907823f6c07e801100a2030c04f80a500b9030e1f28043018901762d18227009a1ea41bb849b116622dc45d804f161a2d8c41c89090bc617bc11b818b030a1f1c03181490fbe2a9456c8b9d01d616bc06140519fb603f400883ef07821ea411385a306fa126c45a88b7117221e441c88570316061402e814900a200cc2a880a5017a178c0bb87c90dce310c75883290d461c8c17c8429040612241b3835d05ea280c12c8a0880a3089c2d180fd116e20e40c2814f117624242cf8df111662d8c11b88b5160601343d4804f0bc61f243738dd50da500467ed80fd0f52168c02880091a9e010c062809f014a0042062cbbf1616099c010401181fa1ea419182270b46027c1bb849b116e013c41c85e3030a1f240a4801080a33f6c07e83c10f520c8c11385a306fa126c45a88b710f220e40c58185029201440198551014a02f42f187c90dce3ac4194872305f210a407780c5177e38d472482c119d1031600889f280a3089c2d180fd116e20e40c28149117624242cf8def11662d8c11b83c10f52013c2f187c90dce01445df81fb1eaa1bac20282c11c6901463d485e30f92052411b8227002229344f980d314ba096452b401187821ea46a7840500b2010c12f82a31bc21bfc38880110039013e45d8909044e168c028804e818706dc3b48f9b15d5028611b8b9d02fe1da423b404b844e168c1bb849b116e21a441c804d009601947e082e102920aa415881c3152a3194550409f941627343ef8faa8097168c0f68227009a04441bb849b116622d445b8b0d16c62c0c434823702e6207470e817e8013297c7dd89d2800b029c035800508b211942308d610f520f046b68423001206f47ed80ef004e04fc508829907c900261e087a9084635b400480ef004e28446998e48804f353c02c804304c23782004c3c1184206041f54005806a168c053800300d6009c2f185f3000a02ec004809f014203f4052804b177e030c3bb8eb3161628a2061c5e30f8e09743ef80a982460382052c227086a0e0441c85d88143102c3d88211005a092c0d581ff03f21f1c0d687df1451027e3d080a1014a027c2f982270b460e1c24d88b3116e2d8c41c87d71b561f6438f862d011e061421a814902c2282443f8a02811f227c2f285ef0be603f408881010aee30846f98d2f119a1fd442383bb0352096a004c5e31ac205943d483c10fbe1f242a580cf0bc61ea43e486e70be6089c2d183870aa2126c75888b3116e22e445d8723107221a442b89090ea2193c351862d0f9a00240ca8185086a05240b08a0913e6280c2d7901c8013178c3d487c9078217bc2f985a301fa04440808c2104220fac0ef8009141227344f78cfd03d20a6419d8f831bc1002604f80651b823f04170808f07e20aac40c84b70fe900160358003006a029c01385e50bde17cc2f182270b461ec406180db0f42001400480a905aa2efc0a581fb1eaa0ed46de804d029e053406288b3161a227c5b1847b046e1f5c3ec83551f36109c398892c818b089c0268e15093603144b28963113a242423d8ddf069608a2062c237028102a63d0840b0f6201ac01682470396048c09a80a911662d8c07d80d9049602d46bd83a30fbe2282054c06b048e012c3d082271c2a126c1b780c5015203ec4b28809113a062c16d847a81f71f6431680fb035a1e9c3d28ac10f962e4c3ef8020835b1f247d48ac10bc22b6207dc40d145103166a78e7500b209b43d387a518be1f2c06287df1bb100260358035014e000c01385e30be617bc2f280c301b606b4002c7a10b46002400288b3116a22dc5b18b03107208dc6c887d71b5a002e38f8d8c800b1e8411385a30f62385424d8ead06de0e0c00580fb177e3d5402681fb000a2594404889d031611ec02e82a905da010c1468e4a83f727640918135095d03ee3d0840b005a25bc4f989cd13de27e44fe81d1076a36f40a7814d024604d4002842711c225944228287114e06a40fd400b829636d2004c7a1044e168c610821101f622cc45b889f16c620e411b8d910fae36b46f788990e3e00240058a4d076a17da07dc7a1044e) (ReplayFast.packedGroup 6 0x2a644ca8ab5049e0a1c6a78a59076a00b4027cd170f6a17ec2f4804f00c722cc586889f00a3389c397404f8dce10cc16a849506de3ffc19f826b164e2b72016c3b508661e544a58957161a227c5b188bd0e5e31e42368c37082233943eb8e2901d21b542e585f68023123403580091386002c2ba800515c6017c0de8795000628fc54c8ab5078200447ee8449116622d456e8b0d16c62c5c3eb8d170f2e1ed42fd85e911561b9c378892515c21aec0268e2518420fac52c829f125200b427883f3055a18ca026c28b184d00b60a48e1b15a50046246806b0012270c0058575000a2b8c02f8a2303d2000c51f81bd1c4a14bc56e400b891a15d40018009147e118453883c108ca296422c8d4f16ba3084200804301da097c4944009891a15d4001800901a200242468575000600b4523806b135e002c008804d13a2089c51b8a3312ee01b452280d31486390c03c85e30199013616a85a3091a06f408685f3060e02940274011935e03442328a2d08c228bc1e387a908b21094211819f040a00441bb8a41009a274473781b301450136113810d0be605d2008c45908c228bc3d48465145a0f1c212819f05aa168c1138a3712ee283c0b48d331f5227445229001021a17cc008890d12062024427886d160610d40c581c50b0229ac16f8527118615f2008c10d0be61194516846908ce168c1138a3712ee167c3288a3d0aa216bc535881d0022230c40b890f011a008c476897e8063075c30882bd18020c541a14009801609bc01883e507da0f141e18009026a3dbc4704009891a01ac0318d6100621bec00481148063018c04580691ac20024032800b04de0f941f6877d078a0f0c07e8fc703f636f40a48031026a12ec47e85af0b3500c611385a3009a00c46ef80fd014a00b4005848d00d615d4123813f1dba008c2f180bf00a2374c44d408b80c63584032800b04de1234035806913620ed44db89670f420f941f683c50786379c48f89a9004610c46fe88b3161a227c5b183f50e5e10446c8866080d335bc005406380c6002a032c00b08c23584031c3c104de0f92016c02d091a15d40018a3d0f62021202ec48d010901462d180a505ba013c0a3402d8f2a002c137802d00a23d9458d405188c22e8c6b0402d8f621234035802c801712342ba80050016021456d402d810a2702005c48d0aea00b42468575001611846b0846508b217c43ca8003000a009411385a300a2194403280cb00c6023c02e808a80c71234031808b08921edc58c8e2880cb168c2f882271bbe11a4232879500ca11243db895712a222f440488e71e2637bc7e9837714d620444178153192606240888068811f0f0473583e507ce280c4f98043050e100c0b188e080cb1234032808b944202162d78cd680cb11846b0806387820f9c1f2804305360a1c22c8fb51eea23ba028c3c10be2240c58b8d170892112c028405d88921edc58c8f12801712342ba802d14ea1e5424685750006009458d800b086635841e08051a00a0f940218e4d13ce28940f48f5880671cdc4764031844e168c480890d161a2d8c45e8809028e00c40194035993e1dec594403387020dc4050403182220212016c003004a01ac016845908ca26c41df8b5d080227040b183fb1842353c12f8de6801f112c00789a8805b01ac00289cb0006009453a89a90be200b44d8800f1a2e1914018400f8892299c802800f135900b61df83e51842379c14589c4804b28f44548a40802315bc0b18598801f07a46f3400b8f2a112458d400580d600d40538005001606f41238011001e00ac0128a5916162b84223821b092e22cc5b1889f161a0b540168a710f420ed423d846d186e36ac6d684110fb20bfc0d282b709ba237c431402d87823d6c1f2402b804a29640de8a231cd63acc146821114e20eac1e287a1161604fc5708037181222cc5868b6307ea00fc1548adf0d6e0bca012cf5b1a9d004622c846508c229646b083bf0f5235b40198422801f281410d801114b2003c511844706ee124c10d810d116e20e445a8b0311662d8c586899515322ad40128e010212012c0bf8b9d029e23dc6eb8c34801f003c502402786de3ffc3ef8fa90e1a1ea43d387a50f96189469385370eb60d94190400f8f62003c015402580ba3502008c011037a0c8c1df87b11842353c021813f003603b407982a316ba101435f8367059a1e2c3348fad0efe1efc0164011877e37dc1f2400b800a029c4f280111ec6002a008c45908ca118452c8d61077e30843d48e6f004e108a005c005014e00d4035800b00a22964502837713ca00446a0805d0ffe358401280e715be102456e405d8b4222cc45b886900ba05240bc82e105520ac4595405d96c62c342788adf1c7a144a008ca59140a0ddc4f2899515322ad43d8805d041e088c109801100c629c401687a1085e1ffc1da85e30c22188445988b519a62c3444f8b6316061b2c63c80bf08221f642c088250b96130c4694063940a29644f2802501ce2b7c56e840915a5017654c8ab5093622cc45b8b0d16c620e4434808b00ca018c5ce80bf00ba1da46b087d70e4e0092045c18905c2052415482b1179901764598b63161a2a6455a8b9d076e30542788ad315be38f42d7851280a330846a78e2505162b72025cfa30935002e0058a2280230444080817b02e208241f9886705c1003e0738adf17d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4452e899d157a2a845218465075a21cc8048f3309ce0b444ab88b50e3e1bbc3db8af90bd20a041ee89d5119900461c1848d01ce1a94391897b14a22934516886b09ce2db42338469015e039c528897b149a02944e987230d4a0e0c3ca80051362170411d80c1116622d445c8b63162e215c6cb80110f6d03061c18b6d0dde1ba405280050c76127406280c901821d3c49d89330d4221b446682e704f6214c08380cc8093034455f8aa515d6297c23282b101a601244f58ae70186358423d845b076a225458685fb0bd2216458b88b31fba299c3ca840f0da23102061c3c107ca0f9c32f8f270185034e1588465157e26843ca80050c7627240698d610cce11ec22d8b0d0bfe22cc53380d481a714e406989eb14523ff402740d59c66125c0f5845c81a70f043c240d18f2a0e0c0688a5d01a6271c0378ae501aa289c22486f105a1035614d83ed1e4e38d2069c3830f2a034c62682d115ca22d43788b17144e013c14d873313d1034e2258a670a7227a2068c0e70d4a1c8c0508a1114b60a6c7b289871ac2033e1e08d4c801300140048e53140d002600280091ca62b92066cb171dc60372065cd4f184238d41458ae48013001400480ca8093086c02440cb9ca62b9a061c0430041002600480050706368c6b080c30c76207c6ae878e81871c8c35280050f2a01bc05080c31ca6032a057c0af04f609cc09840cb8d4a1c8c050879500de0e0c1e38a4113322a7455c89e7144a400c22280d508b2119c2348b6d0802348c78f80af0dce0b343d6826f06b631ec70940c39c42279c51280d51efe3082050c4490e7101be2258b551632013a004c0050186002406589aa80130284002806f13962bbc57685c107061a946d18d61078e002473b8ada818b0e0c7198f2f093a11a41154009878e291c07e80091d2e07a45fc80cd145500262ba80091692320a037c0a1091a001403789c7133a2af45508a4315d6170405288730f1e27a4351823b018a065c0af8ad6818b03f4094811d11f60f240668a2703d232e46b0406f8142001406289c913422afc5528a450b8202943c789eb0d4608ec037819702be2b62037c9a1154a2afc05289eb088a2724002863b01fa04a408e80210792033451481e91ac23344230888700de227c0f240cd86ee2f8c13b845907c6100464a888c818b030c050800507061a943918da31ac20314065c5c1175103161e38383091a259c4db89bb135e02945fd84e713522db422c86e70de210044d681e91a460b3478f830f06b61eb41a0809b1191030e5038ae915ca028457383831b4635841e389c51482400c05fc4590806057c56a40a780e63412052c7951fd6255c02740a1984200147298a07077e2714095812f023e0284634840108b202945744035806a28aa052c79515ae2b64051844b13cd028e1c18c6a8143353c12f88ee813f11842188a34811f01dc0ce408d823a3b52045ccbf148901e62e08ef680db1f846454069877e057c2018b3906ce16b43c786bd09d618d461e4065877e16b40af8e77195a408a031c5c11e05017e097811f0979014622484f2809f112c59e404d9566278a01acd4f17563e5a016c5bf1e6100ae2f487b6804f3eb45d18fdb01e6010c25e40118e9e18b42f18aae801703bc212400982be2b6a003c2951df100160048007140a12342ba8003147e01ac008800b004e2b8c002826f13860c8c7b18d4f07da2e8c1f28c3b0f4629646b083c5161604fc570837d196a125c56f88b30d6e2c3476d82a908f5009e0058009000e28142468575000628fc03589c31ec6017a008c48d0aea000c0048a3f000e2814511828d00d6270c5df8e6b1a9e3d8c0aa8ecf00be00ac5714007801200440138add04e209e42468575000628fc1378d4f14b2002c16a800715c640645d280e715be1ef435686690dfe1c44669802d1ac21e843ff88b300632c345b1847b1b7e1f5a016c7a707823eb42a585df0d3635b421483670595001e1bb800b091a01ac00489c31532265455a84491d8a0b4445988b50dce1bb437a8b0d16c62c5c3de8ce51a2e2b7c2e384f1000e234a013c009091a15d40018a3f002209bc1f68009091a15d40018a3f002209bc5d18009005a2b8c511848d0aea000c51f801104de353c52c800b00d6270c16a8d61004e06f47b38e2515c23ffc0738adf00623b74107849b11662c34397847b02920aa46328ad2804f0ed416a857513ca30ec0138c9b1d0222cc5698adf161a1cbc612847a805b0024511848d0aea000c51f801104de353c52c800b00d6270c4ca8997156a1e5402f81bd1c8e00d4712892919b202646b08433005a345c3da85e30dce2e3c0f08343068a0d645f94035891a01ac00489c30016017c0de8795144615d40018a3f002209bc6a78a591532265455a81e91ac210cc1da802d009d004624685750006002451f800b00d6270c54c8ab5000a2b8c3ca805f037a00446b08433006a249c45988b5161a227c58b8add1a2e1ed42fd85e90dce1bc457086bb009a38946108a59076a014201ac009091a15d40028ae300223584219806b1386002c02f81bd0f2a000c51f8a99132a2ad451180651c4a308452c83b5005a345c3da85fb0bd2018c21982d5092a3ffc56e86bb006900b64a5802d161a0aac23d40658012288c2468575000a2b8c0088d61086601ac4e1800b00be06f43ca8003147e) (ReplayFast.packedGroup 6 0x1ec402580b3009f25346f5404b806a010409990050f6216f4007848d197e012c027814b14ba267c57584651cf23b2c1c1829f0516289c24a88fb0de222d47bd8b3e80bf3694575403b8cb200ea027cda515c900ee01d819c809700d40208133200a16f4007804f00be018452f804b1452268c765404b85620ddc0258ec514ee22cc45b83c1161a21a41f484f104de052468882e080c31e5477883830d4a25f47848ecb1dad017e0078ae700b33bc452d404f8266134a020c3d1005a00d4007804103322802020ca55091a1e0c0358041159a01e4565404194aa12343c1806b01ce2b3c3f28cb1158d00d600783d1005a26fc37d8035138e3e0410a40359bc61a247d78060801f0efc7bc83d1005a00d40078041162a16f44c58283140d01062468a011bba2b343c0806b00c62b2a01ac6fb001f00d400783d1005a0104027806d19562b3456385b31fe9013e1e8802d001e00d40208ad115da037456d4041877e3de4246878100d6322c0368ad113162ba201ac3d1005a003c4df89cb008200d44e487df1712270201ac03513860efc7bc83831f0227042b38c191352088404f89b317463f6c5ad87a904ca399a01ac5b71825003e16a83d1005a12343d88035001e02a40598d591bf62532007c0350f620f44016848d001e1fac026cdfb0f19003e01a800f0f620f44016848d009a0efc7bc8c8b0296262c566404d806a003c1e8802d077e170402681331cee2b52026cda5159900d600783d1005a26fc4e387b1091a36942dc894c801f0f44016800f184212343c0806b026617043c786bf1595003e1df83d1005a26fc0078ca91351003e7d7800f0f021e5424689c513921a943918383006a26b414d80cf1c8a26cc09d812708c2356c04f891f12ca25744b0866d0222229c58b885505521a343b681bf0f6d00d639180a0805b00243c08005006a26bc5228e51005a290a01ac0090f061e04002848d006a01640268d590d622ec4094404d877e272456c805f15d5012e1da8ca5183d00d66f18deb1bca297c016c5b31d99001600280010011001600280090f02058a013c6e304d619d2002c027000a00243c18f5f13e5009e1df8005006a05bc0048781004e190402640279406359c0708e73016d001601382d5005a012c00287831bd637942048a5a8097009c01680091bd607bc6f24033802a007c6f0402780121e040198641006a00b41df80090f02009c6b0846100661d840b780e11ce6278c64d88b51ae204fa019c2d91acd009e1df838305aa2e8c7ed80fd009619045d18fdb0086123402c8761077e05bc01380e111fa1e2c73980ed0fc2278c5ae8ad3156e1164019404b8f52359c78f8c1d08b22b7c11385a300960524641825f080900b6004802d1ca21e040009026805b00240a0873d091a013c032802d1f21019602780090f0203ea027c04f006a0024320875d02de2b6c070806f13c6197c6a78c21008623f2027c03500121e043ae8e2f00de032a01ac00900021e040b180090282002409880350f0204aa01ac13100121e0c3c080010eba123401a8a47145a290c728816102be16cc1c18cad009e1df464b894d0f1a194c2cc404f990e39dc22c808d13a2112c630804e806b00240a0813100121e0c3c0873d091a00d40aa8064806b04c400487810e7a12341c180d3029602fc0348034817f0efc05f40d3877e1cf42468d6701a6321c22c8068825700042ba848d00b2054c559812b0ebe220a0b1ca430c8239420a0c1411bd5054e036848d077e2acc0a9815f0b66321c3c782491775054e6d08ad68257063c609857280cb0efc0698065025637740a98a0282c300044f88a43192239420aac53900ca37ac6f28c9113e5019607d80b7140601942d9894c81f7359c026ced3141100d624680d3091a0efc02c803501f604ac02681538b6639da0a5cb7900f21faa069c3bf1ace321c0af8c690b660d9c3c6878f090e1fac0fe80d309d6066a0a0c6411bc901a62468059078214e403480fb93c627a402fc15f0b6632b43c78e7700be03ea034c38300d200d60a0844b088e00d20a0c75d0282126445a8b17009e367a0a0c2210c8204fe6d28ad280d3123402c83c10e7a359c643815f0b66120c3c687eb046601a40cd413182520022016c02d054904a643a8d6281cf1e040734115800208b2088c3c906c5042662788ce820f11d44b441018f0207ca07dc5b30d2503ae14b8f8681d310e41f040e187920b1a06ec5b31b39036e0008a1881b316ec74c40d58d7e29f2069c5ad1a350236095808c81a30efc70f40cd820e0ecc1ee40c9871602e200bc44b13d611242198a29002e29da052c465014a2c12063ced315a903161d6892a8013002400285bf17a1030e572898715cd002600480af000903063f08c8b138902be2df8c12804f0efc1638fdb004e1a446c14061939201844d840a98fca322a004c009197e0012052c4d9110d01261e384011e3e10843d58ccf0741005e1e081e9002d008635686691bfe1ef2004c0091b4a001200bc0a919b20a640108017036201247c181db0136025448387ad002101263058619002339ec3d5801c801300240088a0d15de2bb40738a60802300243ca801113e625bc4fc89fd14162824232803f12ca257445e8891113a2c5c028804f139a36bc4f88e8d0502256c24b8b0503ce031a008c0090092401c3ca848d0706)) (q (ReplayFast.packedGroup 6 0xbba027cbdb16462392023c3ad075e292201ac06d059900ce28d801d006500ae2fd8bb6804f1e64015401787761732009c7ab1f49002612f8d828007000c7698008801f07a46b04009801216e45e88002801301e4001800f02de3b9400480b7058201bc1df865f170100266b380091eba000e0288db100a2003c0b780470006004c75f84df09b6005c206802711522b9c7da8fed0706051c459810115c9009e01a8ae08027000c0288567002e10342dc8047001e19040278a051412282c113805513e2004c35f845711a202a479c861b0c1a1f0c3df8e8500b227fa009c567001e05bc01380131ac225646ad40558b721e346a783bf18422d9c02a813b11c1013e00185b91752013a02cc65b13b5013e0078047002e014420680030ace16e40b7802700b22b740098d6115ce0e0c0a388b316c636ac57240138ace31441e38b5b0026187c6788829009e1b6c0f4871880270f1c3d4805d0cea006c009826b027a05440dc405d878e146437181b9085203bc7444059802e000c02885b90f1a353c1df8c2116ce04ec47780558ace09943bf87a50f4e1efc63b801e804f11642308d610f520f1c5ad80270845014600185210006003c0b784e115aa012e2dc86bf00c900d656f80e714b1000e00185af002e1e343ef88a90c822b2c00280090f022baa001c00f002e011c001807902de353c1df8c211b0601b412f82cd18fa00d2023c0af002d008674d8587098e319a00bc0170236015200bc01700ba015200bc055002e22a40108445148100860108cbf00aa15d400b85af1482281c00080508043005c02a808b00020024500809d00020024548898d155a111431d8795001e2b2c0be8acf013e0e0c352872312ae25945b68d171dc6365c37785c70169005e02a85af008e112c00b856711523c3c4f34017997e011c00b800508663584225844907a2280450f89e11cbe29540108060808f01542d78215001e32fc02a804b11520f442d7805f140e159c02c8aeb14be011c23280a480bf01542d7804b0ace3c3c65f8e5316ce017c503879515ce028c572405f877e11642308b5d080235841b08c5a8097017c02540618f06030202ac05500c2000c56a86bf17b1019626584f509de035c03f8039006e3822030c00f02de01946d284e115aa16fc05f405195ce18ec0078a9d157226644cd809f12ae25941d48ee31a2e01443778a25011a180c4f385c700c2339205fc6bf0996323c27a84ef01ae01fc32b80f6816b0234301406580de015624680b50b72335c6d2800f02de032c65f80b50b72138403280d30d7e132c27a84ef00aa035c12a813b00fd019605f84330892112c0328d6081a7034c50340bf817e2bba069cad900b3016457240cb9a9e0efc6108da51b0601b46af40b5816a01e2060c009159502d656d800f02de353c1df8c210086360c12f806d059a369456380c111fa112c32f89e280db0efc6c180b506ce36045ae4003891a3944001806c81873b1c0858d24818300243e88ad2817f283457680e714c102ce2f180d4811b3b8c5aa85ed116a0234466409f917a027c797405f997e017a045ca3b000a022a031c7750f4a1e9c031406f9ca201ba046caf9011901261e38049080502a62b38c510ced0236222808c80631e0c01840a589ae086c5bf40a18002000a02fc00500121e0402f409f888a22f44488e2914d602367d8885301fe34e203ccde500df0024563402180f228ec52a8acf00de0e0c3c18ef100422b3203cc0051c6e0022037c449019e287a024c0f5009101b651d8e510011013e027858880c311642308d6103ee07a403040699d363cf2032c3c11442278c0f48b351e1e15ac77340618c2e2df4027c5871d36049425c4047948a3c3c4f5403b87da0f941e18df8806b2b1c0028ad8805b011c25c400f801e00d4016803b009e0004246806080c713442c340218f2a119462688b3116e2d8c43487d70e360b44373873f0041013e246804f00c3394c035403b801e00d45208001091a01ac01d80c115d100ee063803a808330cc420403b801e00d40168a41088a0004246806b00820184572806314b600ec56a406381ba2b52030ca0713361e5424680410d123fbc58a87e515ce3fb40618723014635840508459078e289464384030802056c0ab836100c20364477826905861dfc11980b90f561eb42ac8609054d01863bc877503ee3032027c7810f06394452180dd145900b601a802d00020024246806b0097394c565402d801e00b451d40418b661704728806a806b003c01a403b8f2a11142b3803b022a178c299403b8f2a11140008567199a03f4052403594d226bc00080091f0226fa008c61d0c1e0042007c035001e1234020804b0076013c03587831bd630cc4f9404f8b7a04cc03689a700c6283201dc5bd091a1ec401d804f00d500ee65f803b1dca282a01dccbf026640143ca87b10b7a123401d814b00c23c0c5048c07026625c42c18ecb0b1227bc2f186f10f75018676784650782308c4f9403b9f6a00ec03085bd026630cc4cf80639992162403e819d0cb22e82030c03b1b4a282201dccbf026640143ca85bd007e281c4cd895d19922c5c2c4858b0bc61eec6798a25051a0fa41e183c5162a00ec477404b806a01042de800f091a0b5402580610166191c6f24061997e01b45308aef01ce369a025c2d5006a01042de800f091a) (ReplayFast.packedGroup 6 0x242a114c229045602e212cc0031505091609580308487101c1e48146847f1b143f38c39158d027e228809e83eb1eac3d6894280db230c12440198fea091a002c7b10032000c00282950d8201b41224005803207d4145800483eb006411f8289000b001400c87a70f4a1dcc35f81f50cfe0074016423f80321e9c3d2824303eb00143b981f483f708fc0fd40a5847e029206cc23f01b1095e11f8eec84ab08fc7134253847e3952128c23f118d093e11f8dc6849708fc5c14249847e2332123c23f0ff5018e12f8146800b1e943d38a7f003219ec388801d002a007c0318943000a328c48b40198f4e1e943b980190e22007400f8015037a1afc34140198ee60062122cb971dd1018e3d287a709a21dcc35f867f0f8216e40314243803e321211fcab111522ae2102c2170f1907ee21d81fa80df1e8403740918f420242072c7810409030635280c0817f1e0c05f40ad8f06039202cc0ad00b108ee31d8628846f18ec31142358c761572119c63b0c6d08b631d862683ff19740ff422b848a07fa114c23503fd089e32a81fe844718d40ff42218c2e07fa10dc5c103fd08663f481fe842f16ac0ff4215847e07fa109c5b503fd075e29a8e82816b055c0a040a18dce081a036cca30f161f840364079889e30fa036c00300f2028405a805d80ba2a22018c46f0061015603681d700a9046669c88530232181a0d3c1a7067906460f882bf03222f2a008c1b10021034e1d784390f3600045ed804f09fe252c586889f16c6034a0c0c1470801023e120808e82a7054c03e8180841f14c429684f8841319b40db420788722bfa099cbab026616f41f383ed0efa0f0c016858a840b1e5435286f106f21c8c5b441ff9eda2b720fec4db0d1507ee00b80d883f301dc0cd41f7893e3c740f741f589923a1a0dcc4511d8d037600d831303d206e202bc05701b9045602b81148223015c08840ef80ae03ba073c05701cd016602b8058811b015c046409d80ae0272016c0570059014602b805080d3015c03441f380ae0d7a0f8c0571c71060602b818083df015c5e041ed80ae1eba0f5c0571791079e02b8bc483cb015c5d641df80ae39820ebc0571cf9072602b8de0838b015c19b41c380ae26e20dfc057168d06f602b84b8836f015c25f41b580ae14520d6c057179d06ae02b85168353015c25e41a780ae06d20d2c0570a15068e02b8a968343015c5a2419980ae2d020cac05708f902e602b80b881b310ec06c418f992e057c62941898256054434141758fce1e1c0ba418782161144582416782ce166a0c2cda1089900d6344803480931a240244031806211320c1c36908990606727844c82ff1a241b0417d9a2a11320bdc6891fd905e6344881482ef34fc22641759a8611320b9c641089905c677b844c82d7396422641698e0e11320b2c7bd0899058e5ee844c82c30b14226415789be11320aac6710899054e35c844c82a31abc226414b8d1214fa0a3c6890599050634e844c827f1a64226413d8d121cd2098c66f089904ae334844c82531a2427040b18d120b3a02dcb790899015e4c981290162016c02b85af13e904a64c980031966260a08dc003122d038e3cd80e2822b01f40af80f7179638e2017c7a1005d04463bd89b9008a1a12080c479078e108a07dc23900fa16c40ce40f78b6233ea077c1cb0119039e25684a9073611f206fc3af08720f6a04fc09f07b5030e22880c2802300440ed40398072037a072c7a1170d038e21e8b6481c308640e440dd895a12a42408bc080f30214544873d01421fac03c40a38bf2028a06cc7a1082230dc0d081a305f5035e6898c4917b503564ba878c805f01bc0178c3708221f5c36a825301ca0032069c06f005e11bc397847b186e1f5c07182510ead032e076816a8193146c00f8015003a12e425e858681831c94157868e80bb1afc02e87790cd6302c509405d899630a45ea86ff00ba302c2c740bf8f421bda05bc5ff0f66255408688eb0b01021654686c5150a021461c40b5950a16ac2d380a0815f2e24542409f9002027a054c5a702761332042ca8d0fbe3d140428a84814b0e141b98b8281471bc422987ba813f2544763409d83d2026c04a809908fa24fc4a088cb149d0246239841103e21f62046cbad061e3f3201ac3bf006a360a045c31d084501e62dc8c8c80bb0174544406f88e2103c1a887d680d7113c625405d80ba2a345d2807900d628c407e826f07c620044a8805d151a2e94547807900de0f5c26587790ad23adc31586f908d501be02e86bb15190176772805c80db03bc078801280bb01bc0368a8900d61854021805d091637443e482a10e2219e41318b4b08d501be544806b1462010c1378a8f00f201bc48b8289142a1bc43ca80fd1a4a1ed2037c079151e01ac51880fd04de03cc1f1880112a21e54037407980d628c4021807880db2a240358a31008601b4547808b00f301e427d408b8f261dd40358a3101fa09bc692806f80861edc3da808b0de2275c0378a148117178c2fc8a870b6e1e3c33e858680f31d8c037c1250512245a036c7730f4a1e9c268846b0c361c44031867f0f0e1f2a035c043024e245c1458a8880cb169c755406192222c3439186a505622cca02fc3ad19dd01762c28a89191a1cf43f587c30c3618342358d57151219ac6144059848638e403540558e020242028c1830192))) (q (q (ReplayFast.packedGroup 6 0x36a404240c9806a0092057c01b07960602056cf53141502a62b181050af500d601a803b8f16260466a4035815200ec01a80ad0006032405783bf19420f946b482ad04ba245c0768403080a0d9c03186b2819300d406480cf07ca03440938a5a819f079452d40c981de02a41df8d4f055a0a8c12e83bf11de03b4201840508fe018c21540af8006292a056c035015204bc068811f054603bc4774035815e00d46b080cf174603bc12e89c5175623ba01ac2a7006a02bc054803b0fc603bc6f380c904562eac49184bb035223c421f894b11fa2d8c2d98d3101590326077891f078a0a8c4e24035815e02a401d8135025e26a44df8035139610fc4a589c116c603242378d5b02e5032600180c8815f03cc0578127000609747a18ba31ac22b5476981731c7e281a093c25d05461dec03440f380760f1407982a3159503ce1e280f3024e1f8c1518ae8824f0a8c0e940f38006032415a85f10b4602a407980ed078a006c07e82a31efe08743ca878315aa16bc0b98e650b321c8c4b18b52819302143f38d74815f05bc1f780ef097606a447e85af02cd02a6054848d04220abc7ed83ed07ce358412e877b078a238406884bb035602bc79f8e3f02ea1932057c3ed04ba0f9c1e282af130223f2054c003055e0fb412e82b680d31afc638403b807603bc064813b04ba0fb201dc03b0fc60acc5c480690c1a186c670406980761f8c0778b6717120a8447e403b8152097413082b9015e00ec5b38068815f000c15a80850e7a3b2405740a997462ef4054803b07ca2d9c1f6877d027601a603485a711f902a65de8003024e1df41e2891701522a12093c3e90276049c0f642b984ba098413d42b5856a054a159c7a505650ade5c58916856b0864153c0031229056e1538680811b02340ad403b8076056a0fbc1f702b508ae115815a80ab01540ad40dd81ba056a008c01102b50ace66d815a822304440ad40e781ce056a04ec09d02b50abe5f5815a855b39a40ad405180a2056a009c01302b5033e067815a83d307a40ad42ab8d2a056a153cbff02b50a965fb815a854735340ad41098212056a150c51102b50a76527815a85372a4c0ad41bf837e056a14ccd2702b5068e0d1815a852f348c0ad4095812a056a049c09302b50a4e188815a85230ccc0ad428f861a056a146c33902b50a2e19a815a85130cb40ad4287865e056a142c38d02b50a0e18b815a85031c040ad40998132056a13fc31302b509f61ca815a84db0c8c151426b8682056a04dc09b02b5099638a815a84c70d140ad4261850e056a12ec29902b5095614e815a84a30e6c0ad400f801e056a0acc5f1009d047611c811d0b6605640cb4241861e056a116c33d02b5040e58b8102806b1f8c1164009801200d211fc1a1094d08b600189b483cb0a6c0ad41a7853e054463840ef9772056a060c6a50e4615442a7863104a2198c2a484b3018102360f4826b047a079404680ef061e06c40e681a7005a26142c6877504c1029637480a52059089e2d78ad4840705bc3aa40df847e2b3a04fc09f01bd074e0018a8881bf037c06985e7036d027e1d6809e836f20044a88887113e2c341d6879508de10e45ed82070e5e17d412a40798de201e462b41b584ba056a0c7c28902b5007e00f8015003a12ea0aace5b01bd04860aa81b6811f16e43648cc300fa131c27b82350482184c090808e82370a440ad40c996ce046a01dcbb9031e08640da8b6700760a6414d88ee80772d9c2ba83ed007603220dacbb9045a197c6dd81a4831f06d40c781d3045a089c3c641d39772085432f81d307da0a640d2418f977215d45b38b89031e1b9401d418f9712063a0dac4ad095206fc10181b51712098c0c7c18f16ce2ee406486e507d9032609d85850191098e09c8262836b12a425681bf04062ee40a9822d0cbe098c09a81a5834a06d411b426387da0cd40ec41c5838a056a09fc6d9027d08ee136815a846317c43d941f992be25443c1846f19ca1ecc31685e303fd07de3be87750ada15bc2118d3303920c5c34a801483e31c8c3a5803f06de116425341ef8c5e3a720f3c28503cd00862dc8020807b00f40a140318f4200c2045c7ab079a022a0f5c5f9107d040e30084510bda040c771824883cf19b4131413182623fca0efc6a51a3106662dc864c832710d47038c0283230ac4132418f84261e320adca25115228820a9c5050f1904560af85a91dfe159c75085990cb6321c634805906ce082c35e4071810e020c1da807081e31e5434f4045808a054c03e81150d923b945d785c30252407a064c1ab036a069411d80c880ef08643c64071802e0362022c04500ae03c40c840458b8601c415f804503e201dc7818ad480ef057c0fc81e680e307dc176807703420664022c071008a0bb40c883fd094901160f7823100e2056c0c9834d03d60bac3bd818f008a1a0c2d98ad4831f07ac17583c907961dec0ef868311dd01c603882e903d501c60c883cb079201c447e85b3031d09ee2b581a884f326bc21c89ca81e30e440f8400b81e2002a13acfc913a509c613d810f164109b61ca86c105220cfc177814b02c909ae0e7808c84d3168c2f8811311121da43e78cba84cf113c788426580020fe2131c6c317a9079e0d08d0b03cd016607b815f00b22bca130c1950845097e282879084bb0a6c0b2425b95561e2a115c7711756) (ReplayFast.packedGroup 6 0x2b54252827d037e281c0f181070276091c45f8053024a029c0b9413b8b46064a092c91912262244581898904e209cc1274039812a01cc08f80dd017e08dc14c8039024904e622c847915aa04e47698a06827304b457480071482296c56a808515ce1e545408172824b09fc0d24123825a2ba40158acb000e29040828a730872003c78889c4820b2a2406d80ef023206540df84a681cf1b9c137826881b7039c544409381260316071811511dd02760ca809d083e0492059c0d50245024e0308073017e024a04ec095024a01cc06e80bf022a0274477402b805608640e9402b8272074c53980cd0056084c08281ff016612ac0df822315a902ce539802b0426033408281ff041606fc256402b80562b2c06681c514b604b45748007148210e43cd83af153a116400789c50eaa031406d804f15aa221c400814d029e17a42fd8217113e094c059413980062a2406680e6826f1b6c36c8176826b0f34090413381ba049408e819505221082097c0df013601ca049c09911dd01160e2811901de06fc11f402d81de02e2015c4a709520a14114400781262a24015812f008a2d9c00383e707da1df41e1802d1f9d0116565812d15d2031c5038085006a2b9c54e8999008904be0968ae9010a2b9c01a80c7140e0de46798a9d1332028c4a98857025e2b2c022cad5008a05ca097c1990d4a2d5a096c0931512089c5f7412781262a24015c02b15a9024e24681d28073024c29a852d0072098a037c00100de024412b4125812a0472091c11d050e108203dc4f509de01ec11a412184fe027406e842880d309540344013817e004a004cc211a9e0efc004411f83b22d3a08ec1dd169d04661178b4e812b02545a7411783aa2d3a04cc099169d045609b8b4e821b04d45a740fb83962d3a07bc1d1169d03be11e8b4e81c704945a740e182462d3a04dc09b169d037e30e8b4e81bb06cc5a740d9839e2d3a06ac1af169d03060e68b4e817f06c45a740b38f3607e2013c7a1004d016e0a8805a815b063c0ad40a78f02077a052c7ad049902761e680dc811f04ac0d3408d81be096203ec11b195d01e604289c880ef232c5a7407383c22d3a038c21d0b46043405b8f21098220dc481818b040207aa035c6f100d501860ed8b4e80bf0eb402140598c1e2d3a021c27700471e5403c4017810a02b2003c139169d001602c8061000e28343f18017140e1e2c0028fb2802f001c50683e51a9e0fb41d583c513e6328c4708023026a2d3c0218d61006a1a8c23787e30f42017c04280ad12de27e400b81fb114a216442b895d03e22aaa00bc6a3010a02b401a837f1e122aaa003c0431ac2003c4d5800714020214056803512de27e421e80e31296255c44f884f00e60f946a783ed07560f144f980fd11c211bc0118135002e2d3c2ff80d900e20382039c073053e281a039c0730069010e01a8fdb1746010c03080739f1e09b2030cf27140d001e5038b671e4e001c5b088e080bf021405686e70de2283450380050f8a1f8c02c405d8ace169479c4059800627da007c5c3001e2ebc0e940279c7e0912008c8871296009a007c0770022003c0128baf030a00d40478bd313322a74503804517de2ba2022c3790f2a1bc4118804516d5003e008808f0aea0f445d78bef15d22b540078b4f022e06e4228894b12ae2d8c44880a50c5a343c02c8073028a2c1452d8c971ced01665a78bef15d21e54000801100ba01640af8d0680bb017c52d400f811e2ebc5f78ae90be21e540008575010a047411c80a711de017407e800f1296255c4a8895312222d8c44888e710ae029403080f714b601f439180bf1ac207a42278b0480fb2aac0ab8bb280c318c43168a9d133201f40c68a07013a190c0be872302f607bc046400f8be208c45ed86f1001d017608e8239014e23bc5f78ae9032e067407d814902be057435e8a0714b602cc030805d1296345a059caab02ae04840b08140814b1e546cb864c813b066c0cb807d01fa33042af876b02c6166c391817b03f9023e0428d74811b1d2471d86ef014901763ca8a8108a2113c22c8b4f037e2c42026c08515b1004604685bd002201740268baf15d10176001805d151d01363f18b14802337ec153801104320132008c011162a0354008c011011b2ebc565404188de2a02008c7b1010a3b240208011169a02345558baf0f0204545038999153a296c04781330049023e15887230f022d3435185670f2a023c3ea862d0b3215540a484db1cc60642047c96512ba22740778191169e0524780408d810a35ca008c7b1010a3b2402087950f62000c7068a0315aa05c40468d9712ba2c5c04786e70de200d401281b9169e3c0400880b31a2d023e3ca808f0f6502360b886a50e461e044c88a950f2a023404787b31296254c488885701821d22047c4cb023102364c88a950f621bc437786e9006a3f44012804503722d3c0968f01002208e468b85e303b607845da809d18e900460968a6f03d202340d1801102da23f404c821e808b1a9439187811296254c488885701821d3a020ced3008201140428129011d04662f185f90b1e04b45a7410584422d3a081c3af0f3601e2079c1091f2903be2288af90205033610a8b4e805708641024027819a009c0158ee30232092203bc21b00ed03460bc878e819f08640a9405b825605c402d8175027e0592042c73d0006)) (q (ReplayFast.packedGroup 6 0x22443e88e712122a544e08991064e2adc0548b2f016e158431884c5003201b2011caab0f1e168428280250022066400780bd00261b7c13780230be62b6c22880f0804700440cc8ad1018626fa008c011004e0a9c555878b0f1e03f46a78c21018e007405380290045009e1538aab0f160864012800f017a00c40138adb04ce2702018c2a70022004c13780bd001e2aac3c58219004a024c01780311ac22b6c07489c080632aac3c7878b01fa11e403b8297003e05d2017c0bd004f066456340139556004a008c011054e023c55580fd04b6031c3c7801d0356008e25d8174803b0f1407083e680230a9c00780cf004a0214008801d004e00bc01189cb00f226c402f89aa804f007405e8bfd004a008e1338ada803b0a9c0128aab010a066452a8ad1159e0eb4011826f002703ac02d84e30f1d004615380251556021407e809301ce00c40098d61003a00bc03e89cb136226dc4b389ab04f201e45558027002101f6089815915b5007655580fd00fa09f408584ed0f1d004e55580fd00260f3c1e681bd097603da009c0fd013e004c052801c813f2aac07e809f0f561eb4056801f037a03de03e816a813f04d40e4403181fa2aac073809303322a444c68a5515a203fc6b08031013e1b9c13780f681ff066407e81f5026a242c1e78013014a00ca073c0a1021e02ca00ac0cd002901de1e3847900ed015e37386f10201014e128819500a500363d680dd001a015c08f40c581fe08da05dc0b90176031c1e280c50379024e04e80e681030204049402f805e045a021c0ef02320654021402f81fa2aac017411781fa2aac0ab818301ed00c655580fd040e00c44a5411181ba0472000c209000101a6034800080fb01f4000405b80b6000202ec05d0001009e0138000821f0954000410b82360002084c23b0001041e1528000815b02b4000408f811e0002082c1f70001040e0f38000820306d4000405580aa000207fc1d7000103f6095800081f7044400040f782ca0002075c1890001039e0b480008097012c00040db99c6000206cc1f30001034e5c88000819b0aac00040c79e4e0002062c0eb000102f6454800081772e6400040b997be000205ac281000102ce3418000814f0a7c00040a1899e000204ec2650001024e3438000812319ac000408b852a0002040c4c9000101be265800080d71b0c00040678d7e0002016c11901de06fc0ca80b9048200b41354057812a0652029c0b3037d013e06a811c804309ec010404584820db2021c0b90482108200cc2fd06020062017c177026e34ec05a402d81821082015c119005900a6070810d0355006e00d8d9a800f10e43cd8af910b22c5c47284110f7203f40cf81c10bc60182001c09b023900060638001025a2ba40038a41024e06e44ab884f1122074c2fc8451001e271410e810b030e2b540e3804f14b616bc0cf8a7308f23e7c326817f084100060018029000e29040968ae90002113c00789c51e223b945654003805200ac0018a89019a086402b402983a600040038a4119fe281c0968ae90f2a00ac2278a9d133202145738cf3005e010c3a9837900d6040c5e1895707620ecc539802910da3e7c3f882a9101e0b840cc8203017a019a015ca5b000200ac77280448057001c0158a40808b001c520800f138a000452d83ad025a2ba42278acb125620044a88085005f001c520812d15d2113c6798c4080570eb40968ae9140e010c0428ae68003000c000400d823e109429b8099038608da000c053001a1c84544800101de046405c80450946022c5398053025a2ba40038a4101fa038c08a80f711ca23bc400828f12a20284135400d95120004077811901720114251808b01ce29ca000c12d15d2001c520808b14e610e41d7804500a62a240158001153a26640078f43138a003407e80e3022a239402788ef110e223c40085e30bea179c44f8b6312a206dc0488dad1dc6296c12583c90176068414d80f3140e020408e400d80a604bc39080531512003c4e280451e8604b457480071482022c5398439075e1e540158001153a26642f1805917b6013c0aa8e131296255c4aa80ff021e1b2c44f8b6311222424048802f1b5a116414d8a0704e601bc0068551044a10542e487f2811701140298a890116128407781190172090421080d901f61c82045c05315120274049805901be384c3d582830202296c062808a813b014c54483cd02421eb43d58e130136037c08e809d01a5022e0298a89025e029c049809d00c2022c06e8e12814f2a24029812f00b2384c14180a70842034e06a81bf0949029e02980a71dca281a022c0db020a29cc5448053005604b4574800714822a744cc804514b6034c2f38ad5036e2dcc66640db820a29cc54480db01de046405c81bf01cf014c0968ae9000e29042f1805901be045c0aa8e1304de0a4c11640db81b629cc0968ae9000e290421c83af00a62a240158a9d1332071452d80d30bc6179c56a81b719f23332053ca8900a604bc0428ae7025a2ba43ca80071482116404e81951502016404a8ad51c26047c2b384190261014e0968ae900562b2c2f88a89000e2904091800f138a1d540278d6100a6128425180ef023202e41208421018208b4073826a80a704e402983c702122b52029c13900562b2c00789c50b460214573800714821d540968ae90f2a17c44cc8a5b075a) (ReplayFast.packedGroup 5 0xa9c00087e300750006067800f1b3200440338085000217e400280c9017a034400187951aea1bc4563807113810016000800508a202f45638f11138100160338bd880073b940254001801e019c000821904bd00060428001017a35d4002800315b5001600880db0011000e063801d017a00d40178275000a0044072846f2042043447e40019b3200440008025017a04a400189c104ce2b1a001c067010a01bc2dc804b01a601ec08180750a1a143c06f8020800336640098025000203bc05e80030052068400880491ac22b1c72e89c08007004405e802b002602140038a03000635840168043048202d406e80c1020e04f40588022800f004405e8119037e019c085810900a21b9c154814b045a03040218d61040e252c586847b14ad0006008801300ce001c16a8001017a002c23c81a108fe120404a800d003636040a384050ef60f2c0738142801b004408f80730bae03d40dd80f9018a018c202400b802202f42528285015e002c006811f0036050c0a38ed900d1003600884a5050a03cc07a824280170a2c14680d88003001c012800108b202f40088795009a2a0452b4001804a004c00380031ac20b5401e80008007004401b846f01ae00c42f8808c800300440098067001a04a400b80011a1208dc2ea877b01ce070a000c01300ce000402a800b002a050c14e80bf0005002e01387ad0015000601c806100e602fc06e8099000202b403f81ac801b004c0338105007e0064006801f0b32174411b8233041e0334055807e803f019c04280328033108413f81050032166400f859a807f2d6406a80dd0466166200fc03f00aa010400f82330136013a020c1330bba176c07d8424807f018403980bf013212ea01ec0110f2a004c03385af009a129400b8d61008200de4d88e5d14a9005e0df805301aa003421080cb051208342e880c4800f009400b80071b6500ce0768ebd028602ac0508037019a08d427c400d823e003404d8236803304740308099012d001e008879500ce00a40858109053612443738459032a00fc6b08047000e2572009c067010a01bc2dc80130096006403d4013802201bc033812900ca017406f8059022a038c00980ad097500c671f8010805f01ac04580bb01721dec059402980d609f408582ef09220afc0d0802b0535009e06e8111007a0182011c0ef023200ac0ca81bf00890066085806b013a0202009c7730ef602440194011854e14f41538aab00461e3c2d08505010a35d401a8011017a004c137808b000a0de40178adb0be6061401a80570f2a028c2298bc312ae25444aa8083010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h43 h50 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z3990,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1389 u92 92) u123 123),Z2349⟩,⟨⟨Z247,Z3545,Z247,Z247⟩,⟨Z891,Z4069,Z891,Z891⟩,Z1585,(R Z2589 u122 122)⟩,⟨⟨Z444,Z3758,Z444,Z444⟩,Z1030,(R u37 Z1876 37),Z2786⟩,⟨⟨(R Z567 u28 28),Z3909,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1199,(R Z2143 u58 58),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z774,(R Z4009 u43 43),Z774,Z774⟩,(R Z1494 u94 94),Z2375⟩,⟨⟨(R u7 Z304 7),Z3591,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z911,Z4093,Z911,Z911⟩,Z1642,(R Z2646 u123 123)⟩,⟨⟨Z470,Z3816,Z470,Z470⟩,(R Z1075 u69 69),(R u37 Z1907 37),Z2810⟩,⟨⟨Z602,Z3931,Z602,Z602⟩,Z1227,Z2223,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z801,(R Z4028 u50 50),Z801,Z801⟩,Z1511,Z2439⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z952,Z4125,Z952,Z952⟩,Z1712,(R u124 Z2688 124)⟩,⟨⟨Z489,Z3841,Z489,Z489⟩,(R Z1126 u94 94),(R u37 (R u7 Z1973 7) 37),Z2862⟩,⟨⟨Z659,(R Z3952 u43 43),Z659,Z659⟩,(R u121 Z1268 121),(R u124 Z2268 124),Z3192⟩⟩,⟨⟨⟨Z153,Z3503,Z153,Z153⟩,⟨(R u65 Z843 65),Z4048,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u63 Z1557 63),Z2486⟩,⟨⟨Z387,Z3703,Z387,Z387⟩,⟨(R Z991 u28 28),Z4149,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1817,(R u101 Z2742 101)⟩,⟨⟨Z531,Z3884,Z531,Z531⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨(R Z704 u94 94),Z3971,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1313 u58 58),Z2325,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z3994,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1393 u123 123),Z2356⟩,⟨⟨Z267,Z3564,Z267,Z267⟩,⟨Z897,(R Z4073 u50 50),Z897,Z897⟩,(R Z1604 u127 127),Z2594⟩,⟨⟨Z451,Z3762,Z451,Z451⟩,(R Z1047 u5 5),(R u101 Z1889 101),Z2792⟩,⟨⟨(R Z571 u28 28),Z3914,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1205,(R Z2166 u122 122),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z778,Z4013,Z778,Z778⟩,(R Z1498 u94 94),Z2379⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3598,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z917,Z4099,Z917,Z917⟩,(R (R Z1655 u92 92) u94 94),(R (R (R Z2671 u36 36) u50 50) u60 60)⟩,⟨⟨Z477,Z3822,Z477,Z477⟩,Z1099,(R u37 Z1913 37),(R u63 Z2817 63)⟩,⟨⟨(R Z621 u5 5),Z3939,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1233,Z2253,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨Z808,Z4034,Z808,Z808⟩,Z1515,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z343 7),Z3661,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z961,Z4133,Z961,Z961⟩,(R u100 Z1750 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64)⟩,⟨⟨Z678,Z3956,Z678,Z678⟩,(R u121 Z1276 121),(R u37 Z2285 37),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3510,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z853 65),Z4054,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u63 Z1563 63),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z398 1),Z3712,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1002,(R Z4156 u50 50),Z1002,Z1002⟩,(R u100 Z1853 100),Z2755⟩,⟨⟨Z541,Z3896,Z541,Z541⟩,(R u71 Z1174 71),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z713 7),Z3975,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1338 u92 92) u122 122),Z2335,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4000,Z761,Z761⟩,Z1470,Z2365⟩,⟨⟨Z284,Z3570,Z284,Z284⟩,⟨Z903,Z4085,Z903,Z903⟩,Z1614,Z2624⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,Z1053,(R u101 Z1895 101),Z2796⟩,⟨⟨Z577,(R Z3923 u43 43),Z577,Z577⟩,Z1213,Z2198,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z790,Z4019,Z790,Z790⟩,Z1503,(R u63 Z2392 63)⟩,⟨⟨(R u71 Z327 71),Z3613,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z926,(R Z4116 u43 43),Z926,Z926⟩,(R u37 (R u1 Z1666 1) 37),(R u124 Z2678 124)⟩,⟨⟨Z481,Z3826,Z481,Z481⟩,Z1109,(R u101 Z1936 101),Z2833⟩,⟨⟨Z631,Z3943,Z631,Z631⟩,(R u57 Z1244 57),(R u100 Z2258 100),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3460,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4039,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1519,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z362 71),Z3668,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z968,Z4138,Z968,Z968⟩,Z1755,(R u37 Z2710 37)⟩,⟨⟨(R Z515 u43 43),Z3876,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u7 Z1145 7),Z2031,(R Z2885 u64 64)⟩,⟨⟨Z689,Z3962,Z689,Z689⟩,Z1288,(R u101 Z2304 101),(R u63 Z3230 63)⟩⟩,⟨⟨⟨Z181,Z3521,Z181,Z181⟩,⟨Z865,Z4058,Z865,Z865⟩,(R u63 Z1568 63),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z421 65),Z3735,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1019,(R u100 Z1866 100),Z2768⟩,⟨⟨Z547,Z3900,Z547,Z547⟩,Z1187,(R u121 Z2109 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z720 7),Z3981,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1355,Z2341,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z769,Z4004,Z769,Z769⟩,Z1485,Z2370⟩,⟨⟨Z290,Z3577,Z290,Z290⟩,⟨Z907,Z4089,Z907,Z907⟩,(R Z1630 u64 64),(R Z2641 u123 123)⟩,⟨⟨Z460,Z3792,Z460,Z460⟩,Z1060,(R u101 Z1901 101),Z2802⟩,⟨⟨(R Z596 u92 92),(R Z3927 u50 50),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1221,(R Z2219 u123 123),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,Z4024,Z796,Z796⟩,Z1507,(R Z2434 u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3617,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z943,(R Z4120 u50 50),Z943,Z943⟩,(R u101 (R u65 Z1692 65) 101),(R u100 Z2683 100)⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,Z1118,(R u101 Z1941 101),(R Z2857 u127 127)⟩,⟨⟨(R Z647 u69 69),Z3947,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1251 57),(R u124 (R u100 Z2263 100) 124),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z827 1),Z4043,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1553,Z2477⟩,⟨⟨(R u71 Z368 71),Z3691,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z973,(R Z4143 u43 43),Z973,Z973⟩,Z1763,(R u101 Z2729 101)⟩,⟨⟨Z523,Z3880,Z523,Z523⟩,(R u71 Z1158 71),(R u100 Z2055 100),Z2908⟩,⟨⟨(R Z699 u94 94),Z3966,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1309 u28 28),(R u101 Z2313 101),(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3528,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z876,Z4063,Z876,Z876⟩,Z1580,Z2574⟩,⟨⟨(R u65 Z430 65),Z3754,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1023,(R u100 Z1870 100),Z2780⟩,⟨⟨Z555,Z3904,Z555,Z555⟩,Z1195,(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z733 71),Z3985,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1365 u28 28),Z2345,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z3991 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1390 u92 92) u123 123),Z2351⟩,⟨⟨Z261,Z3550,Z261,Z261⟩,⟨Z892,Z4070,Z892,Z892⟩,Z1590,(R Z2591 u122 122)⟩,⟨⟨Z446,Z3759,Z446,Z446⟩,Z1032,(R u37 Z1883 37),Z2788⟩,⟨⟨Z568,Z3910,Z568,Z568⟩,Z1200,Z2148,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z775,Z4010,Z775,Z775⟩,(R Z1495 u94 94),Z2376⟩,⟨⟨(R u7 Z305 7),Z3593,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z913,Z4094,Z913,Z913⟩,Z1652,Z2647⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,Z1076,(R u37 Z1909 37),(R u63 Z2811 63)⟩,⟨⟨Z605,Z3932,Z605,Z605⟩,Z1229,Z2236,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z802,Z4029,Z802,Z802⟩,Z1512,Z2440⟩,⟨⟨(R u7 Z340 7),Z3635,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z954,Z4128,Z954,Z954⟩,Z1730,(R u100 Z2689 100)⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R Z1127 u94 94),(R u37 (R u7 Z1974 7) 37),Z2865⟩,⟨⟨Z673,Z3953,Z673,Z673⟩,(R u121 Z1270 121),(R u124 (R u100 Z2269 100) 124),Z3198⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,⟨(R u65 Z845 65),Z4050,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1559,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z992 u28 28),Z4151,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u100 Z1846 100),(R u101 Z2745 101)⟩,⟨⟨Z535,Z3885,Z535,Z535⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z705,(R Z3972 u43 43),Z705,Z705⟩,(R (R Z1314 u28 28) u58 58),Z2329,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z3995,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1447,Z2359⟩,⟨⟨(R Z269 u5 5),Z3566,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z899,Z4074,Z899,Z899⟩,(R Z1605 u127 127),Z2615⟩,⟨⟨Z452,Z3763,Z452,Z452⟩,(R Z1049 u5 5),(R u101 Z1890 101),Z2793⟩,⟨⟨(R Z572 u28 28),Z3920,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1209,(R Z2167 u122 122),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z780,Z4015,Z780,Z780⟩,Z1499,Z2381⟩,⟨⟨(R u71 Z320 71),Z3599,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z919,Z4100,Z919,Z919⟩,(R Z1656 u94 94),Z2674⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,Z1102,(R u101 Z1932 101),(R u63 Z2821 63)⟩,⟨⟨(R Z624 u5 5),Z3940,(R Z624 u5 5),(R Z624 u5 5)⟩,Z1235,(R u124 Z2255 124),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨Z809,Z4035,Z809,Z809⟩,Z1516,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z344 7),Z3663,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z964,(R Z4134 u50 50),Z964,Z964⟩,(R u100 Z1752 100),Z2700⟩,⟨⟨Z494,Z3873,Z494,Z494⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64)⟩,⟨⟨Z679,Z3958,Z679,Z679⟩,(R u121 Z1277 121),(R u37 Z2291 37),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z178,Z3512,Z178,Z178⟩,⟨(R u65 Z856 65),Z4055,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1564,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z402 1),Z3713,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1003,Z4158,Z1003,Z1003⟩,(R u100 Z1854 100),Z2757⟩,⟨⟨Z543,Z3897,Z543,Z543⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z714 7),Z3976,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1339 u94 94) u122 122),Z2336,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,Z4001,Z764,Z764⟩,Z1471,Z2366⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,⟨Z904,Z4086,Z904,Z904⟩,(R Z1627 u28 28),Z2630⟩,⟨⟨Z456,Z3786,Z456,Z456⟩,Z1054,(R u101 Z1896 101),Z2797⟩,⟨⟨(R Z593 u92 92),(R Z3924 u43 43),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1215,Z2200,Z3105⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3430,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z791,Z4020,Z791,Z791⟩,Z1504,(R Z2404 u43 43)⟩,⟨⟨(R u71 Z328 71),Z3614,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z928,(R Z4117 u43 43),Z928,Z928⟩,(R u37 (R u1 Z1672 1) 37),Z2680⟩,⟨⟨Z482,Z3827,Z482,Z482⟩,Z1112,(R u101 Z1937 101),Z2845⟩,⟨⟨Z635,Z3944,Z635,Z635⟩,(R u57 Z1245 57),(R u124 Z2259 124),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z4040,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1520,Z2471⟩,⟨⟨(R u71 Z365 71),Z3670,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z969,(R Z4140 u43 43),Z969,Z969⟩,Z1756,(R u37 Z2712 37)⟩,⟨⟨(R Z519 u43 43),Z3877,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u7 Z1146 7),(R Z2034 u36 36),Z2887⟩,⟨⟨Z691,Z3963,Z691,Z691⟩,Z1293,(R u101 Z2307 101),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3522,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z866,(R Z4059 u50 50),Z866,Z866⟩,(R u63 Z1569 63),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z422 65),Z3745,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1020 u92 92),(R u100 Z1867 100),Z2769⟩,⟨⟨Z548,Z3901,Z548,Z548⟩,Z1189,Z2112,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z723 7),Z3982,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1362 u28 28),Z2342,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,Z4006,Z770,Z770⟩,Z1487,Z2372⟩,⟨⟨Z293,Z3578,Z293,Z293⟩,⟨Z908,Z4090,Z908,Z908⟩,(R (R Z1631 u28 28) u64 64),(R Z2642 u123 123)⟩,⟨⟨Z461,Z3794,Z461,Z461⟩,Z1064,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R Z597 u92 92),(R Z3928 u50 50),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1222,(R Z2220 u123 123),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,Z4025,Z797,Z797⟩,Z1508,Z2435⟩,⟨⟨Z334,Z3618,Z334,Z334⟩,⟨Z945,(R Z4121 u50 50),Z945,Z945⟩,(R u101 (R u65 Z1698 65) 101),(R u124 Z2684 124)⟩,⟨⟨Z486,Z3832,Z486,Z486⟩,Z1121,Z1957,(R Z2858 u127 127)⟩,⟨⟨(R Z651 u69 69),Z3949,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1253 57),(R u100 Z2264 100),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z830 1),(R Z4044 u50 50),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1554,Z2483⟩,⟨⟨(R u71 Z369 71),Z3692,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z976,(R Z4145 u43 43),Z976,Z976⟩,Z1765,(R u101 Z2732 101)⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,(R u71 Z1161 71),(R u100 Z2056 100),Z2909⟩,⟨⟨(R Z701 u94 94),Z3967,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3531,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z878,Z4065,Z878,Z878⟩,Z1581,Z2580⟩,⟨⟨Z436,Z3755,Z436,Z436⟩,Z1025,(R u37 Z1873 37),Z2781⟩,⟨⟨Z557,Z3905,Z557,Z557⟩,Z1196,(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z736 71),Z3986,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1366 u28 28),Z2346,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z3992,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1391 u92 92) u123 123),Z2353⟩,⟨⟨Z263,Z3551,Z263,Z263⟩,⟨Z894,(R Z4071 u43 43),Z894,Z894⟩,Z1591,(R Z2592 u122 122)⟩,⟨⟨Z447,Z3760,Z447,Z447⟩,Z1041,(R u37 Z1885 37),Z2790⟩,⟨⟨(R Z569 u28 28),Z3912,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1201,Z2156,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R Z4011 u50 50),Z776,Z776⟩,(R Z1496 u94 94),Z2377⟩,⟨⟨(R u7 Z306 7),Z3594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z914,Z4095,Z914,Z914⟩,(R (R Z1653 u92 92) u94 94),Z2654⟩,⟨⟨Z473,Z3820,Z473,Z473⟩,Z1097,(R u37 Z1910 37),Z2813⟩,⟨⟨Z609,Z3935,Z609,Z609⟩,Z1231,(R u100 Z2251 100),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z804,Z4030,Z804,Z804⟩,Z1513,Z2442⟩,⟨⟨(R u7 Z341 7),Z3645,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z956,Z4129,Z956,Z956⟩,(R (R Z1735 u36 36) u50 50),(R u124 (R u100 Z2690 100) 124)⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,(R Z1128 u94 94),(R u101 (R u71 Z1988 71) 101),Z2869⟩,⟨⟨Z674,(R Z3954 u50 50),Z674,Z674⟩,(R u121 Z1271 121),Z2276,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z158,Z3506,Z158,Z158⟩,⟨(R u65 Z847 65),Z4051,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u63 Z1560 63),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z392 1),Z3708,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z995 u28 28),(R Z4153 u50 50),(R Z995 u28 28),(R Z995 u28 28)⟩,(R u100 Z1848 100),Z2748⟩,⟨⟨Z538,Z3886,Z538,Z538⟩,(R u71 Z1171 71),(R Z2086 u43 43),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z707 7),Z3973,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2330,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z754,Z3997,Z754,Z754⟩,Z1468,Z2361⟩,⟨⟨(R Z270 u5 5),Z3568,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z901,Z4075,Z901,Z901⟩,Z1606,Z2616⟩,⟨⟨Z453,Z3764,Z453,Z453⟩,Z1050,(R u101 Z1891 101),Z2794⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,Z1210,(R Z2168 u122 122),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z785,Z4017,Z785,Z785⟩,Z1501,Z2382⟩,⟨⟨(R u71 Z321 71),Z3602,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z922,Z4114,Z922,Z922⟩,(R (R Z1658 u92 92) u94 94),(R u124 Z2675 124)⟩,⟨⟨Z479,Z3824,Z479,Z479⟩,Z1103,(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨⟨(R Z625 u5 5),Z3941,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1239 57),Z2256,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z810,Z4036,Z810,Z810⟩,Z1517,(R Z2459 u64 64)⟩,⟨⟨Z360,Z3665,Z360,Z360⟩,⟨Z966,Z4135,Z966,Z966⟩,(R u100 Z1753 100),(R u37 Z2703 37)⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,(R u7 Z1137 7),Z2011,(R Z2883 u64 64)⟩,⟨⟨Z680,Z3960,Z680,Z680⟩,(R u121 Z1279 121),(R u37 Z2296 37),(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z179,Z3515,Z179,Z179⟩,⟨Z859,Z4056,Z859,Z859⟩,Z1565,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z415 65),Z3715,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1017 u92 92),Z4160,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z1859 100),Z2762⟩,⟨⟨Z545,Z3898,Z545,Z545⟩,Z1177,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z716 7),Z3978,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2339,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z765,Z4002,Z765,Z765⟩,Z1472,Z2367⟩,⟨⟨Z287,Z3574,Z287,Z287⟩,⟨Z905,(R Z4087 u43 43),Z905,Z905⟩,(R (R Z1628 u28 28) u64 64),Z2632⟩,⟨⟨Z457,Z3787,Z457,Z457⟩,Z1056,(R u101 Z1898 101),Z2798⟩,⟨⟨Z594,Z3925,Z594,Z594⟩,Z1219,Z2205,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z61,Z3432,Z61,Z61⟩,⟨Z794,Z4021,Z794,Z794⟩,Z1505,Z2415⟩,⟨⟨(R u71 Z330 71),Z3615,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z935,Z4118,Z935,Z935⟩,(R u37 (R u1 Z1677 1) 37),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z483,Z3828,Z483,Z483⟩,Z1114,(R u101 Z1939 101),(R Z2853 u127 127)⟩,⟨⟨Z637,Z3945,Z637,Z637⟩,(R u57 Z1248 57),(R u100 Z2260 100),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3479,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z821 1),Z4041,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1525,Z2474⟩,⟨⟨(R u71 Z366 71),Z3689,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z970,(R (R Z4141 u43 43) u50 50),Z970,Z970⟩,Z1757,(R u37 Z2716 37)⟩,⟨⟨Z520,Z3878,Z520,Z520⟩,(R u7 Z1148 7),(R u100 Z2049 100),Z2894⟩,⟨⟨Z693,Z3964,Z693,Z693⟩,Z1296,(R u101 Z2310 101),(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3524,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z869,Z4060,Z869,Z869⟩,(R u63 Z1571 63),Z2537⟩,⟨⟨(R u65 Z424 65),Z3746,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1021 u92 92),(R u100 Z1868 100),Z2773⟩,⟨⟨Z550,Z3902,Z550,Z550⟩,Z1191,Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z725 7),Z3983,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1363 u28 28),Z2343,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,Z4007,Z771,Z771⟩,Z1488,Z2373⟩,⟨⟨(R Z296 u69 69),Z3579,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z909,(R Z4091 u50 50),Z909,Z909⟩,(R (R Z1632 u28 28) u64 64),(R Z2644 u123 123)⟩,⟨⟨Z467,Z3795,Z467,Z467⟩,Z1067,Z1905,Z2807⟩,⟨⟨(R Z598 u92 92),Z3929,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1224,(R Z2221 u123 123),(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,(R Z4026 u43 43),Z798,Z798⟩,Z1509,Z2436⟩,⟨⟨(R u7 Z335 7),Z3619,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z947,Z4122,Z947,Z947⟩,(R u101 (R u65 Z1703 65) 101),(R u100 Z2685 100)⟩,⟨⟨Z487,Z3833,Z487,Z487⟩,(R Z1123 u94 94),(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨Z652,Z3950,Z652,Z652⟩,(R u57 Z1254 57),(R u124 Z2265 124),Z3186⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z833,Z4045,Z833,Z833⟩,Z1555,Z2484⟩,⟨⟨(R u71 Z370 71),Z3696,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z982,(R Z4147 u50 50),Z982,Z982⟩,(R (R Z1787 u36 36) u43 43),(R u101 Z2736 101)⟩,⟨⟨Z526,Z3882,Z526,Z526⟩,(R u71 Z1163 71),Z2061,(R u57 Z2919 57)⟩,⟨⟨(R Z702 u94 94),Z3969,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3534,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z881,Z4066,Z881,Z881⟩,Z1582,Z2583⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,Z1027,(R u37 Z1874 37),Z2783⟩,⟨⟨Z559,Z3906,Z559,Z559⟩,Z1197,(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z739 71),Z3988,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1378,Z2347,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3338,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R Z3993 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1392 u92 92) u123 123),Z2354⟩,⟨⟨Z264,Z3563,Z264,Z264⟩,⟨Z895,Z4072,Z895,Z895⟩,(R Z1603 u127 127),(R Z2593 u122 122)⟩,⟨⟨Z450,Z3761,Z450,Z450⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),Z2791⟩,⟨⟨(R Z570 u28 28),Z3913,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1202,(R Z2164 u122 122),(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z777,Z4012,Z777,Z777⟩,(R Z1497 u94 94),Z2378⟩,⟨⟨(R u7 Z314 7),Z3596,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z915,Z4096,Z915,Z915⟩,(R (R Z1654 u92 92) u94 94),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,⟨⟨Z476,Z3821,Z476,Z476⟩,Z1098,(R u37 Z1912 37),(R u63 Z2815 63)⟩,⟨⟨(R Z620 u5 5),Z3936,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1232,(R u124 Z2252 124),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3449,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z807,Z4032,Z807,Z807⟩,Z1514,Z2444⟩,⟨⟨(R u7 Z342 7),Z3651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z958,(R Z4132 u43 43),Z958,Z958⟩,(R u100 Z1749 100),(R u124 Z2691 124)⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,Z1129,(R u101 (R u71 Z1997 71) 101),Z2875⟩,⟨⟨Z675,Z3955,Z675,Z675⟩,(R u121 Z1274 121),(R u37 Z2278 37),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3508,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z849 65),Z4052,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u63 Z1562 63),(R Z2511 u50 50)⟩,⟨⟨(R u1 Z395 1),Z3710,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z996 u28 28),(R Z4154 u50 50),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u100 Z1850 100),Z2753⟩,⟨⟨Z540,Z3895,Z540,Z540⟩,(R u71 Z1172 71),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z710 7),(R Z3974 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2332,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z3999,Z758,Z758⟩,Z1469,Z2362⟩,⟨⟨(R Z272 u5 5),Z3569,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z902,Z4077,Z902,Z902⟩,Z1608,Z2619⟩,⟨⟨Z454,Z3769,Z454,Z454⟩,Z1051,(R u101 Z1892 101),Z2795⟩,⟨⟨Z576,Z3922,Z576,Z576⟩,Z1212,(R Z2169 u122 122),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,Z4018,Z787,Z787⟩,Z1502,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z322 71),Z3604,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z924,Z4115,Z924,Z924⟩,Z1659,(R u100 Z2676 100)⟩,⟨⟨Z480,Z3825,Z480,Z480⟩,Z1105,(R u101 Z1934 101),Z2829⟩,⟨⟨Z628,Z3942,Z628,Z628⟩,(R u57 Z1242 57),(R u124 (R u100 Z2257 100) 124),(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3458,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4037,Z811,Z811⟩,Z1518,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z361 71),Z3666,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z967,Z4136,Z967,Z967⟩,(R u100 Z1754 100),(R u37 Z2706 37)⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,(R u7 Z1139 7),Z2025,(R Z2884 u64 64)⟩,⟨⟨Z682,Z3961,Z682,Z682⟩,(R u121 Z1280 121),Z2299,(R u63 Z3229 63)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3519,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z864,(R Z4057 u43 43),Z864,Z864⟩,(R u63 Z1566 63),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z418 65),Z3733,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1018 u92 92),Z4163,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u100 Z1865 100),Z2767⟩,⟨⟨Z546,Z3899,Z546,Z546⟩,Z1182,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z719 7),Z3980,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1341,Z2340,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,Z4003,Z768,Z768⟩,Z1473,Z2368⟩,⟨⟨Z288,Z3575,Z288,Z288⟩,⟨Z906,(R Z4088 u43 43),Z906,Z906⟩,(R (R Z1629 u28 28) u64 64),Z2636⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,Z1058,(R u101 Z1899 101),Z2799⟩,⟨⟨(R Z595 u92 92),Z3926,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1220,(R Z2217 u123 123),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,Z4023,Z795,Z795⟩,Z1506,(R Z2432 u127 127)⟩,⟨⟨(R u71 Z331 71),Z3616,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z940,Z4119,Z940,Z940⟩,(R u37 (R u1 Z1678 1) 37),(R u124 Z2682 124)⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,Z1115,(R u101 Z1940 101),(R Z2856 u127 127)⟩,⟨⟨Z644,Z3946,Z644,Z644⟩,(R u57 Z1250 57),(R u124 Z2261 124),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3481,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R Z4042 u43 43),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1526,Z2475⟩,⟨⟨(R u71 Z367 71),Z3690,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z971,(R Z4142 u43 43),Z971,Z971⟩,Z1758,Z2722⟩,⟨⟨Z522,Z3879,Z522,Z522⟩,Z1151,Z2053,Z2898⟩,⟨⟨Z696,Z3965,Z696,Z696⟩,Z1305,(R u101 Z2311 101),(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨Z184,Z3525,Z184,Z184⟩,⟨Z875,Z4061,Z875,Z875⟩,(R u63 Z1572 63),Z2570⟩,⟨⟨(R u65 Z428 65),Z3752,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1022 u92 92),(R u100 Z1869 100),(R Z2776 u50 50)⟩,⟨⟨Z553,Z3903,Z553,Z553⟩,Z1193,Z2124,(R u121 Z2941 121)⟩,⟨⟨Z728,Z3984,Z728,Z728⟩,(R Z1364 u28 28),Z2344,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z772,Z4008,Z772,Z772⟩,Z1489,Z2374⟩,⟨⟨(R u7 Z303 7),Z3589,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z910,(R Z4092 u50 50),Z910,Z910⟩,Z1641,(R Z2645 u123 123)⟩,⟨⟨Z469,Z3803,Z469,Z469⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u63 Z2808 63)⟩,⟨⟨Z599,Z3930,Z599,Z599⟩,Z1225,(R Z2222 u123 123),(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z800,Z4027,Z800,Z800⟩,Z1510,Z2437⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z948,Z4124,Z948,Z948⟩,(R u101 (R u65 Z1704 65) 101),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z488,Z3835,Z488,Z488⟩,(R Z1124 u94 94),(R u37 (R u7 Z1971 7) 37),Z2860⟩,⟨⟨Z656,Z3951,Z656,Z656⟩,(R u121 Z1265 121),(R u124 (R u100 Z2266 100) 124),Z3187⟩⟩,⟨⟨⟨Z152,Z3501,Z152,Z152⟩,⟨(R u65 Z840 65),Z4046,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1556,Z2485⟩,⟨⟨Z386,Z3701,Z386,Z386⟩,⟨Z986,Z4148,Z986,Z986⟩,(R u100 Z1799 100),(R u101 Z2740 101)⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,(R u71 Z1165 71),Z2064,(R u57 Z2920 57)⟩,⟨⟨(R Z703 u94 94),Z3970,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z188,Z3540,Z188,Z188⟩,⟨(R Z887 u50 50),Z4068,(R Z887 u50 50),(R Z887 u50 50)⟩,Z1584,(R Z2588 u122 122)⟩,⟨⟨Z443,Z3757,Z443,Z443⟩,Z1028,(R u37 Z1875 37),Z2784⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,Z1198,(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z740 71),Z3989,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1388 u92 92),Z2348,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
