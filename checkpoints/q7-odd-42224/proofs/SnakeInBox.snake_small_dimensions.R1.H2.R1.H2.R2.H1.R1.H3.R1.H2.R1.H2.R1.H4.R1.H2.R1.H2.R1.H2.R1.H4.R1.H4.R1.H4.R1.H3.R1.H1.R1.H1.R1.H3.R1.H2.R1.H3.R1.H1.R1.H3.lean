import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2364639 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140202833862815) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 121508719730837) (lf 16980598971) (lf 121508719730837) (lf 121508719730837)) (node (lf 12148170915) (lf 12215091228) (lf 12148170915) (lf 12148170915)) (node (lf 1026932878448541828) (lf 17047519332) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 13221798021) (lf 1603340847750348836) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1148555359906676926) (lf 1351717) (lf 1351717)) (node (lf 103366241058964) (lf 12483739706) (lf 103366241058964) (lf 103366241058964)) (lf 14832738501)) (node (node (lf 10134659219) (lf 62129722662957) (lf 10134659219) (lf 10134659219)) (node (lf 15503581351) (lf 3359035) (lf 15503581351) (lf 15503581351)) (node (lf 140200686117051) (lf 17047175226) (lf 140200686117051) (lf 140200686117051)) (lf 14698602707)) (node (node (lf 14429642899) (lf 1657386792662171696) (lf 14429642899) (lf 14429642899)) (node (lf 6936768500368374268044) (lf 3416479) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 141300197630113) (lf 2080975) (lf 141300197630113) (lf 141300197630113)) (lf 9224371956933029675162))) (node (node (node (lf 1204359) (lf 141302345474257) (lf 1204359) (lf 1204359)) (node (lf 12819095703) (lf 2072701) (lf 12819095703) (lf 12819095703)) (node (lf 12282388627) (lf 13892943916) (lf 12282388627) (lf 12282388627)) (lf 1695949)) (node (node (lf 1630343) (lf 1071984270166999238) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 141304358772929) (lf 11611185315) (lf 11611185315)) (node (lf 104465887019174) (lf 1491016) (lf 104465887019174) (lf 104465887019174)) (lf 909391)) (node (node (lf 10182981046450943836164) (lf 139104127590605) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11208532105) (lf 3391845) (lf 11208532105) (lf 11208532105)) (node (lf 140200686117039) (lf 1597512) (lf 140200686117039) (lf 140200686117039)) (lf 121510330785941)) (node (node (lf 118209782145171) (lf 9445818464106941382832) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 11543830572) (lf 12819226791) (lf 12819226791)) (node (lf 1153027620096835744) (lf 17047388244) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 139103053766869))) (node (node (node (lf 873787397950718084) (lf 1153045214564843680) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15100813471) (lf 141304224768221) (lf 15100813471) (lf 15100813471)) (node (lf 20669964324) (lf 17047060524) (lf 20669964324) (lf 20669964324)) (lf 1794255)) (node (node (lf 95118293082253) (lf 15638257893) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056197) (lf 3416479) (lf 12148056197) (lf 12148056197)) (node (lf 172627486793770) (lf 15033876576) (lf 172627486793770) (lf 172627486793770)) (lf 1958095)) (node (node (lf 117110136283283) (lf 1957999) (lf 117110136283283) (lf 117110136283283)) (node (lf 127555161342116) (lf 3408241) (lf 127555161342116) (lf 127555161342116)) (node (lf 140200551833759) (lf 15033983072) (lf 140200551833759) (lf 140200551833759)) (lf 120960574849172)) (node (node (lf 10738647188) (lf 2056371) (lf 10738647188) (lf 10738647188)) (node (lf 12953460911) (lf 1597575) (lf 12953460911) (lf 12953460911)) (node (lf 1859779) (lf 16107880560) (lf 1859779) (lf 1859779)) (lf 139103322218701))) (node (node (node (lf 10000375941) (lf 15504007331) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 1139548160517701820) (lf 15100813457) (lf 15100813457)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (lf 1925339)) (node (node (lf 10805715081) (lf 16040960235) (lf 10805715081) (lf 10805715081)) (node (lf 11745419427) (lf 3391797) (lf 11745419427) (lf 11745419427)) (node (lf 139101174472877) (lf 16912924796) (lf 139101174472877) (lf 139101174472877)) (lf 1080978823360118928)) (node (node (lf 14295408773) (lf 140203773485231) (lf 14295408773) (lf 14295408773)) (node (lf 1400875) (lf 3449251) (lf 1400875) (lf 1400875)) (node (lf 175926223028272) (lf 15033172040) (lf 175926223028272) (lf 175926223028272)) (lf 6510256201)) (node (node (lf 1269787) (lf 137454121795762) (lf 1269787) (lf 1269787)) (node (lf 12953460881) (lf 1753095) (lf 12953460881) (lf 12953460881)) (node (lf 125908377247941) (lf 15436873824) (lf 125908377247941) (lf 125908377247941)) (lf 9298154428528259072156)))) (node (node (node (node (lf 1106053) (lf 1843297) (lf 1106053) (lf 1106053)) (node (lf 121508719730829) (lf 17114816747) (lf 121508719730829) (lf 121508719730829)) (node (lf 12148170899) (lf 17046929436) (lf 12148170899) (lf 12148170899)) (node (lf 963883583311200390) (lf 2080998) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 1122439) (lf 1062977070778040516) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 141304359002337) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015642841255) (lf 12886392896) (lf 105015642841255) (lf 105015642841255)) (lf 15906480325)) (node (node (lf 12013723795) (lf 68727060930605) (lf 12013723795) (lf 12013723795)) (node (lf 15503646887) (lf 3408193) (lf 15503646887) (lf 15503646887)) (node (lf 106115691372719) (lf 12885491776) (lf 106115691372719) (lf 106115691372719)) (lf 14430134419)) (node (node (lf 12282224791) (lf 1657386792527724592) (lf 12282224791) (lf 12282224791)) (node (lf 8707709976289488486540) (lf 3441021) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 869299194305052832) (lf 14363033684) (lf 869299194305052832) (lf 869299194305052832)) (lf 1810525))) (node (node (node (lf 1335431) (lf 123709890896033) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 25502392428) (lf 1318945) (lf 1318945)) (node (lf 12550824099) (lf 14362705964) (lf 12550824099) (lf 12550824099)) (lf 1679555)) (node (node (lf 9731907717) (lf 1071984270166999206) (lf 9731907717) (lf 9731907717)) (node (lf 12148056227) (lf 141304224555201) (lf 12148056227) (lf 12148056227)) (node (lf 104465887019158) (lf 1695926) (lf 104465887019158) (lf 104465887019158)) (lf 1712335)) (node (node (lf 10537312403) (lf 139104127393965) (lf 10537312403) (lf 10537312403)) (node (lf 11879637129) (lf 3424613) (lf 11879637129) (lf 11879637129)) (node (lf 140200686117023) (lf 14228676692) (lf 140200686117023) (lf 140200686117023)) (lf 120960574963908)) (node (node (lf 10805764245) (lf 9445818463007429755056) (lf 10805764245) (lf 10805764245)) (node (lf 62126769446959) (lf 1490951) (lf 62126769446959) (lf 62126769446959)) (node (lf 1614019) (lf 15034138720) (lf 1614019) (lf 1614019)) (lf 123709890928845))) (node (node (node (lf 10000343173) (lf 1153045214430625952) (lf 10000343173) (lf 10000343173)) (node (lf 12953329821) (lf 141304224768189) (lf 12953329821) (lf 12953329821)) (node (lf 20669964308) (lf 12215287860) (lf 20669964308) (lf 20669964308)) (lf 1925327)) (node (node (lf 918828892453707908) (lf 16175145191) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369412773) (lf 3449251) (lf 15369412773) (lf 15369412773)) (node (lf 172627486793754) (lf 15302312036) (lf 172627486793754) (lf 172627486793754)) (lf 1712209)) (node (node (lf 10537312389) (lf 1648378493627121710) (lf 10537312389) (lf 10537312389)) (node (lf 127554490237064) (lf 3457393) (lf 127554490237064) (lf 127554490237064)) (node (lf 7084410014100092207262) (lf 2080963) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122060220809366)) (node (node (lf 10067542152) (lf 1859795) (lf 10067542152) (lf 10067542152)) (node (lf 16174686383) (lf 1105992) (lf 16174686383) (lf 16174686383)) (node (lf 1613893) (lf 16913186940) (lf 1613893) (lf 1613893)) (lf 123709890863261))) (node (node (node (lf 11074117765) (lf 195720318328900) (lf 11074117765) (lf 11074117765)) (node (lf 15101075617) (lf 1153060608667254972) (lf 15101075617) (lf 15101075617)) (node (lf 103366241173668) (lf 125356405981236) (lf 103366241173668) (lf 103366241173668)) (lf 1053962173398220994)) (node (node (lf 11879587985) (lf 16846282987) (lf 11879587985) (lf 11879587985)) (node (lf 12282290339) (lf 3424565) (lf 12282290339) (lf 12282290339)) (node (lf 9298010295745849426076) (lf 2080950) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14430150867)) (node (node (lf 14295670933) (lf 140203773452463) (lf 14295670933) (lf 14295670933)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (node (lf 175926223028256) (lf 1884232) (lf 175926223028256) (lf 175926223028256)) (lf 794709)) (node (node (lf 837756402579759250) (lf 17114833147) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16174817457) (lf 1753223) (lf 16174817457) (lf 16174817457)) (node (lf 117111747289221) (lf 17047486560) (lf 117111747289221) (lf 117111747289221)) (lf 9298167940976408625308)))) (node (node (node (node (lf 1335429) (lf 141302345490653) (lf 1335429) (lf 1335429)) (node (lf 6936696433977169445004) (lf 17114816731) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12550856883) (lf 105564659515436) (lf 12550856883) (lf 12550856883)) (node (lf 1035941177349128326) (lf 17047617648) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 1237127) (lf 1062977070778040484) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 141304358904033) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015642841239) (lf 1491011) (lf 105015642841239) (lf 105015642841239)) (lf 13758931085)) (node (node (lf 1220629) (lf 68726792429613) (lf 1220629) (lf 1220629)) (node (lf 127005875298467) (lf 3522881) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691372703) (lf 14362869824) (lf 106115691372703) (lf 106115691372703)) (lf 8043744303020015894674)) (node (node (lf 14429708439) (lf 132507192107185) (lf 14429708439) (lf 14429708439)) (node (lf 8707709976289488437388) (lf 3539325) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1153027620231151776) (lf 123159530176596) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 123709890978005))) (node (node (node (lf 1597587) (lf 141302345474209) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 25502392412) (lf 53330676293661) (lf 53330676293661)) (node (lf 6863008549520194945170) (lf 123156845821996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1794253)) (node (node (lf 1122437) (lf 1044962122311188646) (lf 1122437) (lf 1122437)) (node (lf 15369281699) (lf 3162371) (lf 15369281699) (lf 15369281699)) (node (lf 100617260679318) (lf 14228570196) (lf 100617260679318) (lf 100617260679318)) (lf 1695943)) (node (node (lf 12147925139) (lf 9298240007368015970476) (lf 12147925139) (lf 12147925139)) (node (lf 15637717129) (lf 3457381) (lf 15637717129) (lf 15637717129)) (node (lf 140200551866551) (lf 1753155) (lf 140200551866551) (lf 140200551866551)) (lf 120960574963860)) (node (node (lf 87970997764232) (lf 2056419) (lf 87970997764232) (lf 87970997764232)) (node (lf 62126769446957) (lf 1491079) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630403) (lf 15302574180) (lf 1630403) (lf 1630403)) (lf 139103322218709))) (node (node (node (lf 11074084997) (lf 15504023779) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454621) (lf 1153060609606910172) (lf 123708011454621) (lf 123708011454621)) (node (lf 169328347742228) (lf 116560312827956) (lf 169328347742228) (lf 169328347742228)) (lf 1794243)) (node (node (lf 1433745) (lf 16175145189) (lf 1433745) (lf 1433745)) (node (lf 15369281669) (lf 3547567) (lf 15369281669) (lf 15369281669)) (node (lf 139101174472885) (lf 1884342) (lf 139101174472885) (lf 139101174472885)) (lf 132506252353681)) (node (node (lf 14295474325) (lf 140203907735783) (lf 14295474325) (lf 14295474325)) (node (lf 127555161342088) (lf 3482023) (lf 127555161342088) (lf 127555161342088)) (node (lf 9371810785588751483038) (lf 14227767368) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 118211594469526)) (node (node (lf 10738647176) (lf 1859763) (lf 10738647176) (lf 10738647176)) (node (lf 12953460909) (lf 1695879) (lf 12953460909) (lf 12953460909)) (node (lf 55531042054213) (lf 2080982) (lf 55531042054213) (lf 55531042054213)) (lf 139103053717709))) (node (node (node (lf 11074183301) (lf 195720318328868) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 1153061709118554334) (lf 2885984291) (lf 2885984291)) (node (lf 103366241173652) (lf 15436513332) (lf 103366241173652) (lf 103366241173652)) (lf 14027432133)) (node (node (lf 7674638256168252833928) (lf 1941613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15503515811) (lf 3473717) (lf 15503515811) (lf 15503515811)) (node (lf 1564735) (lf 13893058618) (lf 1564735) (lf 1564735)) (lf 14698586323)) (node (node (lf 7822230220957683957892) (lf 9372026984762365821102) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130304812916909) (lf 3375485) (lf 130304812916909) (lf 130304812916909)) (node (lf 175926222913568) (lf 2080840) (lf 175926222913568) (lf 175926222913568)) (lf 696393)) (node (node (lf 18143888236565) (lf 16980599019) (lf 18143888236565) (lf 18143888236565)) (node (lf 16174686353) (lf 15033491552) (lf 16174686353) (lf 16174686353)) (node (lf 125908377182341) (lf 131956697071716) (lf 125908377182341) (lf 125908377182341)) (lf 123710025195735)))) (node (node (node (node (lf 1597573) (lf 123710025212065) (lf 1597573) (lf 1597573)) (node (lf 12819112095) (lf 17114816699) (lf 12819112095) (lf 12819112095)) (node (lf 12282388643) (lf 13087637548) (lf 12282388643) (lf 12282388643)) (lf 5436416069)) (node (node (lf 1368199) (lf 1044961022799544484) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 141304358904001) (lf 55528894275589) (lf 55528894275589)) (node (lf 855784546461073558) (lf 1597622) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738445)) (node (node (lf 29139004465171) (lf 139104127639781) (lf 29139004465171) (lf 29139004465171)) (node (lf 127005875364007) (lf 3318163) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200686117047) (lf 17047224384) (lf 140200686117047) (lf 140200686117047)) (lf 1744981)) (node (node (lf 14429905047) (lf 9445818464107209818288) (lf 14429905047) (lf 14429905047)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (node (lf 1153027620231053472) (lf 15436775508) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 139103322218715))) (node (node (node (lf 1597603) (lf 1153045214564941984) (lf 1597603) (lf 1597603)) (node (lf 12953329823) (lf 141304224768237) (lf 12953329823) (lf 12953329823)) (node (lf 1482805) (lf 125355869110316) (lf 1482805) (lf 1482805)) (lf 1925325)) (node (node (lf 1187977) (lf 1071983720075411622) (lf 1187977) (lf 1187977)) (node (lf 11611185285) (lf 3293443) (lf 11611185285) (lf 11611185285)) (node (lf 104465886920854) (lf 1753270) (lf 104465886920854) (lf 104465886920854)) (lf 1827023)) (node (node (lf 14295408787) (lf 9298226494919463764140) (lf 14295408787) (lf 14295408787)) (node (lf 96768164659336) (lf 3309935) (lf 96768164659336) (lf 96768164659336)) (node (lf 140200551833775) (lf 1753283) (lf 140200551833775) (lf 140200551833775)) (lf 117112082825364)) (node (node (lf 87970997764232) (lf 2056403) (lf 87970997764232) (lf 87970997764232)) (node (lf 11879702701) (lf 12483354682) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 1884374) (lf 1728707) (lf 1728707)) (lf 123709890928797))) (node (node (node (lf 13221568645) (lf 15772475619) (lf 13221568645) (lf 13221568645)) (node (lf 12953329809) (lf 1153060609606910140) (lf 12953329809) (lf 12953329809)) (node (lf 103915996995749) (lf 14362771508) (lf 103915996995749) (lf 103915996995749)) (lf 1925315)) (node (node (lf 927837191354318982) (lf 1925227) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8412526040113556504708) (lf 3178773) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557073053) (lf 16107618416) (lf 106115557073053) (lf 106115557073053)) (lf 1080987069898670284)) (node (node (lf 12147925125) (lf 140203773485287) (lf 12147925125) (lf 12147925125)) (node (lf 127555161325704) (lf 3539313) (lf 127555161325704) (lf 127555161325704)) (node (lf 1581121) (lf 1753160) (lf 1581121) (lf 1581121)) (lf 122060220711062)) (node (node (lf 10738630792) (lf 1728691) (lf 10738630792) (lf 10738630792)) (node (lf 11879686289) (lf 14228185172) (lf 11879686289) (lf 11879686289)) (node (lf 55530236715013) (lf 125359358771296) (lf 55530236715013) (lf 55530236715013)) (lf 9298167940976811344028))) (node (node (node (lf 13221666949) (lf 195719848296484) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 1153061708313116862) (lf 11208532131) (lf 11208532131)) (node (lf 99517749035156) (lf 17047126068) (lf 99517749035156) (lf 99517749035156)) (lf 14832771277)) (node (node (lf 1812111379) (lf 68727060930661) (lf 1812111379) (lf 1812111379)) (node (lf 12282355879) (lf 3522869) (lf 12282355879) (lf 12282355879)) (node (lf 106115691405495) (lf 14362820666) (lf 106115691405495) (lf 106115691405495)) (lf 14295916691)) (node (node (lf 12282159251) (lf 1657386792662171728) (lf 12282159251) (lf 12282159251)) (node (lf 103915460010125) (lf 3391869) (lf 103915460010125) (lf 103915460010125)) (node (lf 141300197744829) (lf 1753295) (lf 141300197744829) (lf 141300197744829)) (lf 794697)) (node (node (lf 121506572181645) (lf 16980599003) (lf 121506572181645) (lf 121506572181645)) (node (lf 12282405043) (lf 2080903) (lf 12282405043) (lf 12282405043)) (node (lf 954875284410613892) (lf 138553766936676) (lf 954875284410613892) (lf 954875284410613892)) (lf 140202833862871)))))
set_option maxRecDepth 524288 in
private def p2364639 : Prog := (q (q (ReplayFast.packedGroup 6 0x5520b6c227044a068c065416b857e0cba0b3c26f039d004617e801082ab0bb40aa416585ee0b620a7c2fb029d052e17f814a827f0bcc09f416185ea0582093c029024d01fe0d6807e80eb06b403a416185e2066a007c00f0335001e003819a801b00340cd401186a200420aac3270021053e1a7801082970d4c008413f8692004209bc1950021049e0b68010823b05bc00841058316004207ac16b0021038e0b8801080030b1c00040e185aa0b4a000c2af0001036e00383ae81b306a412940cb82d605fa04ac1ab036d024e0b781c4810b05ac0c040838362097203fc16d030501d60b68184809f09ec027405d855207fc107402b8056033a025c02f074500ee17382c0806300ec170401984da08aa004c1c70512020c02e8009060a0c1c1748309003200c404980f901e2012c01b839300c6014e016807480970c1418482e901f202fa018c30905d203e40a2401980620a240e3811d06120ba4087804b0412083400c8145017e058c082813a803300bc01e8077034e0064019404b8062071c144810f0126059c0a581688063021404a816100620c24174830701f203c403f80370096014c0318396812b00c40e382890126058c040807100ce0c2a042c031038e0a24049816702ca020418382e906120a240e3809300ff03e4078803700c601b401680cb0726049a018c1470621002602e8031031a03d414481c702aa0474049807f02ce081408781c7001207741a4835701b6019c0c281d680ff043c0e38289012600240aa81450512071c049802f03ba0b3403a403180ba04540c680f5006101e603381d6806304dc04a8163026e02540f1813d02d2082409f828d05ba0b9c1608133026201e406c8085006201fc0bd4085810a038c0708045047a0284159413f827e0cf4177814f028905ee03b80710046019c1af814480df00bc036405d83ba0ca2004c009004a000c011805d00dd05560c4819103f1054603081d2829f00c401e40bf825604a403180be829704fc09d40938126026c08e408381060eca0a2c145028600da07dc14f02a200da06dc0c30759020e08a808305520632041c083022a03ec0ee80db0512043c1a1820b029603e401782ad02d201dc0a080810275052e0cf8149835606e2041c11501b6063404d808301f203c410881af03fe080417d803681070a24087809b02ce05a40a0813b010600f40a481af042103ee08a80db0512043c152818d01f6052c04d816702d2050409d81f3010600f40a481b10326099c0aa824e807b00bc01e414b81f60a94144810f035606d4105814982ce05a40a08149029604ec01b808102f506360ee8342822b076c08a4155854e03ec0b4808102aa05ee012802300d9055615380fb046a05540b3814b029200dc017807682ab06c40d5826882730914121837c826b030412d822a823b07ec0c681f6822b07741ac40e7843209e2043c12d025603a404340c9824e032408f40e5823e09dc0e740b985160b7c1314051847e0a2a027c27105fe0d4c04683b5009e0a4c0288368809f09ec18f827b076a0da41a9836107420a041ae81a502f605cc05c8381011a0a4c14782ff009e00440ef837b05560e9419d80a1014a039c0728310817309ec1b0827d06a60ed41b481e904fd023613d835306c20e841da8369011a0d1c1ae827d03d20edc04d8212811b09ec13e835306c20e8408a831f06ba02341da836903d20d8417f835304d6011402c804f022600440ef82b906f60ac410982c30722056c05c8154822b09ec1da836904de0d8413e835303d2016c0e6408d84f60d8413e8353076a0da40f483a104e2022c109837b07760c0c0468347022a0c7c09a805b0239045613d835306c20e841da836904fa07a4045821306f60ef402283bb060602341a3826f0396068c14b81390622045413f8380822b02940ce82c5022906760b981a3033a08821dec27b076a0da413e835306c207a4135c26f03990886110824107060e14119826a877709ec1a98361076a0da413e81e904de0ee602a81cc876f077c1bd428184f60d8413e8353076a0da40f4826f0395084e1378213033a072a0aac271027a04a419d40e7850209ec13880bb025a04a403180e702a901a6034812c83ab019c0ea43b584f60ece0ee835c84d703ec13543b1817604a21d7c3ab016a034c11282270346005c0bf439181220e421d6c067025a01c403a801307250b6e033812c856f08c406842ad812e03e40b340498002012415682db056d09fe13781cb04fa09fc0bc819a875702d40be8226875301940e943a780c600da079c0f3006d0ace08a82b305150e9610f82c502210e8e07a83a28727041c1c943a38152033a1d0c27d04fe066a05fc0bf006d0e7e0d181a105290e7606180d2873702fc1ccc143025d0e5e00880bb020e049a170c0e7010f021c01b42c985c20b2214dc0ab02350a5e14b829b04fa07a21c5c103009a04721a5c38b05850b661a5801085970b6416543898376075216fc2df05a1014608d811d00a20e221cac215046208aa1c9c10900210afe0dd81d2856b0ad415f4391813200da1c7c0a502210ace15982e285bf0b8416f42cd80ce0d5a162c2bd05aa0b320fac2b5058907a60f481f503350aee0f6829485670acc15d438d836a03f4134438b85c20ae21c4c0ab016200421c3c233018603520cbc19700210dae1b581df06ad) (ReplayFast.packedGroup 6 0x2d60958084815f030404240ad817a0212053c25b0109029610c80848147030c042409f8466021204ec231010902361168084811708a40424027842a0212012c3870109000e17d800305da009c012803f0259021604280010639006e06f801b016d021e01680b4810b021419a406f8242046c13a806e810b0dbc07f808506ce016c020408583ba0d6a040c233002a065203ec001062d01ee04f80d2801702ec005403981820702018c0310072035203cc0cb0449008601080f480e3019c1b9406f80f605b2027c27b009d01a60018160805308c40e2400b801600a2032c09700dd013e027808c80bb08c410a822480b30034003813e80a703b407e405184da08640d4817a8097006409040498206013408f401187160042011c02d0046016c08f80ab016606ac0424047822a0d92021c0c3046203741ce404180ce01cc0388039010d00fe13b803b83360752014c0a9019e03bc07b8036803302ac0588010802709f40c6400984320312000c00106de0e0c19a806700120de40ff802903ad0026000836f066a00240ed8366801300a40c14001821e004c034803b065e0bb40ff815100320cdc00081570552026c02e8211033e052401a80f9055a03640b48141007e0cb40048043067100fe04081ed00b204ec0aa80bd009500660ff825504660a940d68019071a0a7c13780e9075200da000c03b0652010401d803f06660c8c009832f065201a419282eb0376012419c823f00a20b9417182b50596044c08880a7043601140518173030e074405c818103d607bc0f280eb060205bc02382370001012613d82a3028900fe01d8013065201a401f804183ba0cb201fc215046204d4197815103fe06ec0b5804100ca02b4073822702a605e403c8052807701a400980c3032201a4009803f06e200ec0a382a9021a0ab40bb8063038500fe061825504660a94069838d04ea034201dc01300d20d141a682f90186022c09e814d032601fc1ab817d06da02941b9805105ba0b9417181dd007607d415a82cb026604c40ad81130222029c01f809d00fa0122052c357014a07741b140a5802601a4151827b018601fc0be836d036a07b415d817104e606f406981af04a206e2034c0690149022e009808b021a05dc1b88063038600bc07940a58652077c198406986d6019c05780c300d204b413b8107018e049c09480c300260d941ac801106ee000c0ba80fb074a00ac052830c8253076c0ef8354824f019c0c1818b024d031e13a80c302ce06c2057c12f06d5022e0618013021a05dc09481a500be018c13a814f0386034c0b3802b04a20db40ce830b048206da03dc01f044d01e61418285001d014e07382790542062412b807b001e01e40f0401386760bfc1ba806700a6022c0638347018604340098069025a00c41c28107030a052c1c0802d02ba033c0578310818f023c06383988027019c17f80c30466004c0e341c58186004c0e2405386ea0cec03380c300a6071e034812d020e052a0e2c17d033604b2097c067021903c606180f0821b030c097408f812e023c01b4017839e005c04240d980e201dc032802f006d010e13d81ff0086079c0f882570219000606c8001059d03ce07983868387030c068803704ea070612d80d2818b031411640d181a203ec05f41bf86c607641ab4013805a030c097812d002a004c018806c82cf08c406d4161805a014c0398031003a033a021c27b05460a7200cc255003101060dd83ab02aa010c020827902c2059c141816e803308cc00c40d380fe08ba00cc01901a506e611e824b061606740dbc0a504c2038408841b584ae085c117401584ea030c1168015033506c6061819b02f9057605280ed02b9066e084819a835f001c006800f029d06b612a80d2827f003c09f4177804a009c097414583da05c2027c3b5009e0a44135836880f301e40bb40f180f203c2086c079021904ae03c812a81e701e4079400780f2001a006c0790019003e03c800e821701e40a2403180f200c207dc07901f502fe03c80be810f01e4043403780f200da073c2870216039a0c2c0dd056d05c60e581cd073e06120aec17102b906ae0df811c82ff017c0964079865606b40d7807906bd039602d80e482a307fc0e18150810f034404340dd846205fa015c0f7005501d613280dc805300a403a41a980ae02c408f417783ca07ac00740a782ee029c10f41a7818605f2015c0af0055057e0af829482fb08c40be407f805201fa06ec0dd04720932044c12d011204a20d0c1bf034209dc08f41a1815602c408e4085839e07340d0808481a30094013812c802b034400a80d4834b041c1d840d7818604b205ac0b501ad0406080829a833b0d14076830a8337041c0934069821201a20bfc215016a02b4093822c82c30a140bf410d801e00340038161021a05ea078c0f901e2051401b8063025d0656061812883270cfc19083410186064603381ff025a09dc0e940d383fe0a9414e40138026007406940cb8196088a0c6c21704f1062e02c81cf002e01ca065c021019503f6120826081cb047c0728103020203f20bec215045903f60be80f481e703f4079418984ee07bc1dc4185803e02120b3c167034209aa095c145025204ac06383a68307019c1c4418185160b7c12f417f838209e20bdc11d01c609e2070c0e1057905c61a5811082df0cac0078007001a)) (q (ReplayFast.packedGroup 5 0xdc03180bc800b0dd4011800501a20224015800b029d002600a837501a200bc03f80a3018e02dc00480230062022a00ac07f04ea0212009c07f01890016016802f029e041c06840038146030c00180cf005a00bc05a80d30212041c05e80dd01be035403381ae8007030c001802f019a005405a4003818600840518003006a001407f80c7003202ac05882db028e0072002c003012e00d401480a101860084051801b018e0b6c096814700be009400280a9014a01ec1288083031e066411c823b0076004c03b804500aa00cc01e81b300d60134038823f04be0b44164821c809b0c6c1bf830f02720aca009c0c7002602340af82988077024c04040258146006c16d80c7028e04b402f8003012e00d406180210122007606e80e3010602e200dc003012e09dc00d806700da007401d401b820e042413a8003012e00d40618021014602e400d8147024a020c036801d01b9006e13a80a3017204240838003012e00d401480c300420ab40b1801b007a01dc00e80dd01aa020c04a8024800702d406982770212041c05e800300ce01340454091803a01da045c077003a053a035c0c300420dc2026c067013601ac0e781be8087026404880368033013402f8018808301040008314805300a402f804280c3018414a405780fe022a020c32d06c603fc16d8041009a015c05d816481b7009c059809d01b605b2024c0b30091039605980e4812b080c04a4011841e004204cc09900210246048801081db07f400840eb83ce0042065c20d002103260f280108137026c008408f840e0042039c1ff002101960f5801080c307c4008404b85460042012c2a9002100860108024808f019c0654023821205fa00cc0ff0736019404780d3019201b2008c00106320044025811700320464011807300c20daa011c023008d012e00083190096047c02d80468097000418c80ff06610046000831902020e2c02580010632015c008408d84ee07240468077005e02d2046c277011e025c0a1808c8103029408382788043020401780d28007000c0104031800600c2028c00300a103a600181a08187000c061408f8006023a06cc00301b100a6001802881cb000c07240b5800602d2073c00301e9038e00180e281bf000c09b40dd8006065a06bc00302390356001810481a7000c08540bf800603ea046c003017d00de0018036810b028c04640398072021203dc07b0109017602e808481030204042405180a20212065c0d70109031e0ca8084818b069c042404380860212009c0130109030e078808481830e540424015802a021205ec10d010900260048084805300a404240b981a6021205bc39d0109) (ReplayFast.packedGroup 4 0x30012000400d80210052002c00380230032005c020800703ba01640218004800f013c0078060800b00141ab40018002002400580230052003401280210026068c0168007015a039c00f802b003a005400840218042009a012c00d0049009e0578026800f0124003402d81b6001a015c087000d00a604e8006804f0304003402580ba001a011c027000d00760378006803301e40034017848e001a009c227000d003e1248006801b02cc003400b800600040728007800e00260ef800a800f001c004800c800f003402d80e9002e073403b80070086032c047801d0046004a006c04103ba002a003c065000d002603e800100ce0062003c0c900b6001c007800d01ae002200cc019057d004e14e8012804709640094021814e004a00ec2830025006e0258012803301cc009401580860362000c0010625001607580048027000c19d401180ea015a005c0030651002607381ce800b03b400840038006011c002800300ce048c034803e800b000c03380bc80070024001809f06e1000e0018005033a0c2c1a2801306da028c011800b018e0054028807c802b04f405c825100a60b5c0fa81588017028c13a80ff01720c5c128838f01c2014a002c3750146008c0028275020e00e40a7802b017e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2364639 : (runProg 5 (evenMask 217) (s2364639,get4 s2364639 0) p2364639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u52 := (R u60 (R u59 (R u44 Z3060 44) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2364639 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2418,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z697,(R u121 Z3138 121),Z697,Z697⟩,⟨(R u121 Z1270 121),(R Z3963 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1761 u100 100),(R Z4157 u63 63),(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z2567 u52 52) u58 58),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z3263 u123 123),Z864,Z864⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z4034 u27 27),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u65 Z415 65),Z2766,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z950 84),Z3589,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1583,(R Z4064 u63 63),Z1583,Z1583⟩,(R u121 Z2102 121)⟩,⟨⟨(R u76 Z523 76),(R (R Z2881 u52 52) u64 64),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1123,Z3875,Z1123,Z1123⟩,⟨Z1652,(R Z4131 u63 63),Z1652,Z1652⟩,Z2325⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2475,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z3158,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z1277 121),Z4007,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u101 Z1889 101)⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2641 u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),Z3300,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z4038 u27 27) u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u37 (R u7 Z1974 7) 37)⟩,⟨⟨(R Z462 u12 12),Z2796,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z999 84),Z3776,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1588,(R Z4080 u100 100),Z1588,Z1588⟩,Z2150⟩,⟨⟨Z535,Z2910,Z535,Z535⟩,⟨(R u71 Z1172 71),Z3902,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1658 u92 92),(R Z4139 u63 63),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2361⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2486 u108 108),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z791 76),Z3187,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z4016 u63 63),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R u101 Z1895 101)⟩,⟨⟨Z287,(R u84 Z2677 84),Z287,Z287⟩,⟨(R u84 Z904 84),Z3331,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z4043 u27 27),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u101 (R u71 Z2000 71) 101)⟩,⟨⟨Z476,Z2806,Z476,Z476⟩,⟨(R (R u84 Z1018 84) u92 92),Z3827,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1598,Z4090,Z1598,Z1598⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R u121 Z2941 121),(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,⟨(R u84 Z1213 84),Z3914,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4143 u43 43),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2369⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z2529 121),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z802 76),(R Z3209 u122 122),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1331,Z4027,Z1331,Z1331⟩,(R u101 Z1901 101)⟩,⟨⟨(R u71 Z365 71),(R u101 Z2729 101),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z944 84),Z3564,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1541,(R Z4048 u27 27),Z1541,Z1541⟩,(R Z2060 u100 100)⟩,⟨⟨(R u76 Z481 76),Z2847,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1023,Z3861,Z1023,Z1023⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4107 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u44 Z2234 44)⟩,⟨⟨Z599,(R (R (R u121 Z2945 121) u122 122) u123 123),Z599,Z599⟩,⟨(R u84 Z1225 84),(R Z3923 u43 43),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1755,(R Z4148 u51 51),Z1755,Z1755⟩,Z2380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2435,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z698,(R u121 Z3142 121),Z698,Z698⟩,⟨(R u121 Z1271 121),(R Z3979 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1813 u100 100),(R (R Z4161 u51 51) u63 63),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2588 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z3293,Z873,Z873⟩,⟨Z1378,(R Z4035 u27 27),Z1378,Z1378⟩,(R u101 Z1937 101)⟩,⟨⟨(R u65 Z427 65),Z2768,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z952 84),Z3615,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1584,(R Z4067 u100 100),Z1584,Z1584⟩,(R u121 Z2106 121)⟩,⟨⟨(R u76 Z525 76),(R (R Z2885 u52 52) u64 64),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1126,Z3876,Z1126,Z1126⟩,⟨(R Z1653 u92 92),(R Z4132 u43 43),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2476,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z758,Z758⟩,⟨(R u121 Z1279 121),(R Z4009 u43 43),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u101 Z1890 101)⟩,⟨⟨(R u84 Z179 84),(R Z2642 u123 123),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z892 84),Z3306,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z4040 u27 27),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u101 (R u71 Z1988 71) 101)⟩,⟨⟨(R u76 Z467 76),Z2799,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1002 84),Z3778,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1589,Z4086,Z1589,Z1589⟩,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u76 Z573 76),Z2911,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1191,(R Z3905 u27 27),Z1191,Z1191⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4140 u43 43),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2366⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2487 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z796 76),Z3188,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z4017 u27 27),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,(R u101 Z1896 101)⟩,⟨⟨(R Z298 u69 69),(R u84 Z2680 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z905 84),Z3333,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z4044 u27 27),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,Z2011⟩,⟨⟨(R u76 Z477 76),(R (R Z2832 u51 51) u63 63),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u84 Z1020 84) u92 92),Z3829,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1600,(R Z4102 u63 63),Z1600,Z1600⟩,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R u121 Z2942 121),(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,⟨(R u84 Z1215 84),(R Z3916 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1712,(R Z4145 u43 43),Z1712,Z1712⟩,Z2370⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2562 u49 49) u52 52) u58 58),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z803 76),(R Z3210 u122 122),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1336 u92 92) u122 122),Z4028,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R u71 Z368 71),(R u101 Z2740 101),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z945 84),Z3566,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1551,(R (R Z4049 u27 27) u63 63),Z1551,Z1551⟩,(R u121 Z2093 121)⟩,⟨⟨(R u76 Z482 76),Z2850,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1076,Z3866,Z1076,Z1076⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4109 u51 51) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨(R Z646 u69 69),(R u121 Z3132 121),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1226 84),(R Z3924 u43 43),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1756,(R Z4152 u63 63),Z1756,Z1756⟩,Z2381⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z699,(R u121 Z3143 121),Z699,Z699⟩,⟨(R u121 Z1274 121),Z4002,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1814 u100 100),(R Z4164 u63 63),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2589 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,Z3298,Z882,Z882⟩,⟨Z1379,(R Z4036 u27 27),Z1379,Z1379⟩,(R u101 Z1938 101)⟩,⟨⟨Z440,Z2771,Z440,Z440⟩,⟨Z958,Z3619,Z958,Z958⟩,⟨Z1585,(R Z4071 u43 43),Z1585,Z1585⟩,Z2112⟩,⟨⟨(R u76 Z526 76),Z2889,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1128,Z3879,Z1128,Z1128⟩,⟨(R Z1655 u92 92),Z4133,(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2356⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2477,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z774,Z774⟩,⟨Z1282,Z4010,Z1282,Z1282⟩,(R u101 Z1891 101)⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z2644 u123 123),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z894 84),Z3317,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z4041 u27 27),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u101 (R u71 Z1997 71) 101)⟩,⟨⟨(R u76 Z469 76),Z2803,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1012 84),Z3780,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1592,(R Z4087 u43 43),Z1592,Z1592⟩,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R u121 Z2939 121),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1197,(R Z3906 u27 27),Z1197,Z1197⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4141 u43 43),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2367⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2516 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z800,(R Z3205 u122 122),Z800,Z800⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z4025,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,(R u101 Z1898 101)⟩,⟨⟨(R u71 Z321 71),(R u84 Z2686 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z906 84),Z3339,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1539,(R (R Z4045 u27 27) u51 51),Z1539,Z1539⟩,Z2057⟩,⟨⟨(R u76 Z479 76),Z2837,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R u84 Z1021 84) u92 92),Z3830,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1603,(R Z4105 u100 100),Z1603,Z1603⟩,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u121 Z2943 121),(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,⟨(R u84 Z1219 84),Z3920,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1726,(R (R Z4146 u43 43) u63 63),Z1726,Z1726⟩,Z2372⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z2563 u49 49) u52 52) u58 58),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R Z3258 u123 123),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z4029 u51 51),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R u101 Z1932 101)⟩,⟨⟨Z386,Z2753,Z386,Z386⟩,⟨(R u84 Z947 84),Z3568,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1553,Z4055,Z1553,Z1553⟩,(R u121 Z2096 121)⟩,⟨⟨Z491,Z2856,Z491,Z491⟩,⟨Z1117,Z3873,Z1117,Z1117⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z4113 u63 63) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨Z653,(R u121 Z3136 121),Z653,Z653⟩,⟨(R u84 Z1227 84),Z3926,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1758,Z4154,Z1758,Z1758⟩,Z2409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z739 71),(R u121 Z3144 121),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z1276 121),Z4004,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z1829 44)⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2591 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,Z3299,Z884,Z884⟩,⟨(R Z1388 u92 92),(R Z4037 u27 27),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u101 Z1940 101)⟩,⟨⟨Z446,Z2784,Z446,Z446⟩,⟨Z961,Z3756,Z961,Z961⟩,⟨Z1586,(R Z4078 u63 63),Z1586,Z1586⟩,Z2117⟩,⟨⟨(R u76 Z529 76),Z2909,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u71 Z1163 71),Z3881,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1657 u92 92),(R Z4135 u51 51),(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2358⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2484 u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z790 76),Z3186,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1288,Z4011,Z1288,Z1288⟩,(R u101 Z1892 101)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z2646 u123 123),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z902 84),Z3325,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z4042 u27 27) u43 43),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u101 (R u71 Z1999 71) 101)⟩,⟨⟨(R u76 Z470 76),Z2804,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u84 Z1017 84) u92 92),Z3824,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1597,(R Z4088 u43 43),Z1597,Z1597⟩,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R u121 Z2940 121),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u84 Z1209 84),Z3908,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4142 u43 43) u51 51),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2368⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z2525 121),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z801 76),(R Z3206 u122 122),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1319,(R Z4026 u43 43),Z1319,Z1319⟩,(R u101 Z1899 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2700,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z915,Z3412,Z915,Z915⟩,⟨Z1540,(R Z4046 u27 27),Z1540,Z1540⟩,(R Z2058 u100 100)⟩,⟨⟨(R u76 Z480 76),Z2843,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R u84 Z1022 84) u92 92),Z3832,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1606,(R (R Z4106 u43 43) u100 100),Z1606,Z1606⟩,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R u121 Z2944 121),(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,⟨(R u84 Z1220 84),Z3922,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1728,Z4147,Z1728,Z1728⟩,Z2378⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z2565 u49 49) u52 52) u58 58),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z3262 u123 123),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4033 u63 63),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u101 Z1933 101)⟩,⟨⟨(R u1 Z392 1),Z2764,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z948 84),Z3570,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1580,(R Z4057 u43 43),Z1580,Z1580⟩,(R u121 Z2100 121)⟩,⟨⟨(R u76 Z522 76),(R (R Z2880 u52 52) u64 64),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1119,Z3874,Z1119,Z1119⟩,⟨Z1636,(R Z4117 u43 43),Z1636,Z1636⟩,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨Z696,(R u121 Z3137 121),Z696,Z696⟩,⟨(R u121 Z1265 121),(R Z3938 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1760 u100 100),Z4156,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2414⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2364639 ok2364639)
