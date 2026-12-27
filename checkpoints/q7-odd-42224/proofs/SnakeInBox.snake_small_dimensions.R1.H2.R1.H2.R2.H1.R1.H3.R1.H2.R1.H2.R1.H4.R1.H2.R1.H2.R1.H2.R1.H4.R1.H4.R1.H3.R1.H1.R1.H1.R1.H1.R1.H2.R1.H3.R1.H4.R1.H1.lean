import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879686315) (lf 53332690051105) (lf 10469212167)) (node (lf 1695919) (lf 31339772715033) (lf 7449927727) (lf 102265856147496)) (node (lf 7895918115861830975622) (lf 1613893) (lf 3178761) (lf 12885450816)) (node (lf 12013854883) (lf 14295916691) (lf 3539273) (lf 12013854883))) (node (node (lf 4630814725) (lf 62125695672361) (lf 15839543460) (lf 14227767303)) (node (lf 10134659219) (lf 16980074653) (lf 2056419) (lf 105564659515436)) (node (lf 10268876937) (lf 7896134315035445444742) (lf 3424537) (lf 14362001475)) (node (lf 99517145063557) (lf 1540282755446259734) (lf 3490135) (lf 99517145063557))) (node (node (lf 1122313) (lf 12148170915) (lf 62129454243913) (lf 105563317338136)) (node (lf 46732801155093) (lf 4362592315) (lf 2072701) (lf 13893009460)) (node (lf 8117288054694580748428) (lf 1695949) (lf 3309867) (lf 138551887888456)) (node (lf 127005875314855) (lf 1794139) (lf 3457383) (lf 127005875314855))) (node (node (lf 24740152582149) (lf 1396146674501730326) (lf 16980484331) (lf 102265050841116)) (node (lf 117110136283269) (lf 35738356228145) (lf 1974465) (lf 123157516910646)) (node (lf 35736342700049) (lf 909391) (lf 3522875) (lf 138552693194836)) (node (lf 792726454291169416) (lf 51132995575837) (lf 3219847) (lf 792726454291169416)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 1585320401457250336) (lf 11543830572)) (node (lf 5435957261) (lf 35737953443865) (lf 1076488969238724782) (lf 109962437656616)) (node (lf 31338296188949) (lf 14295834821) (lf 3211535) (lf 13893107776)) (node (lf 24741763391523) (lf 1744981) (lf 3260747) (lf 24741763391523))) (node (node (lf 13221568645) (lf 62126769446953) (lf 61029942616135) (lf 15033491552)) (node (lf 14161207443) (lf 16980123821) (lf 1859763) (lf 117659287601196)) (node (lf 50031738724379) (lf 44535120437257) (lf 3244315) (lf 15436636262)) (node (lf 11611185285) (lf 999917328870719638) (lf 3293535) (lf 11611185285))) (node (node (lf 40134926016521) (lf 12282388627) (lf 1621357445551800392) (lf 10201194520)) (node (lf 117108257235091) (lf 34638576148527) (lf 16980484317) (lf 126455917625396)) (node (lf 12819112095) (lf 1794243) (lf 3473717) (lf 14362992726)) (node (lf 8486285992611741450374) (lf 16846119067) (lf 3211631) (lf 8486285992611741450374))) (node (node (lf 42334217674757) (lf 105015642742935) (lf 16175177901) (lf 109961632350236)) (node (lf 30238247673875) (lf 1441187619047669792) (lf 3195139) (lf 105565599039546)) (node (lf 88521357631641) (lf 1958095) (lf 3440961) (lf 138552827412566)) (node (lf 96768365985928) (lf 121510733455517) (lf 3473789) (lf 96768365985928)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 1925347) (lf 12214919222)) (node (lf 10805715081) (lf 172627486793754) (lf 13577312605488510992464) (lf 117659019165736)) (node (lf 10330428900450345598996) (lf 14295801989) (lf 3326223) (lf 126456722931776)) (node (lf 29139809902597) (lf 14832804037) (lf 3211601) (lf 29139809902597))) (node (node (lf 73735) (lf 132503030849705) (lf 1612345848116068390) (lf 16912449543)) (node (lf 1220629) (lf 16980025501) (lf 1024053) (lf 138550008840236)) (node (lf 120409073885339) (lf 12101532526851584983048) (lf 3359011) (lf 16913031292)) (node (lf 30239321546787) (lf 1761433) (lf 3408225) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 1482805) (lf 16040960235) (lf 123155503644696)) (node (lf 86321931657349) (lf 4228341791) (lf 25636487262) (lf 105565330604086)) (node (lf 12819095703) (lf 5436448837) (lf 3408183) (lf 16107044943)) (node (lf 89464347826477860678582308) (lf 68725987057755) (lf 3441009) (lf 89464347826477860678582308))) (node (node (lf 9961593105864873607174) (lf 100617260679318) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 47832447000599) (lf 1581247) (lf 3293443) (lf 12482895930)) (node (lf 8265006124671624773776) (lf 62128917192777) (lf 3547567) (lf 131956831289446)) (node (lf 1053937981860438178) (lf 53332690034775) (lf 3383707) (lf 1053937981860438178)))) (node (node (node (lf 1089541) (lf 26941189365801) (lf 15906660517) (lf 12886007872)) (node (lf 14027202705) (lf 12550840493) (lf 16175194349) (lf 138549740404776)) (node (lf 84122774184073) (lf 98530627489893313900199942) (lf 3227927) (lf 13423370312)) (node (lf 12148056227) (lf 52232641372183) (lf 3359063) (lf 12148056227))) (node (node (lf 1122439) (lf 7084346957107568115856) (lf 130857387704486) (lf 94568200896536)) (node (lf 29139004497941) (lf 1135012671697289372) (lf 16980598971) (lf 12080144436)) (node (lf 1286173) (lf 13490512009) (lf 3424553) (lf 117661166649416)) (node (lf 88859811084653856798556166) (lf 1843401) (lf 3514795) (lf 88859811084653856798556166))) (node (node (lf 110512261243017) (lf 99517749035156) (lf 62129722712109) (lf 92369446043676)) (node (lf 117108257235077) (lf 105015911309487) (lf 2072817) (lf 12214460470)) (node (lf 35736342732825) (lf 15906611405) (lf 3522871) (lf 117661971955796)) (node (lf 97318121824421) (lf 53332555767837) (lf 3539313) (lf 97318121824421))) (node (node (lf 1695889) (lf 31339772813353) (lf 62129856897071) (lf 138548935098396)) (node (lf 100615985504407) (lf 1614019) (lf 3449251) (lf 123157785346106)) (node (lf 1306066984232058915) (lf 101553901283135817486237712) (lf 3408201) (lf 1306066984232058915)) (node (lf 26941055082509) (lf 105784551419033653416149022) (lf 3506559) (lf 26941055082509))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 53332689952801) (lf 10470088732)) (node (lf 927837191354318982) (lf 35737953542185) (lf 110620845065368920025317422) (lf 105564391079976)) (node (lf 1253401) (lf 46734412161093) (lf 3326217) (lf 13087801408)) (node (lf 15235080355) (lf 14698602707) (lf 3162443) (lf 15235080355))) (node (node (lf 78582687194285503361908741) (lf 62126769446957) (lf 15168209060) (lf 14228185172)) (node (lf 12013707411) (lf 12953493677) (lf 2056403) (lf 109962706092076)) (node (lf 720660063086346376) (lf 8486430125394151096454) (lf 3473689) (lf 14362894422)) (node (lf 12148088997) (lf 14430134471) (lf 3539287) (lf 12148088997))) (node (node (lf 22541666164741) (lf 12148170899) (lf 62129454243881) (lf 10201096216)) (node (lf 83418980840616371454885892) (lf 4362592311) (lf 208915598770268) (lf 116560312827956)) (node (lf 1302559) (lf 1925325) (lf 3391789) (lf 14227767375)) (node (lf 127005875298467) (lf 6376087579) (lf 3506535) (lf 127005875298467))) (node (node (lf 24740957921293) (lf 11437260579666835849238) (lf 15906726061) (lf 105563585773596)) (node (lf 7822122132367603810436) (lf 35737953509409) (lf 1843393) (lf 126456051843126)) (node (lf 53328528744465) (lf 1712335) (lf 3350935) (lf 123159664394326)) (node (lf 96768366002340) (lf 68725718556701) (lf 3375485) (lf 96768366002340)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 1585320401323032608) (lf 12080021511)) (node (lf 5435957257) (lf 11511056563710617616424) (lf 1974385) (lf 11274936360)) (node (lf 31338296188937) (lf 13490495621) (lf 3244303) (lf 116561118134336)) (node (lf 29139809902627) (lf 51132995510293) (lf 3342667) (lf 29139809902627))) (node (node (lf 11074183301) (lf 62125695639569) (lf 61029808136231) (lf 15436144742)) (node (lf 12013756563) (lf 16980123805) (lf 1728691) (lf 123156845821996)) (node (lf 10404368998033204142098) (lf 57729796874249) (lf 3277083) (lf 16107044931)) (node (lf 12148056197) (lf 1761493) (lf 3318163) (lf 12148056197))) (node (node (lf 40134926082057) (lf 12550824099) (lf 7449976939) (lf 13892780056)) (node (lf 99516339626131) (lf 34638576148511) (lf 2072813) (lf 131953475846196)) (node (lf 10671579287) (lf 1925315) (lf 3506485) (lf 15033172047)) (node (lf 8486322024707295297670) (lf 9224371956933029675162) (lf 3285391) (lf 8486322024707295297670))) (node (node (lf 9887797112474236461060) (lf 855784546461073558) (lf 16980484301) (lf 10469629980)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 3227907) (lf 12482797626)) (node (lf 106113677910169) (lf 1712209) (lf 3473729) (lf 126458870415456)) (node (lf 32438613270563) (lf 139103053717709) (lf 3506557) (lf 32438613270563)))) (node (node (node (lf 1597587) (lf 16040452263) (lf 1859747) (lf 12482723847)) (node (lf 11879456905) (lf 9224227823600260169882) (lf 13577312605488510992432) (lf 123156577386536)) (node (lf 10330428896601853558792) (lf 7822338331541218279556) (lf 3457297) (lf 131954281152576)) (node (lf 99517145063587) (lf 14295802005) (lf 3342673) (lf 99517145063587))) (node (node (lf 188423) (lf 132503030833321) (lf 13208364209916567142438) (lf 16912539772)) (node (lf 29138736029715) (lf 16979959965) (lf 696373) (lf 100067638165556)) (node (lf 120407194820755) (lf 12101532530700077023240) (lf 3260711) (lf 13422420040)) (node (lf 30239724216359) (lf 1843413) (lf 3440993) (lf 30239724216359))) (node (node (lf 110512261111941) (lf 1387139475112755220) (lf 16846282987) (lf 126454038577176)) (node (lf 99516339658901) (lf 4228309023) (lf 25636487230) (lf 12214362166)) (node (lf 53328528793625) (lf 6241787981) (lf 3424567) (lf 16107823216)) (node (lf 89464347826474012186542088) (lf 53332555816989) (lf 3457393) (lf 89464347826474012186542088))) (node (node (lf 1187975) (lf 104465886920854) (lf 1957999) (lf 123155772080156)) (node (lf 84022336846697872777953286) (lf 12953575601) (lf 3326211) (lf 13893058618)) (node (lf 8265006124671490523280) (lf 53331750363153) (lf 3260743) (lf 138553901154406)) (node (lf 1053944579064430763) (lf 6510338139) (lf 3408255) (lf 1053944579064430763)))) (node (node (node (lf 2483101701) (lf 62125695688749) (lf 15235326117) (lf 1597575)) (node (lf 7674638256168252833928) (lf 12550840477) (lf 16175194289) (lf 98967589650476)) (node (lf 10268893333) (lf 98531217785703672605851654) (lf 3277079) (lf 1695939)) (node (lf 99517413531813) (lf 188022797295686) (lf 3408215) (lf 99517413531813))) (node (node (lf 1237127) (lf 8855301943827497320592) (lf 127008761233574) (lf 98966247473176)) (node (lf 46731190542357) (lf 1135012671294636188) (lf 16846250171) (lf 13087703092)) (node (lf 51129237020685) (lf 13490495625) (lf 3457321) (lf 123158724870216)) (node (lf 100616656707747) (lf 1843353) (lf 3539297) (lf 100616656707747))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 68727060930605) (lf 94568469331996)) (node (lf 99516339626117) (lf 105015911309471) (lf 2072801) (lf 13893025846)) (node (lf 53328528777241) (lf 663631) (lf 3277113) (lf 123159530176596)) (node (lf 92919941079177) (lf 68725987057741) (lf 3252619) (lf 92919941079177))) (node (node (lf 1302663) (lf 31339772813337) (lf 7584210991) (lf 94569274638376)) (node (lf 100615985488019) (lf 1630403) (lf 3482023) (lf 126456320278586)) (node (lf 11208532131) (lf 8265082710607389065360) (lf 3424585) (lf 11208532131)) (node (lf 59926403915789) (lf 1008928926708908190) (lf 3539327) (lf 59926403915789))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 1585320401457348688) (lf 11274616839)) (node (lf 1187857) (lf 35737953542169) (lf 132507192090855) (lf 11274838056)) (node (lf 18143619768329) (lf 46734143692805) (lf 3178765) (lf 109964048269376)) (node (lf 8338730055520019054755) (lf 14430134419) (lf 3195211) (lf 8338730055520019054755))) (node (node (lf 10000343173) (lf 62125695672337) (lf 15839297700) (lf 14362001415)) (node (lf 14161191059) (lf 12953493661) (lf 2056371) (lf 13892943916)) (node (lf 32437673631771) (lf 8486466157489704943750) (lf 3490073) (lf 15033172035)) (node (lf 11342749829) (lf 14430134423) (lf 3277149) (lf 11342749829))) (node (node (lf 22541666230281) (lf 12550856883) (lf 57731273269289) (lf 13087473688)) (node (lf 86321931657363) (lf 4362592303) (lf 16980599021) (lf 117659824472116)) (node (lf 4228128799) (lf 1794255) (lf 3375413) (lf 14228774996)) (node (lf 127005875364007) (lf 16846135515) (lf 3539303) (lf 127005875364007))) (node (node (lf 42334217707533) (lf 1396149973036613654) (lf 16980517101) (lf 10469531676)) (node (lf 7822230218758660702340) (lf 11806208975238511067168) (lf 138554573062336) (lf 131953610063926)) (node (lf 53330676293657) (lf 1695943) (lf 3375425) (lf 126458199326806)) (node (lf 92919873962120) (lf 105181121517887267174711324) (lf 3391869) (lf 92919873962120)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 1843421) (lf 12080701492)) (node (lf 82209907429036952849055752) (lf 1531963) (lf 62129856716849) (lf 13892911144)) (node (lf 84626873552489231146975240) (lf 14295867589) (lf 3260687) (lf 117660629778496)) (node (lf 29140078370853) (lf 1531274456545656852) (lf 3440973) (lf 29140078370853))) (node (node (lf 13221666949) (lf 62126769446929) (lf 1612349146718330950) (lf 16107044871)) (node (lf 14161240211) (lf 12148121757) (lf 137454121795762) (lf 126455380754476)) (node (lf 87421711769747) (lf 12101532530700077023300) (lf 3326235) (lf 16107724912)) (node (lf 6641602578041397330052) (lf 1843415) (lf 3342687) (lf 6641602578041397330052))) (node (node (lf 79791760605864921497911300) (lf 12550824083) (lf 7315742763) (lf 116558433779736)) (node (lf 117108525670547) (lf 4228341815) (lf 2072797) (lf 138550545711156)) (node (lf 12819095707) (lf 1925339) (lf 3522869) (lf 15034081376)) (node (lf 1384489) (lf 1810525) (lf 3375473) (lf 1384489))) (node (node (lf 253969) (lf 104465887019174) (lf 16980484269) (lf 13892812828)) (node (lf 30238650343447) (lf 11806208975238511067168) (lf 3252619) (lf 13087752250)) (node (lf 88521223381137) (lf 53331750395977) (lf 3506497) (lf 131956428636256)) (node (lf 58827831877675) (lf 121510330736797) (lf 3539325) (lf 58827831877675)))) (node (node (node (lf 1597603) (lf 16040583343) (lf 15772475619) (lf 12483354682)) (node (lf 14026940553) (lf 12953542837) (lf 13577312605488242360368) (lf 126455112319016)) (node (lf 10330428900450345598984) (lf 1630279) (lf 3490065) (lf 138551351017536)) (node (lf 11342749859) (lf 990909030104334484) (lf 3375445) (lf 11342749859))) (node (node (lf 319495) (lf 106114751733905) (lf 131407143526599) (lf 85772107743256)) (node (lf 46730922074131) (lf 864793395117523100) (lf 16980599019) (lf 102266661453876)) (node (lf 120409073868947) (lf 12101532530700077006856) (lf 3309863) (lf 13893173320)) (node (lf 56628003282983) (lf 1745097) (lf 3473761) (lf 56628003282983))) (node (node (lf 92919001391241) (lf 12148170917) (lf 16040943787) (lf 131951596797976)) (node (lf 117108525703317) (lf 106115691372719) (lf 25636356158) (lf 13087719478)) (node (lf 53330676293663) (lf 100344827939109294114897932) (lf 3473719) (lf 16912449615)) (node (lf 89464347826477860678582280) (lf 53332555767885) (lf 3482023) (lf 89464347826477860678582280))) (node (node (lf 1302673) (lf 855784546461073558) (lf 7584211051) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 565315) (lf 3350935) (lf 116560715481146)) (node (lf 1335331) (lf 62127843385361) (lf 3342663) (lf 138554572243056)) (node (lf 1417261) (lf 6510338135) (lf 3441023) (lf 1417261)))) (node (node (node (lf 4630618117) (lf 62126769446959) (lf 15906414757) (lf 13422878792)) (node (lf 1543675923) (lf 16980074677) (lf 16175177905) (lf 100067101294636)) (node (lf 10805780631) (lf 98531217821735768159698950) (lf 3375385) (lf 14227767363)) (node (lf 95119098552453) (lf 188022797295638) (lf 3424599) (lf 95119098552453))) (node (node (lf 1368199) (lf 12282405043) (lf 130857387475110) (lf 100065759117336)) (node (lf 29138736029701) (lf 1564735) (lf 16846119099) (lf 109963242962996)) (node (lf 10478164982626875818004) (lf 936859236700815496) (lf 3506473) (lf 126457259802696)) (node (lf 127004935774371) (lf 1646745) (lf 3359079) (lf 127004935774371))) (node (node (lf 7379454313395251101828) (lf 1396149973103861798) (lf 62129722466349) (lf 98966515908636)) (node (lf 117108525670533) (lf 864796144299262110) (lf 2072769) (lf 116560447045686)) (node (lf 53328528777233) (lf 647239) (lf 3359035) (lf 126458065109076)) (node (lf 97318121824393) (lf 53332555702301) (lf 3449251) (lf 97318121824393))) (node (node (lf 1433735) (lf 35737953558569) (lf 7449960551) (lf 98967321215016)) (node (lf 118209782145171) (lf 1728707) (lf 3547567) (lf 131953878499386)) (node (lf 15235063971) (lf 14430150867) (lf 3457353) (lf 15235063971)) (node (lf 11068532859376786292772) (lf 1008928926440472734) (lf 10200743943) (lf 11068532859376786292772))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 1585320401457348640) (lf 11275395112)) (node (lf 1140957193) (lf 31339638497305) (lf 1080995317913600174) (lf 13087604776)) (node (lf 31338296188951) (lf 46734412128261) (lf 3162383) (lf 12885549120)) (node (lf 1351717) (lf 8043744303020015894674) (lf 3244363) (lf 1351717))) (node (node (lf 11074084997) (lf 35737416572945) (lf 1892455) (lf 14362402902)) (node (lf 10403111059) (lf 16980123829) (lf 1859795) (lf 116559775957036)) (node (lf 32437539397651) (lf 1646665) (lf 3522841) (lf 15033983072)) (node (lf 12148121765) (lf 14430036119) (lf 3211615) (lf 12148121765))) (node (node (lf 40133852274697) (lf 12282388643) (lf 62129453998121) (lf 109961363914776)) (node (lf 99516071190675) (lf 4362592287) (lf 2072827) (lf 123157382692916)) (node (lf 2080595991) (lf 1925327) (lf 3391797) (lf 14362001487)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 3211625) (lf 6715398561535624495238))) (node (node (lf 24740957888517) (lf 105015642841255) (lf 16175177933) (lf 13087506460)) (node (lf 1237015) (lf 1441187619047669808) (lf 3187075) (lf 138550679928886)) (node (lf 53330676293649) (lf 1827023) (lf 3408193) (lf 131955757547606)) (node (lf 96768366002312) (lf 139103053766869) (lf 3416479) (lf 96768366002312)))) (node (node (node (lf 1335431) (lf 12819226795) (lf 1892579) (lf 12214255623)) (node (lf 9731940489) (lf 172627486793770) (lf 62129454063665) (lf 116559507521576)) (node (lf 10330320810210796666888) (lf 13758931077) (lf 3293455) (lf 123158187999296)) (node (lf 24741763391493) (lf 14295916741) (lf 3178833) (lf 24741763391493))) (node (node (lf 13221798021) (lf 106114751783081) (lf 1612349146718330918) (lf 16107233392)) (node (lf 7748434236364146507923) (lf 16980025517) (lf 1024085) (lf 131952938975276)) (node (lf 102814874558611) (lf 12101424440460528091144) (lf 3391773) (lf 16912449603)) (node (lf 1368103) (lf 1761481) (lf 3375457) (lf 1368103))) (node (node (lf 92918464454789) (lf 6863008549520194945170) (lf 7449960491) (lf 117657945423896)) (node (lf 117110136283283) (lf 4228341807) (lf 7449862207) (lf 102266795671606)) (node (lf 14966579355) (lf 1053962173398220994) (lf 3359031) (lf 15436734566)) (node (lf 89462576903014139050622984) (lf 53332555817045) (lf 3408241) (lf 89462576903014139050622984))) (node (node (lf 385041) (lf 104465887019158) (lf 15906480301) (lf 116558702215196)) (node (lf 47830836387863) (lf 1441187618644951072) (lf 3285391) (lf 109963645616186)) (node (lf 8265006124671624773784) (lf 62128917192781) (lf 3522881) (lf 138553498501216)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3359103) (lf 10994736874783114616866)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 15504007331) (lf 12885426183)) (node (lf 11879587985) (lf 16980123835) (lf 13577312604388730732592) (lf 131952670539816)) (node (lf 10330428900450345582600) (lf 56630687899719) (lf 3227925) (lf 13422362691)) (node (lf 11611185315) (lf 1761367) (lf 3391829) (lf 11611185315))) (node (node (lf 581639) (lf 132503030800529) (lf 130857387704518) (lf 92369177608216)) (node (lf 15944596496389) (lf 1135012671697354924) (lf 16980599003) (lf 105565196386356)) (node (lf 981871590655615122) (lf 13490512069) (lf 3375401) (lf 116561655005256)) (node (lf 56628540153895) (lf 1745049) (lf 3490145) (lf 56628540153895))) (node (node (lf 110512261177481) (lf 12148056213) (lf 1941613) (lf 138548666662936)) (node (lf 99516071190661) (lf 106115691372703) (lf 210014103650366) (lf 109963377180726)) (node (lf 18143888220177) (lf 15906480325) (lf 3506487) (lf 16913129596)) (node (lf 89464347826477860678565896) (lf 68725987057749) (lf 3506545) (lf 89464347826477860678565896))) (node (node (lf 1433745) (lf 35737953558581) (lf 7584211047) (lf 131951865233436)) (node (lf 100615582834835) (lf 581699) (lf 3424517) (lf 117660227125306)) (node (lf 2886000675) (lf 62128917192721) (lf 3375433) (lf 2886000675)) (node (lf 24741897609229) (lf 6510338079) (lf 3473791) (lf 24741897609229)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 15839543492) (lf 1695879)) (node (lf 1812127763) (lf 16980074669) (lf 1085498367919390896) (lf 102266124582956)) (node (lf 10268893321) (lf 127008023060679) (lf 3408153) (lf 14228676692)) (node (lf 11611218085) (lf 188022327394326) (lf 3473751) (lf 11611218085))) (node (node (lf 1630343) (lf 12550840499) (lf 1071983720075411622) (lf 102264782405656)) (node (lf 46730922074117) (lf 35738356244535) (lf 1135045110511911098) (lf 12080242740)) (node (lf 10478164982626875768844) (lf 12175328519692063703106) (lf 3522857) (lf 131954818023496)) (node (lf 100617059377319) (lf 1008923978503880856) (lf 3424615) (lf 100617059377319))) (node (node (lf 1155085) (lf 1396149973103861782) (lf 16175177963) (lf 100066027552796)) (node (lf 117110136348821) (lf 1581121) (lf 1974497) (lf 117659958689846)) (node (lf 53330676293661) (lf 778319) (lf 3391803) (lf 131955623329876)) (node (lf 97318121808009) (lf 68725987057693) (lf 3187075) (lf 97318121808009))) (node (node (lf 1695903) (lf 35737953558553) (lf 7449960495) (lf 100066832859176)) (node (lf 118209782210711) (lf 1859779) (lf 3383707) (lf 138550948364346)) (node (lf 11476983971) (lf 14698586323) (lf 3490121) (lf 11476983971)) (node (lf 11068532859376786243596) (lf 1843297) (lf 10201653272) (lf 11068532859376786243596))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102a437c315087521b607e827090d70564174486982ca08a4144804b03ae045c433c53b0baa148a42fc4b5094210dc21d84d910bd21960b2811090c7056c430c04b022d217e10984868b1306ec13644ef867e13bc2c4485d83660b2412e45258b72149242dc2e510b3049c2904857881e20fa429c845034a214a42ac23d04e1214e0f2842108460d5c014831290a3111c1b88332909f103c18f843a909b06dc12e484787ce211a425c47707ea12541cd85cd0b3317c42cc4849834a0792423c37f072921160d287b0908703e4041484185860b9a41fc195084120f622984ac8b0708c404144e7838210ea1fdc4e70b060cfa1e3c47707ea135a0b9c47708861dea0b7c16f00ea05ca0a7c14f078e0fea41dc2130416079a41cc2cd04bd20de257868e906b12c434c483388ee1242418c12f0fdd20be2098420905b161419f482990522022415c7f705dd20a6259863a904f068c12c482587ea1352135c1bf05b209aa411c4b30db92086259868e903f12bc32b47b587ae102a2dec7b50b7920760df80829037205440cc6c3102f12bc3664815896612c43b0480184662002409c40f083d204623684208a5f179c297480f881e108a0cdc19b046607a2406c1c103c9202e259864c8ae7172c2b94809876a1932403c309084520160dd824704e1200e25986b69003067c0f447ff84121ff60a480828ff712cc38547f9832a07a22cbc22f010513e627c85b28a87179c2a1442b8856165a3fbc2530efe159a3fac4a908411fce0cf869a8e3f1c7c00b47f18c461d1404147ef870202ba376c6ed0c2a005a3f6c6b70fd7137436645338b9614ca3f4c7cb05cd1f9e16087d28fcb1e6c17547e389a21f863e285ae8fbf12a421147db87ea0e723e3c413084515661f78559073a13f42d147b58be217322a7c54f0be21472284c071067e14242f085848f1b09b4138815102011236246854e8947129c1c78422891b13fc2b282e888530b0c3c682e6881b12343a084af0e6e1f1c25886bd0e3218743da80cf0702090c0d386a303461a241db84290c8e12b4207841b0e7a0e541e6840d07561cec39c83f509461c1410f828902ca0bbc20385ef8ada16de2dc85b689471384152873f0bde19a2214c48d0e8212c435e87c7034e1a8c0d18689095e1cdc1db864708520a2414087050dae138415284a30e7e19a439e85ef8442110c3ed4429891a1d0425886bd0f8e069c35184af0e6e0ecc1d5873b0e720fd4214870509c20a9439f866908b60f7c0ad84c3080e17962f2842b8bce16c2214c48d0e8212bc39b83b30e760eac39c83f509621af43e381a70d46068c3448187043e05943d582ef0dae15942b484a309fe13e439e85990bde14e41cd84d1085210ac0e847c78e3218742468741095e1cdc25886bd0f8e096406780e1002e1f76209839308451f6e27182a30e761a8c23b83df08b6124c26187930b9d1f662b587bb89f6174c3dd47d7892613443e8c7c50b991f1e25482430482005c3d8c3110845123624684dd0e0912363e3864709b61cec0b284d90e7e123435e87d10dae09fc3d8868903461f5a3d8c2c30f611f463e3864709b61cec26c873f091a1af430e8719047a1f443eb81a30f6a1a24144822905ce159427f85ef09a6135423b83f50e7a1ce42078385094612b23ebc48d0d7a1f443e3864709b61cec0b284d90e7e1eb4157840f0d461cf43eac2230fa711dc17587cb8f36134a246c7c70c8e136426d84dd0e7e1cec38287cb05860b0424686d7048a1bba3cdc79b0bdd1f2e3e3864709ba1c1414284db0e760594259873707561ce417487b387ea15be2b787b309a91236142816509661cdc15e82c30dae09bc07383ab0e720fd41ce85990b3a13fc27c85650b5e17d420484d1091a0bba3e3c7cb0f8e137438287d1853a0b0437747c789ba1c1426d873b07621f1a3e7c4fd0ab11f1e3e387388f9b0f640af84068f8f0fd426a85ef09fe159426c873f0f8e1f2e35e84b30f930edc39b47c7855e0ac435186690446057c17547c58be217ba3e1c28905d91e8e3d184d28b7f16fc2ee85f48f8308f413747bf897212b23d8c22905da1e6c3d847bd89fe16641ce47bb88ee124a3dcc3f5080d1ede0ac82ee8f6b06640d580168f6713f42fd47b18a9e17bc12e84d3035e06dc239873d0f5f103c21c47a987ea1ea23d6c4cb08411eae13f82c30f5303c426a825f0f4f17d42a9c5dd0aa5129611e81c104da10ec21e8415042a121a251c4a30e6e12bc26387408947128430e87350e32128c21b83ab0641128e252873508e6114c2518499090e0854109826c8947129425184a10c3a1cd438c8421083e00bc186834f079212dc3a084b10d7a066400b83ab07660e4c39c873b015e0fd407387a589a21e8e1ce87a18bea1e7e2ee859c8f3b0dfc256479b8be215922a6c4fd0a99151e2a385e70a3d1406038804d0a0e177c28045118aea13d603884f50a211e661ef84068f2f11a40d384208f2b11a421047938bce17923c8c5f10b791e3e0db82e50f1b09743c5c5650f1317c42a741278bba15a2092c13f027a019c09381250f0f000c03884e90bc21422276c00309d713b4275478589fa15ba3c1c5e70b2d161e001833f09d6176c2c347818a9e097a3bfc5e70a8d1df60e081e686970d2c00b477b836e10ba1eec36f07ba102a3bcc22305cd1dde13b827f0c75) (ReplayFast.packedGroup 6 0x19fc32c8699067e0a9c341433f8c6e02ec35d82bf02b221ac2b285670ad215b43c487830a4216dc3c081170d220ebc1d686890d260f64205832907190b2630d82c90d621a6c31c869d067e0a9c350433f8502196c05d869f057e199c43583b9075e15a435586a90a4203c443242c98c360b2435986e70c7a197c19f82a70da10cfe05d8289043e056417785690ada14842db811700961b5c1dc83af0dc21b5436f42c98c360b2432b863f0c7618d419f82a70c810cfe35d82bf043e0b9c2b685b7067e0ee41d786510c9e10fe1ec815f0f710cfe15f821f05ce15943c4884d0ca61574301856d0b6e1f14323833f0ca20eb4190825d035e1f142698473087d0cfe15f864307b2057c205840706da0dc414784d307e607b419f42c98c3618bc16442f783661c6a164c71f0e320a0433c86310e5e1d5405d82f707720ebc3b7876907b2056c07881110a3a147c39387890a5e0b2439182608e3f1c643ff82f707720ebc38f873107b20fd444747ff8cba0a9c33147198dd21bfc15386b485ef0a0417b87410c621cbc3aa871509c613843b78775088e012c05d828107b2056c431851d0a3e148c3c4852f09f604fc38c806310ba0492398c70f054e1b1a38fc70d054e1b12317c21f0c5e0ee41d7871f0cc219cc338816505c91c7e10f82810176056417785650ad2148408b811101e21bdc3908747057e1c7a317c21f0502199c33086010cca19a415f804b05ce15942b487890aba1f1429087810ce20eb433981650c5e045405a80bf01da1cb6147829109aa07ac1e184828e53137426d870e8e4f147428f87890a5e09743018723827e06c403181248e3f011402187890c4d1c6e0d887fe860b155c298839e85ef02ec26e84db09b21c14387871307b2056c43183710a42221a10cc04b0a6e15dc38c8333066a0bdc1ae83050ffe06cc10c81d48e3306c40c481d28e070d74288831c8dab0f643dc46bb84fa09fc31b4687881e0d5e211842106ae0c4a333c0bb02b218be31782bf0d3e1bbc10f804b05de191642c81168c5f0ba42b285690f12148408881170086012c02287170e66189e30187ff0362097230dc6f50d86193434787610dba19bc353862705021d0c38e82bf10d6056410f85650ad215b417287890a4214e43ac8603075e0eb439b875b0096218c08a80b70c56186c3ff462b80c60dcc2834627854e1c2a30dc1b10312073a301c1b304b917c620884ac86b30d641ab83948137013c04d4135826a0d222f3c4ab04960be41ca442984ee10a200bc62f002d177631485dc8bb718cc2ed45d58bfe17522e9c6110ba5170630c85c08b7318342dc45e18c461c7a2d5c6270b5516a631585a88b43180c2d0458d8c0e16322bfc61d0afd0d3e30f834e85f700fc17d45df842a21a2192c36506490c861b2832086470d9419145638c3e158a18ec35d06390c6e1ae831a86330d7418c431d85ee0c7218dc2f706350c6617b8318869f186c1a74015802a0d3a005c00b069d004e009834e802f1cb400b45dd8e4e005a2edc731002d175632280168ba71b5400b45c18e06005a2dcc6bb002d16ae39180168b531ca400b45a18cce005a2c6c687002d15fe38c80168ac71c6c00b43498692005a17dc2fb002d0bf617e801685f30be400b42ff85fe005a279c56309e514b62b1852c8a07158c28140718b5601c2001c5ab000515f62d585a88a33176c28c45178bb6145a2b8c5e1105913a62f084e889ef177c27b453f8ae214fa011c5dd004515ee2ee857a8abf179c2af45078b72141a298c5b90b4114562dc857e811b175404645138baa174a287c5d50b81142e2ea857c82f317c40bc43558b1a0d520bcc53102f10236289808c8a0f145404640718a1e01c227bc50700e113c62858070804713dc011400389e2000a279c4f3000521a6228849907f9214e22388688fff00cc44245018016214a19fc361067d1226018850084d7091413741b9848a09aa079c03301e500d601a81b886f30d6c1bc43f986be0fe2026c03100990c7601b831c863700dc18d4319806e0c6207ac03301e9121e1b4848886270be4189405d8072017202dc03900b50dee1b1837a820300ec08041c9807a07220e3c03d038d072e01e81ca870f0bf41c343fd86d2121a1b3c36707f90c9617d832486430bec190432385f60c8a0a7c367029d1726078839c8a1b143403844e989d2000a2b0c5710ac115762f8855c8b0b025c3ff44eb88260612241c12b000613ac294433f867e120c2c285e10b910006095800103dd03fe07f826e8b9711a4212443f881e10fa286c5cb0a19227e37c83f50ded22761b4836508790b5e073839c85ab0b5c16a8082913700f401f843c8b2f08d42cb4899881e10da44bc053109112262078411091122560d2842087e30fc41cd489388820c5c1968891873616642bb488f81e2056c446c39d0b3b101c27cc4f90b39222e2a781148b17162c19f4889822a216417747fd84e209bc10887fc910f16cc20542e584fe0afc172878b0f01221607680e90f0d220e1f783a8910306ec3c6478181e2097a293c15b081514862ee852089fb13f4293454784a6151c08b44ff89fe03c43c0453b8ad2154c42644fb89f614ea43fc78505d521f60e0826c8a73177429c487b8176218a43cc2bd04dd21de0eb82ed024f049c29c487586e2059419a82ed10e7049c2bd487186e2)) (q (ReplayFast.packedGroup 6 0xc3b546d5845218bc364466784521cf4317c4770582134c3cd82188c3b15b42db85690af6148414488688a7b02ec1ec838c84330a24173406d881e0ebc10c806d030e1eb210cc40f0e6a187435e823d043101b6144822909b2136c025844703ae14f427d85390a2a15ac2e8806d06e21b1c16082af0ffd0e2e144822909b61b840b282c105da15942b4856d0f8a14842bd85b700060e2c37186d7063e189e41286de863f136418f4617886e10ec10983fc863f0c7c207884f086e084c1fe81c708a205ec21040f3896603ca301c4d10b5b1e841cd457389e6157e1e783d50b15155616082e68aa3115c23984928a8b0b042a0c2e70f36000a27ac40f102103ce079863a86ab0dcc1b6808c8287175c2db840a81e718f411e863f09ba136c26c86410ca2195416083550c9e0fd426a85fb0bf217dc2b085310b6e144c1ce839b01ce09bc138821105ba050c079842708030724008800902f6096418dc2b101c503ce11482c10c9217f420080f30a3614642b9831b088e0dc4204849502ce11ec2784401813e0a421aac4dd09b2136c1aa86410caa08a432884770886000c2fb8513092a0dc41d7864686ab194c11e864b0bfe0cb6207821982a60e8c0c8c4c70959054e20784d9047a217c21d8437095a070c0e283fd070a0bf422881ab084101b6207806c80e3103c285851300db125c24a845708e6107c21b8301062a0cb2001c47709a50006001806d0ec2195c00086fe80cb15ec2e8402387aa0232000c71509661fb41528001017619e2000c71505020b3427087750322138c3b787550e5e18c400080710f0220e412e876901d206c41d78741088e0dc40a987c509aa134c1f984750046019422e808c82a70a0428e8069043101c611087550e5e18c42aa85570aa6144c29285f500d2135426983f508ea1da4046845d06de125c223871a80031c54271876f059a13843ba82810eaa1cbc31886b100021e04426883904ba1da43b980e903620ebc3a0804b0c06111c1b883350aee15e428587c50f06151426a84010719000614082cd0322155c3c485530a4a054c2fa806909aa0fdc038850d0a8214ac000406d800601b437a84b30e310c1e0058726811b0fcc1fb850880d301140b1811680470a0441c80e900ca189c0c7802280cb0884022816306ee045c291808d00ca01842c34023850220e4076862709ea010c2c5836f07aa01a4183802306a90b26025844703ad054e1ec815b0502064428e85950b5e15441ee84070816154c1f985f509a611d41fb83770a1101b6001806d0592054a0bcc1eb02f115461ff828102b6199a164c4dd0ff5054e166815283df0054009800b0b71054e0f7815283f70ac433141b3802a004c00585c082a70a0426e872909b21c2c30b87010e0e1a8438982210322054c1648781109a20e412e870d01d206c41d787050096111c1b881b30a8a13ec289808d03ae07ec24b454586e216d429185f70816218426983cf07aa02fc23a8586859315542ab85530a1614942db85f50716135438283f5075e1c320a9c2810322088438387010c2e054c0b184f505921e0442688390c4e1c343818105031e0ebc382844710a2075c201c53f0b010b2611087070e0215542a985130bea135426983f307ea100c239847708ea1c34388858b08ba125c2238705063e22620f7c2af05521ada0d9c04b050220e407686270e0602fc0d940018aa2154c2af85f505220a3c26a84d30786113c00041b3822e07bc4284191836611ec037c25d0f4e134a036c641054e202c31d400380de205400184b30de9000e35d82bf0006202c0c884b30c421c743a186a70c3606342b282530f1215743e280b9017a01b20c8c2bf0a8a1dfc3c485670f02186c17486a902ca0eb435540038d7607d440582b3059212cc33780b904a6064400142c9857e15143bf87890ace1e0443582e90ce205941d6867280df1aec03787610cae1bfc36682c90d6218bc09c85ad0cad01b641c80e900d916b615f861b0aca1e243c087c50daa20e439884d501d203b41e1812b07f214b42d646d5857e186c2b287890ad214843e2855d02ca1d5439786310ec21b5405a80bf00db1cb4036862685930b243b0471f809608a422388748c070c040d3880e85930afc32b86bb055a19e40ac80bb0e3e21aa0f7c50b0a4501be16482b30c05000e15f86210e3a1d0c337886b0aca1e242ae87c51072189c12e828f09a603a403781b1089e000c2a081ee8c07180c164c2c9110a0ac435a4885910a0ac431d4885857e1aec158869b0d86186c2b285690ada1e24290857b0b6e1e0436283af075a1af4363816507161364365486982ca0e2e025844706e2218419a838b08151ffe30d86ab0d5e059411482ec8e63087c17382910abe159a30dc21f05cd182617384730f950b2612d861b0592182431785fe8c4f0b3414086271071180e35d87ff0c061cc433c86ff0176056415f82e90e3f15942b487890a421e04430871e8e631cc443482af0cb921a615f80bb02b221ac2b285690f1214843c08861055e217635e882d875e1b123ffc657055e18ea398c2af0d691c9e00a80130dd91c8e00a80130b411c7e3b4871b875e1d0236ac1170222010c02286268ccf02ec08b81110086011433383d908160e341ad82f50c4d199e392874b0c4d180e36182af0ec10cfe02588508593186c164867d0d02) (ReplayFast.packedGroup 6 0x116c27086fc84ab06640d586ed0702095415c84c7099b12b420d84cd072902f6289856a803702f441582ef003619122c1c20d02fe07c211bc2370b0514463cd83fa863311dc21641738f2205ca0dac42f085a06d42888318816f010c05b81168f0f0b54136826f038a210a077c24704920be2075c0ef01d61e1a2e2c445036e09f421885c50f9e2132465c5210b6523261fa84d08e4f16643e2839b0e4e1342463c2811179231611e8115022e039c0588271118206bc0c381ce918710ec21b858b8426071a226c291013e0a3c148844d025614b42c54305860a09823f1c7e30809230611e825887bb0d6c1ae83dd00ca0cca3dbc2290f6d22fe14082890da122f616687a8917721343d380029173103c3cb48b787be19ba165c0db01961782076c0ed059522d620b81c3087122ce12085d4916311fc26948af844e058417748ad8ce60ab435548ab854a0a8c32d4147828e0a42454c599073d229e0958290914b097417b825e91470454396c72d03a90b2e165825e8b0f02d42c3487b8eae005400580130bb5217e0b282e882af01140ab81168d0b11942358753002a002c00980168c0f06bc2174605844208a43504561808a058408b453382be0ba2282c3cf080d12460198031022907ee15381fa87bb0d6c1b0849486a30d4c1a8838c87870abc158865a87470bf417f84ac857f0d6c1af8408843b0d841af84d081130fdc42f4023859e11ec269400180021a043478699004619fc31b86850c0a1a2c26e84db09b21a0c34986970d7612cc33e80890a09064623984388113059415f80bb07b221ac2b285670ada1e242ae87c50a5e16dc12e828f09aa134c09f83dd0816081422780890119054e15f82e90aca1e242ae87c510720974147829107f6135426980e901da08140bb83c3025600d4299852a8047008c26c86968047208433e868f0c6e1a14302868b0d02137426d86830d260594160887b0d22228c344837100461a34303815307460642011c69508820fec23b85fb0bf217dc3c285610b6e144c175828f0812102c0118490832308f42078190804708b410e844d0045228e1d7869090f715541fa85f90b6e101c1ec8505856219621fdc2c10005000600083fb0dce1d8432b86ff0a0a1dd425986cd09c21c5414488a30e82012c11e84df0ede0b040b282e90ad2148429c886110f60454058867901ce09641388187055a06bc358821f039d228e26f876f075e05943b488858582155443ac79b05d1141637386ff0ec2141443a41d184520a240b281d08287056c1ec837102851416282822104521ac415187148a0b122c32b88850e2a139414482c105ce15a42908539077214143a048858cae138c3b782a50cf2056c1ec88850e82111c1b8840b0b6a144c24a847700e21dca442c3af0ed20fd444285af080d228606585da910b0fd42cc87c5073a22140738887857a1f02442c825075e1da243ac76110d312cc366485f85a213523ebc44308ee1f5a3ffc7d109251cc6020811687f700041fd86f50c9a1b7439887ff0d85213e270875e901f0b0430d480b858221aa3ffc28709ba136c26c870b0eb61d7c11481650a8a0bbc3ae85650ad21f1429c85550eb21ffc0c3818d09ea1a9a3ffc75f0e1608a414382c90f5b0ebc39b47318c9a1bd426e84db09b21c2c3ad875f05120594160822905da15942b487c50a4214e42aa8759075e1cdc282c04b088e044a1fdc4b300d901ae0ff81fd00d607b41fd85048e5b06bc073827483671c240d9472380161c8a393c31508e610da381c5650f8a135a36ac18d105513c616282c709e1199e2b287c50aa9187623b83170b8a10b2304c53f09fa044a0f7c46b08c207ba2efc6c50aab0b04412453d845215520f7c6c103dd044e11e81d703aa061c0d7825904e202c40738112880306bc136827102a20e2e0508100865b05940ac867281e70a2411481650c3a0bb2036c00101e6137426d84d900da1bf4389876d05820e2c3b388250bf61e14196438b8e260b041c583af0e7d0cb6144832c87171db40b282890d960ac417486770ad2148443d432d90d61ffc159867680db136c26e800101e601b437486b50df208a41448165065a227c15882ef0cc215b41ec85b7080d0cde2cc851c865b137426d86e90df205941448229075e1bbc0e8c61d05dd01b626e800101e601b436887290fda08f40e8871108ee0cb438683f509a217e4298839d01ce09bc138821108010cb626e871108ee110c39483af0e0a0dc415782b10d42198c110815b07b2050e0a18494843316dc2eb41d183a21ca426e870d07ea08f426d840f077e086441284d1057a11cc3e0826d086e070c19b8423083e06ac26285c1015212b210cc40f0e520fd411e84dd0be617e43c1853107360e7418a80e7086e09bc2ef841f05620c0429e866283a3137411e86190e120cb2036c0f304520e2c03686d5047a1824381866703a2061c12c84cb0562108421284130616038c050826f04e208440e441d1858208a426d821903a2159422187c50ed620943b2471b89961c6620784208c1308a403684db077e0b04144840f0996107c19b8609086d1b5626d86c70d8a0b041fa856f043101b60368703075e199a0e8c6d5047a0a2411484db043215942b487c50a4214e40e881af04e2039c001876b10ca02ec15886748e070b0411484db0432159430e87018f8a))) (q (q (ReplayFast.packedGroup 6 0x9b41d18151042a013c04148db838208f4138803b0f1a0ef408f8321101a10ec0d0819309420e8a46cc33906411c8e0d188c088ab19b439140ad848a103c21d8617086e070c25d845108aa12b438c841f052602b401782fc91af08a414182e681570c5c1fa80aa880b12e425e887a87a70f4c1f98406846b0dc4202422f846a08bc16a808301f209ca46ac259004a016a469c16505dd234623e85088f371e6c42f430581e20c12466c7850b4522d60b28825022a13f42fd489f89aa1f8420347ff81e20c5c1cf45378ffe134a274c0b5017e13a20b9c1730a6d01be21d8437035e11cc037489388ee1f1446448538f8a000a2dfc4770b7d212e3d1840489cf103c2734847858a11ee163850888eb11ec23a8508908710541fe47f585d2216408a47dd804a00ac0f247d186e2110441947cf82b61e623e1c21505b9019608b8115016a03d2024c04906ea1f0c03284948b7f000c2df84328f87110418b83328f4713e41cd46fd84e2084416e46fb87fe139237bc4d50f420e8237ac247038609d2235c4130846108423583128de30dc420446ef8b761e1417741ad89ae1f440d646ed8f9e16ea375c1af044610a234fc5f510491916298839c8c2717bc20445c384da09c415e80e70f45158619283af0645155e38c826184c2107a291c301083d12de23684b6899f0e9c21d44b7833e1c62216c3170b59100e20a84ac86ff1f84464431b90be1ef42b243098f360392130c02f0625097e2f782ec835b0dc4223849481cb05943e140d98b7a10b2055c42d0b8614c41cd40a3881e185a036c0a304be1bd425786ff04a20364184806d0d01028e35a84b30dea12c437f84cf0dfa03941848681015606b4322846d06fe12dc34f818d0442098425680a30dda0c44015842284c312cc37a83090d02036431f8287099e1bf420786fb07560ecc1da86f70df21bbc18b804b0592100c42841ad8d6a12cc37a84b10dfe133c37e80d90c7e03941848681015602c4130831b030e06b41d983b505521be437788530dd1036607280ab0a461ad425986f501b20324376452381ca02ac06b80c70dd9133e26786f5095e1fd2267c25f0d6a12c43fa431b8b2a02aa130c3110056109212fc0e50156033c07086ec84330a2418d417587b20dc40af821881cb039431f83b70dea12bc25986ff0d6a066413040e581ca1f7437f40e584be03940ba431b82ca08a40258371088e045c29185210a2615a42d9849505da133c20440e58206002400880ab07560c6c072425f86121a04144884a82eb1bdc42186fd02ea0c2434080ab0162184c37586f104be1b3c26d84dd0df2227c374816504520cdc2ab84d10bf61e1427e82ed022e1584162804301d5155e2398477116a1bea19bc39d066e044212fc6f701e2211c2ab825f0586212e26e86e8908f14c426d88cc90871f743fac4d90dfd1f7605584af09621bd435a83930826066421147b1848222023d5c15b02210c2605583090d6a12c425986ff0dea137426d84d90dd21be437e87ab0b2a11b434f82230f62108c1da83ab081e1bbc37b86fb06e20c5c220884a8f630e4c05547ab8162061c015819f032a1a7c3768223019218fc1428165105516561c98424861302ac0d182610dfe12bc37a80cf01c21f74376426189b21bf426d86f909ba1ba405580b10562132c33084210e32109420986fb060200b437684770726028437a83d9071a16543e284d3057a0b0c13040ab81561bd425784b30dfe1ad418486810ab3068c12c84cb0fe90c2605586f5095e1bfc25986b5054e1ba418486f90ab2136437e87ab0d9e23040d58199077a0ec415886ed0dde1bdc44f866101ee0dc40af87c108120af42d787c510491eae05586f5095e1bfc25986b5054e1ba4184855909b21bf411486f904fa0b0c45d86fb077a0ec437786f706e2111c412861580e217da2e2c3170b89156605586f5095e13360e6800087d714c42e143e7854e1ba21bec27d058622ea184c0ab0dea12bc26d86fe84c31f0436742198816086424b42558a1616d2127c28904520b22055c61504aa1ad425886ff07d60c0418483110dde0df41bf83e707660edc1d5863f0dee0c8405586fb049e136437e424f8dee1be41b8889f112502ae35a84b10dfe12dc30a840f087612b40d7818101de093c36780ab04f603c41e5855904c10df61f583090dde0c34188830104aa1ad425886ff0de618543228307082213341be83810dee0c8417c84db09b2227c37c86fd06e2224c37d871902f610ea266c6f307d60c34183841104aa1ad425886ff0c8a108412a86b509621bfc1d986f307d60c3418384b5062218543d882ab076e0eac374863f0dee133444f80ef0f561b3a3d8c1870df21ad425886ff06121bbc33083b70c7e02e426e84d90dd20ad437e8853033e1a021f5c2550d6a12c437f88470c8a107c42386f3094e10441f583948c8b1bcc230846b060d0c1618b830484ab095412c84a9048609043d886ec8bd7103c21d425584aa0a9437483b30df2069c34f81a30d02087c1db83b5075618fc37786f702ca0a2402582ef0ad2148429c8115118a03c4367425584aa1bfc0d386610572138c37c88d107be191426185eb0b6e1be41d5884291a31be40ad83b70c7d09560d382a7056209521f5c3eb060d233e0258334919b1bdc44f85c89087227c203464582721a7c12a82a70dfe) (ReplayFast.packedGroup 6 0x1d6a2adc5c30c0612a44374085810a059c17582bd04da03fc40e4481858a120426942e3896218ea167c82905170ebc145864f00ae0b3c32b83b90ca20a9c32082d185621f940af8634859f0b8c145c7d307720ed43bb890309160ebc145870d11e21c2c38783f503f60f640ad804f080e1c4444985ae851709440e687770fa6096c145855b07720ed411e8903075e1374152829505e2013c036826f01ce238c3d287610eb21d0c310875d0cde24041fa847707be0b3c16887e306ee14323d2c4af0ed21dcc1fa84770f49238e3ad84af12111f4e3e989270fa6130448183af11c624b414a806d059a0ee41da8759054a2406337875b02b62402496c4c1091623c2471c4af0fa71ddc1d787d3076a24341dc890911c624b438a48e389ba1c341fa88e303f524b63b483f50b920a543cf806d0bea0b3441247d38da21374373477792060ebc02b8777125a1f4a403c1a3100d24b61da83b90eb6059449687e50ec124b61dc82df0916130427247d3876a1d623bbc903075e015c496877707721d8c0b287d3126712bc3b447d3853a01b402782c10fa61d92496c27f05be240c2458057125a23c41dc829d05621b84036804f065a0b04498c7d30ed524be25786e6925b240c0b282df0916015c47887e5853a01b42aa82c10fc92496160829d00d92486158865e86ff0dfc20349039242240c48b4923895e1d7a490c9231242195426c86569243248c1dc892b02ca24841fa83b5123e249426c829d056201b433b82c1091d24960b283f504fe0ebc37381a3118224b433c83d9080e249444f492d8c66032c06d87b10bb524ae3b7892989b21db2491c2e3034609fc4908923124f12bc1da86dc92470ebc46083b5077223a4260816507ea12bc491866f12021e64492c2bd0b5e1f042cc82d69247188c06587b1059524861d7876709b20ed4473477784fe0ebc36f405780ae068c3bb469f8f3e1a7a48fc761123b13643af491b8e1a088c35447f38e16088c35347778eee015c3f984b106730a141da84b3121900e60e081e7067210f40548038922f245c270891989ba1dd248bc71309b21c5248ac4df09c61c4a489c70d09c21d9a3f9c3b50d861fcc488c6cb09b2205a487c3af11e91fce48787ed04461fca487c3b511e5041e1fa8825113e17e40838644921b1c2c26e876092171704270801692131ca43b7483d84fe20f2483c6dd04f61b0a453c8ed04fe229a482c2850e15202625986b28eef202402b84b3034618ea217c7770c79015e02b83b50c9a10bc26e881e885f015c10b81e9067610bc32a8641044618e4478846d0849221e257864c885f015c26c865705c712bc40441818e260a143654057842e07a41dc83af085e0ed402981e300ae221c171818112070ed42578818911f1c3c270876c8303060438a4819909e1c2a171c2e105c60a1413f8819111e239a480c75b0ec219bc1fa83df113d223e44786dd0eb61d840dd88c107ea227c2f088b7819622da447c88f114312bc3b7488f87ea12bc44f86e707b206ec46088a10cf1221e26e84d90e261d9c3af876d05c20b8c142827f07ea1b2c37281bb1182005c065848f0ced10be1da821703d2014c0f181af0916223c478833b077210bc1d787df04b20abc14e82b100da038c05089010e161c3439481fb07ea0b540ad83d90da2221c44f490185c20b8c11186a70d521aac32d88ff87ea123e1ec889e885f223c10b805703c607a41dc83b500a600f40d78843113606ec0df81c1010623bc07d824904de0af41d788f511fa1b1c35b86c907ea209417184770bf217dc2db850f0812123c21748fd850a1fea47dc2850e2923d638682850d89223e1da821703d2014c0f181af00ae13740c088f5075e0a54271833b00da1f7c12c82a505e2038c05087c111b2239447482d581e20b3413287a71049060626e83b505aa0ebc27187690ede0fd444781810486176a447c76109c61dbc12c82a505e219e407183d90142223c3e086e685ab00f43ab86cd04f61b9c0dd81bf0bb6092416a48f991e609ec45348f78dbe09ec36248f5876a12c4479c4af0d8521b6257874485ab0b5443648f18772139244dc6c1050a1c22421c84311361b42421c285108523be2dc82850b8121b6436808291db12bc38548eb8ede23a6257875a91cf1da4472c4af0eb1238e1ec888e91b31b9c453c4af0db90996166826491371adc13d864090db03ec13748438eee1aca41ec69d04461b9202bc05703d120ee286852b114d052e0b2828910c104060a581008efb1df434182850c6d1df614182870c810bee13c868304ee19fa13cc28304f21b420cec24705f5024e0f1809303c9013e0e0804f0efa067413682730952091c01d843b05f62364424419d9076070410a8435087600fc19088d9077a07940f3878d0936067221ac1c1086a210c01c849b03cd20ee0e0843d0872226c19084a9077a1e323bec1c10f5e0704124826d04e20544006804f113a02a411b877d11b217aa1d3c4b10d8d02a6124826d042a09c40548843107a0ff2027c1c1009e0bce124886c809f23840e0804f03ca079c41d849b0382210c21d83a704e209cc0cec247048a0bcc17d87c3033a01d411d48e1838210f421c83a7095209c246fc40f034a065446ec2fb0875013e1d781c100720e9c13884a9048e140417d40398072070444e843d08761284254841704e2)) (q (ReplayFast.packedGroup 6 0x1fb2187c28702061df426e83b5061720dc34c428b8d120a1c35e427b820600e414586bd0962077626e8740814b040c0ee8039103a0c9c0ee8103085e1374052827b0d66183418584af120e0eac47b83210916183420788450876185c21b81af037a0d2c22982d5070212b4126806c8617040c21784dd014a1fac04888f7075623e213dc103085e137425880a483bb077435982810cf9077613d82870cfd029644986cc8123110423b80aa805310bc308808f0072024400481a1014a13940ec82590952108c2808029061e0eb40f48321040e072c21b84210406114423841d9801200943ee802d03d2108c103840f0395029626581a1112a1094254802d04b10246047809103b21392048c08f085e077439483670b8210bc12180390616023c048837109b618440d1833d04b204cc26580cf0142029438c85e5077e0c8c44083d90752126e23b83ef0fc50d9e0c984cb105d07760d181dd09ca1ddc04884cb055e0a7438c883d00da220447183fa83bb136c0ecc325095e0ecc2f240918dca09fc389408f8916138426c84df0bfe023c21783250eee0244453410b834623f411887df00b601dc04981cb08261f1c2108467062502461d587b507ea042c09980df03460cf412c84a904822114048410b83461f3c2d8879307be042c26184a908ae165412c41338cbe09fc331410b87be1f3c2d887930986115c21040918ba609fc485408f8bfe137c26c84e1019616a42c4805311ea170c25787d3020e023c1c9809111de00ac012862303d1024625787d307ea092406680a104de0af441285f90b6e1f3c09a408f819613842d48589020e17fc26c85c300720a2c26f805311ea12bc3e983f5011e013c3d283170122076409988ef07020e6c18b84af0fa60fd42cf85990f3e142c2d785f5119211cc0858395079a101c0b2814189621ada085c301083a127c1b5840902160cba099c1a5011d024601c84e10bfe16a414580cb11ea162426f8053020e023c02787a5062e024412481a511dd02461fa827104da039c15e869f0741023e06584e10b5216240838039064217fc048808f0f49041e00881dc8123070421e849b03c5023e2d485ff09c200e414580cb11ea0c5c2ff85a909c213642e1803909be014c06588f5095e1f4c2e588ef070209242c488430b360e541868133095a108424e845f020e07a400983df00b6023c04883c9028204d633182850cb904ce1c082490942104400983670fde09bc09981350df90d9e08080fb06ce0f2a083c24907ea041a2cdc24909b2170c26f8053095e1f4c1fa83cd07221094083c457020e0af413780e70742166c3c984c28b9717fc2d484e109b2170c25787d31086015c18885cb0575188e24e84248b53032c2ff84df0072226c1df890109b216a42ed80cf0e4516a626f8723019e037c46d85ab0bba15fc2d085a904670fd43e783170f45053e2cc839a819717fc26f84d909c2122c01c83ab0196247c40c875b0c461d143e98165047a226c11985e1070a03f4138826f03820af4191890f07de053c44f88b7015d032e2ff84df09b213842458039095e24ac2e187150c661d5c44d823d02ca08cc2ed838501fa09c413781c1057a0c8c48783ef029e02bc065848f0cf108ce11e81a1120a2304119823701b603fc16d82b8829b053416e489b847a064c0dd80931135243e1c280fd075124160d088c1120700940f445ff89b2195c2ff82e282cf0dcc0b3840a910f0dcc20444f989f20e822ffc88709b2195c2ff81a3118212bc32683ab019e03843d885d49203068407088c0910f138401c85ff085e221c32988fd83461c64207849d0932119c21181e9086e00a419083ab0625221e31e84e10c820b0c26c865709be194401c8647110e0eac47dc64f085b0fd42168824846307a40f28231093a20bc0e547df804a00a43ef82588c231864308827f0bfd23561fa839a913723540f2415184e2054413645898b1217fa421c89b0c9510be421842f0c81224e32b827b0dcd2206388827f0dc5207636b827b0d791fae364827b0dc51ed6386827f0dbd1dde370827f0e1d179636e827f0e150ce61b8833880af2114188805708220fb41f4800a8b8723ec3664589801a001400788ee8ab700ec01e827082131ed4084838c867b090c06582588673056c1ef840b0bca130a192c6e704fe1c52185c70504fe1b5a167c1e3012608ea145c705050a1af20efc1e3004e079a0eec24711010646123858880af211406e84a70729014e36382850e1d00e6167828b0072014c1da84b3120d014e167828b0072210c02983b50d85014e25787ea80730b3c145881d121e0b3c3bb828b103a0ce435b81650c1a015c1da87d300720e5c1fa84af0d9a136436581910f4a0c9423b88c90bf617e43c285310b6e0e7420480e706d6014c0ee81df06761f7c2e1405380a61adc306833d01de09bc15e82ea80a7014c185833c86730a2c167881d076a12cc3e941918382103c0c8855a8073224c03684af06720ebc47a83f50d6e1b340b284d900721b2c3d28477119217e42db840707b20a8432e4893875e23d444986b70aaa238e2fd878510dd224e1da88fc90df0b040b282ea905312cc365481d89ba0ed4167828b105212bc40e4829902a1b0a40ec4dd06721b32080c0a702011f4e48286c28eef0a2c1dc87768f4b1b2414287108eef1b1c1da86038966) (q (ReplayFast.packedGroup 6 0x4434681a304b202041a382710142046415680db03e613ac2b14119847a004434681a304b20b7c15c87dd047a004434681a304b201e42b180e308260614403820100b60782053c23d00221a340d1825901ae034c06382b90ac606ec209818504e2080408c81e08023004405386c086cb059411482870dde1bc21b1c4b30d8100460858345068e0d040088709045218743a783630eae0ac426d829d08aa1d34379815f0fcd0d8e085861d0e9e110c008870904520d141a3834106c60a6c14c84550d4a116c1b281090c960edc3a283e309861eec2f443658fb2042a1b1c10b0c3a1d3c008870904521bcc2578745076e18bc32541c7833206ac1c082fc8023071c36d84dd039a0d141a382f1052a12fc00841c7847213743ab810b038e0a8c35241c788ee110c110845b092616f43bd40a786ca029c26e8708814f08e4053810b08ee175a053c239084e071c36d81cd01020af4160806d048a12c43ab80a702fe09b205ec0bd092908e630e874e838f073412d8239038e1d3a11cc37d02171d4c26c87570c2a01e4085875306c60da424f808109c20e1c11c84d90eae1e5c0d383a4870f1d4c08584d90eae0e1c36081a308420e9625482590b2a21b21c3c75309b20d96258875684eb0b0c1d1410b82161d4c1a283470d0a11a4291861d0e9e1a942708709043e137c3a682750512192c1db886c84eb12bc3a283ab076e0ed43a4864b0e6a0c5c1fa88d3026f23341cd40118c3a0d14040823d0f8209b40e48011082605ec21184ad04b20e4c1d28386814f091425c8345010201fc14982a1026e029c00881c904e9071e1b2808106d210dc44e8417038d17fe067886c8217042c346423186ca02041b484a9047a090421b81ca821717fc3a98345068e042c34287568217187430f808109621b040d1860d039609043e38259034608c41c9833b0242042a30ec36506d22262306c1a3037612740f489050ac6001c03c84af0e8a0ed41db805a8bff1d4c2ff87570c1a068c30ac4b10d81184615e88248c1b12740f145ff868a0d1c34242e582b20b922f3c413107d17961d583b502f917661dc83ad02f9098e3c482628baf1f2c46b427984f21adc13e86b28417082c1fe45d189621dd22e5c6cb045219f22d4c69304521db22cdc70f0e261c1404887108b131a4c34486910cfe1a5431b83f5062e03c437b453d8d261a24348853d0d2915be36580030d91158631386e08aaf02e40ac882a8a9f0ec41de817c8a7b024434b425d859a09721d1c56f10bd0d2e1ef815f041f0fd444f415182a209b40c2820f05b90d261d1834b069212fa291c46708be21ea28ac1150a9e098a285c4a7083d08ae220861c82a709fc0a9404984560122280c2890e3d126e007849a89930a0c29e428185022292024c44700910c6e1fa831a86ab0d7c1aa447586c211d2075c03301d5006e142801a898b09f43c7408d86be0232235c00908d5126e00887b0892f0574315448d8ab61ff2236c8970a01041e007810688c70a24457442f849a179a182c281060900a60818028880b245444742cb81be0b2a183c6f3060d0f5e25d8404864700fc191417f82fe07221e5c11510ce073a103c051109207a410381ca870703c43d54321891a0972182c1b706090b6622b84c284f70c5c08888a90a3904c635e80910d89042614487b6814b1f1426840858206042404280a50efa137441a40a5810a0a1405283ab0ff6137440a40a584f60c9c052848b020604c40be82d882630214142827b02621c3404887a48263137409884dd012212c43b442d9838210ec21e84a9015207be2ad878c8353103c21b8617068611442ab417d807e0c820bac4af0ee504c625887728127024c02d81e4810b042413d8327014a122c081867d0262021422083ab0d92070420788e10a0202a446f8686826b09140df82d904d904c6306832709161b1419080910d92070421e843b015212a43c64085821219f4306827b064e029404286c50642024427386c8810b042433e83ab0d8609ec1b884af0fda1b3416f8165010a05f426484c503de11b41c1869b044605d424b81350bb2175c3c285b708120fbc1e5813110de01b20bec16505be09ec1b88327014a122c0d487a5106605f42e6840b0f8a0f641fd813505c30a840364085814a042433e83ab0d8612bc3f682df04f60c9c2458457010a1e940d4c1c111c2103c42b850101522372042c0a5021219f41d586c3095e1fb40b282df0d9a1b04306860b0d721afc13d837108ee05f4204840b07b20f5409a82b30d36088c22c84950b9a17643e2878507f61204036808d048a02120bec4770b5e16d43e2851300060b8424a410984f6012c1448287088e1adc26e86cd0212088434d850b0c1a0dc4193848b072e024419086c9085e103c2fc86170a2a118c291833482130a1c306827b088e0dc4193858902121b141908091085e18543644109850e029414486b709ba1b3422d869b08ae183413d844700960dc41d586c307ae0424180841f02fa103c2b0410987ae0dc419a85790af61e0c2d9810882fb1834212841f02fa06a420782ff0d92126c4874589850e0a2435b84dd0d9a09ec223804b06e2125c2e685d10f8a15ec4288315085e142e36283ab11e510be04888c90d920ea62398898861f0fd4378428b8f22181c136427b84f60a2c187867d05120ed43618367895e) (ReplayFast.packedGroup 6 0x123a0cec1a503d104761db805d023a05a636484b30eb9047601381b900da20141de83b1023a01442d582090afd0476013816d024604740b481e7033906e60b68245037209ac16d855b01050f4e06380d70bb9099e0b681690105057618b83f507421e7c2fa85990b5e057c1e9815d014e232426a848108fa11ea104c3f5062e11320b6c05502da048a0cec237033a09ca0f3c24504ce0b7410481e688df134c240847d0119009e02e80270e1e1c441d883bd076e1c34185c7050e16024412bc4af122d009e18580270ede04de1db88e8804f04dc18583bd076e009c06380d704ae11ac2ee4027918206ac0cc85dd01ee1f0442a8211004d0c2e09b805d08de1a541d883bd076e1a4434483f5062e0e6c3cf85f50aaa01b414e830a88df04dc02e83b1077a0edc246820d0e6e1d741fa8317094a1d8423784710cdd129615882af0cde1a9c0af821f0fc912361de848d094a0fd425f84af0ee61d0433c84eb862e057c1ec84cf8b3a235225fc29b00da155425785f90ee61d0429884b5862e2352252c48d076224ca246c3bd05620a7403682c1091a0fd42aa85f90a62235421a848f82be123a246c29d00da0b0415883bd0762189439087650e7219c40af83d9113e0abc354821f05d615942b687c50b6e1204269840b08fa0d52238c15f0f461e62237c3f5053601b4226c5ad0aa904de09b86b7076e1fea09bc13707170e2c363413780ba04dc36483b1077a0edc09889110d8504de09b83b7102904de09b8283089904de09b844d876e208209bc05d089a12cc1de845502be0ec41db820d0eba1cdc18b81370d4e0a7c442806c826f0fd40af821f026e0bba22ac3b70cdd113626083b109660834150806d058215542fd878511ae0edc48f420d876e1d620bfc20d02fd10d633a83170cd1105610f86aa87db1f6c3b44387843e0bba013c23d04de0a7416e802704b105760ae8886842b1f144128720830719c42aa866082ab1da42aa86fe80eb0554203405d842a0e1c0c1402780ea0524091802700b90fa6438887f0b750e1e1db83e9070e13641f683e30e150fb626c83b711d6153c1db83b102e2136411e855b081e22e421b847309321c6440981ab05f203dc3e082bd07da1d64337840386961d821f6c93307ea12bc26b86990cf21ac42fd815f043e21fa1f4c54f077a08f406982b1053604740b888c1047a156c20781ab086e0d2407b87c102461f0c03a805c874b12bc3a04183842a060a105c43b087a105410542158382153c10a418387620edc0c183a50d8e1adc36286c30cba0fd40af83d9080e16bc2cc87c5073a155407386b5048a184413743e3895e1c521d2c3b7102a13641c3c3b70a9e0ef40d44183876e153c1de83a503060e1a1d2c70b095e0d8c38a41838c0612c41d28183054220521d2c3630d310e2e1db8602870f1b0c25783698d9a0d8e26c81a886a712bc34c418380da060c26c881483070d4c2aa85fb0f0a1324259875e823b04740c1435389661d621a7c0c501a217821a3c2c1068b199c2994341843e1b520c1c16d0305051e0a3844c867712d42014171882e05c219bc70d05121a42189c02d084500560e083130bd6005413841f3838207ca0e1c19f102105c60e1843a80ef01dc0b8431d8be20b3a189c051038209cc13883070fba06140914215887610f4254827104da03dc10a8434860f12a40e0843b03be00520cec1bf0105004e1f683e900250056124819c8017004c00580150bb90b3e188830d069e004c00a82f884730c342378424846f00ec01e82728463039c0d782bd04e508be11188d28407059430982e8802300442cb41f3802208ba02bc01100ad078600887868397004411b400b8022002a009c011002500560088014830b00442c2418380221232090c0110949020e008808280f301e418e410b83820bcc4708245026a10d40854099812a02640f34119807a10ea085c4cf04e103d63b783ad0ed103063d68758814f101c1a984088103146407a407f85820ba202dc24504e10046008874d00b6136c3ab40118472048408580910e6a02040c2810b014e1c2409080910e6a0ef432581830db600440b2803907ea0e5c03f82bd05821bcc122826f01ce0e2c19b811901821b020c2c10b014e1c2409080910e6a0ef4325801102ca00e443a83c683070fd416185c90f420f1a090c7490762016c3ab874909b61d3432583ab0e8a042c0538709075e1cd411c84770882048404282af0d4a088c0a182b10cd9048602d875709b61d341d787350c960eac3a2812102160dc40b2805b0eae1a941118143017a19b416082a10de504861d5874500b61d5c1578362817b02f417640a780b613743ab407989e615d202dc05b0e1201e4271874c80f3042c11c80790e92024439a84af01030ed43a24079875621b202dc2df0982042c245801100f2029c30a8185034607640f0808103ca0484478805a810300440d181d90c3a02041a081cb0306179c2118203072607a419d831283c31874008810b091602041a3834108e20b3c2f381ca8023004434641858c2a0466008868d034609642548241048608c42368562814f1854008868d047a209c08580110d1a18541a383450682029c18382990982122c23884af034616543a240a789821854146823d00221a340d18259014e06ec08c856301c221b208cc5ff0c29029e16f80a7047a))))) (q (q (q (ReplayFast.packedGroup 6 0x3020dac443036906f62b685b70aca1f1405381bd080d0c7e1e986dd063e07340a943d38eb609443e9822f0aca1f1441287590eba15a429c88e10d1e0634060c24f01810e6e3f48003071711cc3d7875c863f1b74326868f031a093c2628737063e1d72085c82500061d64085875c81831d6c41280c086df0f541b7840a86c70fdc23a431988e62382103c5fb09a906f60de83e50b4a13bc26a84d307ee11fc28641bd87e61352069c4170379001e1db80d3000e23aa063c4a904b1001e1db80d3000e00241de854f06321b1c0d1836308d6081c2ee8243018e096218cc0d30c0506fe111854481a70edc0694183823619c20b4c6e30dca1b7c04886d681a70ef40c1870b000e1b7416181690ec200240df86c307621d641a5866f01a6068c12c84e5095210841ab849d00a207a20c1c16907c60ef40b481bf095e060c16183b102fa002436687690e8220942fc81a30a62139446a83170ee6103c38c8499086d0b7609582738a5a157a0dfc1691029060e003892e82d305a41de873707621d642a7891d012209ca0b4c16907620ef42a7870d06c613642cd4169863205a4161815f09660f641d883bd037e123c15783f50d521ce41b482dc82d30ec41de854f09660e2c158829d0ce2060c2fc853106c605a21c5c65d0d8a1af4150805d0bf214c446a8317071506fe09c83b1077a153c0df838b86c61b221bbc41108c2108203ac3f700e90da611183e8869f0d841af84d68633001c36886dd06321acc14e892103b60ec424783f50dbd0c660038822837b06f421d430b849a12b211ac3f504690bee255838103ce0962170c5330cb909e623a84d2836b11dc11483f507ee0bb405e856506e20ddc3c881b484cf08a423b870305d9097e3e5861a841f0ac4159869a8413022c2054009876e00220a4c22904be1bc2004c00700121b84349870f0eb60ef42a786030d8e12bc3b78267036e09f4161829d055e1be4355861b0f160972004c00702921b4434183b1077a153c386870500121c440db8317088a23541f584308293052400382090cfe1a3c32c82c307b2057c1d8820f0d2108260a480070762082413c88d905860b84201875885c3057c1ec84af041e1da213cc455095e19e2104c54f077a0ec4104827d0dba197c36f86d707ea1f342d7859911aa0c5c00486e28413153c1de83b1041209e416181db0dba12cc14e86b284f309e417087590f6614ca170c15f07b2227c1fa83630eca22ec16ec4d90ecd09e60af86dd11fe1b7a104c54f077a0ec432f86710cd20b0c2e280090ce905261db8149041223aa133c0090ed5082630182b10d8d0526003814905f6082438586b705620f8a104c0070292153c1de83b1041209e413e86dd056224ba0a4c54f077a0ec400381490d06082633f868f058612bc34c83630411052600381490e160f8c00381490ff60ac435b41498a9e0ef41d882670586052440d88e705ba20942fd87850c360ab435342dd874a0b0c47384af0b8a00243b9414984ce153c1de83b105620b0c0a487590e6e1714139c3630eb909ae259869a82931304161814909661af42e283690d91099e36e892f0562202436e417b887610dc0bd858a8477186c4564237847e1efa104c6890d2210b434a4009881e230c21d800902f61a1a0f3c1ab033216320edc2c305821b3a02dc1c111be203201dc03b007a01ec03e823700b60b720e1c0970d9106e606886ac833b0c5c1cd416d91da245a0b4c43511a9047616b826e823719d433b80910cd1035e114854481a31aa435180910d5d031623984d680bb177c35a402787e61412003c02700ba001c3b580c5100a03440d183d311810346003838a818b0ec43b183bd0e760c5c31480e701ee03e408f839f0b3e143c06281cb0eda110418c40c58ff207a40d285dc800f0edc1de802700ba001c06280d106161c42068c3f50e460edc06380d301ae046c3e08805057a178424785a0818b0ec439180c701ae046c40285aa800f0edc013805d000e046c402811d076e05a41db83bd07620674062816d037d03161a780d1018a057625985b8800f0ef41d8802700ba001c01d80f701f2047c0ae870d0b36072c3fc81e9034a17020aec007076e01740dc816901ce0edc1de83b1037e067425987370e86188438e815d0cdd06e600380e7076e0ec402e81b90eba1d940ba83f5073a1e7c2fa855505c106e6003811f01f203dc01d83b7077a009c0ce81b90e6e02443af81cb0ff207a40d285e08373047c07c80f700760ef40dc8191095e070c25986bc8387024441481cb03d213640d285da8373039c1fa839d0f3e17d4308419d87620672003c3b7000e04763fd86b680ef0af426a4007876e0ec4013805d00ee092413782bd000e04743ae8765037219d208ec3b1077a0edc003811d037f1b1435e86c30cba0fd4275418581221d7a08ec3b7077a0ec408e816d89661cdc04884b1123d0476259820c800f092413881bf001a001c1db83bd02da099c0418123025a076c05784a706ad025e09886ca80ef009c40283b7012e014403b40978b7212cc2f04077823a009c40283b70762048c0c2806d058201dc139826f037e12a40f381a5012d0676106814989661b1204bc42103d2025c24e84e5038608ea03bc14900ee0b720c2c0270246047440283b7076209142ad826f057a06140ce81e78b5617842d081b987ea) (ReplayFast.packedGroup 6 0x134c23981650ada16dc01384d5011215743c4804d0eaa1cbc318840b02ce0db40a9846f016a1dcc47086e704ba081441d404385be0e2400e84af000e022c40b806b0cae0a6c33c806707b212bc16f8389003a00d434c808b102e001c035865702ca18cc15e82c30dce04d4137819101ce0a6c0b786790176219428e851f0a42166429785690b660fb409f82ef081603fc07e805f042e0dac041809b0bb500d616f8007071200740458817095e01ac32b808700da013433c8035079e0f5404f806d00ea05943aa872f0c62186c10f80430aca15a437387c50a4214e40aa88c5075e012c3a0403585be0e2400e84af000e195c045881700d6021c036804d0cf201d40b2889f07ea1da41d78741009603cc01a809f855a1ac201ac1650e5e18c430d821f0ad215b429085390b6e231401a86e6810f0b7c1c4808b003a205c25780070cae01ac03a8067053619e203ac2bd05820b0c37f86e7047e09bc073829b0cf202ec1ec886511960b0437f823f057a0b0c373826d035e09bc0738165080e0fd43b483af0e82012c1e5821f05321ac2035c65705be0a2434c808f09c9018e11e855b04b206ac0cc834901fa0bcc1c2810b0f81018607687a70111010e10f861b0aca159c2b487890aba150c2908839028e010c030806a808702fc0214035827a0594205802705da15942b487890f8a14e401a80bf036201140b3809e806b15a429085670f0615943e2816500d2021a012c08505121b2c047867c8047036c2ed401d800e08b403a801d004a056449280230eee0a2434984d9055e013c3b686ab0faa1daa011c27300c6008c11189288047056417485650f8a15743c4812b0dc2073426c876d053a1be412e80ed051e0b941fd8023052213540f58129006a0fe42be853482570abc02784d90d561dac3b682230a81018e15786aa804b007403a82b10ce5007603a822d000e059415882af053a01b4160812501760f6444f83ef06be0fcc1fa804d04fe0a240e880cb006609cc00e8039009e18b4395876706461dc4487812b1182038c01281e503d206bc10b806305d504ae0d08193002d032e354867b019600e402786af0d461ab443887e1000501361ec80bb05820132092c29d00da0b0415881650786043c14481330cb2136402786770faa19d2087c2b10c02199433583c3053a01b4160816505d215942b687890aba1f142db808909a6009c087865f10720974074828f052208140bb81ed025614a4295852d09da14342af80bf02ad043e14e806d07860ac413984d9009e19dc0df867480c715942b387c502f214bc240812500c604fa085c0af04220532033c3d9017601360b281ce806705941ec804d04460da417585650ace15a42b687c50a5e1e0c29085b7004604fc1c6836f00ce018c17a810b091200cc08741d1805219fa0e7c53302ae054e2b685b702ca01340a941b1869e0a02034c16500d2089c42d41578ad215b429085b70412045a0a9c40b004e15942b385690f8a1e0c2908086827b0594026409f83ae073c0db81b109d2171c224408789220d3c08b838d06a20bd4194810b013d01860ff81fd00c2021c0f681eb0b0e045a04fc3790b22163c2b888b109ed01d6116808b000e1b1c03a8081057a0b0c16086b300da0914150829f09b209bc32e869b0d96039c05d8223010a219442c88d2810319f40b2809f0cba00743658085010217bc174401d87b202ec0b2848b011e0ba42b385690ada14bc3c185210b6e04fc00e838c813f19f40b281390542083c03684d90d960214111822f02a615142b286b30d921f14269831900b902061ec8165087e21c442e404d87ee227a00ec01d009901d6116808b0d8e059435f860b039a0a2426c85cb0d960bbc0e885650ace15a42b686bd0f8a14bc29085b7063e0a8432e80bb07b2055c21f8865060604f403a82c309e2027c040431f8d7a0ebc02e430381161b1c0b286c7113e0fd441642b589961092116c007045a022c31d8251924a19441288637011e0ac401c86550c6a191c157815f07b20da431c42798ada193c2db83af0816191c1b88266845b001c116826789b21952116c007011618ec3288925045a0f641588634845b022c00386510c7617f4321826701620ac431a815f091e0fcc1fb83f50c9e0ebc32388710b5e16ec2d887c50f0a1e0c176838d045a0c0c13c427389820302133c08b000e18ec13385590c6d099e04580070c76094626081cd01830a74000408b81821fea026c38d0816045c045835106520de402685030b2506063208251010a1df40478180836b04ac22782728217134c1b184d48183030440a40438086045a060c4c10966247c259875b000e19340b282510fa6042c03682c100fe15943e283fb09a61d7423981b5056a030425b868e836b1d6c160864d02ca09443e9807f0aca1f14412875907f615a429c813905661a9c3f9831e8217059412887d3053e0a8408586a70cde0af4161822f01721b742b482450a4209bc0738110821719bc05c816504a21f4c29985650ace1f143bf8253021606d43478003096e1d720dac7430c420f4c3ae81b504cd042e12887d30cde14cc2b287c50172059435387f306821a3c08586dd064206bc1cd410b8cde14cc2b287c5021503063ad816504a21f4c03f85650f8a0fec3ae80c107a7061c27a40c18eb6059412887d300fe15943e285690a72)) (q (ReplayFast.packedGroup 6 0x1e14420861b045218e445c865481db18f416183ab076a03b2063c125018e0004095864c825b0244327412b8c6e08f41d5849b0256209a063c12d039a0b7c063800989b60022063c001018e04b41db8760825b0004063864d0cae136432a822907560ecc32882d10c9d04ae07080cf0ba904a61d583b50c9e024432340c7839a0b7c06383bb0011031e063823d00021934329855b0252137c32883ab0bca05c432783f5081e10dc2398499090a232438c841f059e17e40d5838f07260be43ce83c90a620b5c057412989820b7c1d984e4818f031c092c2df02430eec00340c7898208f400082df0c9a031c31a80df05360ab431f86390582048432a83b509be191c328806311f5048610f84430225031e06383b50c8e137c328815f07be0eac327831707ea133a063c23d05be195422184770452044c31c81a70532230431f80e1019e0b0400185d50bee104c063850f0c0d044e23b845b092614dc2e682bd0515043e14482850cf9043613b832082170a0c1a040fb850a155a063c24702a1019626f8064811306940ec406985060e1a030c24900c100d645f81d08067119429140018002137c00084db006600041c480cb02e900ce259800109be000426d800100660ee41d2403380020eb407d8103064e02240198933006a031c04381af010201a2063c4270d661ffc3d0856e810f068c0498087018e11b2040c441062e16fa01ac2c3125d00ce034893300660c5c22088530aca022401a82e7042e205c0d1808103c500ce019806881f700041d68089006a000407d810b062e0eec31d86550c7a068c22082c30b7e214c0d7856503c6085c420410b8776193a07dc08900020eec31d86550c9e068c11e844100660c5c2df8401118100ce15e82c100da0914019826e81e712bc35840898002136c079808881eb16042fd833107321352079c4df000103a6074856881db191c2e2864e811300040448389019503a629085390225036e38c85510871032e1dc85d9035102fe02581d4808b058423180450ad2148429c872d0219022604484af0d321dd43b9837d0dcd02261a9817500d2022401a8001045212bc434844307fe0ee43a0804b0c1208ac07a40b585320a6c32d409f8452150204dc4af0bb5022600083bb103d018607d812d015d00d601a800105be018425784db0b85018600084db00c102060d785be80c300d4081806b0072103401a810300d6023c034803502060004035803903460b7c144827f03a2230404381af011e01841ff84af0ee603d4220831701020af42df40878fba024a040c23d0f8200ce13680e7035e00ca035c28906a5019e033808f0ca901a6257877480cf1aec31e406583820eb42ec843d041602a418381ee80c317640904035895e018401a403388ee110401940618776000201ac00109b6195a019c317073e0fac21940278d020a6c32c401d8346079a000c00105be0e2404586c7095e1dbc14e86f9000e1944158832d0ce6007401a869300c2009c01986ab0e4a1d2c02f85650ace1e242ae87c50a5e1354032812b0dc1019605d80ed05221e04147812907f207b40fb85a7027e0f842b840618ca20b7c3bb808f0eda018411184af0ede2494158832d009e24c2030c0330d55017e19682e8809b06bc12e403580020b7c003838901161b1c0e684af04e61dba019c2af114100b60cc882e804f0b0437c829d1141000616f80070712022c000863b095e1b34016808105be001c1c4808b006a000425786cd005a009431d81650d72182c019865d041e0a840c7818910be01b42b285690ada15743e285210b6e0224013804d10c20c7a026c0b509060a42019c13901760f64170806902a500b6012863b057a0b0416186b50d66091413784d901ce1b2c150829f0cba1a6c05d822f10b22192011c7e10de1000601a8187095e0194033806d0136000416f8007005a008c0268389021d008e026872f0eaa1a6401186e70f5201843b483af0e82217c02f8565079e1e242ae87c510720a3c14884d301d206d2011c679067a2304058802310be20142b480e70a422192016c657056218d4299834502be0f6413c40018136019c03284af006a061c16f8007010e01ac16f838904fe0744092848f07e601b41af88c1016205941ec82b1055e0fd4065803307de000401c808f009e1d9c191890f01c600b415a400187120002043c4af05be001c1c480868047008c33c409b85be001c257806707121332043c2510cad019e03284af05be001c14e8657053619e4033804309c9019616f8007006a12bc03240758b6e0afa032c2c305820af4036823f030e0b7c12c80b1053a0a6414d86570dce1ac419686790f820f6407384e50086219428f85210a5e15a409f81f905dd010e32b8289011e1a62012c0250c7500d616f8389003a12bc3aa872f000e195c318808b102e01ac01a86990086090c11f8241047a01b42ed81db0dce013400c87a90cf21da41d782ad0e82217c358805f0aca1e242ae8839051e03a40f681eb0ae5010e16f8389003a12bc01a8699000e022c40b806b0cae05943aa872f008601b402682c10cf20ab4358885f0aca15a42b687890aba1f1429085b702aa15540448027075e1d0402f83d500ca20e4147829101d207b416e406589a611cc26a81650eaa1cbc31886e711c21dcc23e846f09de011c28d806480bf0b0442f85650f8a) (q (ReplayFast.packedGroup 6 0xb7c01b86890d261a44013834b02ca0fd42aa867d0cb2227c2fd85f9047a037c1e687850a6216dc46082fb05d61bc4204801d072a085c34b836b00c2107424f87c3023900de160817d006e103c21b8473013a12c414482c101861f2c42f40c38582097c092403785120b04258803702ca217c1d1856907ea14843b287390d8a052c222804b01621fd446080e7030e049a01bc4b105121cec36387630ed6012c2228037024a087c074880e806f08f402582890582056443587f50f0a039c07a87c1024e09c41808211030e1f1c0e4401989620eac0be8019016a040c01b80c30b1102d6207843702f6230c21084230946092c05a40c3803200dc1d58035016e04641d58019016e00dc01a86df0eca14ec42f40b78e761d8c37083050ed500de1d5807502fa0b0c16382c50cfe1acc36b86d30c1e1b7c370823f0096059401b86e3081e10dc0bd87190946108c05ac451095a020625e82ce806f0fd418b8445027a04cc055836d06e6234200cc4b10031009e34981510d21006614683ab02fa00dc2078171086e11cc00c809d0102032c013829b01f902760ac80b50f960ba200cc245051a0eac1c482bd016e02040b280d3004e0a6c30586bf0d7a19f4362804b07ea23242fd85f909fa16dc0a58115081202c404e80e706e613c428b80c3003220c42dc40d38cba196414c87c101a6196a05bc13901b602dc34886c505321f0435480d381ce034a05bc3f511921f843e74037851a0eac01b80b70272009c14d808101fb046436240b7806e0eac19680b70102032e32c86710512046205bc0b505d215942b385690ada1e4c29085390b6e124406580b70d25032e3e284d309aa0f7c10a88250986102c3b28739089612041aa40b78e761b1c0258299082a231205ac2df05120cdc1a58692806f0eac03a80b5027202040b2829b0c161ae435e867d0d8a1b24025844507ea0c5c055813d026611f41b68036804f04e41448027021d02d615e83ab0196020432e8659016a0a2410f80b681970af412280cb01b60f7c07e86890d2208cc34a40ff8f461f3a07ec32d058a0b1c15e8075016e089c10f80fd0c161ae435e86c50d9211141fa8317109602ac09e836d11a103f63e08299081a039c35686a9009604541fa831701c7053c28e40b7865a02dc17780e70aca1f042cc86bd0d8a12d436440db8d8e1a4c3e0829901ce1aac069c21f016d032e16f8289066e09bc34486930d2a0fd418b80e709f21f3a05bc289065a2224025840c80cb034c30b85d309760192056c40f015902860508695088e1cf2050c44108861a22035c3b3008101961c0830a80c708a4207804b088e093c0ea8187035e036a01ac2df04fe00d2020c2df00ca022c032802302060b7c03180010d861d6c04381a302ca13940d7808f00d601b416082e90aca15a43c4852104ba1b740dd88c1059602c415c8041022d01ae08181a3010e00f43ad8165047e096414d866f07be01ac36e808905860efc343835701c6227c19184a70142220a035c23f053609640588103011e0efc03582bd05b60ba40e5809f8ad207a4290873080d71f0407f80fd0396240c071406380ca008c16f806b00da0b0400087370d861d6c347816505120ba42b285690f121f14290882502961d6405880630dba0974269884d035e0e2a035c06b00021cdc361875b0d1e012c0b2809f0dba0a2438e874310be15942b4856d0f12148414c86a702ae087c1448165009602dc24b8280813f0a2414c86a7043e186c2b485210a722312040c6c7053619ca035c2bd0586000439b86c30eb61a3c36e804b0f820594144829901ce1a9c10f888880cb008c032806d05822054040806b09be000404f868e80cb205403281130103137c08180010e6e1b0c3af8087035e032c1d6875d01021d62089c06500d6044a0afc0010d1d044e26f84af0d1e12bc04fc75f013e032c3ae4065857a0b0c03280010db9019608182df048a057c03284df00021cdc361875f0eba0a6422086a70fe6044a0afc06b106e057c0ac84df00021cdc361875f00961f0411480e71111057e00086c302af0a6c337406b851201ac3474075843a1d2c2fc816500e900de1b98846806300dc018833282a70b1414280eb04f505461428118829b033406e85dc828f0a140ac80b90fee0ba209fc85b02290396114833f10e6039209ec3f107a21672099c40904aa0cca095c6930d2219fc1fa827f04e904a616180f106350106020819a81db1c8436980ed0e49049e11e87c104e20af40d782e9024e074a092c8ad0d8d04661fa83a281db0b0c07888b4818f00bc17c402385be048401140a980021b0a011c023018e18dc31d82e30cae099c000864d015218f41d98651076a0eac0be81290ca612dc2f586eb0c7102a61da83ab02fa0ecc32884d9020e19540948653038210f410580a903be1752056c1190159031e000864d05c6195c0e683ab076a05f40638267076619441d5864f07ea0ed4323817d045204a40d683a90ca5031e16f82bd05820b0c31f863d048a12e401d826d04de0404149817f09b202b2033c45b0985008e09280c70002193407686370c7a0b0c1d983ab076a1944327864707ea04ac32b82b10c6a057c14e863f068e1554011806682570ecc32883ab0c9e0d2c31a80df0346015c12c833d116503b631e827d05860ecc32880ed0ca60eac32788250bf6) (ReplayFast.packedGroup 6 0xb7c0be8087034613640d7803d06ee0a74158806d009200a4051807904ba1e242b2886b030619ca024c49b004d007e00f806b0015007e00e800b0046136c0d184d9053a01b4000875b0ebe007c38d875c803f059416f87e7055e1fca00ec01d003e00041d5868e803f00741d5801e808f0004049401f80161364011800b09b60a2400c808300021d7c3ad8229088e0dc40728165017a0c5423b81a90eb9007600c800b0046011c03684d9003a007c349816500d1007e00083b30d1d007600e84db09b20a24010801f0d7a1ce439d8667099100863b380950ed9007e14480490992008406b85650ad215ac3e285390a262094031876a803b136426d8289003a01d400f80890e7101d63b3876d068e0ac433b401f89b6111c158801e803b00740414047808e136c349816509b201a6348869307ea1a240be86970a7a1bc4207843700d216ba023c29d00ea011c35e82a1053e0262034c7c50189011e26c84db008e1b2c3b3876d07ea01a40c6809c80d31d44316872b07121304034809d853e1aba034c165051201a4101814706e606f2023c4db0512012402382a10659011e114844700960a2443b82ed031a15a42b585390a26018c023407982d21b82010c229088e012c14487210c4a1d8c0b2837101ca140410c8877017a0084059818b08ee01e204cc6690d4606340a340958f361552049c08b0d85023e1b883f50405022611483b30e760c242aa401f80960a24196808f10ee0bb409f85650ad215b43e285210a7216dc1a78117118a075400f80ed0112158417b80f106ea141c3b186710276102a047c2290b521d9c1a3867681131a5c3b386e50cee012c0788159111620e202fc0010eb5007602f80010d1e1d643ad82890039020e000873680bf00043af40578172151a024c6c50d8e00761fa81650291006e362830f0d8d00660058023057a0b04161806d0032006c492801d075601aa00ec2df0002007402f804909b61b8426c817d02d2103c42280648093000400e84b9020609141508191026a136413784db065a015c01980e7020207d405c81110526147c0f8877f06ee061c129401b8046002c160806d003624941d580748037008c00582c100da0b0c15e89250106006c33f86d70dbe011437083f506ca1364372404589b6002a00dc2bd0586249404180190542136c26c832d048a05f415e80ad0a7a006c39f87670ee219dc3b6804b07ea0c5c05c80e3022d006e29e832d058a0af411480a100921ccc38b87390cd202e407d8109003601140c5856901d6148408840498452012c1ee8049030602e410c404984520cb43b187250ce61dac05c80fb08ee012400d818b02a5020e35984db0d8e13640be80ad038501d6000868f0d860a8414f866f0d4e056405c810a80d70b7c054805f89b6022a00ec01d0d85015e26c84db009e011e14f804183721aaa019c6710cbe19cc027811a803b1acc12284d910fa070c1d986c68033040c1428925004a136c363400b8046002c3a080190ede0074020806d0066011a026c0010ec1011e160816502061da40aa83f50bf617e43c285b70de21dd4047885e808300cc3b782df0ed201043738325025101063b7876907ea05f43a0810305be139c12284e50ee6023c1d1831707ea059415e826d04de06bc07383a10b46167c2cc84fd0a1e16bc08a8409065610c200ec00b0d3200cc00e403b8756022a019c00107561d8200ec0230512002c00c876f003a01b40aa82c10f35007600087610ede1da41fa817d0e82012c144816500761dcc207843b035e007437382c301e2145200ec40f0ede09140208047102600740194047861a0e3c1eb84ac80831dd405682bd029100ee3b483f50e82012c14481650c621cbc3aa8317088a0244182813301561dd4373836b06da0dcc239847d048a0e8c1448165057a211c1e083f10066168c24f84fd0a7e085c4514019801600041d987608017008c020806b0032002c036803b07560b7c01482c10206011c42f83a3096215941fa80750f121b7c0268086808f0b7c01482c10ec61b8425887810d8e1e240d18565101619cc02b80df067a096412085dc80770b04005810305be13941d5803b020e023c01383a710be159425887c500b9002e1d582df001600a408180470962017c03ac6b302521b1202fc087034608fc01e82590726022406784230f8e0bfa023c2df0052040c3b186e1058603c425886c7010e011c0d782630ac9011e14d805e8017040c16f84e5075600ec08385e5011e139c0058027008e12c4081808f01f9011e0b28075048a0af416382c504de039c25886c50c161ae435e86c907ea0c5c09e83a10b4616643cf84fd0b5e17d408a80a71192011c4684027834623041c980e1019e0bfc211400b8206023c083813505be00ec12280270d8e002c25084a70822121c04a82bd05b6072c041809d0ce6015c0a685dd025e02bc13480930132106424f409d82b202e40a382e9030e027a04ac24504de09b408082930b0608040cf8469100208e424f809506f5002e42285dd070212b425d84bd059e002c233841e804f068c46080e1019e177200ec4bd0f390066035804100460eac0be801900da0b0400e80350256009c207843702f611cc38c809d09a611442fd86170f0a186c42f823b0f2a00de258869a804f0b0405b885f074615941fa87890dbe21343b2401d8582)))) (q (q (ReplayFast.packedGroup 6 0x3404a4045807e0eac1da817d012601e400782410726096200ec389003a0ed439d83170756040c0228049010e1b840d780010e1e101414a844100da0b342df4045871200741da873b062e1a4c22280950d26022c27082a30eda1aac22d8221008a1db204cc2410486177204ac0010e1d022e000890880c70edc32a83ab0ece03c437282df122e0eac3b3804f076a0e5c25886cb0e7e1d9c18b83b70caa00043898917080a0a941fa814f00c619da03ec00104ad008e0218654800b0014011407b800a031a013c005004d0126002804880ef00140454015800a0052008c005002101ce00280ee80cb001403b405d800a10ba01ec00505f9003e01f8422801b13840414005801e0034002805d007a0ed42bf403d807a003c002800d0002242a01ec05d000a003c00683ab0b56019401e85dc80bb01740078005001a01cc03e807b0fe205740078005001a0a9c04d405b884e060a026c05b0099024e0bd804c811f06a4026408b83e60132044c3070099005600a804c809f013c02640838c2e0132040c813009901fe393804c80f3230c026407783c2013203ac719009901c6038804c80df215c026406b838a0132034c43b0099019e21b804c807f103c026403d807a0244026403d807e00f42f540658002138c30c405d801e003400280010b81013602e86c9009a12c426e877280af012c02b406187b2149a02ec05d0ed6138c026405d80ba1d7402682a702e9017602e82a7009901763b980010e220a9415186750d5a01741db865280bb017422d8339076a1cf202ec71109c21dc2026c0010e21011e1ef8066808713841db875e80270ffc04583b50e0a0024009870d01221c440be864109161864272840f0c2e1184010881306760c441c8839301de10bc02186e8808b11dc06c84928083122c37d403b888a02fa009c3ad0075002648b88ed122a001c32080090026101402986b705321ba4021804480272454003864100121b440098029805222fc341400980120172009c25b122a001c320801300ba08fc202891702da0a6c331804707560ed42f282590e1a1c140d18683016a0102023c0b1008e17b41d584fd0099011e06f80e1019e198c2e083df05b200b2009c6e9080a245c01586410026010c38684af07561c2a021c6d1117a231c014868280271c4c26c82b70013095c3858713122e1364202823d0056190430c83b5008e17941d580090e0a1c3402488c100860fd434181990356004c02585c10602106c256805f057201840328711086e11cc3e188c904de17e4073864480cb0c5c22288910661017e25d8080802706640d585c107ea08f41ca805f083e204c250871100260c5c07f866280c716bc3e7405f88be0d6420c81b3078a12b2004c00901c2033c1c987c70b81011e0d384690b2a2302021c8ed118218640e34041860a1c42015c04100561c52019c72907c500ae25783b70e15007e1fa83a08013007c019802b0086032406a85c1032e002415d404380be007c34180330d6e02c40c386410efa094c2a585490a4a13ec1da8705008e198c43187290085017e019805d8d6e014e2588916803f065401986b700561704064801f03020ecc387401f805617040668033003e067c15d401f8056170426c8713076a02c401986b7030e094c2a680c90c821ca400f8044809b0e0c38640478056061c06a80cd0c82170416481970c0901161d5870c80871c5401981408083136c00340338056033c0cc85c0803f0fd42d1839d00660fd42dd87050de2056c33180910e2208d41e68371072e05f41ff85fb0b02039c07881050da201dc00f87c10dea1a0c35b844701160cd4180839501ba03342e0403387ea168c255839d01ce03c43688879040d009600084dd0d41008e0d5819905f9004e06f8381072a17c40094021871e142a00fc1c110fa12a421d401d8eb60eac3b1401b835e021a00cc42b0719002e13084208003002c1d7800b0046040c00c8039003a006c1da805f0002007a00cc00b076a006c0af8019003f0b7c02340198036017c0118289003a000614e806d003200043ac401d801600741da804c803b002c1da800b0046040c00e8039003d007600e80210099007600e8021876a002a00ec01d0016007e1d7801b00460b7c00087590eb6024c00c83f50252059403683a30dba0a6c15e866f0f821e6407387bd0b5d007600e800b00460a2434b83b50046040c14488370085007600d82df0916139200dc3b90015006616080948017007c1d58063003e007400c800b0046011400d806d09b2006c012817d0042017401980530082023c37087810f12154c2b285f50ef20fec35584b70ed501063b186df00ca059408681af0bd500ce0be825b09ce019403a804105660cb4019807f068e1c042b240658ec61d94288885e803713640418025003601ac034817d00f2103c422806f00c901e6035807900ea1ea414f86aa80d705f416f87670dbe0a7c035891b0bd606bc214401b804a014c36286cb0d8e1acc0b284ff0b5e006a041c02502fa139c26c829f008201ac03a81190ed901d63bc85650ada1f142db870102ca0fd41e386f10e7901ae16f87390ec61d9c3b2891b02ca0dc422084770179017635e86c702ca01743f0801a80d31db43d486e480a71b5c39c87a90e75009608182df050a00940294063803e0eac005801d003e136c00c80230206) (ReplayFast.packedGroup 6 0xf403d8067001a0d34229831d049a12c403686e7117a1da2011c5e501250016031802d0bca0014009802280771cfc02180570d9500b600085e500fa068c0164013807e01a4033806b002500ce01f83df002f056c00b809e805712c4004c0630ee900060008008805301cc18e402580ce11440064023807e026200cc07f0101004e22983fc8013004c04e8009014e018c37d4009804a004c04e800900b2131c1da83ab014e1c14386817d012200fc0028069046e02640d786e905aa1b42009c80300260e2425787150032068c2658074803300ac060871480270164011800908ee006438683f5095e1c5400983d902b60dfa00cc3af0031008e051801980b2006401486d100461c14015800900c6021c0d7803306e21bec0fd80a100c21bb412e401980460164382800900c6068c39180b100660dc437d84cb03f610941ec806106020062011c68300761c1403c80a90e1a0c5c01380630046002423b8441009a1734249845b014a1c5203cc02700c6008c00484770e0a110402c84af0286004c38a403b8e0a01640138063004600243688029036e05cc01d402d807e018c034806700f2084c1fe84510059004e1588012806b0aac0094029806a00a2032c84f01390046031801080bf018c32a4055854a004a011c21f00461c4a022c04500aa1a3c02f83b50d11017e013806300860a9c34c845b054a004c00e8637067202b202ac353054e01160008682803b01541c48063077a0ec400e812100be01940448045095e0172044c121054e017a032c2a70035017e02f805480bb1d04048876880b70004486405580c60ef41db83b1003a1cdc3af820d01220112028c45b0671004e009867909ba0192009c0550106018c02d84c10df6017403185e500260142041c0630146029c04d808e80ab0154056806480ab018c33b84b1003e009c22d805b0cb208843eb83f50ce212bc1d5866e80270154009405b80ca02b402d84dd0cf1016e02d805d895e19ba02dc06500ba018c1d585e500fa0ed402d407d807e003403f807480cb0004331405d8346007c02e80070cf101760d1805c80af06340ad805680c7122c270806480a7009c00f404380221a5a020c1dd0e0900e600484e10035009e0418001004e00540208008804f02b400080a50e2a029c476402383ea181200ac2a30029006e49187748023019403e801100da0a5436582970ba1004642783ab05be006c3728011020e014c01386ca8037213c1d5876700c60b340118043123212c436580890f02099401c801a81130b341d587670aa617d441280ac81070abc00a407780ba195a032c0010011017e259801e80bb12c400f40598056190200fc0010d6e007c27086ca803f000435b80ad00b2007c31d83b711e5016600087ec803f016400f805d0d65007e1d586c5010a03c445e801f00d9017600083ab00ca0c9c098817d0d6e020c02ac38f007e0c44006806700e6114c2f8401f80021fb403286b90c1601741d586c50f520fd400f82d300aa16643cf81630b5e17d411a88c907b60f4423a405d89160194193831500ee19f402e83ab012d017618a8083071e0e4c1c8803f108a017c02e84ac8107122c009c03f002501fe228806680ef0194245825b064e07341d5813100a1019635e83b500b31b0c000836680ab13e4378404f8552005201bc3f309a1009600386b6802b009400a804f00ca1bec45580370d3a009403286b100b20f7c0ad84af0d4e0eac35480f107ea2232028c03f00ce020c049845100e9013e0128054806f005401280650df60094358804f054a00da027c0770d4e005435780250d62019402c865b07be056c1da86a306e221c419c85b308ae15ec028804f010219ec1808447119d014603283ab00a101de01280f280cb022c03286b1014e1a9c153826a80cb029c03b405980b2019403bc4af0d4d01961db863880b300943584055806e1ac2028c4e101a1005e1fa807e802b13840454011802a0ef400887c8802b0ec41db801d09c2005400881850eb1004600882df0966068c1b3401185e2005c07c811f002207a200bc26f002e07a4008816b002e03e409184a9062612a40398422802f1384124824700a2005c1248059048e01442bf801500aa0ec42d5405588ee110405580ac802b01dc00a80550112019201ec3810079028614e83e6809b11dc3c888a910a608c42194015802a03dc026409f8b5e1ee204ec0010e15026e05180a902f9026611e84ac80930124284409588ae1f42045c0010d41012e23c821b0929012604d875501420ed4399809507561d1c0be83b70c92027c024868b013200fc025806680931d1c324835f06ba02741d080f10db2022c02486be8137022c35f82a70135015e1438056803b0eec00e40ad89c60072054c3ad0039029e1d9801c814b136c00e409f86be0d8404f404b80960d741ad833f065e1d4418084990101028e1dc801c814312bc3a1400789ba136c003409d8f3e027204fc0a50aed022e258808a813b17d410e409b80021c1a04cc35f06ba0d6c025844511220cca045c08b012b007400084e30e0d022e3aa83ff09ba001a009c067010611440404007800200740038012808b153c047401d808a007436340458962022a00ec01d0ca204dc045401d811623a41d583b502fa007401f8067012a0014256823d01322114022400587020014251409588a6)) (q (ReplayFast.packedGroup 4 0x36005840c8013001402e8008800f0074056800f001a001c00f800b002612cc26e80168027007c01a8814801f001c00f804f10290036003800d003d001e002800f00160eac00f84b1000e0172007c00f00c6002c32a8013007600d2007c00500160eac00f804f001e004e015801e802300141fa85990339003e258805c8007001422085790b62173c2f9800508ee00dc1b887d100621254025845d08b208940018049011a0514378400b89ba002a006c4b300c9002e056801d000a002c00680090cae056c1da876107b20ebc3b4847711921f843dc400d800a018c00584b100a60ebc1da801b08ee011c2f187c511922392005c055003e0ed440a4005800213740008005007e0034005800d0022020c03180050036009c009801707b212bc32b87410176056c1b888710b6216d43c1838d0602003c0d180450442111c03840178ec21cdc028864c801b020c009803f077a0ebc00683d9095e195c00b8768801b0ebc1de8083002600143b0864d00661d62005c54f00ce00341a184510015004e00880550001004640d8005803a000426e80050002004c00880768027018c01f85e500fa019c0068013069a114400c8021005e00a2008c011000200fc2f28024802300fc03a802300ea02040178005000202b400f803f002201bc1d585e5010a) (q (ReplayFast.packedGroup 2 0x2c16f84dd0082245c32b872f001211dc220837100060eac3c1805b001e0f640a180bb00c208841c685b5008a0c0428981a3012a1092006c00500260eac0068011025a017a008c00f07be001c00a82df02b6014400889128027003c2608007002a002c16f8039095e005a008c7b9002216ba007c055000d) (ReplayFast.packedGroup 0 0x80ad003a00140068007002a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h114 h116 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u94 Z1104 94),Z2439,Z3897⟩,⟨(R u71 Z332 71),Z1402,(R u63 Z2824 63),Z3983⟩,⟨Z541,Z1712,Z3351,Z4065⟩,⟨(R u65 Z851 65),(R u121 Z2100 121),Z3660,(R u65 Z851 65)⟩⟩,⟨⟨(R u1 Z45 1),Z1195,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3921⟩,⟨(R u65 Z415 65),(R u94 Z1536 94),(R u121 Z2939 121),Z4002⟩,⟨(R u108 Z587 108),Z1813,Z3434,Z4087⟩,⟨Z904,(R (R Z2195 u44 44) u59 59),Z3722,Z904⟩⟩,⟨⟨Z141,(R u121 Z1270 121),Z2653,Z3945⟩,⟨Z456,(R u63 Z1557 63),Z3158,Z4024⟩,⟨Z700,(R u101 Z1889 101),Z3524,Z4112⟩,⟨Z952,Z2276,Z3789,Z952⟩⟩,⟨⟨Z259,(R (R Z1365 u25 25) u59 59),(R u114 Z2784 114),Z3964⟩,⟨Z486,Z1611,(R u128 (R u124 Z3308 124) 128),Z4043⟩,⟨Z775,(R u37 (R u7 Z1974 7) 37),Z3596,Z4138⟩,⟨(R Z1017 u92 92),Z2347,Z3868,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),(R (R Z2460 u44 44) u64 64),Z3902⟩,⟨(R u7 Z338 7),Z1411,(R Z2858 u127 127),Z3987⟩,⟨Z558,(R u114 Z1752 114),Z3384,Z4069⟩,⟨Z865,Z2117,Z3666,Z865⟩⟩,⟨⟨(R u65 Z65 65),Z1200,Z2600,Z3926⟩,⟨(R u65 Z428 65),(R u94 Z1541 94),(R u121 Z2943 121),Z4009⟩,⟨Z609,Z1831,Z3445,Z4094⟩,⟨(R u114 Z909 114),(R Z2222 u123 123),Z3755,(R u114 Z909 114)⟩⟩,⟨⟨Z160,(R u121 Z1277 121),(R (R Z2668 u50 50) u60 60),Z3949⟩,⟨Z470,Z1564,(R u128 Z3198 128),Z4029⟩,⟨(R u71 Z739 71),(R u101 Z1898 101),Z3568,Z4117⟩,⟨Z966,(R u101 Z2322 101),Z3820,Z966⟩⟩,⟨⟨Z266,Z1384,(R u114 Z2792 114),Z3968⟩,⟨Z496,(R (R Z1629 u30 30) u64 64),Z3319,Z4050⟩,⟨Z785,(R u101 (R u71 Z2000 71) 101),Z3616,Z4145⟩,⟨(R (R Z1022 u92 92) u116 116),Z2362,Z3877,(R (R Z1022 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),(R u121 (R u114 Z2519 114) 121),Z3906⟩,⟨(R u71 Z365 71),(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2880 u64 64),Z3991⟩,⟨(R Z569 u44 44),(R u114 Z1758 114),Z3390,Z4074⟩,⟨Z878,(R u108 Z2154 108),Z3690,Z878⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1215,(R (R Z2618 u49 49) u59 59),Z3935⟩,⟨Z440,(R u94 Z1545 94),(R u58 (R u57 Z2953 57) 58),Z4015⟩,⟨Z635,(R Z1842 u44 44),Z3477,Z4100⟩,⟨Z919,(R u124 (R u108 Z2259 108) 124),Z3759,Z919⟩⟩,⟨⟨Z181,Z1288,(R u101 Z2729 101),Z3953⟩,⟨Z477,(R u63 Z1569 63),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4035⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),Z3574,Z4124⟩,⟨Z992,Z2332,Z3828,Z992⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1391 u92 92) u123 123),Z2803,Z3972⟩,⟨Z503,(R u128 (R u94 Z1636 94) 128),Z3325,Z4054⟩,⟨Z808,Z2028,Z3620,Z4158⟩,⟨(R Z1072 u69 69),Z2383,Z3881,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨Z35,Z1183,(R u114 Z2574 114),Z3910⟩,⟨(R u71 Z370 71),(R u94 Z1531 94),(R u128 Z2887 128),Z3997⟩,⟨Z574,Z1787,Z3425,Z4080⟩,⟨(R u114 Z899 114),Z2188,Z3716,(R u114 Z899 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1229,(R (R Z2642 u116 116) u123 123),Z3941⟩,⟨Z452,(R u94 Z1550 94),(R u121 Z3138 121),Z4020⟩,⟨Z652,(R u108 Z1853 108),Z3510,Z4106⟩,⟨Z940,(R u124 (R u108 Z2266 108) 124),Z3763,Z940⟩⟩,⟨⟨Z187,(R (R Z1338 u92 92) u122 122),Z2757,Z3960⟩,⟨Z481,Z1590,(R u128 (R u124 Z3301 124) 128),Z4039⟩,⟨Z770,(R u101 Z1939 101),Z3579,Z4132⟩,⟨Z997,Z2342,Z3832,Z997⟩⟩,⟨⟨(R u71 Z322 71),Z1396,Z2813,Z3978⟩,⟨Z525,(R u101 (R u65 Z1692 65) 101),Z3333,Z4058⟩,⟨(R (R Z833 u25 25) u49 49),Z2034,Z3653,(R (R Z833 u25 25) u49 49)⟩,⟨Z1088,Z2404,Z3885,Z1088⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 Z1117 94),Z2444,Z3898⟩,⟨(R u71 (R Z333 u69 69) 71),Z1405,Z2829,Z3984⟩,⟨Z546,Z1723,Z3359,Z4066⟩,⟨(R u65 Z853 65),(R u121 Z2102 121),Z3661,(R u65 Z853 65)⟩⟩,⟨⟨Z61,Z1197,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3922⟩,⟨(R u65 Z421 65),(R u94 Z1537 94),(R u121 Z2940 121),Z4005⟩,⟨(R Z593 u92 92),Z1814,Z3436,Z4088⟩,⟨(R u114 Z905 114),(R u108 Z2198 108),Z3724,(R u114 Z905 114)⟩⟩,⟨⟨Z155,(R u121 Z1271 121),Z2654,Z3946⟩,⟨Z465,(R u63 Z1560 63),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4025⟩,⟨Z705,(R u101 Z1892 101),Z3528,Z4114⟩,⟨Z958,(R u37 Z2291 37),Z3791,Z958⟩⟩,⟨⟨Z261,(R Z1366 u59 59),(R u114 Z2786 114),Z3965⟩,⟨Z488,Z1623,(R u128 (R u124 Z3309 124) 128),Z4045⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),Z3613,Z4140⟩,⟨(R (R Z1018 u92 92) u116 116),Z2348,Z3873,(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1165 71),(R (R Z2461 u44 44) u64 64),Z3903⟩,⟨(R u7 Z341 7),(R Z1416 u60 60),Z2859,Z3988⟩,⟨Z563,(R u114 Z1754 114),Z3385,Z4070⟩,⟨Z866,Z2135,Z3670,Z866⟩⟩,⟨⟨(R u65 Z69 65),Z1201,Z2613,Z3930⟩,⟨(R u65 Z430 65),(R u94 Z1542 94),(R u121 Z2944 121),Z4010⟩,⟨(R Z621 u5 5),Z1837,Z3446,Z4095⟩,⟨(R u114 Z910 114),(R u124 (R u108 Z2252 108) 124),Z3756,(R u114 Z910 114)⟩⟩,⟨⟨Z161,(R u121 Z1279 121),(R u37 Z2703 37),Z3950⟩,⟨Z472,Z1565,(R u128 (R u94 Z3199 94) 128),Z4030⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),Z3569,Z4118⟩,⟨Z969,Z2325,Z3823,Z969⟩⟩,⟨⟨(R Z269 u5 5),(R Z1388 u92 92),(R u114 Z2796 114),Z3969⟩,⟨Z497,(R (R Z1630 u30 30) u64 64),Z3321,Z4051⟩,⟨Z790,Z2011,Z3617,Z4148⟩,⟨Z1028,Z2372,Z3878,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1174 71),(R u121 (R u114 Z2523 114) 121),Z3907⟩,⟨(R u71 Z366 71),Z1499,(R Z2881 u64 64),Z3992⟩,⟨(R Z570 u44 44),Z1760,Z3395,Z4075⟩,⟨Z892,(R u108 Z2158 108),Z3696,Z892⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1221,(R Z2619 u59 59),Z3936⟩,⟨Z443,(R u94 Z1546 94),(R u58 (R u57 Z2956 57) 58),Z4017⟩,⟨Z638,(R Z1843 u44 44),Z3503,Z4103⟩,⟨Z922,(R u124 (R u108 Z2261 108) 124),Z3760,Z922⟩⟩,⟨⟨Z183,(R (R Z1309 u25 25) u30 30),(R u101 Z2740 101),Z3955⟩,⟨Z478,(R u63 Z1572 63),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4036⟩,⟨Z765,(R u37 Z1907 37),Z3575,Z4125⟩,⟨Z994,Z2333,Z3829,Z994⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1392 u92 92) u123 123),Z2806,Z3973⟩,⟨Z514,(R u128 Z1641 128),Z3327,Z4055⟩,⟨Z810,Z2029,Z3647,Z4160⟩,⟨(R Z1073 u69 69),(R u63 Z2385 63),Z3882,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1186,(R u114 Z2577 114),Z3914⟩,⟨Z386,(R u94 Z1532 94),(R u128 Z2894 128),Z3999⟩,⟨(R u108 Z576 108),Z1788,Z3427,Z4084⟩,⟨Z901,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3718,Z901⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1232,(R (R Z2644 u116 116) u123 123),Z3942⟩,⟨Z453,(R u94 Z1552 94),(R u121 Z3149 121),Z4021⟩,⟨Z670,(R u108 Z1859 108),Z3512,Z4107⟩,⟨Z945,(R u124 (R u108 Z2268 108) 124),Z3764,Z945⟩⟩,⟨⟨Z189,Z1341,Z2768,Z3961⟩,⟨Z483,Z1591,(R u128 (R u124 Z3302 124) 128),Z4040⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),Z3585,Z4133⟩,⟨Z999,Z2343,Z3854,Z999⟩⟩,⟨⟨(R u71 Z327 71),Z1397,(R u63 Z2815 63),Z3980⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),Z3335,Z4060⟩,⟨(R u65 Z840 65),Z2059,Z3654,(R u65 Z840 65)⟩,⟨Z1095,(R Z2432 u127 127),Z3886,Z1095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1148 7),(R (R Z2456 u44 44) u64 64),Z3899⟩,⟨Z334,Z1406,Z2833,Z3985⟩,⟨Z551,Z1727,Z3372,Z4067⟩,⟨Z859,(R u121 Z2106 121),Z3663,Z859⟩⟩,⟨⟨(R u65 Z63 65),Z1198,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3923⟩,⟨(R u65 Z422 65),(R u94 Z1538 94),(R u121 Z2941 121),Z4007⟩,⟨Z602,Z1817,Z3437,Z4089⟩,⟨(R u114 Z906 114),(R u108 Z2200 108),Z3746,(R u114 Z906 114)⟩⟩,⟨⟨Z158,(R u121 Z1274 121),Z2657,Z3947⟩,⟨Z467,(R u63 Z1562 63),(R u128 Z3186 128),Z4026⟩,⟨(R u7 Z713 7),(R u101 Z1895 101),Z3563,Z4115⟩,⟨Z961,(R u101 Z2310 101),Z3792,Z961⟩⟩,⟨⟨Z263,(R (R Z1367 u25 25) u59 59),(R u114 Z2790 114),Z3966⟩,⟨Z490,(R Z1627 u30 30),(R u128 (R Z3314 u127 127) 128),Z4046⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),Z3614,Z4142⟩,⟨(R (R Z1020 u92 92) u116 116),Z2354,Z3874,(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1167 71),(R u128 (R u108 Z2473 108) 128),Z3904⟩,⟨Z360,Z1447,Z2869,Z3989⟩,⟨Z567,(R u114 Z1755 114),Z3386,Z4071⟩,⟨Z875,(R (R Z2139 u41 41) u44 44),Z3674,Z875⟩⟩,⟨⟨(R u65 Z70 65),Z1202,(R (R Z2615 u49 49) u59 59),Z3931⟩,⟨(R u65 Z431 65),(R u94 Z1543 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4012⟩,⟨Z626,(R Z1839 u44 44),Z3449,Z4096⟩,⟨Z911,(R u124 (R u108 Z2255 108) 124),Z3757,Z911⟩⟩,⟨⟨Z164,(R u121 Z1280 121),(R u37 Z2710 37),Z3951⟩,⟨Z473,(R u63 Z1566 63),(R u128 (R u94 Z3200 94) 128),Z4032⟩,⟨(R u71 Z745 71),(R u101 Z1901 101),Z3570,Z4119⟩,⟨Z970,Z2329,Z3826,Z970⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1389 u92 92) u123 123),(R u114 Z2797 114),Z3970⟩,⟨Z499,(R Z1631 u64 64),Z3322,Z4052⟩,⟨Z795,Z2022,Z3618,Z4149⟩,⟨Z1032,Z2373,Z3879,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1175 71),(R u121 Z2525 121),Z3908⟩,⟨(R u71 Z367 71),(R u94 Z1527 94),(R Z2884 u64 64),Z3994⟩,⟨(R Z571 u44 44),Z1765,Z3397,Z4077⟩,⟨(R u114 Z894 114),(R Z2168 u122 122),Z3707,(R u114 Z894 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1225,Z2632,Z3939⟩,⟨Z444,(R u94 Z1547 94),(R u121 Z3136 121),Z4018⟩,⟨Z644,(R Z1844 u44 44),Z3505,Z4104⟩,⟨Z924,(R u124 (R u108 Z2263 108) 124),Z3761,Z924⟩⟩,⟨⟨Z184,(R u94 Z1319 94),(R u101 Z2742 101),Z3956⟩,⟨Z479,Z1584,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4037⟩,⟨Z768,Z1931,Z3577,Z4128⟩,⟨Z995,Z2340,Z3830,Z995⟩⟩,⟨⟨(R u71 Z320 71),(R Z1393 u123 123),(R u63 Z2808 63),Z3975⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),Z3328,Z4056⟩,⟨Z811,Z2030,Z3651,Z4163⟩,⟨Z1076,(R u63 Z2388 63),Z3883,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1191,(R u114 Z2586 114),Z3916⟩,⟨(R u1 Z389 1),(R u94 Z1533 94),(R u128 Z2900 128),Z4000⟩,⟨(R u108 Z579 108),Z1791,Z3432,Z4085⟩,⟨Z902,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3719,Z902⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1265 121),(R (R Z2645 u116 116) u123 123),Z3943⟩,⟨Z454,Z1553,(R u121 Z3150 121),Z4022⟩,⟨(R Z675 u30 30),(R Z1867 u116 116),Z3514,Z4109⟩,⟨Z947,(R u124 (R u108 Z2269 108) 124),Z3784,Z947⟩⟩,⟨⟨Z190,(R (R Z1363 u25 25) u59 59),Z2769,Z3962⟩,⟨Z484,(R Z1603 u127 127),(R u128 (R u124 Z3303 124) 128),Z4041⟩,⟨Z773,(R u37 (R u7 Z1971 7) 37),Z3589,Z4135⟩,⟨Z1002,Z2344,Z3861,Z1002⟩⟩,⟨⟨(R u71 Z328 71),Z1399,(R u63 Z2817 63),Z3981⟩,⟨Z535,(R u101 (R u65 Z1703 65) 101),Z3339,Z4061⟩,⟨(R u65 Z847 65),(R u121 Z2093 121),Z3656,(R u65 Z847 65)⟩,⟨(R Z1098 u30 30),(R Z2433 u127 127),Z3895,(R Z1098 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1161 71),(R (R Z2458 u44 44) u64 64),Z3900⟩,⟨(R u7 Z335 7),Z1408,(R Z2856 u127 127),Z3986⟩,⟨Z552,Z1730,Z3382,Z4068⟩,⟨Z864,Z2112,Z3665,Z864⟩⟩,⟨⟨(R u65 Z64 65),Z1199,Z2594,Z3924⟩,⟨(R u65 Z424 65),(R u94 Z1539 94),(R u121 Z2942 121),Z4008⟩,⟨Z605,Z1818,Z3439,Z4090⟩,⟨(R u114 Z908 114),(R u108 Z2205 108),Z3752,(R u114 Z908 114)⟩⟩,⟨⟨Z159,(R u121 Z1276 121),Z2666,Z3948⟩,⟨Z469,(R u63 Z1563 63),(R u128 (R u94 Z3188 94) 128),Z4027⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),Z3564,Z4116⟩,⟨Z964,(R u101 Z2317 101),Z3794,Z964⟩⟩,⟨⟨Z264,Z1378,(R u114 Z2791 114),Z3967⟩,⟨Z493,(R (R Z1628 u30 30) u64 64),Z3318,Z4048⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),Z3615,Z4143⟩,⟨(R (R Z1021 u92 92) u116 116),Z2361,Z3875,(R (R Z1021 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1169 71),(R u121 (R u114 Z2516 114) 121),Z3905⟩,⟨(R u71 Z361 71),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2878,Z3990⟩,⟨(R Z568 u44 44),(R u114 Z1757 114),Z3388,Z4072⟩,⟨Z876,(R u108 Z2145 108),Z3689,Z876⟩⟩,⟨⟨(R u65 Z71 65),Z1213,(R (R Z2616 u49 49) u59 59),Z3932⟩,⟨Z436,(R u94 Z1544 94),(R u58 (R u57 Z2952 57) 58),Z4013⟩,⟨Z631,(R Z1840 u44 44),Z3452,Z4099⟩,⟨Z917,(R u124 (R u108 Z2257 108) 124),Z3758,Z917⟩⟩,⟨⟨Z179,Z1282,(R u37 Z2716 37),Z3952⟩,⟨Z476,(R u63 Z1568 63),(R u63 Z3231 63),Z4034⟩,⟨(R u71 Z746 71),(R u101 (R Z1904 u69 69) 101),Z3572,Z4123⟩,⟨Z991,Z2330,Z3827,Z991⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1390 u92 92) u123 123),(R u114 Z2798 114),Z3971⟩,⟨Z500,(R (R Z1632 u30 30) u64 64),Z3324,Z4053⟩,⟨Z807,Z2025,Z3619,Z4151⟩,⟨(R Z1046 u5 5),Z2382,Z3880,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R u121 Z2529 121),Z3909⟩,⟨(R u71 Z368 71),(R u94 Z1530 94),(R Z2885 u64 64),Z3995⟩,⟨(R Z572 u44 44),Z1773,Z3415,Z4079⟩,⟨(R u114 Z897 114),Z2170,Z3708,(R u114 Z897 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1227,(R (R Z2641 u116 116) u123 123),Z3940⟩,⟨Z451,(R u94 Z1548 94),(R u121 Z3137 121),Z4019⟩,⟨(R Z647 u69 69),(R u108 Z1846 108),Z3508,Z4105⟩,⟨Z926,(R u124 (R u108 Z2265 108) 124),Z3762,Z926⟩⟩,⟨⟨Z186,(R u94 Z1331 94),Z2753,Z3958⟩,⟨Z480,Z1585,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4038⟩,⟨Z769,(R u101 Z1937 101),Z3578,Z4129⟩,⟨Z996,Z2341,Z3831,Z996⟩⟩,⟨⟨(R u71 Z321 71),Z1395,(R u63 Z2811 63),Z3976⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),Z3332,Z4057⟩,⟨(R u1 Z823 1),Z2031,Z3652,(R u1 Z823 1)⟩,⟨Z1082,(R u63 Z2392 63),Z3884,Z1082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3920⟩,⟨(R u1 Z398 1),(R u94 Z1535 94),(R Z2908 u116 116),Z4001⟩,⟨(R u108 Z581 108),Z1799,Z3433,Z4086⟩,⟨(R u114 Z903 114),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3721,(R u114 Z903 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1268 121),(R Z2646 u123 123),Z3944⟩,⟨Z455,Z1554,(R Z3155 u127 127),Z4023⟩,⟨(R Z678 u30 30),(R u37 (R Z1888 u5 5) 37),Z3515,Z4110⟩,⟨Z948,(R u108 Z2271 108),Z3787,Z948⟩⟩,⟨⟨Z247,(R (R Z1364 u25 25) u59 59),(R u114 Z2780 114),Z3963⟩,⟨Z485,Z1606,(R u128 (R u124 Z3307 124) 128),Z4042⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),Z3591,Z4136⟩,⟨Z1008,Z2345,Z3866,Z1008⟩⟩,⟨⟨(R u71 Z331 71),Z1400,(R u63 Z2821 63),Z3982⟩,⟨Z538,(R u101 (R u65 Z1704 65) 101),Z3341,Z4063⟩,⟨(R u65 Z849 65),(R u121 Z2096 121),Z3658,(R u65 Z849 65)⟩,⟨(R Z1102 u30 30),Z2435,Z3896,(R Z1102 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
