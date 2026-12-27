import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2459455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (lf 102816082649251) (lf 1925325) (lf 139104127393965)) (node (node (lf 5436088337) (lf 12080021528) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 1108003719927611542) (lf 2056419)) (node (node (lf 10404368998033204142098) (lf 13423370312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 138001260044443) (lf 140202833862871) (lf 14093884496544902398014)) (node (lf 864779649745649808) (lf 9371810785588483047582) (lf 9076843046387410583718) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 14832771277) (lf 132507192058031)) (node (node (lf 10134659219) (lf 17046683672) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 1794139) (lf 7986667575)) (node (node (lf 88521223397517) (lf 688207) (lf 88521223397517) (lf 88521223397517)) (lf 139100906021021) (lf 123709890896033) (lf 141304359002305)) (node (lf 10773348923200854310916) (lf 1153027620231151792) (lf 132506789404873) (lf 3473717))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 1958095) (lf 62129722499121)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (lf 35738356244527) (lf 15504007331) (lf 3285391)) (node (lf 1368103) (lf 55530236715013) (lf 16846282987) (lf 3473729))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 14698602707) (lf 9445818464106941382832)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512780695877238806) (lf 139103053766813) (lf 141304224768189)) (node (lf 35736342749209) (lf 106115691405471) (lf 8707908163813707907236) (lf 3326223)) (node (lf 15637733513) (lf 1646665) (lf 110016382146554406048989228) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (lf 1053944579064430763) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 10805715081) (lf 548888) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 712789) (lf 1859763)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 141304358985967)) (node (lf 2886000675) (lf 1441187619047604256) (lf 62129454243941) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 130303739076749) (lf 13758931085) (lf 140203773452463)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 6376087635) (lf 16577781975)) (node (node (lf 88521223348365) (lf 16107823216) (lf 88521223348365) (lf 88521223348365)) (lf 106115557073053) (lf 1153045214564941984) (lf 141304224686305)) (node (lf 125905692565667) (lf 1153027620096835744) (lf 16175145189) (lf 3408183))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 101553310987325458780586000) (lf 13577312605488242360368)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 51133398294557) (lf 17114816747)) (node (lf 10805829783) (lf 35738356211743) (lf 59930162520101) (lf 3350935)) (node (lf 11745419427) (lf 125907840344261) (lf 62129722712165) (lf 3227973))) (node (node (node (lf 1302673) (lf 1597575) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 5704933445) (lf 974899)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220161174) (lf 139103053652125) (lf 141304224653501)) (node (lf 53330676293661) (lf 140200686117047) (lf 1892455) (lf 3293463)) (node (lf 127554490237064) (lf 1044949476249747652) (lf 139104127639781) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 59926672416811) (lf 5436448781) (lf 69826572574767)) (node (node (lf 14027071633) (lf 1695768) (lf 14027071633) (lf 14027071633)) (lf 16174817457) (lf 712777) (lf 1040503)) (node (node (lf 981886983952629915) (lf 16107724912) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187757) (lf 6510338141) (lf 9445881521099734106334)) (node (lf 8338730055520019054755) (lf 1441187619047604256) (lf 7047274569) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 100067101294636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 14832853203) (lf 2056315)) (node (node (lf 8117414155484147122316) (lf 15301640276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 6913040483) (lf 1157564759124345024)) (node (lf 15369347237) (lf 811075) (lf 7449976939) (lf 3391803))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 85771907383428) (lf 12214362166) (lf 85771907383428) (lf 85771907383428)) (lf 103366241173652) (lf 68725987057693) (lf 16846119099)) (node (lf 12819095707) (lf 34638576148511) (lf 13134568226422340206628) (lf 3514795)) (node (lf 15503581351) (lf 918844288368394372) (lf 68727060930661) (lf 3260747))) (node (node (node (lf 1433759) (lf 1106004) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 1677910037) (lf 139650460008506) (lf 1677910037) (lf 1677910037)) (lf 1531963) (lf 1135028616763637916) (lf 1153060609606779068)) (node (lf 87046200935750735069642768) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3277083)) (node (lf 32438747504683) (lf 1044949476249747592) (lf 132507057823949) (lf 3277151)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068532859376786292748) (lf 7315628109) (lf 132507192090855)) (node (node (lf 1543675923) (lf 15301640216) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 696345) (lf 8523800679)) (node (node (lf 51129505521691) (lf 117661166649416) (lf 51129505521691) (lf 51129505521691)) (lf 103916399665309) (lf 123710025212065) (lf 9445881518900173848766)) (node (lf 55528894275619) (lf 141300197744801) (lf 13282160193960349040712) (lf 3326257))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 3288719403) (lf 909391) (lf 62129856913489)) (node (node (lf 46732801122323) (lf 11543412780) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 16846151899) (lf 8389615675)) (node (node (lf 2214846487) (lf 17046683732) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401632412) (lf 15504023779) (lf 3162371)) (node (lf 99517413499013) (lf 1859779) (lf 16040960235) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 10470088732) (lf 95118293049477) (lf 95118293049477)) (lf 16040452267) (lf 8855378520966094717072) (lf 9445818464107210014928)) (node (node (lf 30238650343447) (lf 12214501430) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 68725718491165) (lf 208915598884972)) (node (lf 14966841503) (lf 69823216672799) (lf 130307766132963) (lf 3211535)) (node (lf 11879637157) (lf 127008023060679) (lf 62129722466349) (lf 3178833))) (node (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (lf 106114751783085) (lf 118211661586583) (lf 2056439)) (node (node (lf 1269787) (lf 12885590080) (lf 1269787) (lf 1269787)) (lf 11585104751532957843482) (lf 105784551419033653416149022) (lf 69827243663455)) (node (lf 106113677893777) (lf 140200551833775) (lf 131407143297191) (lf 3244321)) (node (lf 102816082665643) (lf 876635) (lf 132507057627309) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 1794243) (lf 9298240007368016167116)) (node (node (lf 5436219409) (lf 12214255640) (lf 5436219409) (lf 5436219409)) (lf 12953460909) (lf 1108007568553853078) (lf 2056403)) (node (node (lf 10404369013426501148690) (lf 1597519) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010609527555859234970) (lf 123710025162911) (lf 14093884496544365527102)) (node (lf 2617548835) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 15906513101) (lf 140203907735727)) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 6376104027) (lf 17114783975)) (node (node (lf 103914654638235) (lf 1695828) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138605) (lf 141302345474209) (lf 141304358904033)) (node (lf 11611185315) (lf 1153027620231151776) (lf 16175145191) (lf 3506485))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 29139004465157) (lf 13893009460) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 1810525) (lf 16980599019)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 15772442787) (lf 3293443)) (node (lf 56628540203047) (lf 55531042086981) (lf 16040943787) (lf 3522881))) (node (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 1450033) (lf 14430134419) (lf 9445818463007429755056)) (node (node (lf 84023517546408279781031942) (lf 131953610063926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437512784544503480342) (lf 139103322218701) (lf 139105067180253)) (node (lf 53330676293663) (lf 140200686117051) (lf 1044961022799544484) (lf 3178773)) (node (lf 96768164659336) (lf 57729796874309) (lf 132507057873125) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 1679437) (lf 69826572574827)) (node (node (lf 11879456905) (lf 1597464) (lf 11879456905) (lf 11879456905)) (lf 132504104607917) (lf 5839167513) (lf 1728691)) (node (node (lf 120409073901723) (lf 15301640259) (lf 120409073901723) (lf 120409073901723)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 141304358887647)) (node (lf 11476967587) (lf 175926223028272) (lf 7047274597) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 6936768500368374268044) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 13892812828) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 6376087579) (lf 16577781943)) (node (node (lf 6936696433977169445004) (lf 16913129596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472877) (lf 9445746397716005126304) (lf 141304224686273)) (node (lf 125906229436579) (lf 565315) (lf 15638241481) (lf 3424567))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 83418980732527781374738436) (lf 139650057355316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 68725718605853) (lf 17114816731)) (node (lf 12819112095) (lf 69823350956087) (lf 59930430971941) (lf 3416479)) (node (lf 12282290339) (lf 112713432342661) (lf 68727060930667) (lf 3227975))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 6241820741) (lf 1007715)) (node (node (lf 819742003734659206) (lf 13893058618) (lf 819742003734659206) (lf 819742003734659206)) (lf 1107986125593821334) (lf 1135030266232520908) (lf 139104127525053)) (node (lf 35736342700049) (lf 140200686117039) (lf 61029942616103) (lf 3522841)) (node (lf 127555161342088) (lf 936859236700815496) (lf 130307900350637) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 59926403964965) (lf 6241755205) (lf 69826438291503)) (node (node (lf 14027202705) (lf 688152) (lf 14027202705) (lf 14027202705)) (lf 16174686353) (lf 712729) (lf 974951)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 6510321697) (lf 9445881521099734106302)) (node (lf 1351717) (lf 175926222913568) (lf 7584161893) (lf 3440941))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (lf 8707709974640019669132) (lf 663631) (lf 62129856946281)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 16846135515) (lf 8523849851)) (node (node (lf 8117414157133615890572) (lf 15435874388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 7181475939) (lf 1157564759124213952)) (node (lf 12148056197) (lf 1614019) (lf 7315742763) (lf 3440955))) (node (node (node (lf 9887797112474236461060) (lf 3539327) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 123709085524113) (lf 132507192107185)) (node (node (lf 98966046916740) (lf 13087719478) (lf 98966046916740) (lf 98966046916740)) (lf 99517749035156) (lf 68725718556749) (lf 9372081034554964132026)) (node (lf 14966579355) (lf 69823216705591) (lf 13134550210374361710628) (lf 3547567)) (node (lf 15503646887) (lf 1026932878448541828) (lf 62129722662957) (lf 3293515))) (node (node (node (lf 1695903) (lf 14362402902) (lf 1695903) (lf 1695903)) (lf 11215908654132681342992) (lf 1761367) (lf 811059)) (node (node (lf 2214797335) (lf 13087801408) (lf 2214797335) (lf 2214797335)) (lf 11584834533905444192282) (lf 1135030266232406172) (lf 1139548160517701820)) (node (lf 106113677910173) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3326235)) (node (lf 32438613270563) (lf 1044949476249731208) (lf 132507057823917) (lf 3293535)))) (node (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (lf 11068532859376786243596) (lf 6241755149) (lf 140203907735787)) (node (node (lf 1812111379) (lf 15435874328) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 794697) (lf 8523800663)) (node (node (lf 10477894764999764770828) (lf 125357748158536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100906021045) (lf 141302345490641) (lf 9408965512754617893054)) (node (lf 29140078338053) (lf 141300197728433) (lf 132506789404901) (lf 3375413))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 3288719399) (lf 1712335) (lf 62129856913457)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 14967070875) (lf 8523833451)) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 15772459235) (lf 3195139)) (node (lf 125906229502117) (lf 1613893) (lf 15906726115) (lf 3375425))) (node (node (node (lf 112711552966797) (lf 11543085063) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 208915598884956)) (node (lf 8191210140627843104918) (lf 96114251522628260181950494) (lf 130307766132901) (lf 3244303)) (node (lf 11208532105) (lf 7896134315035445444742) (lf 68726792429645) (lf 3244369))) (node (node (node (lf 3288473613) (lf 16912539772) (lf 3288473613) (lf 3288473613)) (lf 132503030849709) (lf 1108007568553951430) (lf 2023651)) (node (node (lf 32437673631771) (lf 117660629778496) (lf 32437673631771) (lf 32437673631771)) (lf 11585104749883086422042) (lf 123710025195735) (lf 69826438225983)) (node (lf 123705863938193) (lf 140200551833759) (lf 9076870068535266394310) (lf 3277089)) (node (lf 129204361732267) (lf 12175328519692063703106) (lf 139104127590605) (lf 3375461))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 1925315) (lf 9298240007368015970476)) (node (node (lf 9731940489) (lf 12482723864) (lf 9731940489) (lf 9731940489)) (lf 11879686289) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 102815008792731) (lf 688195) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029098) (lf 140202833862815) (lf 14093884494345342271550)) (node (lf 2885984291) (lf 1581121) (lf 9076870067985174806694) (lf 3309863))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 130303739125901) (lf 14832738501) (lf 140203773485287)) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (lf 3691405347) (lf 6241869907) (lf 17114783959)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 1153045214564942032) (lf 141304358904001)) (node (lf 12148056227) (lf 9445602264933595480224) (lf 15638257865) (lf 3522869))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 7449468971) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 46731190509573) (lf 12080283700) (lf 46731190509573) (lf 46731190509573)) (lf 169328347856932) (lf 68725987057755) (lf 16980599003)) (node (node (lf 6375858207) (lf 138553766936676) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 1876069) (lf 3318163)) (node (lf 10846928735012479320070) (lf 55531042021381) (lf 9224444023324234498218) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 14698569875) (lf 1007735)) (node (node (lf 118208171532435) (lf 139650191573046) (lf 118208171532435) (lf 118208171532435)) (lf 855784546461073558) (lf 123709890863261) (lf 139105067180221)) (node (lf 35736342732825) (lf 106115691372719) (lf 1062975421309026468) (lf 3211543)) (node (lf 127555161342116) (lf 114912455614661) (lf 139104396091627) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 5436448837) (lf 69826572574823)) (node (node (lf 14026940553) (lf 13422362648) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 6510272585) (lf 1126035161941164210)) (node (node (lf 120409073868947) (lf 15302418532) (lf 120409073868947) (lf 120409073868947)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 141304358887615)) (node (lf 11476983971) (lf 175926223028256) (lf 57731273498697) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486564) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 10469670940) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 104576584825608357357961242) (lf 16577650871)) (node (node (lf 8117414157133615939732) (lf 14362001492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 1153045214564843680) (lf 141304224555201)) (node (lf 12148121765) (lf 581699) (lf 16175145161) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 11879702699) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 99516339626131) (lf 102266795671606) (lf 99516339626131) (lf 99516339626131)) (lf 169328347742228) (lf 68725987057749) (lf 17114816699)) (node (lf 14966595743) (lf 69823350956079) (lf 57731139018789) (lf 3449251)) (node (lf 15503515811) (lf 125907571875973) (lf 68726792478821) (lf 3195211))) (node (node (node (lf 1302663) (lf 1695879) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 6241820693) (lf 1007699)) (node (node (lf 963857191810515078) (lf 12482936890) (lf 963857191810515078) (lf 963857191810515078)) (lf 1107989974220062870) (lf 1008927827197264028) (lf 1153060609606910172)) (node (lf 53330676293657) (lf 140200686117023) (lf 108203214782563847118798918) (lf 3162395)) (node (lf 127555161325704) (lf 8560226109437932765320) (lf 139104127639725) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 59926672416805) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 14362001432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 794709) (lf 974935)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 53332555735073) (lf 9445881521099733975230)) (node (lf 29140078338083) (lf 106115691421873) (lf 7047258185) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 647239) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 13087637548) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 14832853147) (lf 8389615723)) (node (node (lf 1302559) (lf 16107044948) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 6778806307) (lf 1157564758318907584)) (node (lf 15369412773) (lf 1630403) (lf 7449960547) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 196615) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 132505178546321) (lf 132507192074417)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 51132995575837) (lf 2072701)) (node (lf 12819095703) (lf 69823216705583) (lf 13134568224772871192612) (lf 3244301)) (node (lf 127005875298467) (lf 1630279) (lf 68727060930637) (lf 3342667))) (node (node (node (lf 927837191354318982) (lf 15033171975) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 52232641372183) (lf 679987)) (node (node (lf 2214797333) (lf 109964048269376) (lf 2214797333) (lf 2214797333)) (lf 11585104751532957909034) (lf 1826911) (lf 1153060608667254972)) (node (lf 123705863954589) (lf 140200551866543) (lf 128108608643271) (lf 3522845)) (node (lf 10994736874783114616866) (lf 745549) (lf 139104396091597) (lf 3318163)))) (node (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (lf 97318390292645) (lf 100344827939109294114897932) (lf 132507192090799)) (node (node (lf 5570207763) (lf 16107044888) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 794649) (lf 8523800631)) (node (node (lf 10478164980977407000588) (lf 131954818023496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 103916399599773) (lf 123710025113761) (lf 141304359002353)) (node (lf 55528894341157) (lf 141300197630113) (lf 128108608659657) (lf 3391797))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 1695943) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 105565196386356) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 14698569883) (lf 8523833435)) (node (node (lf 6375612447) (lf 126458199326806) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 15369789603) (lf 3227907)) (node (lf 125905692565637) (lf 55530505183301) (lf 15906726059) (lf 3408193))) (node (node (node (lf 918820095555379332) (lf 11543830572) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 11437512784544503578662) (lf 139103322218715) (lf 208915598770268)) (node (lf 1318945) (lf 106115691405495) (lf 1062977070778040516) (lf 3260687)) (node (lf 15637733541) (lf 8486430125394151096454) (lf 68726792429613) (lf 3342673))) (node (node (node (lf 3288473609) (lf 10469212184) (lf 3288473609) (lf 3288473609)) (lf 12953460911) (lf 999917328870719638) (lf 2023635)) (node (node (lf 32437539397651) (lf 125357211287616) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 140202833862875) (lf 14093884496544902529118)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 9076870068535266394278) (lf 3178789)) (node (lf 102815948431523) (lf 1679555) (lf 139104127590573) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 1925339) (lf 9298226494919463764140)) (node (node (lf 10805715085) (lf 12885426200) (lf 10805715085) (lf 10805715085)) (lf 16174686381) (lf 5839167561) (lf 1859795)) (node (node (lf 102814874558611) (lf 1597524) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029082) (lf 140202699612375) (lf 115457101795695841518534718)) (node (lf 6644080675) (lf 35738356162593) (lf 1908841) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (lf 130304812916909) (lf 15906480325) (lf 140203773485231)) (node (node (lf 10403111059) (lf 13087506460) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 6241869851) (lf 17114783927)) (node (node (lf 121506572230797) (lf 15302516836) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472885) (lf 1013431976714698912) (lf 141304358772929)) (node (lf 15369281699) (lf 1153027620231053472) (lf 132506789388489) (lf 3359031))) (node (node (node (lf 13490004101) (lf 3539325) (lf 13490004101) (lf 13490004101)) (lf 4228243495) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 169328347856916) (lf 68725718605909) (lf 16980598971)) (node (node (lf 10805829787) (lf 138554572243056) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 57731139264549) (lf 3326211)) (node (lf 10847144907794593103878) (lf 97926090784102505085681668) (lf 1941613) (lf 3178821))) (node (node (node (lf 1187975) (lf 12886007872) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 981902380672499858) (lf 974947)) (node (node (lf 118209782145171) (lf 13087752250) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220161190) (lf 139103322218653) (lf 141304224653533)) (node (lf 35736342732817) (lf 106115691372703) (lf 1062977070777794724) (lf 3277079)) (node (lf 1044931881714614408) (lf 110514274869385) (lf 132507057873069) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 26941055131685) (lf 6241787981) (lf 62129856897071)) (node (node (lf 11879587985) (lf 647192) (lf 11879587985) (lf 11879587985)) (lf 12953460881) (lf 794711) (lf 2023543)) (node (node (lf 981871590655615122) (lf 15436636262) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187765) (lf 1843297) (lf 140203773386943)) (node (lf 12013887651) (lf 1441187619047604256) (lf 7584161895) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 98967589650476) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 14967087323) (lf 25233899624)) (node (node (lf 8117414157133615939724) (lf 15033172052) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 1153045214430625952) (lf 141303419248833)) (node (lf 11611185285) (lf 680003) (lf 1925227) (lf 3359035))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 132505178579089) (lf 141303419363565)) (node (node (lf 99516339626117) (lf 105565330604086) (lf 99516339626117) (lf 99516339626117)) (lf 103366241173668) (lf 68725987057741) (lf 16846250171)) (node (lf 10671579287) (lf 69823350956063) (lf 13134568226422340206660) (lf 3490053)) (node (lf 12282355879) (lf 125907840311429) (lf 68726792478765) (lf 3244363))) (node (node (node (lf 1433735) (lf 688135) (lf 1433735) (lf 1433735)) (lf 62125695672337) (lf 5704818709) (lf 1007667)) (node (node (lf 18143619768341) (lf 117660227125306) (lf 18143619768341) (lf 18143619768341)) (lf 9076653868811560468630) (lf 1135030266232520860) (lf 1153060609606910140)) (node (lf 53330676293649) (lf 105015911309487) (lf 108203214782563847118798886) (lf 3244315)) (node (lf 1400875) (lf 1044945627757707400) (lf 139104396091621) (lf 3244383)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 11068532859376786292772) (lf 5167947789) (lf 110621361574202983892762670)) (node (node (lf 1204243) (lf 15033171992) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 696393) (lf 974903)) (node (node (lf 18143888236565) (lf 13422461000) (lf 18143888236565) (lf 18143888236565)) (lf 103916399665325) (lf 123710025212113) (lf 9445881521099197104318)) (node (lf 55528357404707) (lf 106115691421857) (lf 7584161865) (lf 3178801))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 1433647) (lf 778319) (lf 62129856946225)) (node (node (lf 29139004465171) (lf 11543371820) (lf 29139004465171) (lf 29139004465171)) (lf 12282388643) (lf 14967070931) (lf 8389615707)) (node (node (lf 2214846491) (lf 16912449620) (lf 2214846491) (lf 2214846491)) (lf 7084401006900703232156) (lf 6913024035) (lf 1157563658807279808)) (node (lf 15369281669) (lf 1728707) (lf 7449960491) (lf 3277119))) (node (node (node (lf 112711552868493) (lf 1105944) (lf 112711552868493) (lf 112711552868493)) (lf 12819226795) (lf 132506252353681) (lf 141303419347177)) (node (node (lf 30238247673875) (lf 13893025846) (lf 30238247673875) (lf 30238247673875)) (lf 103366241058964) (lf 68725718556701) (lf 1711436586065690716)) (node (lf 14966579351) (lf 69823216705567) (lf 13134568226422339960868) (lf 3162383)) (node (lf 8486322024707295297670) (lf 98530627489893313900199942) (lf 68727060930605) (lf 3440973))) (node (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 122609976631495) (lf 13651140118577370775602)) (node (node (lf 10330320810210796666888) (lf 13893107776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11585104751532957909018) (lf 69825364451415) (lf 2089087)) (node (lf 123708011454623) (lf 140200551866527) (lf 127008828350631) (lf 3178785)) (node (lf 10994736881380318601250) (lf 876621) (lf 139104396091565) (lf 3342687)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 103915728511147) (lf 14027432133) (lf 140203907735783)) (node (node (lf 1812127763) (lf 16912449560) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 598041) (lf 7986798647)) (node (node (lf 10478164982626875768844) (lf 138551887888456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 139100906021037) (lf 141302345490593) (lf 141304359002337)) (node (lf 55528894275589) (lf 869299194305052832) (lf 15638257893) (lf 3424565))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 1827023) (lf 62129722695729)) (node (node (lf 29138736029701) (lf 13087703092) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 16846119067) (lf 8523833403)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 35738356244535) (lf 15772475619) (lf 3252619)) (node (lf 125906229436549) (lf 55531042054213) (lf 16040943843) (lf 3440961))) (node (node (node (lf 918828892453707908) (lf 12080701492) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 102157552558725185994768402) (lf 9445818464107209818288)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 123709890977949) (lf 141304224768237)) (node (lf 35736342749213) (lf 106115691405487) (lf 1062977070778040484) (lf 3293455)) (node (lf 11879637129) (lf 8486466157489704943750) (lf 68726792233005) (lf 3342675))) (node (node (node (lf 3288604689) (lf 11543085080) (lf 3288604689) (lf 3288604689)) (lf 16174686383) (lf 1108007568553951382) (lf 2023603)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 123710025195679) (lf 14093884496544902529086)) (node (lf 123708011454609) (lf 9371810785588751483038) (lf 8781695141208057757862) (lf 3227941)) (node (lf 129205167038635) (lf 1794253) (lf 130307497500845) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2459455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0e35c8b0189a21b6a3eac7d507f52bfe157831705a92bf62e386f295f70a6c1704af981760b1a57bc32505ad2bd6400855095e70c641674389867e0a8c1c489890d412bc61ec8aa10af614fc2044ad185360b1250bc3bf15a11e5e4e7864a8d43036c35082de84f30a2413c807484e709cc3cb80649003285c4004aef8ba21b623b5c33f15a51d4e3a9876a95971b0456589388eb31d640324aed883e198a575c5310ad92ba64bf82ca95cf1a5c35747d980ca1f6441b875695cb18045634ae38896198a570c68515bf06d41674add83760b5256dc4290ac92b662cd855e95af0cf41744ad581ce0baa472c69711c91f3e3e783fa95a705941c64ad18a62153a561c0a715852b3e3408acd8b56157a565c6c11593126445047eb83960b9a3e8c7eb0e830fec3a087d0958f016c11a4ac584aa06341054ac3829e044a4bbc6810a7625dc3764ac1879a158a55fc31f03fe08ca54ec5390b3e2a7255ec1b703d2157c2b1842700560f4255dc5390d520f642ce8580957309b42eb8ab78d720cfc55ac6d91567264c1c54ab1806e00e4170493d8d561ab449984891279292e3808a4b0db5293e2a8866b0db11c1638286ef084a293a4b1c96305892abe06082cc955b0ad41ae830693db028c25a810e8f6f0c3c4f6435b80ca0d6c3ae88150f6d2aae0db81e88ec705340478074819700140658739106e1d8a554c1bd03520062553c3270de12a9630d8aa38bca1962550c4fb08c211ea54fc34b071526d64da87ae953b069c2af4a9b84fe01d254cc61f03a615f23cec6c10f392a5e2d6866285030a541408074952b115403a4a9388ae14b2548c87d093222b2547c6910d5d2a36047825300e92a2e14e82c4951314c42a84a8790721cea542c6b30db12a0e4cc86d8950320c44204a4d8b7218b412f825906091c1637a86f10bca17d452647038e0a19943814a7f8d7e0bd253ec6690cde1c02511c9350e5224ba3f2c62304fe19823d1c25d04a607aa3a8c8310fc51d363cf87a30e9a1d4442087e5144529761418a5c94f71a741a982de8ed31ca43b44a798cde1b6a53bca6500ea29d60828371060d29960fc8a6494bf07e452f4a738d5a0ba2538c3d9090929be24a889694db14f42af4a6b8f9a0fea534c2a3067e0bda533c1b505a929961b7830494c70dd41bb807494c31404352871494bf041403a4a5d8346078a52dc68308fd29660fe830a94170d7c5054a57828e290e183830b0296290a52ac27700e9294e19086f094a30dcc1744a4f8d86293636284089497273441d4a4986d60db403a4a4786ba0ba2522c2bd05760062521c25700e9290629c855c947f06ec51ec5fd0abd28ee2e3865c947317bc2af4a37850e17dc3314a358a4a14bc0a68180946706b414381ec9463109c21286ec945f0cc41674a2d8d821bb23cec61f0e251d2e166874b0f3928ae366830c93a30f6435484808e971d2c4e84a298d66177436c4a278f860e4a512c6b90db5288e238866d0db5288633d855e943f0ba450ec679060d286e244889494330c8c1674a179042210a50ac48911f5284e34b829b13560b22508c29b0591283e298858b0aa528361b486a70e25282e1b08074940f073c503836505db19fc1764a0984a2052c03a4a0786ca0b92502c67508e11dd63a98774940709f403a47fd907e1ff2500c1a5059d27fe1b1830693fb0ac416747698bee1bba3a2c7450ed127ee2288662933f164c4cf49f9930a0e424cfc3910f871f0c4cf86ae93ef164c35749f587b216023c8c83f0f211e4e3cf88310f2526a64d487fc93e70a0c0d681e293e317f437749ef92c21ef23c5c8390f1527b615782ce93d7162c3574907920e00624f4c45107e1279e2c786ae93cb21c449180748fff20c43ff48e791ce219400c49e3836a0b5a4f0c2910cc1277e42486fe93bb1a242b149db82a6043a4ecc3530e01275e03283fb0eb220e43e649d58d821bba4e9c993072527463de8392939f264440d46e98dd20b3a4ddc9bb10911eb63a987ac939b212c42449cb9062213a4e4c6c70d19271e418882e938b14e42cf857c9387053c05380ea938313d437e49bf909e1eae41887aa937b054426049bb90961eea4dcc4e509be10224dbc7530f49208e33b86db104626d6425883a9367135c36d49b1904619da48cc88d092624624d7c5c709861b724d6c05504691d2603287490ec126ae3ce89a98e9620b435749a7833a0b124d2c18d03ad268e0bb817f00e9268614881e4933f1d4c41a499d85ea1b64108838a933717cc0dd855e933325b44204997853a0b1a4cac38d13271ef44c8c83f1079263e0da82d2931b115c295498b88ca1a32402c84b100926263dd898790961e9a046c1b50b520a4c0f6808d0cc5261641788310f7d260e00280650e7620e43ac473f800a1cf639f873c930315444bfc7a112fb2084400497b85360b1a4bcc7530f851f8641f87e092ef1374271840892eb01a4035837c92e700141fd873d10521f3a4b8c3270ddd25be20384f092db1d343cf496b8d721b623a3c0050e921d1a4b4c6d912cf1abc4b2c83d107e20b24b1c82d12c320fc3ce495f850e196a4aec06504ea1e5e3ab88370f2d256e0d682ce92b30c7417f823092af1b24365840892ab05ec0ba807492a70ca40be83a492a3168c0e981ea929f101400c494d8386183c2b7494b891e24b24a4c26d0715) (q (ReplayFast.packedGroup 6 0x99e02a826716b704cc0978031020e034a39cc00503421ce441b877c967f140422885248e330c7402d871890230c744088133025e08ac08481070b7a034c204802708460252522c31d045a2b1c11a81fd03fe016400c8409148a041c36883069363212c4d84a93851a09ec03a4a5f83fa0c1238cc059044a2914181830502121c62408c31d025e297c11547cd8d9e0c1239ec6b9053620ac41a884b0f8a1e9c3d787a505be0bd417b8997058a061404f813f01920404002873d0edd0fbe1fd86150f9a20e44084309939a20aa133c31d025e0bfc115412b84ce29bc184812b164e0a0c1f748f18912126444a48658d5a03a417445238d0a1c52277c4b3095e1c521f7c4c309060fbc36a84ef0622148a241c48316b11f8e2e08715039e1a141734523873e148c1d043ef86ba0da419e86d509de130c59f883b1082212c41888490fc623c435986910dfe2c2c27a88651526125c2448499111a225443e889d00921ab4063860d07de226a549c17f0e5e2a4a432c36706ca0d74241886491e3120c478412b8612225c593828302552196475886482570ca40be839f067a0ca40be84c316b60a7435c8a251076211c42587c50f5e1e9417b899701f202cc060812b00aa224442b8b2a96b70d745acc49911092d5e15a8a81863a2a025aac2b515031b3c0ff83048f3f2a043cf4b538c361c4a5a8c6b3151e259436b4b4f836222625a6c5f30acd2d2e24b88e886130c245a44b2d85362cb25a4c497168f12644464b43892e23524abc7250c3e196a3bbc0650eae20dc3bb442d8be606c42b3430984ce2c9c184889712ae10b45374957898619a4332869712ae2c740be88a2885b130c21684830932220c14d8885165b122424c889510fa031c58e8b2d0d621c9c1b18a60885b10b44a9c499110510b6141842d107b126442b442d82fa137c27284c30daa10b45a28b431346254c393848909322274450888b112a22143598a2506a620f24d1c33d1492122424c889d1142222c44a88850d66289441ec83b107a212c41f8849105a1bfc35786090c1a161c4d1889a968b12644484b4389be05f4216832914160e7a216c453009210b25a0c6250e25255e34b8b3d11ca234c43188d712ad2c760638b1c8907289442387c50f4a2a44063899688fb11f433e8482967f130c51288f115e31acc36d49a38d522bc240ac6a907b2120a3aec8150eb90c264d1889686070c24342830291cb1a444724a819502289259ec6950d2e236a59dc0550255268e4d18a6e965b126445088830d660a6c58e49b98bf2197a3b0cb2d0ec110b604a842d00aa13c24d1c72f13460a2c22885ad0cc6179c59d80c70182222c4dc887c9677114439786630b8e130c36e8499108e2cde44187c505361e9416343d387660f4a537c49910fd296e2d0861f0cc1270608a84f093470a2c2d68b209283012404a493f8c36179c32f47a38d4a140452d87148e331b3c2044561836214e42b0426789321c6413388870f462ca249dc3d5166d1e8e3d1869111411e8e10688a114de114439784c30d661b6c41d884b1092224442b888b0daa0b042d682910cc21d8430484df096612d437f833d074e0e844d1833b04b21e8c1868047148924960e782e68ec31984331842b0b721022133c499113a12641338b2889d7182437f42678912130c38c87610daa099c24a893b0b4a1aa41ec8b3909d621d625884af08f50f860e98abb1131099e1f085d70dba20f441f881b1076212c4248489092a175c43a8925128224fc35982668ec31c6424c850f07c2130c2eb86dd107a20fc40d883b109621243d3888b1142215444788910d661a44244889504ce226c35485a507b22cec59c80d513822bc2133c6910c1a163c37e86ff0c8619140a2808304ce01943b087b90fee1f7427c83f508912cee448888b0d5216941ec8aa116722bc420485bf0b0207040e98afb11052ce6212842107d12706241845b8c1227021f7c5a507b20fbc23d83bb08b611c2595c36706ca01d24abc7270d4a1404296842108a6255c5954b3787760fa259ac31311452cb61d983b507d11c6644b8499041a1b5416087190d4e2cb4445888710ae22441b48b350e2a1a14366895705ce13940e7833b13460e8a59ac5190a0a0e9c599c28f1405170635387170e2a110434285c105ce074c3154b3186f20dec03a4b2f88a614b238cc89709321c64596c727110d1c6638c8421112e145c24c8497091210ec445888710ae223444a895708a61a94595ca490e291c6638c88970932130c443889d1106175c14d86dd108e12243e288950f4a1404163852d018e05f45484719912e12645938b2b0e46215c4488b2f0e320dac59647199122215c38c4b2f8a02286a38cc2910e461c6428c83a68e331c8c59787178e3219e438b4b2f8c461c8c596c9a30a592cae2288b29892e2232593c499110d2c9624b88f492df10044b74b2388a214042964897892a225a590c4410876198258fc1d10c5215f244bc499112d13ce2d3855c89df13cc1ff84ee9557011c5554b1d963a0b1a583c539160d21964328074963b1e7c54086da963714e429d862e9633170c1034b17836e157a58ac1a303fa08aa589c1fd03212c460c981a3035e284400c80b3020e04b2587c293161b01240f54b0b8d661c02584c8370e7200123e4c8290f912c1e351861f0af52c1635185410d19) (ReplayFast.packedGroup 6 0x20a6006882894f70d145694a778c8a0cf4304871294d70ccc37849ad87520e8c1b3827891ef23dc4d64a65932e0d1453247df801a1f7a532c9ef0719295e1a6834f0e85230e2fd85e90feb230c3fa4a4d8b7218aa515c0a101d9235e46b8017001a00544034a1f8026002c0684a1d8d7e270a4ffc2ad059d27b62bd858104ba18b24f5c2530c55277e304864493771afc1a2838b1376270e34c860d0dfd239e00688e6937f0cac4a6c5f70de92436491832b129a24323dcc0150f711fd600b8015001a1fd24d6c017002a00343fc49a5937e1bfa4d1c47d08fe010c2308463002e0eda3c7c5b7000b00143c781f4929b1bc437a86c30d8a1804006491987b215ec489c68708f5244600b80151011239e00b801511cd1f7e00b80150fbd243637886f50d861b143008829802e20a20f8c1f1130524262b1855f084e0f42483c69d05b9240635186250af523ce13485cb13ad237618e89ac91a71acc4158835105a27344bc899116160e341c586db027a128c27c807f117f1d243fb48b58c4a14fc2e248a785060e7a3e6c1fd0f9a005a445c8dd10f7127444148798536216416389610f5121de48c8491093e2252439c2b506e628aa438c2bd0576100a436c29f05421cfa0f0c1e105cd21ae3688837060d21a6022809490cf1b344ff48638cfe287242fc6dd0db2132c26c86b50f9d217615d830a90b30a6c16f483f85360b7241cc2bd061515fe2bf867b0b0520de08684029063248c0fe81ff001a20a600a87f2904f00bc02e482596121cfc3be87cf0bb60682410c31d129901ce0368072803321e400c481f90f62082404c857103d201e43188088ff3219c40347f590be1fe23f9c871120d1f9e43987f48fbf21643f947b990ee1f9a3b2c85d0fbd10f643587b8881321b420443b580860ed221ac0410ec90f7e21e83de87b710f41ed43dd887a0f721ebc435075a0f5a204c8690811005e00b8408801b00342044015802a102200cc911003120864898018903f222c00c480991a60062403c8f300311fe645f80188feb242400c47f3914e00623f3c90d00311f7e45a80188f73240400c4403880600621dac3b500310ede1db801887fb0ff400c43b3876600621dcc3b900311e663dc87988f0f1ee43c347738f721dca1fdc7f507f501963fa8064800b1fd400247d78fea1fca3e9c82910111e0e41487828eff20a43bf47cb90521f2a3e2c83914d50d6641c83588e9f20dc3a74789906e1e223b6c8370ed91e563e287948cef20c433b4757907e1d5a3d8c83f0f6100963fc80248ebf208440f475b9042201a33bc8270ced1d5e4128676895b1f9c25643af8fbe0eba20ec7d708390fee3e983fa80cb1d7c032474f8eae01923a1c75b00c900963a78024800b1d0c002476196421d824bbc00d1579253615a8a7687df10e41f7470587661c12220c441149901ce0398a56922b0ee44bb490f856a287a481c69313cd239634989ea8d3f1a7c4a6484b8b5a2c3a417c6a3163d15862cf8560903b17b455f47af8e3a2a923d3c58b15111e9615a8a6488bf0a8c53d41c5807207120e3c039038d0ebe1d7845e8c2b10e430a46178872185a27cc43709f10f1e1d583c687af00ec1eb444988661122071c03701c5038601b80e08ec7110458d426186e6098222cc441151910fe21f876287a30ecc1e8404b807a012a21dc43b08b103b601f80ec81d700fc075476584aa2692315c4410c55075e02081d68a1710fc2854467876e119a316c4410c59143621f850c8a1310fc28443df876a0f7a1edc3b507b518be220862e87bb0ed41ee475d84b22c62241c12513d903e601f89c28183030407c8a9109ae120a07ccb27062203e40608b270932225c43e888309ae2cb239ec6a907b215ea39dc75d00c91c660028a870ec9099e26b8b1c81832d1406042618d4e1b3438d40c181822c9c194812b058209841cf832906ca0d9c1338b2a84c30304593832901f30d741cf40c1968a254c14d80c1112e2c9c194812b04c20e94393872f0932227445088850d660d4c5b180f90b8e17444cb88990f3606c4425822d0f5e07bc53f440581b623ba1acc73b0009098619482c104c229241b6836b04cf015409781330146044c0698407001606bc5b24261867a0a6c34b8329022a1b541d4872f1552016c02a84970932223442a8889113a228444289a30d662d8c07c84c7132e1cf43cd86af109618cc4ef40c1912e2c9c194812b0582099c1d287270e5e239413080c111a61c645ad81af0346088c00c81070605098635784991116227438c8593169d030614d82c102562c9c1338329041a1b54415882f106a212c41887c50f4e20743d28ab116220ee41d983fd002a101400689031116245448880d301820d64099812d14220154082819300ea08dc0fc822d0b8e180c1308b670b0e158a130c6090c1a09840e8890e96cf1914321808304e52d96105822a96230b04588871884cf0ca41338a0a93971ec441f884c909320bc4e586fe86b321243d3835905be050c5854b6386a60a7435c86d9108e1f143d2899701f302cc236812d144a03e442382f70f6b1f143da4aa9825e04cc5b1815101460e0c089825707fe101c201822b1552180a5b1c12f0462054412b838296c3212c3d74a09811e282252ac28514a92d7e29e819096bb1a042be4a458ce61542408c0e705d11c6652287191021))) (q (ReplayFast.packedGroup 6 0x3176040807f0c8d316e0e986ab17550a3e147838698b30d7415a82e698a71ab407649f58b4a1aac0e983d913ea1604147827d18a530ae073846308fd27d60e985a5185627d2555c5ab155530ae344867b03a616946154c578b5615725d5c59f175531562f486ee928b175c4a24c538d1231421edc04307b53146595886500e907a6045804b03d1313e15a81cf06de0b9a626c32d189713a437a4c49833a174c6124bd3851e01140f6424f8016009c5e9803303da158c127853903ad311e2a081cd0af92f9e18e81070261277660b8be68783009c01589dd05a50ef61de83c112e53116175815505cd310e36683730e252ba62e9819d15d23092620c6650db130fe523887e984f00fc02082ea973b073c1bc82e68fd717445ce8c2683d7079401481ea856f0adc3f54c3d808e0f341f64c3b83a60baa61cc5d7150903b605380ec985730ac17381eb00922caa22dc3d90e7a116c23d46138d320d3430986fe986f162461b4a018562280261bc5d1174130d636382af06360c1a51cc1b5147130ce47c826d117130c61a98a1c985f21045144c2d84ae081a615c03d008207aa614c35d0741309e2e88c258a6216242a84c238b7218ba1c3c04903d9053e0b7838705ea061411c898281db053c0764c2189fa1b2c38a4a4b89ea292a60fca450595307601583d298370adc1da408b83ca022c0f44b01818e02ec4494ad58d662c02455c2b915a91f7e29c81b7034e0ed42c042ed91561f7a172c2ed05c9160e35485a507b2160a5b5c6c70da2207a12dc25704b6064256dc6cb0d4a2daa217c42f15b5302e2048015002e0edc1da8c0b0fcd0afe00b82be9833119405184c0857f00540068409057e2c8260bc6b50b9a1b625bdc6710a9d14ce2998b7a982b2bd45144c118d4630425f5c4cb17d52f6e16682c5016e030c337829f14f21cfc36c84cb09b22f6a584c19d0bba0b1433786d88f8f2c243e383c6982725945424c118c520dac3894b5996b223b2607c49311dd30363c1874298171404352847a981308fc11d856e980f074c35582e68f3b1c74351879c946f1ca451b4c058332067c4368359016e0b1a2a9c2c50ce6154a601c1990e7d300611a822b0bce082a5fdc17917f52ffe30c853f0e792ff630c853f0af9076e0ed83ec97f705cc03a4bf988a2198254aca5b17e62a525fbc3690d4e0e8c1d0852308b12c1e2cd8b0697eb1404391871097e7187c351871102b21c4a5f8c5ad0cc12fbe35a85cf0db123ce13885d511e503ae0ab80ea97db140423d847d0d06118c07581550e29269634e85810af6070430489a5107d2fae35b86da97d3175436e4be78db61b6420c84c50f9d2f96335854e97c70b341628be1817e21b25efc7590e860d6443680b5058d2f7652282c48a4705240a68522979305e40b98b2b17911e5e3cb86dc97b717343e74bd983260b325eac5cb17a92f5e13488f313ae2f5635a86d88c17184430589d697a7009c01881e897a306d42af4aeb8b121a643068aea979f2a141a58994979b0fac1dd854e97970c8c4ff45238a460ba25e4c27907412f1e37986810abd2f1629e85630abe17ec1e84bc3890211ec0ab80a101d52f064e1866b0ad92efe0d68a2e97772eec2ae4bbd8d761af44eb42538cc61964129862e977700d41e84bb98722262442c4b8d8ba61912501cbb9171a2cac0b98a0307412ee60bc8bb7851e0ea25dac19d05992ece1938ade976317bc37787050d0215725d7c4250acd2eb647585e90bf6239a5d5c5390b012ea62d48a38974b19dc420425584aa2e92164c19f0591297e15d8a5e974f0af40838306974b06341034a9b85262a6a523c1ad055e0c5c16749b9856a291a1f9c45107e5113e4d582c6854b0a941538358851b0a3422789b893a7274c36e4ba38c4e1c4a5d0ca85139f273c3224b9f8d660d2c34e8700973b25f442186d897371b644e7864297331b644cc82c4972f0a2c19183a8972b06ec5a64b938a7a266a5c8c2f7013e1dce17a82f70b6604043b987d493a3039c23189d0971f0ab41694b8d96560e8a5c5c46505661a325c4c3e50cb12e1e30486fc970b13d45854b7f86862dfc1c64b83819e03343f94b818d7226ca5bfc13705ed0d4611f83ee81b30a8c06c835096fb186c364871096f71f3c29a873e943306ec50c4b7986a61bfa406c5e107f620325bbc16b07252dd624f891696e7182c37f47d18fa2136a5b8c13f05ed2dbe26985d50dad2ac6558886096db14e42ce855e930b26141c54b6b88c21a32538c6a914e12af61d48abd07452da60b587428863016c218435186a20b7a495c2ab0e7d1f66322864b04921f64224481f9256005c0068015103d244627a87009053248c41448918d8a1b0c448800d122124a62f786ec8f7300643dc4927889a14aa00cc5ef0bf624a400b800d002a00623dcc943124e17d400b800d0f712d9e43687ce96cb1e340fb491191221b0c362891096c70a7417b4b5b82d20e325a7c0cd019e2022596c43308721922590c3b707721a3258fc16106860e3258ec5fd0de51c663f684f881c71c640714aa58d7e050c5524b1b827604f43804b19887210dc37e4b118d7e0d5430886fe961f18242be4abf868a287255ec36705012aa630686990df9034e05180d28b9317242998550954b0d5c38044f3879213ca546c3c90b3a1572544c6c30bd21bca543c9ef0589) (q (ReplayFast.packedGroup 6 0x74c68686951a0a14044898d11911a343e24b88928d2b1a54635889499bb126c48b49778d12074c4bb8cdc829f026c0a74d0d98d6342e44b88929a1300cc2b149f1865627c267dc00d002e33ea683c62906f21c6a682c69118d62282671c6cb19c52d063648b4095eb2bd436c4d038d9a2e9a4afc5a312bd340636585070e2133fe19e838c947b06c451e4cfd8792158a67dc015101133e61a38269071533de0ff88b499eb0c7c3774c0b801a302a4a8ca9b12a1024e32c80930cb533ce0ea858082c701d45988864829f058c0a749cf939e1b624bbc59f12ed33c632d851b0cb933be131865c99d316c41a84ce593222bc2671c5070e2931ae635869319c92fe62d68bf898d7338c34b8c6a96bb187c5ae4ce399d2074c671868f19dd2d762d18b5d17e933a63488ce899df33bc280891316eb12645ba49138b4a0f64489858099df1a54676c499125933ae312853f0b0933a624c893899cf0dcc5304ce5893224ca671c49d093224ba501c32d140533862f4856499bf1a240e9858103d6306a66ec1d318362eaa66dc4630d19306e15c8c1a97db0f645f643ed801a005400b87e680532aec02083d90b3a14e42308463076e20a41e68a8d0846158c01483ec99b314f43464a51856a2942527ca4f0589010e1f486630cb2010c22c4cd58d9a335266bc0170879335615a868c99a70cd458e4bf78e3a24a2506cbf714192be601f804105c926b657c89ac99a324bc27388ac999f1bc42f684e11051333619e8714815b02b42604ccb8c3e15f2664c937117222b4360833513e1248e19e8a6081d703ac23d4229924608a2171c92305c527d649189f49667248c5994c8992463222605c92318150afe49182be98a3248c6284a039246280a57cc92315f12a564918a9497f7248c5fd49ad924626b25d8c92317612a6e4918a9a957b248c55e400d9246003200ac923002909e649182789347248c4d140179246005a595c923165528264918a089663248c5984a639246298a524c92314912a4e4918a928503248c140470592461c1248ac9231229290e4918a429043248c4104a0b9246282a03ac92300e925564918954930326041624825833220920f4c59f0a721f7c4bb81e8998f14e454489ec897312e4346439987320ba2662c5a108a20fa2661c8b9163a24c2660c345071932fe15a82ea997b09b465dc33f0715082e005820a82df05bc1388392888f111c3244cb985060302654c593195132de31f838a996b2d844bc899105ee0e2c5bf86db094e2cb2659c59315cd2e863068ba099631d5c29b81a0995f1b6442089c70d261aba4c1c183130532b62ea8cab89b21b72654c5d1190d329e2eb86d886bf0d7c1834c5385ce314c1724c7d98fa0b32652c1b51751328e27383210de926164c286ae994306b457f4c9f86360b4264ec1bb15fd326e4898584993317744b44c9789f21bf2634c1af18d132560d682d699030a8c6404bed8d4a2fb2649c58b15cd324613589d6920f0a6c1a58906991b0cf41c54b458b5206d44d0438982ca0e2258ac58b162926a62c589a8962b1a4c0ce89a993521e9a52cc31b059d248e5a2892294ab2a7c4c98a848cd3304c357454393222a12171ca930bf208c2114c2e3063a00440fe82290cd22c5450481a30a8608cc0828c8c90bb27bc4bd4669863a07f41148a5506050b8e18e8011001629640fe8229002e295442e42db85c619a416d4a4f8f4225b44be8841149d323e09588f899130c741148b15063a00440fe822919120aec2a1810506060c2c5048b6b191b10ac0974c8b8ce6199c16e4c89863a07f411481a304651f362e88b50845300440058a59063a016c11487cc96270734589496395ce0a6c4b14c8798262a3a52ac1050a87004452a8b14845307f4008800b14b20c7415d805b00aa005c5058a630a862174367815110420e0412d825f04521712642c0bb02ca1d2a543c29b150e2a7a641c6ef08561bc2640c353120d31fe4b0899114f20b1a63ec0c310d9296618e81090da221c452c4c7b8d0e15942af8c798b560f4263bc6610846196a109c29d105620d44168b61136e264417d82c504261b6263ac20310b930be4b68c2e98e704240974c7185220e92637c5e50de931b6392861b0e2d31ae24c88d898d3016411a4c678e02092c37e4c658d021c52445c29111152d4e3648b52911731941d4817d11153196397888a90bb1b3c42e4c638bc6157a61ec1f904552f863688109060d133e2ed84cf0db92f5e4b08991059a0b145f089dc8da72c844a784030da5207e2f885e3103d1dde3bb817096270aec2a081a316252f26311865a961f07045874bc58d0e15723ecc0390fb1148e3538522821b003c0864b2d84e22f5a3eccb2d0fb1116e354845a877b0eac1de4af986522f22305c4390c151f1e1d587c69557002c5e247cd85761f324bbcaab12ed1f7e2cf87de8a470dec2914a17853a2be2086c6d1021916362c68a1697ff16ac61e4b9d8d4e2e725fac6a517e92b6629c8ad8951b14e454644f38be213ca039c06900e522ae35688aa937f16845ff40198bd2006245ac6c91169240639589be91d714fc48048e791d6239a5b5c6cf16d5209e214882687bf010c1ef43dd80860f72630c1ff0615317e19f8878985b17b4377486b866a17b437a435f86be0c2c0c58206821b043415e80130012101c4358c2d0615) (ReplayFast.packedGroup 6 0x18342e98d4a817302e463ec2a1058d0fce1a5888307e631f41388167072635fc3df4c7d90aa223c1a7834d0696225c2878a57196e2bae42a888f0e761fc43c18889018e1abc4158835105a26dc3f082c718fa301433a829f091211c40e284c907c213e457543f3868a36144428345067a0ad41f988808ed3138c3b440e9807e03a403a43f38daa0fcc52c4d8784e234be0b3839298fb31f469782c69b0b1264319c633113d34ee44b850f0c1a163c357882b106a27344bc89b70dfe1c0c1c5838d0cde04f413882691a760b1a5e0c58f0d5e20ac41a8bc112f20f5c1c68cf90f96343223ac703178219bc35e82df08ea13e26a3c5370ead18ce3198b6e91a71acc41589cd0dfe20d44bc88970a1e12241c5823f11a52dbe24c889c8c671acc5b788491a8e18cc5424d8384ee01d25b7c49916dd36062cf85390abd2dbe1a58883069e36045b78a850ba20f826a5c89b1a9622625b7caf1098e2f543598b6f112e143c306858f0d5e20ac40289cd05d62c6455487c50fda122427c4d81908235fe4e38d738d5e32de2c7859307c118ce3198cb69a8f20ec42389cd12f21bfc31d838a90931acc3578d4710912ace1368ab31871351e357883512f235cc4b44d259a4a351a6b3cd671101357e442888110fa21fc0d68d5e87c3125c44d88f107c22232319c7bb0f7e27344e386ff0c661aba6bec4a109f135ee079838c9af317fc2f587f493ff06d44ff47818f8a1e040e34c7582c231d26a1c979136e0e2c1c6827104d2350a66bc015001a335a6bbc6c706361bbc3788c830bca1da626e8cfa8bef0cc42fb87690dea138c4484a5389ce294a6bac13d0eed2da60b08b689ae718dc1c54d7185ea35be0c481c69adb0eac1d8854e9ad70c0c0fc8955025d34be011886c971b34bc367801496f716b454d8387039e07921c3c5ad15360e1c03a4b4f836a28aa525c62100e92466354891894672dec2384a2b8e5228ca4f4c26d1719254639485a90bde24542ae493b836a29621d6c16707591b4e33d85c4875b09ac1c7437f8b5a27a2175c3ad076215b20f5c6ab055a074c62282eb05ce010439485a312a224ec54d8a2b03d6327c1bf806b009611443694a338bde24545d446d380820b9c6228a9b00ea097c33041cb927623c2013c6b3055a225c37b838511e21ab40208497111a16b449d81cb0da622640da82d3169e009c43e80d109ae292c61546d38b5a24ec2c586d292771ab41568c4511562a6c0d281e48da711442d686ad0daa0ab437b81c10396073c49d85dd10fe28cc523804700921b4c03a8503185524ee2988a851076210440287ff0ae224ec2a74d69898e1b6a61bc60d186d0fce442889f193e0c6c3638c3500620c14051818b1011009e013803307e5359e442831710fd30fe61f888498eb05ac3ac4125824a31d2587c987139a320458786fe94db06ac5364a59855e29626b2c02f07a1358e5a78afe95bb2b74344899a9ac317cc3314a3b8c1228ea6afc2d704522d3a6aecc451536078a3b2ca0105ae0b440d981ad05661d926adc2ad177d242e1d883ab0aaa242a6acc2590c5d06960d281b31011355e1998a01169d3556123856e9aa7182432e4a538d8e294a648cbef19212d9e4c88bef16cd34a626b8d2896cf258463f82c7098e2d9a428c0f112f51d6e3ad88509aa317b40ff822c98e713846394d4f8a76157a6a6c4e91913180437948398d8e1b5464486f30c0217b467d8109025e01641128839101134b636386d519122c7469684e909c234bc4044d4b8d56074c4e24d49912e24ba6a3cb3b026601644044d45893a342a4c1c01f10b202641c5838d107e01fc11d89829a87057c6024bc18c1a20144e68bc09a83070455d4d3f871a04e468e4d3d8f3625b45b087bf16fe3472670c53b19c134ee0638776985f30bc4d34d398b3e158a69bc5ed063e07fc40e822d050a017221cc5a30871123646d848d11a930163ac8743180a31f251cc29b04cd10e629c8a38886f10e421b87029a6b06bc0f34807836e201a61ec2771879201e0d388069a670c14699830a977b0f342b34aeb8c1a2baa305c60b177a1bfa4a6c335129934ce0a8810e93170af44c54d318bca20a2697c2bd020e318400a4d2d8d8e0c8458e84e109d201640de881d00190b6e4e6898707b2205406a82da993706e416a4a7d84920b7216dc6a905b60b7c0e0866f14fa1bfc27a8609193528fe2ce8539147d34ae063897a9a5326545784d27806e00e416d4d25820a04b264fc2af193d0206040877693930abc4e44cf58bfa33d2507c3bf141d32fe14f82a101952bae40289cd0ade19ac554406f8ba225a2036c5ad15d5010601f804100da01bc57c8cbf06fd2606337866b130122be18f88ae95d711541f8475b8eb62baa691c48d1259348625e8466829f20d44db8997029e2a2a20ac4150f8d2dae5b58a4293df27bc6604d1f830615c268ec38d071601fc13287769a370d643c081c49a3306940d987f2829f007c14e83450d7e20ac41a8b6112f20bdc660814f07151be633586f90add345e108855099eb1b1c67a4d1584d60e4a59dc00f020e2cec03a4d138bde169c2af4d0d82be059c3a14d05863e2c7263ecc7d058933ce02c87f298cf1b1c3774b9198ce0fbc37e49ef93de2a2a5b8cb71172131ae2a08cf28d3724e434d892c8d2b31ac349889b0d2e31ac4418c6b0d1e)))) (q (q (ReplayFast.packedGroup 6 0x2992355c69d161d19961148b83193916d605d887889ab09a45b44431889a17e4218447585ae0b3c1588b8288bb177460a443784522e0a1f9c53b18c50efe3638d0485df1ca449442a7806a0eca152c31f1109072e15a831d16ae2f8467d411d8bea2242020c6910c661bdc1c2889b0d5601042d181d3039503162c8858b123500ee01d80390ae1009e3488633113e009c0628898804f0ab434881b5004e0cf457c849711e222344328b7a818b1acc44788550d22162c3578caf105a234c2ee8991068a359c4d98d5e80cb0a8c4c38b61139a320453f86ff049216dc35e86150f0e206200ec6b3112e143c0018d2909ae26cc0af81671076211c42089cd12f21dd43a886ff0e022a7c11f873b00ca1d643f88771102e18541fc85b509f2117441182a7054a040c0628471003a0472172c6ab03a60bba0e3c105025d000e24c800282871aac61d403194e61ab416782d114022be4073803116410386363831b055e0c1461a80e1059e0b445008af90062028c4a740e19ab6095417240df99c200cc16a40af815e3482040c00d002e2c82001c69101be000c3dd87bf130e271c35786651966163c24b888511e22264446889b1a823202001c6311b0a0fcc4a4887f0006163c2c9889b14be2262001c0df110a1e9444186311b0a0fcc44b850f086e21f44a4887f10aa03842738a8f105620cc4c389cd0ebe320422f8b11157e0704552889b14be22640018271072213542e386f30d0219e404040e1866a0e2c1c688b71166216c458827104d20a8c35f8777139628ca06fc6650dee225c3188d85086e21f4273832101be1efc4e386af1966125c47885870b1e2264446889b15120f6429c86a913d9037e21b887d0cca225c3188d8507e6143c3a2887f0df222646598593105620b44c389cd0ffa1f844408859120e070440e827104d2000c0a180df0e021c0c44a866b0c12183431b889b0a9e160c1df888c800727342c9888f10aa01943a4873b0f0a1fdc3b38475038e000c24480e0903b225c3188d8507e610dc43e874510fe0c8441c408190aa020432486090afa169459447e1845206b46b147458c620fcc4a444d5951e20ac41989870ebe1354040864a89ab04e458d866f05bd10de31883f309aa19943f087bb130e2d844e68d27086e122424b8bc1110a0a8c35f845f16221af455287850e8a0bdc04f80e08fc3199426a863107e60e2c1c68cf9110a057c332863107e60a8c35f87e110561224357858f0c761bfc42987ad0f6a117c17b86bd013e1e143a280e08fc3261c5b089cd1a4e10dc6868783157e1af615186bf1ae2320226ac6311b0a1bdc26a87bd0f7e25844e386af0cca1af469588808d7b164c2c78587092e1b1c31882af063623c4446889b113206d429c8b6d08821cf2332c7a5110517661fb85d900a207dc10c44d58f4a18c41f984d5018e25241c5838d02be199459b88528ccb09a413880c70f4a225c287863107e610dc332863b0e061bfc33786bd058e1e6c244898709f22ac445f4665818e1e9431883f31b0a19945478835136e25ec45888d110c223846a18a5f11bd14ce40e802d0a65135631883f307160e34131827104d209b40af84d488eb261c3068475138513563188d85115e1b1c3d283f3112e220c42a8889110221fc15781ad05aa35440598769163a1bcc44c85c70c0232cc2c98cfb105620b425089cd0fc21ff426a860a94bf167c52f4a33886e22cc42d86bf15d5199631883f30d5e20ac4e68437100a18344e18d3b0e0600e433249cb93962dfa3d2c8970a1e18c41f987a5146635cc44286bf111e21544158835139a25e45888aeb8e0229d61c6838b00fe35d2519ccb70c6228ca3d2c6311b0a225c37b8aeb10fa139c19087a50b0e163c2c98a751a9622641b78a890c591e963188d8515d621f4190889709ce1b1c28783f3151e2e9c692882b106a220413689cd12f226dc43f87a504522f1a648c2651921084e35c82129a6f108421186f48c1710dc30542db8d3a0b6a219cc271ab9020621980809a5b1ca46bb45f78e5217da299c4011a6d0ec61d8853296770c7459d424f836e093a5dcc695177121e634a88788df30cd469646658cca1be266fc67f19bd244e354891296bb1a945ae49a98d2626a262fc69518bd31ee1ff8c7a9a9b0cd46a64c73864231ca6a8c31f1aa134e629c8d3880db01240364b8d863a2e324bbc67f12ed341e3538d0699ab1a9c66a48598d2a216241fc695107d30ae3568c2a9a8b143c6a24d018d4a3402528c6a714a12d063518b4099d71a8c6754c6b8d5631aa6c4c327140135fe1918c94903f17bc40f4d2590fa1abc41a8979129221fc19088971073139c1c8815d10712f1e4a4887f10fa223c42a838b071a09c4134815d0eee349458d80b30cde0b1a5d3cd57193d2bae65b8a3294bf14e451e4a339b0a0fcc52f44d589aa0f0c51948af863622ba52fc6af106a25e4447885505b2225c287838b071a09b4138826902be21fc3a18aeb1ab622021f9c34b11060fcc1a2888487e70fcc19e8d85112e1bdc52f85870b1e164c53ac2b50d8e21f444d8d4b1132139c1908ba703a61aac22087df178d297e42a86af10661d7c41a8979067a0d3c1a688970a1e0ad4363887d06422e9c5f08a751afe21fc3d28a5f16ae202467d8007035e180403a8285158d35fe447826d07260204324864b0c12) (q (ReplayFast.packedGroup 6 0x16c5c6403d8852359201acbbb0abd009e01a8027003a000c44e8d0b0e5217bc48a8385169e25442d48a2b162e22043828a3d032600f408a81eb066e25b436387bf14620e2c1e8826313f500f600e8d0b0e5217bc48a85a9147a21fc5158193169e220444788550a1e21f42738a5305de2214358829d1a7a2a2a01ac027003a000c44e8d0b0e5217bc48a8857068a0d2c44288830d8e0ad4177876911e2125c356888d0d1a169c6898463178a00d40d3894e804f0074001889d004e21fc2f98d0b0d22223c4448855113e00f41e58497111a114447886af0b0e1acc2a281b1050e2d3410a865d079225e4304838d0dfe05744268991150a2bc426184c709a6149c40684fb0b5e33ea013cd0b00062274348888f1112215444f803d0796125c446845111e21abc2c386b310ae00740138135153608544bc81cb071a22040ae8b1b036a21341f98991150a2bc42e384c30ace149c1e484fb19f50856359884710a62a1451d86fe83971acc3488979136e0e34133884d1635009e6858003113a1a442878027111e215444f803d092e223422888f1091221f400e8d1d12f2085201ec02710fa227c001889d111e222442a8691003a342c19e834506960d3c4428883039621fc3b38881091223c424b888d08a208544db803d017209ac52b83e185b60dfe064819b059908562d486b310ae223c444850f108e214c5428af117de08542e385df0986131c3e285270fda05d427c8a9b1aa61bf201ecd0b0006227434888551112223c44f8345069e0d3400e802710fa0cf4442834b1106072c43f87671102125c44688f10d66143c4bc89b70726099c0ae8777109a01e401e42db8e7e21b40ca82c48397215c18e822903961394218805b079e225c1fe426793222a1457885df08da0b340cd8b66842b16a427a84fb0a061bf454d860919e217c42f18cfa807b1144356887d0b520ad401e85271856137c2728cfb10ae14ec36783f30d1a06dc0d383b6807b16a427a84fb0a061bf4304803d03260fcc67d820f87921e1a01ec7950436171c67888571535009e44f86b300062274348801d1a1600f424b883b108e22344e6897908a2169c107887f0be6009c37f838b0c1233ba013c003113a227c24b888d0b4e00f4420875109ae1acc2a2834b110606c41f08b4d004e0eec44080c7140a099a107c003113a007444f8691092e22342d38d0b08a200f442389791076273424481150d66223c42a85450a1e083c6948b0b0dfe0e2c1d6815d02be13d4304826304ca1d24293865d0fee10ac6be84f0841f227c01e8847136e25e4359888f111221541a5834f069a220c1f080271102099c0f580b9053e066c1ac873f0eb2343468a401d803a224a08ec54b1509011e348859304da2612020c6910b26212200ec899008e010400e403d8d6626ca00ec0031a16143c42a888f1106227400e8729007a21f4273894d10fe0474440819d15a21e6c4b689870f7e34fc42c411d866629ac036c11d0de900f6685801d000622743488385022a00f441a806d0a9a2202036c3850d22000c44e801d022a00f441687fd106a25e44158b611a5a17dc442887f0d7e0a8c0328a7f0a62162c1c5820f1a2d00f639486af0b161654478889b0fe2223200ec89f0d222154444888f003a21f44698003113a1a4435785870b161654478889b111a1aa44df83d908a201b45508cc506fe33ec01e84e5084e08543dd89cd170a0b6a10ac38d0716057413185270cba140c525401d8d66000c34889b311a620ec357858b00ca00720f5c0c70599011e023869100060104685850f10aa223c44c889d0e5207ac4408215105620d44e68979136e153443e84e7129a21fc0ce8d1d071a0b143378b1a8a9b342c580854c842b1ca435785870b161654478889b127a22340e989bf07b22a842c08cfb198a1a0451841eb8006227439486910dee0e1469685f7110a21fc35f86330d5e20ac41a882d139a25e43fe86ff0716182413181eb113608545fc888c842b163410a8a0e8c67162c0f5889a808f1a4431980411a1621544478899113e0f2c35785870b161654478889b111a27441ec845107e23314635803d008e0eca1e5c69111a50106449834b11061a440018041068a0cf468583851132221444e8d2d056a1ca444083cb10fa2c0424b888d0a9a20d4357858b11e2226c3f8c3d9137e1da43f8454d8006227424b888d08a226dc166819d0b5a28dc43f43cb8e520c846518be10bea33ec2738c6e8083342c1e5834b068a0cf44498899110a220c44f80411102216c2a6887f10fa13940e540418696220c24b888d11e21a44319804110fa137c2728cfb137e009c44d43cb9132344434888930c66227c1a58883068a221419e88391102216c43f854d10fa072c114831d00b610c41e58809001e225e0838d6a8a9b1acc3488b011366135c1338847108219d44db8751138e0b34238854d0d5d216e2ee8a29033a211c42089b70ffe269c166867308de155241cc34b1071010644f86b30d2226cc42089c70d5e162c02048399106009c0204823892224b238ccb190f8a1c645c840278582009a40ec6730aa92066363831b0de51fc6228806d14691f862de830a8f4b121407c84c08f0f17c42b34771950a2bc420c84a319d11d9e15a81b515e51d165428af117de10643e8473b8bbe173c3ea4703833a117237cc1650176) (ReplayFast.packedGroup 6 0xc324a1c5d70db91f263e487da925f1b3418280ed0e25248e22a866092271b3c34647718d661a444158835105a27344bc899116161bfc1c58a850c6e1dc208ec79b1076047416248d3804e224a155c6a7055505061ab82f702821c02468c27104d21dda458c31518cd225e5f5838b071a057c5964879853a269a169c169072506ae0d582b105a52076156898e8f4b17745148847108226dc3ff881d0589062e45a8b410316081617e825704090d562e887a4848b0d5417a82450dfd21762d188518d46332a424c5ff0bd6005241cc69513ed1e9634a8593130225a23d1c6c70de11e4e3678d328f1716a46b047878d4e168c54c47698d2e25a22fbc1bf03560eda2e0c6b9195d106e35c86af105620d465a882c856f1ae44158835105a2d844bc899105ea2dfc1c582b70db1103e35c86af12d220ac41a8b6112f20bd45bf838b056f08e4108895c842706d42d481ec83ef214407980f510f1058e42e819b17c503c6151833f0d4103be1a382650715019e24988da807f126449b803f0ed2126407888d90e46253c24c88b9126a175c1c28c330a1e2414490850102c6231434a8067106a20b441980ef12f226443af88ed07262fbc36c86dd04c2059435b86090fa2103c32340678d5e2dd42c780671265058e28088b9126a175c1c28c330d4e0ab43d18c2b173a058c03481f70db21ac435c88ed06e6098460382b70c561d74203889683ef0ab4423884112f2271c1c5833d180e240c49940f1893222e4482886f12420e1424e892f0e4624d46198ab9092624b410988c50b8207dc3de896112f62c0407a80f108362ee20fbcab919f225241c98c75069205ac3c588d10f2607da2e0c84712f226dc1c980f512f5084e24c8ab911da0abc36685d70d4a1404109871b067a0e2c5ba87bf138e2b9c2c3858f123224ca109c499120a21bc4908609042620d4416883312f226443af8cf907261b6436e864702c2103c2fb42138a021a9424c8ae719662dd42c78931126614e44898625039a00a4346403f893200fc4a740ef905a26445f78835136e1ae41098a25142e1b6425385df0fa100fe0778499126e22e42e088c5007e1da2382c5f10cc500fe34a8501107223b435c803f126a175c4b4858f0b2e24cc48b806783a6244a01fc83911da14043538b7d0f0e2c04456803f06f20dec4f280670e0900fe2808b7d184200fc4144787909223822e0c0ef0d4e12643d185c10ed3127449745c1893224dc1568b9d02c601a44a188ed0d7222e41c28501116224d42e08c330bae0cf455a40ef893224dc3c3849d118a24bc4a7849911b222e41c28769126a30cc55c87a511da03bc36689228ed3126446c829b0d2e1da447686b9067e234c4aa8d7b05bd250e15686a70d9a0dcc38a871310220b9c283854d112d22c624c8385129e0ab45ce86a70a02058c5be88390e0a0ce46158d19059d1c160bd87051286263241cc6cd19cd1e1e24c893711720e1446c849d125e1e1c6198ab911da0abc3d2815d02ca22b418c894f0d9a1264352850114c222c41bb89e5165e2dd23d2c49911b20e4c3df849316ea271c4968bed15ce163c4994787893224bc46c8697126e22e449a895111da1ae4151833f11a61a8416e892d03821a942808b5d16fa2554569838d115a05743c3883910520f7436584df0f4925563de89910db62126261884916e9254624c8935125e24dc3b4894f892624b23b4c4730d9a12642808a6117ea0cf41ba837713ca019c14984570ed222b40b2838d0f7a26445ba8525135e21fa4a6c3351a9a333c37749458bd6353a4a1c4df1051204615c88109283174449849278362338248dc1850e7d24560458d8303c9241e19f8b0313262d6a470ca251332265a46fc42b0c092176436885c8837175c24c89d30726237c3de824b0f2225844c886d917aa19bc35b82c7058a1f4405f80b5032a106c39f8b650431237e4e983930f7a1f044c8875f0db22f5432386b7117f103c3e848b78d822fda42ec2c7016a0b6a428c38d117e1ef44b088508e73060c39c40ef916e2524077885c83ef2fbc2eb86dd0db217dc20d8219043606140fb48d195a2065446848d38d721ea44c387b113221eec4ce48d195a2066c5ef48b7916e2522466c26d13d2251432248bf871a22de4c4885881c3067c6014031856a0c1c01880e0916704c4043812c91630dd418282590e3522be230850708fd225e43983050632043a43fc455152d216e14d829d11991e9623085070f49006600c87b90bca250a42bc14b06f921263918b3e90731c8c59142ab86e60b9a080c2ab02011fc62f885a70cb11fb64ca86d88fc30ab44ad47a3855a309a3c3c4e5124d1da64aa898d09be1c1430d8c0a881328c42fd8a4081db170c12c862a8103102400a808081c303b407045bf8b8616fc43980af19a91d9e15489728bef1adc35a85f6807f1c8c2808767007e1e8a3b3c44d09ca1c5c295862312a91c164aa84e5131918ce0dd822c8bef275c5968b76836706cc5c745af953625022c6c4bb13b513c60678c9a842f06b416a405389a613c200dc219042e006c029454d8b8609521f1c0630496191c32283e3089113c62ef86dc88630aa460b89d709a6176c36e43cb89a62fa2154c6b71ad107ce15481f314fd0bbe2f786ee839307240c842678d9e1f820f5c6cf18c1072e098812d00b601545b5413597ce))) (q (q (ReplayFast.packedGroup 6 0x7c2428c59b0a7221421f7c6950d662c2c37f8bef15e22a14251841907dd2c5e351861f0e252c4e29c868c961f187c38840658d2e1afc53d87bb0f7e01944e38c9296131a9c62149ab8d2a162c4d58bb4960f14c434a86af105620d44028979136e0d0c602834118120e2a53bc837060d061e3048183030e15ba1a1c34302be0e324c1c26d14ee2522128c61f0b46024e38987110cb6024c0ac8a6304a22b741be460f8bd228b21adc60d0d2a0c04184c30913cd059e34a89e7106a25e41368393129204ec4db882b100a163c0638d2b02ce113c0e5835b0ce6183c6aa42c98592260a100c9b710f1072615d820103911e0600981fd045234ca003c0070f01280e0038a028513001c14449ad800e26b24cec00713390b8e00382e28bef001c2fb409b800e026a153c007054d2c160038cb8922b001c48a45af800e16ba1c3c007070d2be60038b7a941b001c50649f5800e27d257ac00718a1292e0038a4a95e7001c5fd4a9b800e2a6a55ec007157920de003883690e3001c4384279800e09e21d9c00707650ee600383b88807001c20143b7800e0eda1fec00707f9030600380c095d7001c5954a09800e282256ec0071661298e0038a629493001c5244a93800e2a4a22cc00708b10a060038280887f001c21f4a43800e290a410c0071041282e0038a0a80eb001c03a4ad9800e2cca55dc0ed0d45250626b86dc90bf20d441689b713222b444bd885f033602dc16d48a3928224d2071c03701c5222e46788a31116238a412cc1713122c2453c86db0dba0b1400886b71049120618d87a281d703ac2404ab5901212643f949cb8c460dac38b45698ad2272a035c56900d527ae2b489ea956315a46ac40ed8ad203b244dcd81113524be2b4892e83e307c444d47878f0e226a0c5c18b1135217642e889a90a3214444d4a4d8ad22932204c40911351aae355889a85cb0b9444d49199232226a552cc471135050e0a1889a9543301c44d4a9d98b6226a52fca5f11352a6669c889a887310e444d4a3f947e226a4e2c9c5113525de4bb889a952b33dc44d495f92be226a014c02911352a36683889a95132d0444d4a7199d6226a40ac81511352996663889a83d307a444d49f593ea226a530ca711135296e589889a88b7116c44d45838b06226a529cbab11351f7e3ef889a949f304444d42538ad2094a4d2c9a51135292e54a889a8e7b1cf444d49ed93da226a520ca41113526fe4df889a947b2ff444d4a3b95b2226a3cec79d113528de5f9889a946b2c1c44d49d193a2226a519ca8d113528c65b6889a92af255c44d48b5916a226a475c8eb113520be417889a8ac3158444d4a2b94b6226a507cb051135281654e889a93f72aec44d41d183a2226a2bcc579113507360e6889a83ab075444d43d987b2226a310c621113518a6314889a8c4b189444d46198c32226a2a0c5411135074e0e9889a8d471a8c44d46a98d52226a2d1c5a31135167e2cf889a8b4b169444d459d8b3a226a2d0c5a1113510d62b484348c5715a431541d78ad2075a2c2c585113515fe2bf889a8afb15f444d45818b02226a2bdc57b1135187e30f889a8aeb15d444d45778aee226a29fc53f113514e629c889a87bf15a41ef462f8ad218ba1eec56907b9166e2cd889a93cb0d8c366821c90cf0abc1878866907b178c32c42c982720e32008c0bf0591003e14d81ca800f0044003800f107a1fca022c0451a6927762c78cae9003200457747a5833a1e924edc835105a26dc3fe89b284f709ec5e449d98d72329a4e5c25f0c5d26d605d85cd0bb61a544c482c7059a0a7c0cf854b12e61abc2658c7f10591e3e35f878e800b1afc00249b3934e06742e98a44935f0cac616428987520e8c1448a0a933b0e8c1d48295141501961a98064823b1a54415811d0d5d01ae22a806b0b5a1984611887e869320b44c8883512f20d2238ec71d14591f3629d8ca489071afc4ec435f8cf63192133c2af193e29641b0848304ce0d7a126c4d70f9908763528712840f087412682068f030ea41d18367166518fe35c89331069090635c833f054624cc42386db0db210640c487a9130e1ec43dd82f705ea0e3425385b30a2604643e841898d721a5c3578933108e1b6436d8419067e0a8c16e80f30f762d8417b82f5094e09040c485b30f0103ce19f82a30d2e0b7416f86b90db21b6c20c8cbb071a08ec31f807f01e604e4289895d0eee2fac6484933867e0a8c34b89790f5a1ed465d838d05ba0bd45bf823b00fe30346b7489b913624ca45fc2f7136a1b62013c499004d226e24c889a8a2b1abc419875f105a26442eb8bd512d21b7432586b70a2a22fa4ccc5e30be200324cac4a50ead264e0708be2931f264435989dd01c22f5a26aca57071a13541c5496592ca1b724c6c5a715b9262605a8c7c8ecf02e43b3442997de014c15487ce87a716ac5de402f805e10a41e94985836e2f4a0f8c5a319be301a07dc6bf05ee29fc07d80fd03e1113e14e81cb8d2a113a04dc1090262072c02c8870800b091400f8a7f05ee1bfc2db8185013600123c7c245003e0d4c22f8c8114fe1bfc04c81830f1d0d2667c8cad13020d2444b498197aa2fac65689d7165a34ba4bfc6c9174516d606d85b492b731244bf887892ab19cc1634951949e26043398af486031afc5bc42e3863a016c0988301020a0b8a10fc307043e) (ReplayFast.packedGroup 6 0x103a15bc88f056d1fe644789808fab223c44b441b911e106a39dc88f0e751f4644789728863223c2184745911e1d123e7c88f1a851f164478c748f73223c5b44777911e29d23b9c88f19211d66447895c8e9f223c68e43b1911e0ec20a7c88f029d1d264478d0c8e87223c3bb4273911e09ca1dec88f07791d064478bda8dcb223c5ef46e3911e2dc2370c88f0ee51b7e4478a568cf3223c4eb455b911e2032285c88f0fa10fee44783fa897f223c3a0448d911e1f1223ec88f0fa910f64478748885f223c3ac4425911e1d3a202c88f0f9d0ff644787428733223c479435b95961a4436186c509720bb409881930d8e1a041708a8b004e258441682cb0d5e164448b42e1804e23b20eec44d0a5d02c6202842503ba0bb434080b105970f2462b40b18dc20b2c058839885970bb434085a905222bb42ae40b1865a04c40c98acb0d8e1ac433c868101620b2c48b88a911aa23a448e80c71422284c1ad879b0b0e1aaa165c2e10b2e0b2a170c691092e23b446c8ba30b3e1abc355882a816304c40db81a707fa02c448e82cb892e24d2088ca9d03a622ac1ed40b195960cb409881930d821b1436186c70d6219e4341868505c210bc19e836706ca044431680b101cf074c4e240b19386214c4db82cb016602c40738876885f204443b442585da04c436286c30d0220a400a8017001a0a9c62b84970879077609881b7034e0ff417683cf15961b1c340842503ba15741e48cdc83bb167c2d585a903ba2e8c48b88ab1a4510961768495079d10160da8130879f1cb45ae42ed82621b0436286c30cf215142fd86e50bde1ee42ad86e3002a005c00683b514ca163c17681b511850bb637281310ab61b0437186790bde1b1436185fb002a003400b83b514ca2b2c2a287b91052000c3fc86df0d8e2eb4176835b100d0e760ae852e826312fc09886c50d861fd434088c30aca0f241ccc8c1092e2312098cb9315961b1436186c70d0215140988829002a005c00688e70766158c2b285870f721b7c17688d706b6167a176c6c70d8a1b0c473829d0396031c50182ec82631a042fd855f0b0e15941e486c70262072c170c29d169623b2098c6810bf61594212842f17261b1436386790d0a02cc170829d10b610141968c4d026204cc561839885c302cc34085fb0abe161c2b283cf084a0f242178b9315961a4436086c50d8e226c1ee88a5065a3134098813315e605cc3968ac302f20e74357850b140e11f4025882b091a078c4c381c105c122965808a90880b23b406388a485c33204170840511092e4e5d386c50d8623dc2fd8acf17252e9e3408ba915961a4436286c30d8e009c41488ed126a17ec44d8309157d2e8e47688d906b624d25c9cb2511f12e4648b8a2f893e224a25fc681097e17ec56586c70d0a0b3c5178327172223b447c8ba9113624d459689ba97231a1416783270d0212fc2fd856507922b2c0138b24897f1b1436184b9802a005c0068ab487d7114c1f544b7896e12e225ec4bd097e1a325c7c5a917252e36280847a970b06d4524836b06d2261404581d70a7a24225bdc45302fe14b25bcc5010a4910fe21f852496ef141438b4b6d87b20fa22bfc539036a167c2af41df8cc2077c2bf4b6b836a0fca5b3c6a907b211ea048c529012214925b2c6a50a022df25aec4e30de92d6e2288662969f15040e68b3096831404388414d8a4a14bc0a6817f0f1f01d414086210cc11a7634e878e8d7b0d4c35e43e3847a0f8a59fc6b31931091635f824482831afc0a04b05870a2c1255bc0391a3516be03485ae9397052c55b43018d3a0c02241c69d09051fc622587f08e671c944e5442d8b5210b2287c50f0e6513b628784ec8e6b143c39a47378a1e1cda285c50f0a15142628785088a5b14b46a445278a4e3522295c52b1a9114a62948d488a4b14946a4452f8a5e35220bfc17f1a9105d60ba8d4882ef05dc6a444fb89f6352226fc4df1a91137626e8d488a4314846a4445788ae352228ec51d1a91114e2298d4888a311446a445198a32352228bc5171a91140e2818d488a3f147c6a4451b8a363522282c5051a9113fe27f8d4889fb13f46a445018a023522226c44d1a9113962728d4889c7138c6a447238e4635220bdc17b1a91139e2738d488e5f1cbc6a447298e52352238fc71f1a911c9e3938d4882fb05f46a4472d8e5a352259bc42b175d2a8e30c8aa296571ca45954b338bf628ca598c6a907b21602490c1b11135223e490888e965f25ec162801f0341248624c8920965b30cc49a46ab86a61aaa595cd451a91090631f824084ef0a1413b80749647021c6004b2185060c8c1d04ab78292051c4874a438d520f645e148b39166290c096492f856a0dcc353892e917f0a1c0f242c985361a543578963039620ac41a898712f20b2416f446d8d722adc45f87ed026e2342120c6b91266062412088470f521b6c4b0846d132d209612e81d681e703cc35743558b26174424c869510720d544b48835105a067c0cc866b136e1ff44c8854f1312209420987c6846707fc2f58232963b02ec34a858b0d5e072c41a866f136e26d44b447c98d661a4c3e449a1927a316242ec1c113411f262c58c98881b15040e6885c878f10341e387c9089116163048584963316ac5604a4b8502292a425c5a508b51c0e2c585310e050aae15a82aa83e3074c148884b15d6)) (q (ReplayFast.packedGroup 6 0x321a080c101126a24c452388ed0d720ffc49c86910b2625a21ffc3ff0856108c4eb892d1a8a2de21ffca4711da1ae408089350db221044e386d503f624c441485b90d9232cc46c86a70e220ffc301c9d712590ffe6a2850083f70ffc2038602820307ec46c890f094224c452388ed0d72040449c86cb10ea23e436988ad065e32545c1840d0b1632ba43ac32314191b4e52388ed121e12840fd88d9020224e435c86d9108e25e448786a711261b2c24e8ad309fa3332080ca4711da0404542884712f2170447c8a7b0039170614381ad06462af459089fd15d60d945914101948e23b410688ad0b8223e41a281008b830cbc4d641fb926221d449c8d45121e1b2c3188a4711da21bc27e82ed0b16170420788f90da607ea43ac893121e1a5c4988c130d5e124c5ba876d0b1624b435483d910e927be24e88928c6718cc49849d78926224a4dac6cd0e2a0c1455d8716931f1a44585469b89ea13f427d89390d362c2a4c0ca930cbd25fe24e801c92e72b7c00e495d82ee05fc03a493f869232ca455c4a1070a24d445583450df20404456893709c20cd2455c935127224a445589351262351445c849f122e1144143878a92531b2c30f82ed1a02252c27e48ab926a127443789050eda137426f8937115622b219ac9371222007419a82f90edb124c5ba849d125a11441cec4fb0a490cd619a86ed126d0cd649b8911003a24c436386c30d8a23b441482f90dea1db44568335066622e4462819d093a27bc226839c8edb24dc36388ed0d8a1ac4488801d0eda1be44624911816224a23b6c691126e0be437a831b11da1bb41a280b10d8600744148a7b1a8a1eec22689cd1222149217cc5f51a6104de1a581f682031acc34888f9120a18ec54286db083204043dd89cd16161bfc2d885110a15040620c86b30d2221bc482838d071601fc08086ff163616c411f86788203106442987b50a26136c28587e90b661db417c82f5026e040231dc6b30d2223e4437883b108e21044e68979138e1bfc1c6838b0d5e2c6c03f823f0c761d62461c93514461bbc3788c830bca230a499c71f11651876226845700ea20a430e85e50cb5247622b852c85df0c9c05882ee91d32df441446d382fe1b4a411c4fd10511b4e397852c83f71b4c3978a4903f601d42828c6d089a114441489170d961bec41146d3949207ec03a85050e5e23a429641fb85161cbc311873309fa243c32f844d10521b244bf81fb0da5243e2fc85e7105123a6145872f02ee01d4311873309fa147449f865f0bf220a2207c2a30d2e1abc19f883512f232ec1c6807f081d20464b38b02901f095c03a45c18e46194422b871714c6170447647998b5a2d6a37dc6a50a021c52368c04903cd160e2288a9b0f1613c601f8892899714143878a9b0cc10dc62f185f11051087e13b83770e36054c10f42e3929a22b2144c31105120e840bf8a0a84eb1a540708549054226c404e82c681cf24f4073413584520c741578b830da204d427887f2825b08a40968133020e33ca09ec695041a24d44378905027a24c400e82750986132c33486af0b8e17342ed882b106a20b44e689b706e2262444b833d06960d144088993115a236447682870a161b7c18e822916ae128403b8c691052208455a82e3020e028448744cb827a00744988609126a161c2ca858b122e0a1c24e849308a224b432e8919137e17e427d882884eb007449886090d2a21bc578883b108e21045ba8493139a271c49683710d5e0d2c2c5858303a6236209ec3850c121b5434a89350dee17cc09e8af11082271c3578587050e06c432e865b0a1e114448b8591147504f62a286090d661a541068935120a04f437d84190b62170c2f084a10996202c40788ad0f3223a4380885312f20e341c5807f047e09d2474c93510de0cf41a58345069a0d3c46c88ed084a2d5c03b882910421a042798b908df717cc1c286d50d2a1bdc3348587050e197432d850f08a22e4209ec6b310de241437d84a30b861fb4542813d108e25e41c5807f047e1d622e1c4190b62156a1b8c6b312f20e2c1c6807f047e2c6c3ac4041926a23a41b7837100ea1a4437b8ab3117209dc479893d03a6170c02089308b8706c42cf89c503ce18b42e185b9010a08ba479c6b306130c244e148e9856a1a4447489e7154123a6359882b139a270c55048e7866622b2459ccd10de11b4636881091165234626e84e30971230e26e8828911f1b3c3688828907b114428a478f88a216841ec851516da14bc1f88b3918391456397817f02ee1e3a1adc2ad127a1a321a8c61910790bb63518b0e85c30e4c09d85d7105a20cc4c8875f1882191428a824b0ff10b2e22788c4824b23144148319055e299c18c8125170504c639f83fc816302c409888f90d861b1425c82ed0d020b2c5924131959602c409882e1036a009c46242e195961b0c36284b9081604c436386b106b61a440c982e1053a0d1454580270f3625b44828b61139a1efc0d882f505ee1c0437f838b095616dc61983508483223c12042c9911e0b22236c88f08d903ce44780f286ab223c1aa48ab911e2c72454c88f160d059e4478166912f223c4da485f911e24ca26ac88f09a90d2644783488313223c0c4463f911e18fa408c88f131d14564478514901b223c42f4767911e1d9a403c88f11a110a6447842881f7223c07d440f911e) (ReplayFast.packedGroup 6 0x230c36186c505f20f3c41441438a52108429640d986660c6c456876b11d90286199831b115a29ec476408589c61bb2020c93100ba22e449a85d30b260214476804111b203640508939028623e41a58046828701cc643805d126e1b1c4588267154d01ce15783a107462b6403981470d9e0c0c3db8a01040d028649a88d901b20abc2c9805d1172174c050814311f2219c1b189b50742054c56c4143926a1b3446c82af00ba22e41368ae7106a20cc4bc875f05a6323432288ad136a0c1c3048be102a6087428440d990de241418d8319061e24dc456893f11f1028649a86cd11b2164c02e80a111f22cb4573883512f2323437d860281430c3c1b1855880830214476804101420d7461483a313962b62050c93500ba2cb4020808511da0abc49885931172174c06c8939151e20b441989910ebe28a432289370c1a327c52c81430142346206cc2af06e624bc5504041810a23b4498805d06360c64187893711f22cb406c833d06e6010449c40d9855e24d45508c3712722c243538a510fc603b443980a70b1902166a280d9126a24c402e88b90956021419389370d72276442085930ba625a42ad89fc810b036449a893100ba22e447c8b2d044e0212255c0d9126a24c402e88b9067a12ac47c8b2d008e021649c889300ba22e404288e7007d12ae49a859300ba22e42e98327126e12ac643893889571ae42c985d302af0da43b488d881b324c46a281570ab203641b68a4915b205fc1d440d9926a156400388d905460cf42c989390d7e1a444498a8f1056261c5b089cd0d4203641228a1d09561c02003caeb02fe001a255c2a30d7e1af417b878509561f5c27c40fd81fa03fc3e8455987420e8c0bb8ad882af3514498893500ba23e459681570ab2224a2adc2ad0b26271c35786931541156602e88b9044e24e401f8acb1165089e1a2804682af24c402e88b9112602162c9816509260e4c49687bd0f7e1f044c889c70ebe276454786af13d224dc49c8acb0d1e18245a0405d80ba171c04289370662089a042c05d148e0214156815714321704451415782ae23e2289c1bb1461055e0ab805d0b8e144c0ab80850a4706b40e985a3117d07860508ad682af055c3f0808482af156449a815703c210ce4f7845083c3055c2ac893500ba171c0f042e986f6141438a41e1850e2a5a0abc559126a0cbc4568693010a0ab402e85c7148e23b448b85910d5e20ac41a880512f2055c0d682870f16224c331865f126229ec56986090a6224e419e856f0d4e07840e0843282af291c47686b90d26245c2c886af105a264436d84c3065e22b441a89791022156449a808508ae0ab452388ed112629ec5698939067a1a9c5ce82e900ea148c0ab85288ab30cbc4568a4711da017443789050baa046634989e7106a20b44bc899106861fe41a087d4810b01742e38a4711da0834437890511b21a5c08c8085065e0c8c45688f9120e07bc65d82630ab20d244f3455990de24d420785870b22198c228891683df0cfc34b82a30d721eec3de87bf16c226444e382f517d61b6c4f38ae70b6610642c5855a810b23640d6811900ba171c0f789351146236434b886f120a279c23a88ad069223e414188d90d2e279c4378905115a0d2447c822d046a10d42ac808513e5156641385650d122b7a0f7c1ad023201742e381ef0b22162c48b8931050e21fc4c6842d171e08d45c1882683df18c452388ed10de07bc20788f883df2c8414581ad00ba171c0948b968233017452388ed10de241408c88f9064601742e381ee8a271b4c451411985461ae419f863f0312217c3d48987108e1ec43dd86db05ea0bdc1c68419094e16cc28981190a1507be0d68b21050604a41d441018662275202ec101148e23b42ac89370d721b6442089c700ba245449a405d948e23b42ac89370d72017436c8101041a112c0f78938889723e41a2863a83df0a1c0f78caf0b22245c1ffcd450f3107be30f895e80bb112c08081ef00ba24d2094c235045a021c407405d85160c8c0d68d7f046a2e5c0168087025201720f7c28306460e841d4833d020226b42ac89370646291c47686b90db220ec4208b610ffe07bc0438a49101e0ffc31941ef846a08c40c981bb03de24c452282f493fb1a5c46c480f8296203a225ca4711da156449b86b908961b6442089c7020224564d68ae711b2277449e82ad035a074c62289150b4a2e424d6c5930b1e24c4369c1ad1135112e0808935089626b42c386d2935b291c4768559126e1ae449a8101135a27f4331444b8896337422649fd995e168a4d6c28712691b4e3698931037628ec5ca85910792245a369c595122e0a1c571455986620404113c6ef0dea1b0c36288291a8a138a080c101126e0cc430085ed10521b143788d4509b9040652388ed0d7204040dd85f30bfe17ac49a88290da623641568bcb11f215640dd85f3126a1f8411381e513ba074a2acc6b90db220ec4e685590b56167c48b8abf092224e456d892c8da7291c47686d30b0e1ae43b446d3820217cc49a8a4711da1ae436989170b2e1da2369c1010be624d42ff85eb1052291c3698893037623b435c88750db2124c4ee883b125a14e43558adb127121d634482b305622c643f946d3820217fc2f588290cf619fc369893915b6180a369ca4711da04042f9893506a6224c34b88f30d52253a1ffc9390b26))))) (q (q (q (ReplayFast.packedGroup 6 0x19402e8093165a23e449a806b11da26ec49c858f1a8a05942498393125a1f0428086a50ebe277c38840938082024c49b80b1154e0c9c37785e91a8a0f3a049cd4500ca24d4035805d117201040da87b711da2764421875f1076273435c85d70b1e024c08f8939024a110c325864304c618240ab809114921c5a0abc5010a3a24b41d384911492114c48b41258a4a1404301411f8c1a2aa432184f508861492049c04100ca24d4035858f00ba22e40da87b711da27640d988ad10861d7c4238775107627342eb869310de130c04989390c1a2c445d08a1d0c860c04131826f067a0d5c46c83a7087a20740ae87dd0166224c08f849f08221122049c065126a01ac02e88b9008206d43db88ed0d72175c2c7815700ba1b54032804100d606d40d9896f11be024c1d3851911260d7c5668b74812727ac5bb8ad880d70194020805d1a8a01ac06c812501260bbc1928ae085df017402080651a8a01ac06c812501261ac41778937126a22e42eb8b2d139e1b643048841138e2b9c14ac0e711b1049649b89351172175c16084e509be049447686b913b20bbc4238979036623e45968cbb139e236430480e683670c940da8474812701046a2806b01b224dc29c806500ba0a5449c8093036a167c2b18909006606cc46c8af7126a22e42eb88f9165a2952049c05d008201946a2806b01b2167429c809285df24d429c85870b2e245c049c1b51136158c449842701250a560208d4500d6036429c806500ba1a8c51789170b3a06d4417889b0ac6109c30285b911d61c441f285050a5e062e0bd807481b304540588cd114d501ae5c888ad1a8a010429c806500ba16740da88751136158c449842700d624e434880d901622ecc2f488f9165a23440b286f107260c6c3dd88ed139a1afc1a286ff0c12039c39e88d9071224b206cc59d0a72024e30285b90e7a253a035c041036a226c29c859d0ac6109c449887500d6253a046c0b10bd21bbc0c58a3080d70f6456d88eb1051019602080650bde0a5447c806b127201742784065808216a4020806b12720bbc49b88b7052a036403288d90d4e024c30d81b5011a2cdc56e84ef10510bbe14a88f900d624e402e86d509e10556272882881b301ac49c80410d021b2c1b880d917a1054e1a0867881e3157420f865881b316a40204065808216a4032806b12720a5447c80d9125a03c44f780410d4a14040a9847b08fe0f74228852d0292160a0a9c68708c2118c1b885f70abd03c6035893901b224b435282d9052a01042f780b1116e1bbc19980f102a606d42d48b37012613b431184ef06fa055445741538d4a1374280842081b3036444940f18bde054a06cc29511f201ac49c804100ba0bbc49b85ef01621bbc0a988ed01e2261c3dd80d885df1b5401f4295808201940358939052a06d42d48291074e0dac5c2836d070d0a56020806b12720a542d48d4502ee01d4399851d0fc90a5614a8089042501ae020806b05de24dc37b81b50b522d1414884330b8e2a1441d89870f6e23b40e080650d3219a42c889171902224c46c8d4509262be4228821d125910ce2af865b04ba1d8a035c06b00822e442d386f700ca06d41f9843304a5054e058831b0ddd01ae03286990082171c2f7893700d6245c2c8866880d7010447c85ef126e01942e381b510ea1bdc035837111263514249876d08a224b426f84af115a14b40b281810292052c5e78a7311b101960328892814313f41764065808206d444d8371087201740508939146a187c01f8d0111f201941ed40a1808210e449b81b511360dc42e386b30d2214e4542883b139a124c5ba876d125a12c44254065808214e427980650bc620a43658a37149e292a032c61f146a166c5c48a408083017445c80410142019436a815311f2077c278893883bf24c4348801d14521acc59f883b0b0e16544e68917093a1144249892d07b22db41f881df183a182459c86fd09ea14920a9c065014224c4020805d1172224c0a989390d222cfc2ca8917093a1e3c4a7415380ca0284020805d05221b546a285a312ae187c63b86610c0e115c5248a8880cb224c49b80a1008218c46a2845d127201940a988c311f21b0c468833480cb0104050893708ba24e42d1863112620c9c199831b11f222b4476833500ca234446c853f0c3224f40e9857c88bb168c360879d05da28dc27e84cb153618720a9c63102a5108627188e8879f13742718828843b05dc0b6c5030a59028605088f902da010451789170b5a24c42c585310d261abc4158805079e198c33085c70c1226a42b7819310b902866a280a10dee224c02e803f159605b40208a2f122e18c4228879911860be437584fd0a4905b60508893145e245c498858b0d26010402e826315360a4447c803f144e05740b6816508a21414668852a8143224c5178917008224c449c806b043a23642108263052223e41a580a111ca05b44fc44219a8a01045178917127216b4498858b0d26017445c845101421e6433088f90b7215a42ac8327167e24da035c29300d5087649c8a2f122e24c42c585310082017445c8d45014223e41488aeb0ab20e9c10e817703262be2050c8931262162c34980410c62017445c86af106a20b44bc8991145224dc19a80a111a21b0c46143cf945e245c0208d4508a1089e45888ec843b0c9c22e8936840f16b4148876082a7) (q (ReplayFast.packedGroup 6 0x11ae4fb85d10b2620b44b487fd132219ac36e846b0a9d13be3918b64868f0d1c53e44ed900a261c34f81c3068e322a275c49d0e3d07be504852c827f1a5c19f82a30f76261c16f87bf138e1ef44c88b610d72062417b86d90db604fc04f81ef094e1064370440f8d720cfc1518697081e25a42ea841a89d3126400e44e18a72158c2b2859b0c09132e34e8a8a89571ad435b840484e71914139864288ef13d4293447581621bc222ec0b11625115639783a3074205dc140444780d2012a1ffc1d30b4a0ffa21cc72f0f3108f63228643047a09ce0418272886724f40e9897705cd10be3918a2a847f092c11f838a849315b42b8824903891056162855317ba0a7c15080210829081653788b8831f16945a740fb927a03ea0c6c723162d03ee29f8912809f1bac36184070d462a2431288b50e2208140c78013141e0634538847708cd0136027804d054603ea214c72f12ba0e9a210c4550b5d1046629886287ff0d9c5758ad916190f8629f85c487bb17ec2f4801487131f0c1c6437d918a009c465435f8d9a0dcc15a8305060e16341af43718b1214c42e886b91002153a0a7c29d068a1afc348882b106a2d844e68979029e1c041228776822f20d44db897910562d846608371022e265a1b8c6bf068a2d8a1afc0ed0d4e1c6c13086c915890d6614e8ae881f707cc07d4357906a20b44db80659322019421443378e221c5456e8a6304be215a19ac6a50a0214a404887110296189c03a4333966220540e080d503bd0be65b7893485e71cfc3a442ef88a214ba171c72f18e10b86157830f15bd06de0db8b1885a714e42af416d8e5a05b2003c291000e1cbc1d040078e5e001a108c5dd04210b2e0e989a084d311341e842518566336a108c19d12a1077e34a8afa836716a401a418796561cd20c2c835105a26dc4c8874082db001c2ac41578d5a2bac4928af4827b2b2449c41258e5e2e5a08cc4430c6a2f3206cc15d144d024e2d181d31479008601180210599019605c83e0800b017447680650126001449c889300ba231406c88d9067e07da06cc093126a0174462886f120a074c06c8835105a25e44db8991163e2a2c4cb89890326046450b8341024a24c409e8cc912d6171c44d413d84da03d41c941258d2a164c07087b907fa09c4513411980ba231441a89b713122a2c4bc886f120a027435c838b071a2b4c4a48cc904d21ee4070893081b320e45ba8493126227ec496409d853a20ac41a8b6112f226dc17a838b071a2a2c4cb8989047206143dc801f0e7d001649a88ed118a0a7434a886f120a0d1435f889303ee236404e8931008e164c41c82cb105620d45b089cd136e0014545409d813a165c48b8a9d07b2253a04ec69510de241454782c9105623644e684eb01cd024e6a2805d118a21bc4828093126e027449c824111b21a8c1c287870d02224c1288929121e00fa04ec093126e1ae4318805d118a1a544378905068a090446c809d0dfe182409e80e703be22e204ec3450d720a74429884d12f21ed44c8838b198229fc5bf896b00fe08e410887588127017446286d508ba24e419a8cd109c613741e785a30df20be429f8aa3003a114401a406b9536197a032c06b00ca017446288ed053a1a5404989310b1614c435781cb106a20b44db8a8b10f2007c0cc88b901b22dd4456805d118a23b414e869510de2414065809d0eae1ac435c894d126d0366498889300ba231447686950d5e20d44db887911720a1c31888ab121e0ffa049c8ad01262e444498d450f320dc426f876c81272e4454d88931a8a124c228817502da24b2035c05d118a23b404987bd12c201aa049c06511da1a54049896d12c2210441686af0b0e16442c5891712620364131811904d622e42f983fe81b30b4c1c5839308a20d140ae80d90a5a24e42828a9a823323b41a181150c6201741c2886f120a098c06c838d06821d641068337176224dc5128beb09b21dca06cc15d02d211443cc852d0a5e12bc1b8409380ba2314035cb01132d019602e88c511da0a7434a886f120a24d42c789e7039620ac41a883316c220144e68979136e1d7c55f8a8b1272007c03289370d82024c498806b016e0d0c08c8d8701b1046600f838b071a09a408b874912360bca06cc69510de241419e833f0682236421786a706b2061c389406b926e01ac360805d118a2a2c0c988ad1992334427484e1129209b465e8829067a236429d85e90d4e157c38985ab0c12111c48b4093926a23b402e88c50d2a279c41589cd157e24e40328937106a26dc5458979033a22e404986c11b0e0b8a049c05d118a23b434a893513ce20d44db8a8b033a22e441589cd157e24e403289370d82163c437890511520b8a035c6c1145a171c2fe88b9197a260c35388d880cb017446288ed053a24d42c781cb0d2a279c41a89b71516007c416899112f220ac5b0886f120a1ae44ec8a2512d62bbc5bf841908360d04032827107321094252877d19610196476886f126a163c02e88c5053a1a5448289e7105a26444b58a250832106c1a08119106a25e44158b610d722dfc5ea81cb136e2a2c00f8a27112635140b5850b0dca12946a3405d90de241402e88b900ca24d4035858f0d26024c47c8b2d01b224dc08fc6af106a25e4170838a81b3224c02080b1036a29646a280d9115a047c2e38b750dda16ac6a783ce823f) (ReplayFast.packedGroup 6 0x6f41024285850a0812143c287040906b60d68204854b0ca410242a3863a0812137c32f0409099e1918204848b1b1c182422b901a1aba10dc9650d5d0806582820483f3291c10241f3816227c20e2c1f9040905061158204824b1f2c3c183d7038a15ca091c6bb16e50406092820481ff11442d3866281fb017446240eb87b227b206cc987139a320437f81c10b09025e18a858c80db013c24a889280a309b42c98a26809f06040268acb1142014402782f480a31a94152404f867a224c036889d00a208140c080d9012e0c9c443826d07161efc4e3804d1596228424488950a021c4407586ed0dc2240c02740eb809a2284280818101b2025c1938acb0dd616e409140978302013456588a10dde1bc437088930b72025c388850111e1025e3528a1a80a306040268acb1142036408083310bda1b84378404d830203644698887064e05b40c080d911a6221c19382b7113201b444e88830ab20cf404b84c309c6139c370889110fa224c4d786ef0b5e081413385b90b762214026819304020b3c24b867f0d160acc478888d01d6290c1ea875b1439013635f869110aa222407e87fb10061ffc02689cd0f2a0f0c02886ff043618f420e40fd892e223461285a50e7a23c204bc8d3110e060406c83270ab20cf415b889900da22742c9869110aa222455384810dea0b5c34286b1112222142e38bbf05a20b3c2058d37084e0a8c1028d57034a224c43e8097092e223402685c9184a155c2a885a5078a19c429a83b116da07cc07e84c9112a1ed427b84ac809b0a8c3fd880316c227343ca82f70282091402680ff0c1609bc10d42d78326060406c8887064e2a9c34282ce8403060406c8887064e064c16b41818e3e1cb4450816791a6221a06cc0d91101051e1ff843281b3051c06c806d113a059c37688b10dea02c45658885065a226443e859303022a3a0b3c16701b20cb443e83150402221217ac6fb054b23c444942018d2a01b444e81810d5e279c2cb8593111a22642fd85e919f6224c47884fb08c22d9a0c0c29d106a26dc58082c682cf051c036889d056e1bc43d18899159622444428593151e180441a82010409051e06c806d113a138c27386e1112221f444989af160208140b385c70bd216e444c8593033a15740a38a8f110a23c44f288a082cf139c43e84e3112203643708b01112601b444e88b1110a051e14e82c70f3625844168489112a2ca434a851d11422a3c35f89e70b0e14fc4fa86a90d56220a06cc06d113a215444388d311422b2c06c814709ce21f44498b0111e21a9428087110c4a16e42c781670dde113c152414781b2221c4698acb11421bb430785c70bda22641028b1511262a2419a88f081b3221c4698acb0dc21bb437886e1110e234c56588a100da227434a812309fa33ec2fd860108462264102852f0b2609b406c4123910e234c45085290a4a02442118cfb066e19f426081470246060215bc4750ab61b8211cc4510b421452036c729027e22844698887047201b44408901040a244444c819d056e0c54442869510f21e6c3d089cd12fa3444469888705221afc22885ad087219842e386090f4e14540f8852b0d3e220a15bc72904721bd42fa88910de101b6553832700d908e637085e5027e228446988870e520a443cc8d10827f04fc11c86e1112613bc3d7889508a20ada11cc6c10e521bc439482f50bea179467d84fd0a4a17d42f28cfb09fa1ca431884570ca21c5c5248239110d0bd63948a2c827f1ca417a813f0bca28b209fc2f5090e04fc44944878e52140427e8505112a33ec2fa84870caa1e64248888c890f113403542f591261b8427788950b5a0ade243888c8473227444984950bca17d467d86eb11a6228427e813f892e18cc44640f385460cfc35c813f071a32ec03f82b701e60bd45bf82390eb103ce34b87b316c21eac41d80f28dcb06d467e408b83a6169404546e189ba1b82078c5f101e11b862718cfa851b0a3410242ed8e46140417646d38b421cf20ddc1bb04091b3e0df859d15811b0e681837716751ade2f286b58bea12e2149c82b139a1acc309834d0ee1053e14984570cb9045e08b814e8d43163c3488c87151e23cc2ea85cb105620d4416834d069e27344bc89910ff22aa457884a30a150a9615282048be717cc102431190e21a32145c28b06220e9234fc4f506a61c1a34ec5d71731144e2898204835306a41024679802e003400a83b48cd31e7c545463f8932226231dc99b040915062a083b88c6b33b444a41b18362081223ec38b04d62fbc3a7843d17d61cec655847c8c67114439185248c4f20b44c8883512f220ac4e6869706961acc334898f153e2bc41c68b1b0bbe128c3b945f78bee220230ec8c90b2a23022fbc49911890a26144820483d32d3410241118222074c0f445c189322202276c3110409134667c84ed0f7505a6268816913a516ce22885a116d90c064e683008b5f171c2e986ef06570cac102458d9a8a05b22c1c0bb176915b62ee896a8ad3092c6aa4247848e07120f9c6bf05ee07cc07e45658162139c669418b82ea062a134c45104d1157641a882d136e1ff460f455b8d8631522a9c451040d147628086fb16f62922039c30f00e5142641e82ee84eb04743598a8f0cd220d441685cd0bb626dc4c882c515e209d42a48995080913c64fb85d10b2620b44b487fd17c9))) (q (ReplayFast.packedGroup 6 0x55626f815483230c3c3a0417186720a0c562814081b319f434386bf01b105be14d84cb132d05a65478ce5105901be14c815680d7164c03740638a6e347a026c063027a01345ba806b09ba1ca4228839d00c604f409d804c81b723144bd88d8817b24b406d88d8817702f405d88c4827f13fc4de413b8932253a035c6b700d503fe0e6819080d703fc394806b0972113409d85a30cc504ee03584b911a21ca413f844d087e0772035c06b027e018c09e80ff027605bc0b8413f81fe1ca448885ef0a72166c27188d1027600d207fc06300d61ca40d989110bde139c4688a91048605a41be813f07e603fc0c98263190a013a0b4c063027a05a447c424383661ca448887cd11a106ce0d9872900ba086624c804e836706cc031813d00d61ca412185e500f2092c37a84e71522086412185e50e521d740d9424b8e521d74031813d00f21ca40b78005118a0c8445289aa848706cc22880630e5212e42fa85ad04a508660b788f9118a007405d89aa8367018c09e806b02e201ac031813d09d22c920b8c8f916ea00720b7c13d02d31264026407991fa13a4498406b80c604f439480790bca01aa09dc729027504fe2f284010a7606ca09dc4510b422a8a03cc6b50e52018c09e806b85221e645ba804c80cb335c24b882880c7019403184e30e3901962fa806380c60194035863309ba0f3c00b800d002a12241da86a50fcd01ae28084fd07da1224414406596ea013a031c61b0e52018c38b80650eee2922032c61b0e521b042f280630e2e1bbc388867b0b8a0bf40028499027d001600288f880c7179430d87290a0a01ac2f285170e39006e013813d0d2a2154444889f00362274478849706ae019424a85010e0e1abc3de87230c6611442c3852d02ba0e4c1c68263067a1dcc3b0401b913e175c136888910aa01943de881b07160e4c09d83fb108e26dc3ca837f01720b6c3aa806302d205bc1fe82430496006c222864680c70fec42389b706fe222442a80b905b61f6c3bc88410ea21e5413680650f7a0e2c1c9813b1036175c031817107fa135c58082430cda11c410c841707c5018e1fd8847136e0dfc444885501720b6c409879504da01943de839310360d5c2eb802700c6317403c82190b6e185a1fdc26d10aa222403287bd07160e4c09d881b06ae175c0138bd50dba0f2c1548941097e0fec266877b102e05c40318c5d0c2f240c30b406592c201921dac3b7076a12245c687e68f3f22f464788fe8f3b30bc09589308f1709dc0d781408f0f0ca44144785835e17e223ec8cf11b2000c471442f88a210ba077c7a9130e26443dd80ef071a2b4c0af847c8143028409e4781818e2ed2139c569028a09ca152c2a5152119d60c981b104da3212336c6750cda2a0c16342ef84720bba0bec17d15211b8627186e08eef05fc48e42758d220a74545896b0a9609d23b9c6a519c51d06397874108a91dc61588cd88edb2a1435986ff131e128c2e1476b82c21d6208fc6930b1e09b408f47438e86051e0b183fc822f17cc51d410b822e1afc1a2809c808b042c41b8277008a01d2088c14702211d76143879885d31a9c174475b836a29b41e983b481f7101c23380fa8e9f069c0e681e68e0b11343824093927a024a20ec41d05462f8425c4749870a0a6c42d8b3511151d06505817f13390c06180883a8e6b227c399c499126d1c1e4468499122d183e2c586af105a1ff4298854f0dba25a420984aa87e716a41f9431f8bf6138c51641eb8b16164c29182f8824f0abc0f5860f024e041423a831e8e030ab4441463f92a62362102c63f1261029634380a51a120eda0f9c1f304091b0e361820485170a2c10244e19af20812106c20d09c115962b28204843f087c10246658cca081237ccca1040904d609a8204811b083404646ed93020812375c90f040910de21b82048dc33224102412d825a0812291c523040904a60948204846708cc10246bb8f02081234fc20d165909de13b82048d172c841024671924208122b0c5610409011602282048c1f2a04102460b94b6081213dc27b0409181e54a82048c0b28fc102460195ca081204dc09b040917fe42482048bfb1e2c102403f841a00fa10bc217040917e661e82048bdb249c10245eb8fc208122f3c945040910b6216820483d707ac10245c998d208122a6c20d0a9914ce2998204877f0efc10245af99ea08122c6ca5f040916166a682048ae7354410245599ab60812114c2290409155e6bf82048a7f3274102453590d60812086c20d021914765e5820484ab083412a4515972e081227bcb95040913be41882048993229c102427984f20812256c90d0409124646e8204818303041024487841a1d7223aca93040910ce5aa8204883b2d5c102440b958e08121ffcaff04090ec652e820486772084102433993e6081202ac0550409089611282048447088c10242218442081202fc20d00bd07fe0ff8204866f083430243358bda0812198c5eb04090cbe106860680b3016410241fd83fa0812141c28304090a5e106829684130834104422f845e0812118c2310409016e02d820480af015c10243298bfe0812191c601040908b61168204846b08d4102431f92b2081218ec20d06710c5e106833a85ef179c10242f58bf2081216bc5fd04090b4618f8204856f0c5c10241af835e08120d1c1a3040906e60dc8204837b) (q (ReplayFast.packedGroup 6 0x13206ec6f70b5e0efc0d88573030e2342004c93701ee0024498859305f2032e6a2804c801303dc2c38937013a23b436386f7070a002416b85ef0bf617a417c88290b1e165c29c8917036e03ac438892d023a123c46880cb118a0c6c0da810d08820b5406887f317c2072455283810cfa04fa065c6f7013a23b449b86c7001217bc2f485fb105203dc17c858f0b2e245c29c81b710e2047446c834b0b0e03ac49684a105ae171c348890510de0b042498a9f150e1eec3de87c1033606544c389cd0f2225843af88590246036c32380dd0fa2032c308873f0f1a176208ec53901ce24f431684bd04b20dbc1864009926e03dc2c3809d11da1b1c00488c5017a013417c858f0b2e226c2c68a051482245c0c982a7057a2a1c46c82db01ce24f4239804f090e2c4c33a80af15220c841854009926e027447688191a8a002207bcd45126e027447686c70d22013417c811d118a1abc41a882d106626dc3fe875f0c9619242e386090c1a051c49889b305a203dc46886f282a30b44363824506160cf40a887cf04ee2a442e481071569051e44d80e70326258c46c411d926e013417c809d11da047406fc93b126100260da805d11a2138c37380df0a7633842af800918f1049e0da83bf0cca14cc468411d86361b1c34886af10661d7c32585c70ba61bcc0d686f911a2139c29940f783fe0f8206fc2af0636234426e84e70f26080c3f981bf01bd027604e80bd893a234a04ec937013a0e1417881810009027649b804d070a0bc40028a23068a1afc348890510de02f449880470b260c241c486af02d620ac41a809d130e2d844e68979118a2c4426a85590f061af423e40bd870a0bc40028a23068a02f4429897914f60e2c548826d0ac902f6026838505e2001451183450d7e1a4437f8abf0c1216342cf853901ce09b423e838b0f76261c355845f0d5202f2071c0e31262234c00888c5070a001437b86d50e6218c447683450d22241443780f311b207ac3578389106a0a4c0b5816112f21d641c540e38daa234c1c2800511da1afc22586db0dee1cc4318850f068a1a44482886f0a8a1db4429884f12f226dc4e38b1f07160e34357826300fe03d45ba85870eb2265c2288237118a19743b1863a817f0e142e3844b12d500be17c80fd0e4604f4348804d126e1acc01785c70c9e195c2f986eb1262007436c8841138e1abc5ba813b0b1613ec48c402f918a0adc15782f901fa1c8c09e8973118a0adc17c80fd0e4604f434880bf0d5e2dd409d858708a20a1c0d6865d046a08b40ff8ab10a2600bc2d940bf85f2231407b8a9101fa1c8c09e883512f22b4c1a588d916ea0be4026893701fa1c8c09e86b3118a0ab4416899108a202fc00e80e30db503de15b813509be139409384b881c70adc41a8979098604d4548816515a60e4c19e82630b5a06b429184330cba2ac411640bf856e1a44359882d132220ac4e6890505f215142d38a6d0376157c2f386db09ee083c340876d079a20a419e8a76816b2414437838511da0014085807d8e4604f201dc3f507f21782012c1470eb1004600884991209004634a849d09262dd400885c70bba176c2e885cd05f2114401286af0b0e162c01d884710a6038c143813d0d660854578807d069e128c38c407d88a210bc32e8b87027900ee34a80250d5e162c2c38499093a2dd400885d105f221bc17e84510b9a176c2ee85c712f226dc4c48993059a2a2c44b8405016603d454884a10726098c32e86190c4212e40c584e503e9009624c8695093a127c5ba80110ba20be443782fd0b9a176c4158835105a27344bc89b70ffa26444c48993059a0b1420a8a79102612ac20280f50b1602d425183930dfa098c217813c8023127424f849900220be44378354802300ec24980110d621acc35c813d05da0634477833d06e607dc46d4011893200ec249849f16ea21bc31886d9108e25e44db8989132600940718813027a01f411f861507f2004203ec6d9108e26dc0128989132621043ff875312f220ec4e6884500761a5437f86fd069a004425480bf00f9038e36a842f007e0a1a012c6950ce619ac162854712d100464bc87b9071a0cf44db898900761a5424c8025058a00440cc8747075e01f409e80e30d6212ac07b8841138e20e417c849d031903de34a84cf0dba063420984f105f1038e5d286d880fb1a5435989b1023900964bc87b90726098c1c689b713121d4c40987ef00761a5424c866f00d61b644b482f9107621044228595139a1ffc24e8b75085e04f41a786df09f201f403d86fd0c2a0fdc01240bf9026262434a849907ea0fe405a86ff069a0d3c36f87b9072601f403d802581c6067c05f80210049038e14d829f0f8e038c2aa82c301ed02d611f861480771a542c58531195e1abc337882b106a20b40e58805136e264405a803b1326183a17ec6950a961abc41a89b7131220b44c8882b139a20142a485cd0bb6171c5ba84510c6206640cf819d0932124c48282870b5a1d7432e87230c1204f43598293026e1bfc57886fd069e2adc251856f0e3107d6476812d854604b20d0c1a103ea1e243be42ef8a0204f216dc92d11b20f6454e42998d721eec41d838d07161b6c4b58807098a0e62129c26705060502125c1fd061504ce0998a9084871cbc3c741dd8e5e0bba00cc019103e251a075c6a901d506ce06384d718fd) (ReplayFast.packedGroup 6 0xd3c01d843d0eb22a443fb849302ca0e4c5ba87bb0f7a11444e689910cba2fac3048c9680a321bc482800911a600cc2d486b30d22016c19e8345069e1b7c476843d02c61e6c4b689cd10822a1436d85c70e76128c5ba813b17d61bf42288a910c1219740a7805080b700cc00488d3120a21bc03087bd00b6150a030c86f120a002446980330b521a441c6838b15a605843a18263136e08542288b7480b7173c2ef86b30f761ef44e689611322263c0b186db09461012023c2f90066002446985450d661a44482886f02d6011c1c687ed0f761ef44e6896113221bfc4c786db0b62128c20c876d02c61012023c8d9067a0d1447680471522016c2f981b1050e00ea02dca910012234c0b58077120a16a4359869104d60e4c3dd87bd16ea04ec4e6899108a22a1436d87450b8e128c37e86090cba014613f8a9b01d2062c082850302b5011e00488d302d601dc437890500660b0437b81150176124c5ba82db08a2011c13583930e961ef40cd819512c2264463f8989150a2fac5f784190fa1011e2d485f303620a1c216865d104e08bc0ff8ab0804b0be443789050012234c01982c10a8a1acc34886af12d2011c4158835105a02d408585c711b220144bc89b70eea26444c486db004a01840b583930712098c135807b067a06c401d8a9101762fac0e5811b093e124c5ba85c3053e040c16d81250edd00ee15a841d0546102a012c6910d6625a4357882d13221b6c20c8835136e01441a786df084a00940b187e91016289c01d816509b5014635986910d5e20b44c886db106a26dc4bc882b139a0e243b68ad302c21d0a020c38500121b5437b80fd0e6218c4287802f01c500ce1c280090daa1bdc07e87310c62231446985450d661a44482886f0b5206d402086af12d220d42e3897914da157c2b38a210d12011c46c881d170600cc54880d103c22b4a023c6b30d221abc41689910db620ac4e6834b0c4e1db2020c8c5070a002436a86f701fa1cc42d48b6b036a143c469804111b20d2c0238591122e1144107882900a2171c53683d30ace288463d87f308a204ec27d89a308f603941f38a9b03ce209432e40518012234c35986d90fda20ec0ae8165139a2a4434d84df0a4d011e1c286d50dee1cc429c8a3b0c9e2dd4369813a808323140da838500121b5437b80fd0e62010451d864f01cd0106462838500121b5437b80fd0e6216a45b581b50a1e164448b8af9041e01c4034882909fe010449686ad08c203a423f40418926234a011c6b30d220d2c011884710a62a1436d86ff131e10643b685b10946010428880ef0a150106359869106961bfc14d883f068e15ac1f74023869625e44db87ad153e0e344bd8ad110b220fc03f8099003e04e411d81830261002646980090046231449b80bd009a0be434880411262164c41c819d0ba6011602880f50ab90106020834b11b20cf40048937017a01341c2869f05f2027447686c70d221bdc022858f0c1a240c513883302ca1d7c5488cd10c8a0c8457e4045856a1b1c49e82e5153a2c4c23c80ab01f6047423340418012008c4628937017a013417c8949008e1efc49889c7120600b62498b75026e0b6a011c937013a23b406f8937005a02f40268009008e0be2004c937017a013417c8009013a23b4348886f00822a44022805b118a00b42ac81ad0df2234c46c81270a6605944988829133e164c65984a1010618f4320882b105a261c4e687fd0dfe048c337866b05ba0b7c2a8854f01ae060c01183bd078d016e0208a91013a23b449b82d1017a1b1c1c2805b1262330c0d880dd11a20a142f688270465016e1608937017a013417c80090d22241443785450b2600740b280bb144e020c0c04045813a23b449b82d1017a1b1c3704041813a23b449b82d1017a013417c86c70d22139c2b28cc3026a164c46286af106a26dc083804100b618042fc82770316071a020c09d11da24dc16880bd009a0be42738135118a026c34886c71986164c357883512f201040228229120a21bc27784b9066a0542022c09d11da32345f04041817a24dc348804d05f2027447682d10d8e139c66185930d5e20d44bc8135118a026c11482b5057a161437988d9156a0cd41a5805910520e440ae8c7280630c8c625402d926e0274476831b0d8e0cf41a5803111b1002649b8385001203ac00e810d001203ac00e849d001203ac00e809d11da010446286f9086e287c49b855911b2098c0d6857305a224c4363804d05f21b844688593196620a440c88330b8e1d7c321860d092624b435484fb08c2272460c84c101a203e401684850f0a15d42bb80448083010400480eb003a24c449b86f7120a21bc1c282c1030e288c138809b152202ec0c0409b926e027447680eb003a24c441c8835136e04fc083886f120a098c0a3827105a21804414809b0166060641c8835136e25e426a898901c20b32083c2d1003a1b1c0c981a3035e2ad415e81811522041c18581c50446062c0974181858202ec166414785a21b1c19a86f2827f0b04075801d04c60274476818d126d010600480eb003a24c4131809d11da24dc02080fd027e03dc17c8839106a26dc0a38181031b2344668857301762f620c0c009126e04fc04e88ed05a21e8a0a3c00901d625fa09fc0eb003a24dc1c2810d8d3e03de24e804c81d7098c49b809d11da0e1406e869f017a)))) (q (q (ReplayFast.packedGroup 6 0x2409e8005005a23641b982b5083900b600f8937005200140118011001204f4482886f05b200b40d8802f05f2163c4818349001e0b2454880b3067a0a8c1148d030fe601642fc823303160554096402f836216a439185f3050e10b43ae827b0e0a0f44005802b03ae079a016c02f003f00a4004813d000a1b3401186930022241443783850e3e013401685af05f2236434f858f09a2003c5138963003e06540198a91064224ca019c0b705e500c61518a90805b0dcc35386cd0e3e0c7c58486fb0e2a16fc4114029800a008c004813d120a21bc46280fd0e461c7c17c8937023e07e2002c02300221514004813d120a21bc1c288ed000a1c8c38f82f9126e00a446288ed0d72008c17c858f0d2624144378caf0d5e172c2ea8835105a25e44c8802d15222fac3ea8d870686054a016c8ed00460be42c7886f120a047c20788d904de17aa014c6b90b1e1a4c14e844f023e240c657882b106a20b42e585d516c225e44db899108362dfc5458a250682007c3fc850b094a129c3ab82fb0a6e0682011c0230022002409e8b9100522314018802d006500ee18c8a90806714e435182af0d1a16740dd853f056e00ec05284bd049500b6004813d0022008c5c88029118a03f4018802d0a721a8c157868d0b3a1814599831b006602bc61a830b0e1a15f412a85e90afd00c601480fd118a2e440088031126e06d444d88750dd100ce29c86cf0b3a1a8c1ec825111d61fcc41484610ee100c601882f911da00a40088539172223143678023120a21bc019883b1082261c4e3818911b2275c1ad892d08c627ec0ea87f280671ae436c89d90b8e144a018c02901fa2e440088539001204f430f86d312961c8a014c009027a0e14014892d00620be40198005091e1c8a019c03105f200445c8859d004614e4004813d0d4600cc2f98117007629040d4898b054d00ce004813d002200c417c8b910a7213cc01186a3006620a44c58539036e10343f9403b807606f40d487f30bfe28cc30388288077167451885e70f0d00c60088b910b3a008c29c8009027a1a8c0db803b008220a40188aa50fe61194188803e808300445c8859d006606c42f3403397220044004813d005224b40178033011900ee0088b91001204f45998a33005a0ca2018c009027a1a8c008803114a62e4429c81b70b3a20bc3188029125a008c1c2803b10e21a3425b846509621f7c3f985630c160f9c1f2874f052e023c24785268077002409e86a3002200c45298625172214e40db859d105e00a4496838511da001401f87df0fe6226c2b183e70e9e00ec46c8c1b16be0824110403b801204f4482886f007500fe1c2800511da00a44968023002214e4004813d0d46241443784650d1a0ae401d88d88063002409e86251722004429c81b7005224b401186a3120a21bc1c28579039a074c3f988d9006220a4232868d057a23b4002803b848224dc019c48f0e3d00c62ce853914660f2421181db0ac500a60088b910b3a008c29c8009027a1a8c1c283d90e7a23ac0db818f0fe600a434682bd015200143858a6080470044004813d070a02c436486cd0d960014414870900461cdc428859b0be20b4c520841f03b21972011c009027a0e1436680050e12004405889370d921b2c41488ed0e46008c48b8a330b8e0ca44b5869f108e25e465d829480470e14004813d0d9a001439182f90e120044058893711da24144378597081e0a52008c01100460be4004813d11263514026803e80470044011802f801204f4016c03f1125008e0118892804b164c34a89db0d5d008e0088931001204f401184eb01f9008e2e985930d2a06740228838803b0b3465f82c48023224c4988011126e03dc49b8009027a241443782f9003a0b4424e871f01fa20e441a8023067a298c3e78a9119a200c429a817b00aa31cc4144023801204f438f86c10df604ea00ec937001204f41c284eb000900464988009027a241443783850daa004407e801d05f2228c39b8593004623b435c896b081e01ac4ee884111b21a3c3338b7502761ffc2a783d90a0220541dd847b0d062a34074804907d5008e36a801101fa0e1439b82f9118a002409e82af0d9a0adc0118305005a2f8401284ee805b0be400888c5001204f4482886f152224fc46c82b70d9a0abc18387651542028c1af82aa804b139409a40238022231415b8009027a24144378a6306e60dd41bb88d9127e2a4409a8437045205ec02a84df09ca1b0c277878b0fe50076498801101fa002409e849d0e4500261c286f700121b540118931003a004407e850f0e6218c4012802f008202fc4764025870a002436a86f700460074498801101fa1cc4287869114522cfc3e4883b0b0e16544e6891708a204ec3548b6d07b2063c1f8802b0fe6118c4e8847b11b213d45cf4023804a008c00488d300661acc34883090059009643789050012234c01186b306961274350849305b62dd2011c02511a6127401140258012234c01986b3069a04dc2498b7511b20b6c3098853109a25e44c8838b15a62a1413182651522171c07181b109222b3c19d402385f221bc482800911a600cc2a28025004623640238051007601843de805a80c31acc34889910db61db4429897900b70e343b5838a80770be443789050012234c0198545004a008c46c804700a20a1c0d885f301c616a43598691067a) (q (ReplayFast.packedGroup 6 0x3160e283048127118c0db83b680f30ad40e78411189d019624e81668033127444f4017800214b432f84af023602f2000c04d0c62000400b804b0032019402d88fe80cb0194026804b0341019622880170e5e081a025c0010b8e130c35986d71082271c5478017085601e439785530856000400b85c709861acc36b8841138e2a3c03c8385009a2704318804b00ca178c17b80c50c3a1e74049874880f3016424b848900f223d466b85e300b501e62c38451002a016c03c88f711f6162c4df40158bc6005200bc001002e1cbc037c01300b1005e0d18135095e00042e3804d002e03f402c893711262c04542813b108e2dec4db897b058e01bc46c40178002009c02680130932227c095818b110100060268155035212bc25980170002052c39a401780fa05540d181a9095e013400584510f3e005c29641a982aa194c32681a308a201f43b041618d0602ac05481a882ab03ac0d1845100fa1984228807d02aa040c0f7810681d716b40d1401792ba03ac0b04015933219e400b801507660fa20d4c67905de029423d41a38e0e2dd4687418985de029408b41618e5e14640c4895c8097058400585c70986068c02580c516a1068e02681a196ea227a025c72f052216a40da82130782012a0b0c5a302c1062e005818c830302bc08541618e5e002c215804d052206340cd866113821484203851503420cbc0c081ec8297194432985b90c9e193421585c709861b74423897911e206a4052815d19fe0432005c04d0c9e0174005801301ae10ac2dc8653097212cc25786510c9a125c47881a90e0e0294086814b03420e1a08ac115059d004e24c8166801716e4026842b02c20cbc0d5800b0b7201342158161065e194c25c81350026068c0df811f041a00ac109400b8b7201342158161065e12e409a80130346002c0c5401380260644026842b0c9e16e425c84af00ba1824261818b093223c444f888518562bc41808882835709745a2418b8b7201342158161065e194c0c580d7017e075c5a241a381a206ac201416182c2068c1338006834717cc0d141a9892e14b4257876119ad068e026864f0b8e130c02e8205164e1cd402d8695017e1b742c5896682c317cc32985b90c9e1934160842b009a18c40d081a304ba040425c84b500ba18fc59387350932016c42a8889017e125c07981d70e0e22146b382b102c1068e0d081e48203257408041a1836a0cbc0d6419b82fa04941d4419581de03ac03a418d8b5a114439789e083030834015804a814301f40c180a1015e0602025c66103da115c025418b8e5e03741d384290a32062606b8106830f2bac1b2839508ae047c3304183815e1a0405580a9030319e42bd417b8b42248a0bcc2ef0a5105d602a812e81ab13d406a8a60827f198c295813f08e905ce05b816b01da0c12046c03103fa0234084830a82d7027c05b811882cb0b3416280c9053e1f4204ac04908a6015404a416388a602520b0c09f06160c1c12b843501ea01d413b86d082b7040c03a415595362fc20a9c2f70dd9054641a882d136e264413a4115822a0c720a7c115062d034608a80d080bf045402f410f822a043a097c12f1521051e1378a90827f05d4548413d82f62a4209cc4e7152104de2728a90826b137c548413182e62a4202ac0551521033e0678a90825b05e4548412986262a42093c32d152104961928a90819b0334548410982122a42082c105152104860908a9082471bdc1c1411f8dee18ba08ec6f70c59046e37b850c82331c6c09e41178e2204f2086c7150279042e389813c820f1c5c09e41038a0a04f207dc727027903e6312813c81ef0dd409e40f586ee04f2077c36d027903ae1b5813c81d30de409e40e786f604f2072c5070279038e314813c81bf0d8c09e40dd86d204f206bc6230279030e30d813c817f187c09e40bd8e1e04f205bc373027902d6392813c81671c8409e40af8d4604f2055c6cb027902a6364813c814b1a9409e40a38d4e04f204fc6cd0279027631c811881370a6c5974099895a0162047c1ad04a5023615d86ba810714e4367407f852210e203dc59b06a101c62d48b6a80d328240944061850e17f2014c4dd005100662a2801880b713a40004027804e000202cc00111f1015e02388fe80a316ac3724047809a0be2022c8fb12e2231a008c29b006e1a5419f86b900221eec14c838d16fe04e43d987ab05bd004635c833f05361a544c38b6100220b7c04f8a6880832b444b688410f362d844c3829b0d2a0cfc35c866914d225ac16f84a70baa1b8a008c01115721ce201fc18b152100e627e813c806f1264000403380021264002804e805f1c7c09e402d818602dc3e840298e5a1b145534023806e00e40ef8860803f0bfc3c54011867e0b72004ca630279001624a80019a8a0044004813d000a1b3401688d90d4e0dcc00085a90e462d4c1748715153613f438288288003002409e8005005a236415a86a7003e24dc3668023120a21bc17c811f0002100401481cf0c56310c130821f0a02147c282851b00ea015c04a804910ed00a6002802d11b20024155813c800300a400f89370046240c416899117aa20d44db8979105620144378905023e163c0168693005e2a446568beb0faa10142468783006600040618247058e19bc33988930db215bc2b487c50c6e0e4a019c90510de21b445281ca805f) (ReplayFast.packedGroup 6 0x28a442389b70f020162010c5f7003a032c17c8205033a005c56a8847136e2b4424d849d0e0621ec06e8064803b17dc0538021040a005c17c8a29108e26dc38189a70e9200740f88b74803b215400e4021840a005c5148847136e06740b38aaf00b1007610285dd033a005c51488410ffe242c42389b70f4a0b34010846f003903760f8888c81970be40658018814f0be46a2817b009a1cca04bc097053a23b2051c0a501560394086408f81ba028c141809f09da26e415a82cb155a0e7c0a481730976029c087408982420c0a043c6b90d2a01aa034c1ad0506099c34583a901be065403480870112023c2de817080db127403640e78262041205ac0bf052202d2033cb0101b501165a48058802f351400b403b811a0ffc066811a802f081401d80fb002e2b2c02682f901ce0c9c195831516b201144ae839701da256c2fb40458076005c074820501ce0c9c09380bb062a2d64195804d05f22b2c07d838500ce02441d38ad904fa040c083810d015e29341ac8045091203f2033c0fb032a019c09d40e9809e005a073c0fb01d2065407340ed81c60602073cacb01f60e8c08581070a321bc2069cad902060432062c0fb01da068407c40bd82ea034c09940b78332081200bc0170e690246052818a80e70a0c05b406785de039a00bc017007603ec03382f9052210a406b80f7018a041a033c0170076081403386950231019e2c980fb00e6019c1418288802f005c01d819502fe03ec48e8017007606540bf80dd01be03ec10282f90b26174405e80a50122050c29684c308861b74421875f0c8618240b08116817b0be409e820480cf08442fb4017807606540bf80ef15b2037406f820501f60bbc08980bd002e03a40a785dd0b2603d408a876900cd045635c8c0e81eb286c02e40bd822600ec0ca80fb01d202f401c82ef01de037406f833d040a099c08a813d05f2115c07a828d02a60fb42da87f4822b00ec06e80df040a045417c813d967a04660e98b58822b03bc0ca80fb08ae0a340a98cfa82270bbc09d803b032a03ec0778ad905de05fc1028113002f0be422b8016822703a41528ad90336164c108888082170e8c1d0817708b103b607d809f025205ac086867f01d903e60be8129074903de06b818c81eb115c01c80bd051a054c46b40e796f62dd2062c2ef10ed02de0be82a50749027605780a901f2042a045c11303f608d201dc0590932013c01d4077807214aa01dc18500b2126410280c5003605ec44084970e0e072405282ef01ee1a541568c2b016e039c0d2807515f201dc229808b00920be401d80f5013900ee13685310b160ab424c869502f6125c2ee8855111200fc01d8527110a130c2b686b906e21e5c42087eb07860f142348449032e19dc49587da81ef12640bd85dd110603dc17c807d08a2012c296852504c6057426189d281ef1a5c23540f5813e045204ec4d7040a14c42ee826d0b12250c3cb883b108e2104421880512f21ffc3af854f119a0f0c304809d02320f5419e8571071e0eb40af87d8818b016424c81c905de05ec06282f9050e01f4070c04b169103160c28059093208140e480c50d2a05ec31880e1035a0ab407380b704ee01d407a8147007e01543b282350282033c06681fb0b7a202467d808d026e044c0ba40f5893205ec34a85d10b26135c36e8b4910762104024808b100a1ffc0f185310a9e07041dd857107aa0faa070c49910aa038444040c580b212640bd885511120bbc05288830d2e031417c80f300fa221404f80f50312043403b8609017e0cf42c585310d5e20ac4168805132215bc0e180f70712057c21840f7827a03dc5a440c58932220c34b8855111205ec2c9819f127e103c4408b49018a2212025c45100961e620e4c63509120162062c0c5027a0a1404a40e18b2617443578835136e02e441687fd1ada2f7410d896901c2134c255419f8ba2164c4fb882d0ffa35b44c88835136e20ac4c3802301722f7403583cb01c212aa073c0e710c902de05180b680130bbc052809f0886114c3218609001204620ccc59305f103d617780a5013e062407a810c805b1a5401640b7839e02da062c2af018906165938058805b1abc0e4882d030a26440cc819f17d6305c3e8802d0542072a0e9c6b900d5072626c85db043505ee027889e8237033c55a40f780fa1144296852f020600e409b80010972030c37640c5828e0312046c09f0119031606280f700e903d612f80f500e902d605a85a102f631dc08d407986ba13b4264807912b9012e0258524838f028c07d817d01ba0e9c1488ad9020604340838685015227ac55040418522168c020416b82fa037c09482e2808303ec0b54011867e00dc35c829d008211b400885d50192265c62f88e10f36131c5b086e2837f04341d2810304f106f62dd85b90e79023615d808c825f04240ba812f1416089418141bb87b21aa42d285810af607442dc811c835f0bbc19941ab8522066a00bc0170a5d03b604f8107060a043407680ae818b0abc06241a982461694223416b817e198463b845702350416096807481d305fc5db40b781d20b9a01dc03b013e02dc0b583050a9a0b9a07bc09f01ea0412062c09f01ee0312082c031020a0c1a08dc0af017e06540c1811a8343040c56c418b85de04320aac539015e0b4c19b80f90152052e2bd818907b5046e05f80b50215))) (q (q (ReplayFast.packedGroup 6 0x273409840c182a635140a0409592ba03aa046c195013900fe01f8149017e01f40788182807f02bc0a480bf00fa052a008c1a31a8a030401f8095011a016431f8735029a016424c888711122154442801101e5023604a8059011a053624c801b110d023602c808d11e202d6057814905de0f6400b847a812b170402c403f9a8a0304071803f02a60e1407d80b50e6a00b417c80730bee04a404a88d8825304ac0bc88f0812b0524476889313b204ec41d8987035d01ce07d828300e602540ca40c180de1a546a2817d018217dc094863e8183030431f412982a604a417c81418e5e114403f8001029904a60a980e90e6a1acc10085d7093223c436c888500ca20ea074c149126e23b444986b306a6124c49686a907b22692060cd450d2a030409480e90282053e0b888f08283054c39780010a1103a66a280c100fe0be439a86b30bee0a6c07441318292116a094c153029224dc46286b30252171c36c883b139a224c09d818f002e116a094c29b0d6601fc17c80e98d3a064c0a040c182fa0e140b58283018a03a439a812902ce03044144129825204d4012411181ea042c50082b302220eca053c05b014d038e05780e302a104161938153020a3624085806b056604441d9813c825f01ac0a7412d804623640b788ec804b0424097812d0262282c0124171829206ea07cc0f9007a08d2059c0b1016505460e8815081d703ec04f80df09da06fa059c0bd01ca0202049c0b302e1007e07582f8802f024c00b4015802a005a008c01f002105560aa801683170b8400b41898eb6005a0c0c705002d05fe3b8801682eb06c400b41738b1a005a0b8c1f3002d05b62b0801682d719c400b405180a2005a041c083002d059e270801682c30f7400b415f88ba005a0acc55b002d02c6058801681e303c400b407b80f6005a038c071002d055e0db80168137007c04d41538b3e005a0a8c9c5002d053e44d8016829314e400b41438812005a0a0ca31002d04f654c80168267084c00b406180c2005a091c985002d04863f88016823b179c00b411b885a005a01ac035002d04664ff8016822f242400b4115968a005a089cbff002d04461278016821f2aac00b410b93c6005a082cbb3002d0406279801681f307a400b40f595be005a076c5e3002d03a6198801681cb17a400b40e18ac6005a06cc1a7002d033e2d38016819717c400b40c58652005a05ec5fb002d02de2af8016814f159c00b4099803e1662045c53d002d022629d8016810f18ec00b40758be6005a035c1b5002d016e1e4801680af16ac00b4055802e24f4088402d81be031200fc545002f351400b4019854a282c1b08018803b0a94098812d04f2282c03a81c5011208c200cc05502ea007c05e401780d601640168019040a007402b80170b2a02dc48b805b00db000403f401780d6224c04c801d00ae006402c80e1002e24dc0168b510986016c065893480b70a0c0be82a50e5e036422b805510d202f202bc01903f10076035889301c2005c04c8937005a01640be8019054a24144378691040a23b400e88c5010e05444b582f9151e127c41d82e30b0e162c48b813b139a0cf402b401d80d6224c0708099126e016400c8283005a05f4152886f002e016c0538557035a24d405b80cd019e0e7c0368b510a821fcc0e684c30562007412d81e5011606a2070c06b013224dc02c85c7114601fc5ba4099805a01ac02c80190e5a04e404c40dd887614aa06ac1b9019e0b52035c017002601ac016817d01aa006410085f680d7005c009802d00d6029c17c408b8032051c1418557035a13240668aeb06ce0154045817480d7032c06a402d81c2039449b890510de0374102806b118a00b42c58595016e245c121860280d7005c07080e5126e1acc06e8691040a0174397806b1269039606e801901c20cac026872d02da02dc07e88d91602003a070c0dd0032038413380d509ae2d2424c80e500320a0c00b86b304ce1a4410285d109121b5c44a883b139a03a419e839f02fe07e4442835311061c040ab40e98d66270c2d2805681cb0be422a810104be0632070c49901aa2d2406e80e105f20064102888910aa2204100802d0b1608e2070c2050b26005c126820481bb01bc00b40d994160a2a065c2051952005a036c205002e1a444fb88330ebe20ac4e688050b26174435980190a62183447982731551012e143875d00960bd417b84fb0971009603a81c5060500760e683b08033005c00c801d0c6202dc10285d3190d006639a806d0032009439680cb00b901b60658058803301b400c40d5893205ea012c5f7040a009400e40578d662c2c37f84f50c122462010c73d037a2cc412e811c803b0be46a280570e5e0074160802101f9029e39781aa80af0164010c4991a8a0084397801d058203f46a28021040a015c00b872f052228a441d89cd0d221acc24b888d031a182437e84f501c1015e17c8d45002e009c02b801d0196029a005c19105221cbc2288239031a01fc0f883a70016188429581590245032e24c8d4502f5029e02e872b126d01961ec89cd130e0d4c241845f01b20352010c167002d00762fb801d040a005c0ce80210e0628a442389b715a201940ce8a8b0b062d641658882804300740108017004e015c17c817b040a160c24f87a112fa0674026891f040a01fc2e380010f4e0772032c017040a) (ReplayFast.packedGroup 6 0x12a005c007002a00cc002803700b2170400d800b092e000c349888910aa05ec2c789031056201441a89b7105a26445ea83cb00260aa420287cb09120f5a009c003055210143c1877f017205940318767013603244aa82488017001c00a8033000a00dc02c85c10036004417c801300fa01d40ba811b050e007c030803d0016196c134822f0062030c06b820a8027004403e807508a2004c0678659026a04dc0618cfa802b001c0c2401380fa01d406784510f3204fc08184748023001c037400f810e051c008400d85de024408386810caa194c05b4007800e068a005c17505f2007c0604007800e02c46a280130e5a009c0058327005225c40ac8161001a0344085400b8006001c6a2804f008e163c0058013093202ec46280970395002e0038d45009e002c003872d016204ec177809116f60652005c003002602ec023858f151e20d44db849901b5001e39a800b000e351407d805d11e212641778b7b032a028c04886810152014467d40078016001c00782f90006163c547882b105a27344c88c39035a147400a8b81093230fa00ac8d90032062c476400f9a8a000c0388115031a097408f400b9a8a0054003800b001e000c26b80fb120620b44c881b3144a220445d848b01be027c04888c6801f000c2c786311126231405d800f03962364337829d13ba23b42eb808e80170be400a80030042005c1ef8385001604ac6a28451004a03ec00380f700fe044c4ae80cb00be14ac210815a8017033c6a2845101f603dc03f829112ba000403b800a8043351449a80f712ba008a00bcd4501f60bbc0528b7b032a028c0488683015211ec33c801705f1005601080150006163c0b44021802a1acc6a282f908a2033c578883b139a01b4001872f0d32149429784f502ee0a045c38660802b000c6a280070986135c44988c50176005449a858f190e072c00785d7053a236403c88ec802b3514228872f019e008402d813b073a087400a82810f31008600180cf1a8a1cbc228852f07d205dc1ef828100860e740c08014800f008400340199862000a003c0070e69002e3cc818101da1fd2003cd45070a17dc0058019005604ac001869302fa071c359800705f2163c2eb860d17362a14221883b139a11dc37e402b8056006600c800b82fa002c015802f005a0be2017c003070a163c2eb8c8701f604a2016c385025605f4228872f0a5d00ae001869302fa008c17c858f0bae321c4b4802d0d7223b2011c07f08a21cbc000852e8017000c0be802505f2240c41588351066261c5b08805139a26dc3af82010006008c0be802505f2163c349838500e61acc30688f30dfa0bac0a2800b0b8e08f2005c01d02ea0a0c0be8073054a08b409684ef026a002a012c07500fd001e001805700fe001c397829101da061c1d34021824a0464092805700d600fc07a868901c100460088689011603541dc4019854a015c141817503ca0a3c0e78aeb01ce132200bc6810201002e00e888f002e19ec3448019001500760ba8057018a029a00cc2a502120094183801d0031005e0ba8057023a0a9407080b700b60094414400b8d021a2404480808007000c02280030016351402c802b11e1002e037800380aa35140058017020a0134058814902e601ac097813d017a039400180af005e038c0108209006a01041d98083001a137401c810d12ea215c06e404181622e2c0b0403580d6052415880fe80430abc24084dd0165000e00580171a8a041402c804700062c940058d45002e041402c80470006013409781711429005e6a2800b002e0084022802b00b2013c24586348043351400580170041009e05880bd010900860098093005e02bc058814902a6038c0a1895d00420104077819515b20124013803501ca0afc26e80390246100c23280ad02bd01260ab805f0092058a020c02f015e02c4086809d00720afa015c18f0169008601780b1062a037c06983a4802f351400580170041009e06c810e8043086402c40179a8a002c0278b750026013c026872d0932054c34a814911b22314033879b02760084032822680271cb40588139024e1bc2008c2b3019a085a005cd450022002c0098059025e054c0a4806b01c2109c2448635002e12e40de8b48802f016405780ab08c205fc05a8b48802704bc0a9814900d60384213801701f601a40aa828f011a0cda005c73500223514013801311b2233c005849700f62352005c06b0292054c070800b0522045c0158132802701ac0a4815301c2010424b801300a62d1c03dc14f025d014e0058b46808301ac160805901fa062c088872f11da099c1cd82f913b2079441d81c1130e320201fc1250221005e0a480bf0b4601f401f8451024201ec0504011802e17dc00887350d2a351431f80411a560254695896d1082135c063800f0e9a2fbc5f5894300a6125c04c83ab0fa6101204ac96d1082135c063874d12820eec2e3816c8083054c0a4890510de016402082f9012a175c1158597122e2c044bd879b130e06bc301409580b2038c4ae80fb015e02544768b011126238426181790275030603a80f8802f1cd42fb802700221acc00b80591472233a00bc5f70022005c5c886b314722d0a00bc5f700221a5406082f9002e30e442389b7160225ec31f40178d66005c51c8952802f2c04359815302922364074889312f6182c09d879b002e)) (q (ReplayFast.packedGroup 3 0xe00380030016005401b8d4502f6004402c88f105de068c349858f04da175c4818a27043625a4419815d09861ae43af852700122212005c003000e005401b8d4502f6016400584d7000a06b400888f105de02940d1885511121a4c02b801d023a33ec230847b001e22742c789030692086c31f85c718560622007c07d08a20182005c015006e35140bd8015006e001400881ad007622140a388551112002c2f58587081e18fa005c003000a06b400a803710aa22240088147001e00ec2f5889d110a18fc2c7840e800b000c00380150022016401b8033000a17040bd801b001612240d98635105a240c0d182f900fa) (ReplayFast.packedGroup 1 0xe001400a801100b200dc6a288f103460bbc001889d00fa1144296852500021e64504806b0019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459455 : (runProg 6 (evenMask 217) (s2459455,get4 s2459455 0) p2459455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1060,(R u101 Z1892 101),Z2799⟩,⟨⟨(R u7 Z343 7),(R Z3942 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,(R Z2220 u108 108),(R u121 Z2939 121)⟩,⟨⟨(R Z621 u5 5),Z4080,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1493,Z2414,(R Z3234 u64 64)⟩,⟨(R Z805 u76 76),Z1604,Z2644,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,(R u101 Z1933 101),Z2839⟩,⟨⟨(R u65 Z415 65),(R Z3959 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1245 57),Z2276,(R u57 Z3015 57)⟩,⟨⟨Z680,(R Z4114 u106 106),Z680,Z680⟩,Z1536,Z2476,Z3294⟩,⟨(R Z887 u20 20),(R Z1654 u92 92),Z2679,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),Z2875⟩,⟨⟨Z456,Z4022,Z456,Z456⟩,Z1288,Z2325,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z720 7),Z4152,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1555,(R u121 Z2529 121),Z3324⟩,⟨Z917,Z1728,(R u101 Z2740 101),Z3617⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3905,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1177,(R u121 Z2102 121),Z2910⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,(R Z1365 u28 28),Z2365,Z3188⟩,⟨Z764,Z1582,Z2590,Z3390⟩,⟨(R u84 Z1006 84),Z1818,Z2776,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1073 u69 69),(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R u71 Z365 71),(R Z3946 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,(R u60 (R u44 Z2226 44) 60),(R u121 Z2943 121)⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,Z1497,Z2430,Z3239⟩,⟨(R u1 Z823 1),(R (R Z1627 u28 28) u30 30),Z2648,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,(R u101 Z1938 101),Z2850⟩,⟨⟨(R u65 Z427 65),Z3968,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1253 57),(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨⟨Z689,Z4125,Z689,Z689⟩,Z1540,(R Z2484 u108 108),Z3304⟩,⟨Z897,(R Z1658 u92 92),(R u84 Z2686 84),Z3574⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3880,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1148 7),Z2033,(R Z2884 u64 64)⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,(R (R Z1312 u28 28) u58 58),Z2336,(R u121 Z3142 121)⟩,⟨(R u71 Z736 71),Z1559,Z2548,Z3328⟩,⟨(R u84 Z944 84),Z1750,Z2754,Z3635⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3914,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,(R u44 Z2119 44),(R u57 Z2922 57)⟩,⟨⟨Z538,Z4053,Z538,Z538⟩,(R Z1390 u92 92),Z2375,Z3199⟩,⟨Z774,Z1586,Z2594,Z3428⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z1865 u108 108),Z2784,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1080,(R u37 Z1909 37),Z2815⟩,⟨⟨(R u71 Z369 71),(R Z3950 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1226 84),(R u60 (R u44 Z2231 44) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z649 u69 69),Z4096,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1528,(R u44 Z2436 44),Z3258⟩,⟨Z859,(R (R Z1631 u28 28) u64 64),(R u60 Z2655 60),Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1126,Z1957,Z2859⟩,⟨⟨Z436,Z4000,Z436,Z436⟩,(R u121 Z1270 121),(R u101 Z2307 101),Z3105⟩,⟨⟨Z703,(R Z4134 u106 106),Z703,Z703⟩,Z1544,(R u57 Z2490 57),(R Z3312 u124 124)⟩,⟨(R u84 Z903 84),(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3591⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,(R u71 Z1163 71),Z2054,Z2888⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4036,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R (R Z1337 u92 92) u122 122),Z2345,(R u121 Z3150 121)⟩,⟨(R u71 Z745 71),Z1565,(R Z2563 u58 58),Z3337⟩,⟨(R u84 Z950 84),(R Z1760 u106 106),Z2764,Z3666⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3922 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u44 Z550 44),Z4064,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1447,(R Z2380 u106 106),(R Z3207 u122 122)⟩,⟨Z780,Z1591,Z2618,Z3446⟩,⟨Z1025,(R Z1869 u108 108),Z2791,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1100 u30 30),(R u37 Z1913 37),Z2833⟩,⟨⟨(R u1 Z389 1),(R Z3954 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1235,(R u60 (R u44 Z2239 44) 60),(R u57 Z3010 57)⟩,⟨⟨Z656,Z4106,Z656,Z656⟩,Z1532,Z2465,Z3262⟩,⟨Z873,Z1642,(R Z2670 u20 20),Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),Z2865⟩,⟨⟨Z450,(R Z4008 u106 106),Z450,Z450⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z710 7),(R Z4139 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1550,(R u121 Z2516 121),Z3317⟩,⟨Z907,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3613⟩⟩,⟨⟨⟨Z290,Z3898,Z290,Z290⟩,(R u71 Z1171 71),Z2060,Z2906⟩,⟨⟨Z499,(R Z4041 u106 106),Z499,Z499⟩,Z1341,Z2349,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z751 71),Z1572,Z2568,Z3384⟩,⟨(R u84 Z997 84),Z1799,Z2769,Z3689⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3932,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1210,Z2211,(R u121 Z2935 121)⟩,⟨⟨Z599,(R Z4070 u106 106),Z599,Z599⟩,(R Z1471 u30 30),Z2404,Z3225⟩,⟨Z798,Z1597,Z2639,Z3471⟩,⟨Z1051,(R u37 Z1885 37),Z2795,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1067,(R u101 Z1898 101),Z2800⟩,⟨⟨(R u7 Z344 7),(R Z3943 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1219 84),(R Z2221 u108 108),(R u121 Z2940 121)⟩,⟨⟨(R Z625 u5 5),Z4083,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1494,Z2415,(R Z3235 u64 64)⟩,⟨(R u1 Z814 1),Z1605,Z2645,Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,(R u101 Z1934 101),Z2841⟩,⟨⟨(R u65 Z418 65),Z3963,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨⟨Z681,(R Z4115 u106 106),Z681,Z681⟩,Z1537,Z2477,Z3298⟩,⟨(R u84 Z891 84),(R Z1655 u92 92),(R u84 Z2680 84),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1143 7),Z2011,(R Z2880 u64 64)⟩,⟨⟨Z457,Z4024,Z457,Z457⟩,Z1296,Z2329,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z723 7),Z4154,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,(R u121 Z2532 121),Z3325⟩,⟨Z935,Z1729,(R u101 Z2742 101),Z3619⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3906,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,(R u121 Z2106 121),Z2911⟩,⟨⟨Z519,Z4046,Z519,Z519⟩,(R Z1366 u28 28),Z2369,Z3192⟩,⟨Z768,Z1583,(R Z2591 u122 122),Z3412⟩,⟨(R (R u84 Z1017 84) u92 92),Z1830,Z2780,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),Z1905,Z2808⟩,⟨⟨(R u71 Z366 71),(R Z3947 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1223,(R u44 Z2227 44),(R u121 Z2944 121)⟩,⟨⟨Z641,Z4091,Z641,Z641⟩,Z1498,Z2432,Z3245⟩,⟨(R u65 Z843 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u60 Z2649 60),Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1123,(R u101 Z1939 101),Z2855⟩,⟨⟨(R u65 Z428 65),Z3970,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R u121 Z3040 121)⟩,⟨⟨Z699,Z4129,Z699,Z699⟩,Z1541,Z2485,Z3305⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),(R u84 Z2689 84),Z3575⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1149 7),Z2049,(R Z2885 u64 64)⟩,⟨⟨Z462,Z4033,Z462,Z462⟩,(R (R Z1313 u30 30) u58 58),Z2339,(R u121 Z3143 121)⟩,⟨(R u71 Z739 71),Z1560,Z2554,Z3331⟩,⟨(R u84 Z945 84),Z1751,Z2755,Z3645⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3916,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,(R u44 Z2128 44),(R u57 Z2923 57)⟩,⟨⟨(R Z540 u76 76),Z4055,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1391 u92 92),(R Z2376 u106 106),Z3204⟩,⟨Z775,Z1588,Z2601,Z3439⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z1866 u108 108),Z2786,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1083,(R u37 Z1910 37),Z2824⟩,⟨⟨(R u71 Z370 71),(R (R Z3951 u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1227 84),(R u60 (R u44 Z2233 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4100,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1529,(R u44 Z2448 44),Z3259⟩,⟨Z864,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u60 Z2658 60),Z3530⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),Z2860⟩,⟨⟨Z440,Z4001,Z440,Z440⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨Z704,(R Z4135 u106 106),Z704,Z704⟩,Z1545,(R u57 Z2493 57),(R Z3313 u124 124)⟩,⟨(R u84 Z904 84),(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3593⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3886,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),Z2055,Z2889⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4037,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z3155⟩,⟨(R u71 Z746 71),Z1566,(R Z2565 u58 58),Z3339⟩,⟨(R u84 Z952 84),(R Z1763 u106 106),Z2766,Z3668⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3924,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1203 u20 20),Z2170,(R u57 Z2927 57)⟩,⟨⟨(R u44 Z553 44),Z4066,(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1468 u30 30),(R Z2381 u106 106),(R Z3209 u122 122)⟩,⟨Z787,Z1592,Z2619,Z3449⟩,⟨Z1028,(R Z1870 u108 108),Z2792,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u30 30),(R u37 Z1914 37),Z2834⟩,⟨⟨(R u1 Z392 1),(R Z3955 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2240 44) 60),(R u57 Z3011 57)⟩,⟨⟨(R Z673 u30 30),Z4108,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1533,Z2469,Z3263⟩,⟨Z881,Z1647,Z2674,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),Z2866⟩,⟨⟨Z452,Z4018,Z452,Z452⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z713 7),Z4140,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1551,(R u121 Z2519 121),Z3319⟩,⟨Z908,Z1712,(R u101 Z2732 101),Z3614⟩⟩,⟨⟨⟨Z293,Z3901,Z293,Z293⟩,(R u71 Z1172 71),Z2064,Z2907⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R Z1362 u28 28),Z2351,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z754,Z1579,Z2580,Z3385⟩,⟨(R u84 Z999 84),Z1813,Z2770,Z3691⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3936,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1212,(R Z2217 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z602,Z4071,Z602,Z602⟩,(R Z1472 u30 30),Z2409,Z3231⟩,⟨Z799,Z1598,Z2641,Z3472⟩,⟨Z1053,(R u37 (R Z1888 u5 5) 37),Z2796,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1070 u69 69),(R u101 Z1899 101),Z2803⟩,⟨⟨(R u71 Z361 71),(R Z3944 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1220 84),Z2222,(R u121 Z2941 121)⟩,⟨⟨Z628,(R Z4085 u106 106),Z628,Z628⟩,Z1495,Z2418,(R Z3236 u64 64)⟩,⟨(R u1 Z817 1),Z1606,Z2646,Z3505⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,Z1112,(R u101 Z1936 101),Z2843⟩,⟨⟨(R u65 Z422 65),Z3964,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1250 57),(R u37 Z2281 37),(R u121 Z3037 121)⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,Z1538,(R Z2482 u108 108),Z3299⟩,⟨(R u84 Z892 84),Z1656,(R u84 Z2683 84),Z3570⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3878,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1145 7),Z2025,(R Z2881 u64 64)⟩,⟨⟨Z458,(R Z4025 u106 106),Z458,Z458⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2332,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z725 7),Z4156,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,Z2541,Z3326⟩,⟨(R Z938 u20 20),Z1732,Z2748,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3908,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R Z1388 u92 92),Z2370,Z3193⟩,⟨Z770,Z1584,(R Z2592 u122 122),Z3424⟩,⟨(R (R u84 Z1018 84) u92 92),Z1845,Z2781,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u37 Z1906 37),Z2811⟩,⟨⟨(R u71 Z367 71),(R Z3948 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,(R u44 Z2228 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z644,Z4092,Z644,Z644⟩,Z1499,Z2434,Z3246⟩,⟨(R u65 Z849 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2650,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1124,(R u101 Z1940 101),Z2856⟩,⟨⟨(R u65 Z430 65),(R Z3971 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1265 121),Z2299,(R u121 Z3041 121)⟩,⟨⟨Z701,(R Z4132 u106 106),Z701,Z701⟩,Z1542,(R Z2486 u108 108),Z3306⟩,⟨(R u84 Z901 84),(R u37 (R u1 Z1672 1) 37),(R u84 Z2692 84),Z3579⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R u71 Z1158 71),Z2051,Z2886⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2341,(R u121 Z3144 121)⟩,⟨(R u71 Z740 71),Z1562,Z2557,Z3333⟩,⟨(R u84 Z947 84),Z1754,Z2758,Z3663⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3920,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1197,(R u44 Z2130 44),(R u57 Z2924 57)⟩,⟨⟨(R Z541 u76 76),(R Z4056 u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1392 u92 92),(R Z2377 u106 106),(R Z3205 u122 122)⟩,⟨Z777,Z1589,Z2615,Z3441⟩,⟨(R (R u84 Z1022 84) u92 92),Z1867,Z2788,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1089,(R u37 Z1911 37),Z2829⟩,⟨⟨Z386,(R Z3952 u76 76),Z386,Z386⟩,Z1228,(R u60 (R u44 Z2235 44) 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,Z1530,Z2450,Z3260⟩,⟨Z869,Z1634,(R u60 Z2661 60),Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u37 (R u7 Z1971 7) 37),Z2862⟩,⟨⟨Z443,Z4004,Z443,Z443⟩,(R u121 Z1274 121),(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨⟨Z705,(R Z4136 u106 106),Z705,Z705⟩,Z1546,(R u57 Z2497 57),(R Z3315 u124 124)⟩,⟨(R u84 Z905 84),(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3596⟩⟩,⟨⟨⟨Z287,(R Z3895 u76 76),Z287,Z287⟩,(R u71 Z1167 71),Z2056,Z2892⟩,⟨⟨Z493,Z4038,Z493,Z493⟩,(R Z1339 u122 122),Z2347,Z3158⟩,⟨(R u71 Z748 71),Z1568,(R Z2566 u58 58),Z3375⟩,⟨Z958,Z1765,Z2767,Z3670⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3925,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1205 u20 20),Z2188,(R u57 Z2928 57)⟩,⟨⟨(R u44 Z559 44),Z4067,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1469 u30 30),Z2382,(R Z3210 u122 122)⟩,⟨Z788,Z1594,Z2623,Z3458⟩,⟨(R Z1046 u5 5),(R u37 Z1875 37),Z2793,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1103,Z1931,Z2836⟩,⟨⟨(R u1 Z396 1),(R Z3956 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2242 44) 60),(R u57 Z3012 57)⟩,⟨⟨(R Z677 u30 30),Z4110,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1534,Z2470,Z3292⟩,⟨Z882,Z1652,Z2676,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨Z453,Z4019,Z453,Z453⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z714 7),Z4142,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,(R u121 Z2523 121),Z3321⟩,⟨Z909,Z1724,(R u101 Z2736 101),Z3615⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3902,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),(R u57 Z2067 57),Z2908⟩,⟨⟨Z509,Z4043,Z509,Z509⟩,(R Z1363 u28 28),Z2358,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z758,Z1580,(R Z2588 u122 122),Z3386⟩,⟨(R u84 Z1000 84),Z1814,Z2771,Z3696⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3939 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1213 84),(R Z2218 u108 108),(R u121 Z2937 121)⟩,⟨⟨Z605,Z4073,Z605,Z605⟩,Z1475,Z2411,(R Z3232 u64 64)⟩,⟨Z800,Z1600,Z2642,Z3488⟩,⟨Z1054,(R u101 Z1890 101),Z2797,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),(R u101 Z1901 101),Z2804⟩,⟨⟨(R u71 Z362 71),(R Z3945 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1221 84),(R u44 Z2225 44),(R u121 Z2942 121)⟩,⟨⟨Z631,(R Z4086 u106 106),Z631,Z631⟩,Z1496,Z2420,Z3237⟩,⟨(R u1 Z821 1),Z1614,Z2647,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1117,(R u101 Z1937 101),Z2847⟩,⟨⟨(R u65 Z424 65),Z3967,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),(R u37 Z2285 37),(R u121 Z3038 121)⟩,⟨⟨Z687,Z4121,Z687,Z687⟩,Z1539,(R Z2483 u108 108),Z3300⟩,⟨(R u84 Z894 84),(R Z1657 u92 92),Z2685,Z3572⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3879,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1146 7),Z2028,(R Z2883 u64 64)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2335,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z733 71),Z4163,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,Z2545,Z3327⟩,⟨(R Z940 u20 20),Z1734,Z2753,Z3632⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3910,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,(R Z2112 u106 106),(R u57 Z2920 57)⟩,⟨⟨Z535,Z4052,Z535,Z535⟩,(R Z1389 u92 92),Z2371,Z3198⟩,⟨Z772,Z1585,(R Z2593 u122 122),Z3427⟩,⟨(R u84 Z1019 84),Z1848,Z2783,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1077,(R u37 Z1907 37),Z2813⟩,⟨⟨(R u71 Z368 71),(R Z3949 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1225 84),(R u60 (R u44 Z2229 44) 60),Z2999⟩,⟨⟨(R Z647 u69 69),Z4094,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1527,Z2435,Z3257⟩,⟨(R u65 Z854 65),(R (R Z1630 u30 30) u64 64),(R u60 Z2652 60),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R u101 Z1941 101),Z2858⟩,⟨⟨(R u65 Z431 65),Z3999,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z702,(R Z4133 u106 106),Z702,Z702⟩,Z1543,(R Z2487 u108 108),Z3310⟩,⟨(R u84 Z902 84),(R u37 (R u1 Z1677 1) 37),Z2700,Z3589⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,(R u71 Z1161 71),Z2053,Z2887⟩,⟨⟨Z483,Z4035,Z483,Z483⟩,(R (R Z1336 u92 92) u122 122),Z2343,(R u121 Z3149 121)⟩,⟨(R u71 Z742 71),Z1563,(R Z2562 u58 58),Z3336⟩,⟨(R u84 Z948 84),Z1757,Z2762,Z3665⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3921 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1198,(R u44 Z2132 44),(R u57 Z2925 57)⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,Z1393,(R Z2378 u106 106),(R Z3206 u122 122)⟩,⟨Z778,Z1590,Z2616,Z3445⟩,⟨Z1023,(R Z1868 u108 108),Z2790,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1098 u30 30),(R u37 Z1912 37),Z2832⟩,⟨⟨Z387,(R Z3953 u76 76),Z387,Z387⟩,Z1232,(R u60 (R u44 Z2237 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z653,(R Z4105 u106 106),Z653,Z653⟩,Z1531,Z2463,Z3261⟩,⟨Z871,Z1635,(R u60 Z2664 60),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨⟨Z446,Z4006,Z446,Z446⟩,(R u121 Z1276 121),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z707 7),(R Z4138 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1547,(R u57 Z2503 57),(R Z3316 u124 124)⟩,⟨(R u84 Z906 84),(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3610⟩⟩,⟨⟨⟨Z289,(R Z3896 u76 76),Z289,Z289⟩,(R u71 Z1169 71),Z2057,Z2896⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R (R Z1340 u92 92) u122 122),Z2348,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z749 71),Z1569,(R Z2567 u58 58),Z3382⟩,⟨Z969,Z1787,Z2768,Z3674⟩⟩,⟨⟨⟨Z334,Z3928,Z334,Z334⟩,(R u84 Z1209 84),Z2207,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z567 u28 28),Z4069,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1470 u30 30),Z2394,Z3211⟩,⟨Z794,Z1595,Z2636,Z3469⟩,⟨(R Z1049 u5 5),(R u37 Z1876 37),Z2794,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1104,(R u101 Z1932 101),Z2837⟩,⟨⟨(R u1 Z398 1),(R Z3958 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),(R u60 (R u44 Z2243 44) 60),(R u57 Z3014 57)⟩,⟨⟨(R Z678 u30 30),Z4112,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1535,Z2471,Z3293⟩,⟨Z884,(R Z1653 u92 92),(R u84 Z2677 84),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),Z2872⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,Z1282,(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z716 7),Z4148,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1554,(R u121 Z2525 121),Z3322⟩,⟨Z910,Z1726,(R u101 Z2738 101),Z3616⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3904,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),Z2086,Z2909⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,(R Z1364 u28 28),Z2359,Z3186⟩,⟨Z761,Z1581,(R Z2589 u122 122),Z3388⟩,⟨(R u84 Z1002 84),Z1817,Z2773,Z3706⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z3941 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1215 84),(R Z2219 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,Z1487,Z2412,(R Z3233 u64 64)⟩,⟨Z804,Z1603,Z2643,Z3491⟩,⟨Z1058,(R u101 Z1891 101),Z2798,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459455 ok2459455)
