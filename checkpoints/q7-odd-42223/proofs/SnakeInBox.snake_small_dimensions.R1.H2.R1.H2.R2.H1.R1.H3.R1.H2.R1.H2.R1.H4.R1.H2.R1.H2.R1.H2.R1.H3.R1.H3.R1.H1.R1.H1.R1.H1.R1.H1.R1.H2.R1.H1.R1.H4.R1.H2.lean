import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 15369281669) (lf 128107132035269) (lf 8255135803)) (node (lf 1187975) (lf 12819243183) (lf 1613973) (lf 3195163)) (node (lf 86871620378758) (lf 106115288703129) (lf 123160269275294) (lf 704519)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 7449960547) (lf 138550679928886))) (node (node (lf 4630814725) (lf 15637733541) (lf 1925327) (lf 69827243663423)) (node (lf 2951695242168969035784) (lf 4362477585) (lf 48934106505241) (lf 3195205)) (node (lf 88520954912905) (lf 139101174472891) (lf 8302034753247350751392) (lf 105563317338136)) (node (lf 53328528777233) (lf 141300197744817) (lf 893029) (lf 13893107776))) (node (node (lf 1122439) (lf 3959808043) (lf 13758931085) (lf 141304291885248)) (node (lf 225194276496244755) (lf 29140413874196) (lf 1810525) (lf 3211615)) (node (lf 102815008792731) (lf 35738356211759) (lf 130307766132933) (lf 109961632350236)) (node (lf 123705863938201) (lf 1613893) (lf 7449927727) (lf 13893173320))) (node (node (lf 13490069641) (lf 59376849469476) (lf 6510223433) (lf 3326217)) (node (lf 12147957909) (lf 34088551759894) (lf 16980353229) (lf 10469212167)) (node (lf 8117414157133615890572) (lf 106115691405487) (lf 128108608413863) (lf 12080300084)) (node (lf 11476967587) (lf 56630687899719) (lf 60480387940400) (lf 16913129596)))) (node (node (node (lf 1106053) (lf 56628540203047) (lf 8560262138234951729288) (lf 8389607516)) (node (lf 1302663) (lf 16040452267) (lf 52232775720983) (lf 3211559)) (node (lf 18143619751945) (lf 279255615845777434) (lf 53332690051105) (lf 15301640199)) (node (lf 14966579351) (lf 35738289045536) (lf 16040960235) (lf 109963645616186))) (node (node (lf 10000375941) (lf 15637815461) (lf 6241787981) (lf 69827176415294)) (node (lf 10805715081) (lf 3691421747) (lf 6510288921) (lf 3227975)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 9445746396616225063072) (lf 13892780056)) (node (lf 53330676293657) (lf 141300197728433) (lf 68726792429645) (lf 126456722931776))) (node (node (lf 1122313) (lf 102816082649251) (lf 663631) (lf 3187075)) (node (lf 29139004465171) (lf 103915996881045) (lf 68725987057741) (lf 3318163)) (node (lf 18143888236565) (lf 69823350956063) (lf 129757741613220) (lf 123155772080156)) (node (lf 123705863905425) (lf 11953832472922519257092) (lf 110621361574202983892762670) (lf 126457259802696))) (node (node (lf 5167620109) (lf 3288719403) (lf 101553310987325458780586000) (lf 3244303)) (node (lf 810733705035423876) (lf 104465954168998) (lf 1826911) (lf 12214255623)) (node (lf 4228128799) (lf 106115691372703) (lf 127558852591782) (lf 138550545711156)) (node (lf 3557072931) (lf 113263121064070) (lf 1007715) (lf 15301640278)))) (node (node (node (lf 1089541) (lf 12282290339) (lf 630851) (lf 141304224522429)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 48384350666774) (lf 3195179)) (node (lf 396334361072533512) (lf 549471593488007194) (lf 436900847076180000) (lf 16912449543)) (node (lf 35736342749213) (lf 35738289045536) (lf 1941613) (lf 123157785346106))) (node (node (lf 13221666949) (lf 15637880969) (lf 7315628109) (lf 140754602934462)) (node (lf 14027071633) (lf 3959873587) (lf 14564270233) (lf 3244363)) (node (lf 1269787) (lf 864795044787683484) (lf 7181492323) (lf 126454038577176)) (node (lf 87046201075363972919820304) (lf 9445602264933595545776) (lf 139104127639781) (lf 1695811))) (node (node (lf 9740205138888510980100) (lf 128654538793122) (lf 1712335) (lf 3260675)) (node (lf 29139004465157) (lf 101167217803412) (lf 12839366271999406604316) (lf 3285391)) (node (lf 144131132739452940) (lf 69823216705583) (lf 61029808365607) (lf 139648446742556)) (node (lf 8264866511433774596240) (lf 15369576645) (lf 1144045712696787118) (lf 1695830))) (node (node (lf 112160656195725) (lf 3154468903) (lf 1008921229322191048) (lf 3178773)) (node (lf 30238650343447) (lf 104465886920854) (lf 53332690001951) (lf 12885426183)) (node (lf 4228112407) (lf 105015911309487) (lf 15638257893) (lf 12214362166)) (node (lf 6778429477) (lf 40136939708425) (lf 8523849851) (lf 125359358771296)))) (node (node (node (lf 2483134469) (lf 15503646887) (lf 745539) (lf 140754468700348)) (node (lf 5435957257) (lf 4362477615) (lf 53332287348809) (lf 3309887)) (node (lf 119307280507029) (lf 103366643761306) (lf 141302345490641) (lf 85772107743256)) (node (lf 53330676293663) (lf 106115691421857) (lf 68726792478821) (lf 139650460008506))) (node (node (lf 73735) (lf 1044936279761125512) (lf 14832771277) (lf 141304359002305)) (node (lf 1812111379) (lf 1482805) (lf 8255152219) (lf 3244369)) (node (lf 50031738724379) (lf 35738356244535) (lf 59380406698052) (lf 100066027552796)) (node (lf 123705863954585) (lf 9445602263833815416992) (lf 1957999) (lf 15435874371))) (node (node (lf 110511187370117) (lf 7315218469) (lf 1712209) (lf 3178761)) (node (lf 99516339658901) (lf 34638307581975) (lf 16980386013) (lf 3187075)) (node (lf 8117288054694580748428) (lf 96111964126363120197550110) (lf 60480052543526) (lf 12080144436)) (node (lf 2617548835) (lf 13758931077) (lf 7449747505) (lf 15302516836))) (node (node (lf 647185) (lf 7449468967) (lf 1777861) (lf 3211543)) (node (lf 47832447049751) (lf 12953526455) (lf 105784551419033653416149022) (lf 13422878792)) (node (lf 10805829787) (lf 140200551866527) (lf 1925227) (lf 12214517814)) (node (lf 15369281699) (lf 396360752573218824) (lf 8523833451) (lf 126459138850916))))) (node (node (node (node (node (lf 548883) (lf 139654889193596) (lf 548883) (lf 548883)) (lf 125906229436549) (lf 8560262142083443769540) (lf 2072701)) (node (lf 1302673) (lf 16040468655) (lf 14832836805) (lf 3244315)) (node (lf 100066162565254) (lf 12416622745) (lf 139652943691934) (lf 1106006)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 8255299691) (lf 139650191573046))) (node (node (lf 2508919334607006007301) (lf 11879637129) (lf 15705161932) (lf 69826438225983)) (node (lf 9731940489) (lf 12953460911) (lf 5973401625) (lf 3227973)) (node (lf 119307280490633) (lf 103916399665309) (lf 9445746397716005191840) (lf 10201096216)) (node (lf 53330676293661) (lf 141300197744801) (lf 8389501005) (lf 12885606464))) (node (node (lf 1237127) (lf 3959775267) (lf 15906611405) (lf 141304291655872)) (node (lf 1220629) (lf 3557064724) (lf 68725987057755) (lf 3244383)) (node (lf 10604478619) (lf 35738356211743) (lf 129757943210180) (lf 10469629980)) (node (lf 106113677893777) (lf 55530505183301) (lf 8523735087) (lf 13422477384))) (node (node (lf 13490135177) (lf 59376849469452) (lf 53331750363153) (lf 3326221)) (node (lf 10537312389) (lf 105015777091751) (lf 14832738461) (lf 10470088732)) (node (lf 1302559) (lf 106115691405471) (lf 130857454854342) (lf 123157382692916)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 60480387940400) (lf 17046683727)))) (node (node (node (lf 1335429) (lf 10846928735012479320070) (lf 8560262142083443769480) (lf 68727664902236)) (node (lf 1433735) (lf 12819226791) (lf 52232641372183) (lf 3227943)) (node (lf 396334361072549908) (lf 549473243359494186) (lf 53332689952801) (lf 15301927012)) (node (lf 14966841503) (lf 4362584112) (lf 15906726059) (lf 12482895930))) (node (node (lf 11074117765) (lf 15637880997) (lf 7315529805) (lf 69826371108926)) (node (lf 11879456905) (lf 3959857203) (lf 5973286937) (lf 3342663)) (node (lf 7969822186296669536392) (lf 139101174472885) (lf 6913040483) (lf 10201251864)) (node (lf 53330676293649) (lf 141300197695649) (lf 8389501029) (lf 138551351017536))) (node (node (lf 40133852209157) (lf 129204361715875) (lf 647239) (lf 3195139)) (node (lf 15944596496389) (lf 846777897163456660) (lf 53332555702301) (lf 3342687)) (node (lf 51129505521691) (lf 34638576148527) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 123708011454617) (lf 11953940561512599404548) (lf 140203773485287) (lf 138551887888456))) (node (node (lf 9887797112474236461060) (lf 3288719399) (lf 123709085556937) (lf 3260687)) (node (lf 1237015) (lf 104465954168982) (lf 53332690034775) (lf 12214919222)) (node (lf 6375612447) (lf 140200686117047) (lf 1071984270166769830) (lf 139650057355316)) (node (lf 6778298403) (lf 126457663250566) (lf 1007667) (lf 15435874390)))) (node (node (node (lf 1409359877) (lf 15503515811) (lf 745549) (lf 139104127525053)) (node (lf 1187857) (lf 1450033) (lf 423386749323493398) (lf 3211583)) (node (lf 88520954929301) (lf 105016045559979) (lf 436900846807679008) (lf 16912539772)) (node (lf 53328528793629) (lf 4362469408) (lf 7315742821) (lf 125356808634426))) (node (node (lf 13221798021) (lf 828759099600830600) (lf 6241755149) (lf 1153061708313116862)) (node (lf 14027202705) (lf 3691405347) (lf 123709622395033) (lf 3260747)) (node (lf 17044376608787) (lf 1135011022429913244) (lf 6913024035) (lf 138548666662936)) (node (lf 88521357631641) (lf 9445602264933595545760) (lf 139104127590605) (lf 704579))) (node (node (lf 84122371432581) (lf 128655344124075) (lf 1695943) (lf 3285391)) (node (lf 10182728842672787832836) (lf 103366241058964) (lf 12839492372788972978204) (lf 3309935)) (node (lf 414348759850500116) (lf 69823216705567) (lf 56631493189671) (lf 100067638165556)) (node (lf 8265006124671624773776) (lf 13490495621) (lf 1144045712428351662) (lf 15033172047))) (node (node (lf 112160656171140) (lf 4228243499) (lf 941365585509941392) (lf 3195157)) (node (lf 47830836387863) (lf 106115288719541) (lf 69825498701855) (lf 12886007872)) (node (lf 6375596055) (lf 105015911309471) (lf 15638257865) (lf 109963377180726)) (node (lf 6778298373) (lf 396360752573235268) (lf 8389615723) (lf 126458870415456)))) (node (node (node (lf 4630618117) (lf 127005875298467) (lf 12175328519692063703106) (lf 1153060608667254972)) (node (lf 3288604689) (lf 4362477585) (lf 6510288983) (lf 3326271)) (node (lf 88520954929289) (lf 104466155389082) (lf 141302345490593) (lf 98966247473176)) (node (lf 35736342732825) (lf 141300197744829) (lf 7315742821) (lf 12885450816))) (node (node (lf 188423) (lf 1044936280432230536) (lf 15906513101) (lf 141304358772929)) (node (lf 3422724115) (lf 3557179428) (lf 6241869851) (lf 3178845)) (node (lf 10404368998033204142098) (lf 35738356244527) (lf 59380406698020) (lf 102265050841116)) (node (lf 123708011454623) (lf 565315) (lf 7449960551) (lf 16912449603))) (node (node (lf 13490004101) (lf 3288637453) (lf 53331750395977) (lf 3211529)) (node (lf 10537345173) (lf 34088551858214) (lf 15101304989) (lf 3219847)) (node (lf 8117414157133615939732) (lf 96114251527134608856825886) (lf 56631426072614) (lf 109963242962996)) (node (lf 2885984291) (lf 15369543813) (lf 7315529777) (lf 15435874383))) (node (node (lf 647199) (lf 7449600047) (lf 1777813) (lf 3227927)) (node (lf 84022336846697872777953286) (lf 106115288719513) (lf 105785658228184424664121374) (lf 1695751)) (node (lf 10805829783) (lf 140200551833775) (lf 7449976939) (lf 123157516910646)) (node (lf 125906229436579) (lf 128106595147973) (lf 8523833435) (lf 138553766936676))))) (node (node (node (node (lf 548899) (lf 1368103) (lf 7969930299079227113608) (lf 68727664902236)) (node (lf 1433745) (lf 11745452199) (lf 14832672917) (lf 3326235)) (node (lf 1253401) (lf 12953526425) (lf 1843297) (lf 15033171975)) (node (lf 14966579355) (lf 1581121) (lf 7181459499) (lf 105565599039546))) (node (node (lf 9463472261) (lf 12416508041) (lf 1679437) (lf 69827176546398)) (node (lf 10805715085) (lf 12953460881) (lf 6510288969) (lf 3342661)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 9445746397716005126304) (lf 109961363914776)) (node (lf 35736342700049) (lf 106115557171361) (lf 1024109) (lf 123158187999296))) (node (node (lf 1368199) (lf 7181131819) (lf 15906480269) (lf 141304157438144)) (node (lf 15944596496403) (lf 103916265447589) (lf 53332555816989) (lf 3277151)) (node (lf 12483543195) (lf 69823350956087) (lf 129757943210148) (lf 13892812828)) (node (lf 123708011454621) (lf 42336097181701) (lf 69826438324327) (lf 123158724870216))) (node (node (lf 1155085) (lf 59376849420300) (lf 5436416017) (lf 3162383)) (node (lf 12147990677) (lf 105015642742935) (lf 16980353181) (lf 12080021511)) (node (lf 2214846491) (lf 140200686117051) (lf 130857454854310) (lf 125356405981236)) (node (lf 93469629776035) (lf 98531217785703672605851654) (lf 7382630448) (lf 17047347326)))) (node (node (node (lf 1335431) (lf 10847144907794593103878) (lf 8560262142083443753096) (lf 8389492828)) (node (lf 1695903) (lf 16040452263) (lf 51682952798278) (lf 3309863)) (node (lf 396330512580509704) (lf 549473243359494170) (lf 53332555735073) (lf 15435874311)) (node (lf 1318945) (lf 4362584096) (lf 16040943787) (lf 13893058618))) (node (node (lf 13221601413) (lf 15637717129) (lf 6241755205) (lf 140754603065566)) (node (lf 14026940553) (lf 3557187619) (lf 15101272265) (lf 3162443)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 7181475939) (lf 123155503644696)) (node (lf 87045020344130017658339344) (lf 141300197630113) (lf 7315693645) (lf 139650862661696))) (node (node (lf 40133852274697) (lf 129205167055019) (lf 778319) (lf 3227907)) (node (lf 29139004497941) (lf 103366442524836) (lf 68725987057693) (lf 3211631)) (node (lf 51129237069845) (lf 34638576148511) (lf 1892455) (lf 126454307012636)) (node (lf 123708011454609) (lf 13758963909) (lf 140203773452463) (lf 139651399532616))) (node (node (lf 86321394720901) (lf 4228259887) (lf 123709085556881) (lf 3293455)) (node (lf 30238247673875) (lf 101167352037526) (lf 69825498701915) (lf 12482723847)) (node (lf 2080595991) (lf 140200686117039) (lf 130857387475110) (lf 102266795671606)) (node (lf 55528894275619) (lf 1646665) (lf 811059) (lf 16912449622)))) (node (node (node (lf 2483101701) (lf 12282355879) (lf 745551) (lf 140754468831452)) (node (lf 2214731785) (lf 4362477615) (lf 51682885550102) (lf 3244351)) (node (lf 84122774184073) (lf 104466222637226) (lf 436899747296051232) (lf 17046683655)) (node (lf 35736342749209) (lf 106115691421881) (lf 8389501035) (lf 126456320278586))) (node (node (lf 7231862348606289805445) (lf 1044936280432230564) (lf 3984911095072614285324) (lf 140203706269886)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 123159866572952) (lf 3293515)) (node (lf 32437673631771) (lf 1135012671898681500) (lf 1876069) (lf 139648178307096)) (node (lf 106113677910173) (lf 9445602264933595480224) (lf 130307833233612) (lf 15033172035))) (node (node (lf 9731907717) (lf 3288686629) (lf 1827023) (lf 3326211)) (node (lf 10182836931262867980292) (lf 1499191) (lf 12839492374438441746460) (lf 3342703)) (node (lf 121506572230805) (lf 69823216672815) (lf 61029808136231) (lf 102266661453876)) (node (lf 8265006124671624741008) (lf 125907571875973) (lf 7449976913) (lf 15034081376))) (node (node (lf 253969) (lf 7449468971) (lf 1008921229322190992) (lf 3277077)) (node (lf 47832447000599) (lf 12416639157) (lf 69825364451415) (lf 1105987)) (node (lf 6375858207) (lf 140200551866551) (lf 15638241481) (lf 12214460470)) (node (lf 55528894275589) (lf 396356904081195016) (lf 8389615707) (lf 138553498501216)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 1695949) (lf 139104060407996)) (node (lf 5436088337) (lf 532529) (lf 53332287348761) (lf 3350935)) (node (lf 119307817394327) (lf 106115557187765) (lf 141302345441441) (lf 100065759117336)) (node (lf 53328528777241) (lf 106115691389089) (lf 8389501035) (lf 109964048269376))) (node (node (lf 319495) (lf 1044936280432214152) (lf 14832738501) (lf 141304224555201)) (node (lf 1812127763) (lf 3557179412) (lf 8255168603) (lf 3244381)) (node (lf 10404369013426501156891) (lf 35738356244511) (lf 55531914428452) (lf 105563585773596)) (node (lf 88521223381137) (lf 581699) (lf 8523735147) (lf 17046683715))) (node (node (lf 10268844169) (lf 7315267621) (lf 5436448841) (lf 3227913)) (node (lf 99516071190661) (lf 34088551858198) (lf 139103322218701) (lf 10200743943)) (node (lf 8117414157133615939724) (lf 96114251522628260181950494) (lf 60480052314150) (lf 12080242740)) (node (lf 2886000675) (lf 1026932878649892996) (lf 7382859856) (lf 15436734566))) (node (node (lf 647215) (lf 11879702699) (lf 1810629) (lf 3277079)) (node (lf 84023517546408279781031942) (lf 12416639129) (lf 105785658223678075989245982) (lf 1105999)) (node (lf 12819112095) (lf 140200551833759) (lf 7315742819) (lf 125356540198966)) (node (lf 12148056197) (lf 128107132035271) (lf 8523833403) (lf 139653278580836))))) (node (node (node (node (lf 9518817198302440767492) (lf 56628540137507) (lf 8560226109437932765320) (lf 8389607532)) (node (lf 1695889) (lf 12819226795) (lf 120960776175764) (lf 3178785)) (node (lf 13745439023113) (lf 1531963) (lf 53332690051153) (lf 15033491552)) (node (lf 12819095703) (lf 35738356162593) (lf 4501501009324950700074) (lf 12482797626))) (node (node (lf 10000343173) (lf 15637733513) (lf 5436448837) (lf 69827176546366)) (node (lf 11879456909) (lf 105564995960976) (lf 53332287234073) (lf 3211591)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 9445746397715736690848) (lf 10201194520)) (node (lf 53328528744465) (lf 106115557105825) (lf 893005) (lf 125357211287616))) (node (node (lf 1630343) (lf 10994736881380318601250) (lf 1695823) (lf 3162371)) (node (lf 29138736029715) (lf 103916265447573) (lf 68725718605853) (lf 3293535)) (node (lf 1286173) (lf 69823350956079) (lf 127558718357668) (lf 10469687324)) (node (lf 106113677861009) (lf 55530236715013) (lf 69826438291503) (lf 125357748158536))) (node (node (lf 1946263557) (lf 1433647) (lf 6510223377) (lf 3211535)) (node (lf 12147925125) (lf 855785096552431766) (lf 139103053652125) (lf 12080701492)) (node (lf 2214846487) (lf 106115691372719) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 7248412720) (lf 15033172054)))) (node (node (node (lf 10872733828) (lf 11745419427) (lf 647245) (lf 141304224653501)) (node (lf 1695919) (lf 16040583343) (lf 51682952798230) (lf 3326247)) (node (lf 396334361072549896) (lf 549473243359428634) (lf 436900847076180048) (lf 15436144742)) (node (lf 18144022470681) (lf 35738289045536) (lf 130857723322538) (lf 12482953274))) (node (node (lf 11074183301) (lf 15637815433) (lf 7315497029) (lf 140754603065534)) (node (lf 11879587985) (lf 3557187603) (lf 15101272217) (lf 3195211)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 6778806307) (lf 125354526933016)) (node (lf 87046200935750735069642768) (lf 7121298999747529801888) (lf 8389501005) (lf 13422362691))) (node (node (lf 9739988966106397196292) (lf 129205167022243) (lf 909391) (lf 3252619)) (node (lf 29138736029701) (lf 103366442524820) (lf 68725718491165) (lf 3244399)) (node (lf 18143888187405) (lf 69823216705591) (lf 61029808365639) (lf 138548935098396)) (node (lf 7084274890716363292816) (lf 125907840344261) (lf 1076488969238724782) (lf 704591))) (node (node (lf 112159850864772) (lf 7449485359) (lf 123709085524113) (lf 3326223)) (node (lf 47830433718291) (lf 855785096552431766) (lf 69825498701911) (lf 12483354682)) (node (lf 6375596059) (lf 140200686117023) (lf 128108608659657) (lf 105565330604086)) (node (lf 3557072901) (lf 44535120453701) (lf 8188084274) (lf 17046683734)))) (node (node (node (lf 4630585349) (lf 15503581351) (lf 876623) (lf 140754468831420)) (node (lf 3288473609) (lf 401455) (lf 1777753) (lf 3277119)) (node (lf 101715094462613) (lf 104466222637210) (lf 141302345490649) (lf 17046757502)) (node (lf 53328528793625) (lf 106115691421873) (lf 893035) (lf 138550948364346))) (node (node (lf 1105927) (lf 1044931881714614408) (lf 14027432133) (lf 141304359002337)) (node (lf 1543675923) (lf 3959840803) (lf 6376104027) (lf 3342667)) (node (lf 32437539397651) (lf 1564735) (lf 59930162520101) (lf 98966515908636)) (node (lf 106113677910169) (lf 9445602264933327044768) (lf 138554371817676) (lf 15301640259))) (node (node (lf 10268778629) (lf 7315267627) (lf 1958095) (lf 3350935)) (node (lf 86321931657349) (lf 34638307680279) (lf 15101305037) (lf 3252619)) (node (lf 103914654638229) (lf 69823216672799) (lf 60480052543558) (lf 105565196386356)) (node (lf 1335331) (lf 15369609413) (lf 7449976881) (lf 15301640271))) (node (node (lf 385041) (lf 4228243495) (lf 1810649) (lf 3326229)) (node (lf 47832446984211) (lf 101717107974297) (lf 69825364418591) (lf 13422362631)) (node (lf 3468267126628559306774) (lf 140200551866543) (lf 128108541542600) (lf 13893025846)) (node (lf 12148056227) (lf 396360752573235208) (lf 8389615675) (lf 139653010145376)))) (node (node (node (lf 4630683653) (lf 12416508069) (lf 1925325) (lf 2089087)) (node (lf 5436219409) (lf 401425) (lf 5973401673) (lf 3178821)) (node (lf 119307280507017) (lf 106115557187741) (lf 9445746397716005191888) (lf 102264782405656)) (node (lf 35736342732817) (lf 141300197744825) (lf 8389501029) (lf 12885549120))) (node (node (lf 581639) (lf 1400875) (lf 15906480325) (lf 141304291885280)) (node (lf 3422740499) (lf 29140413874196) (lf 6376087579) (lf 3277149)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 59380406452260) (lf 10469531676)) (node (lf 106113677893785) (lf 811075) (lf 8523735143) (lf 13422420040))) (node (node (lf 110511187435657) (lf 26391097933836) (lf 6510223437) (lf 3293449)) (node (lf 10268876933) (lf 30239925518358) (lf 139103322218653) (lf 10201653272)) (node (lf 8117414155484147122316) (lf 106115691405495) (lf 131407277777095) (lf 13893009460)) (node (lf 11208532131) (lf 1630279) (lf 7382859824) (lf 16912449615))) (node (node (lf 9961593105864873607174) (lf 11879702695) (lf 1810581) (lf 3326231)) (node (lf 100615985504407) (lf 12953526453) (lf 140202833862815) (lf 1695879)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 7315742763) (lf 126456051843126)) (node (lf 15369412773) (lf 128107668906183) (lf 8255266875) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xce4402c29d0715 0x1de424d877a900f 0x126c254872a9013 0x1f9c24f87c49017) (w 0x126c25287c2901b 0x1442406c80d101f 0x1452408c4c509d6 0x123a409c45f0996)) (q (w 0x156240ac0f909e2 0x124240bc2090b82 0x3a40cc0f5093a 0x17b416d481b83fa) (w 0x206e0fb881a903b 0x195600386570ca9 0x185240fc5f70c0d 0x1b5c358482189b2))) (q (q (w 0x208e003841b0c9a 0x2096041808506fd 0x209e1b583750661 0xaea414c2a90579) (w 0x193c326482b8556 0x199a327c0070c9b 0x1c03f864b0db6 0x20be15582bc905b)) (q (w 0xe2a418c1a90719 0x95e185860704ae 0x20ce0dd81cd0121 0x144241ac1f10575) (w 0x195c3374837899a 0x20e6355866f80fe 0x20ee2ac85ed05bd 0xb4a41ec32305a5)))) (q (q (q (w 0x1b6432c483f81ca 0x210603f80510cca 0x242421c1b70121 0x38416848458392) (w 0x21260fc800e908f 0x1f0a425c5910c0d 0x6341c6484d8946 0x7ec101800e909f)) (q (w 0x214e2d9842290a3 0x214a42ac4e50c39 0x66c1c948538b62 0x2166277851090af) (w 0x123a42dc5bf0bbd 0x15c42b2485d89de 0x2186017800e90bf 0x1522431c1310619))) (q (q (w 0xcac167486587b6 0x12042a4486781c2 0x21ae272861890d3 0xba417681870201) (w 0x199c36d86ae90db 0x16ec437c07f0836 0xd3c31448718b82 0x21d60c2814290e7)) (q (w 0x14a22a8c5510c4d 0x72c09648778c7a 0xcac30c48798966 0x21f62ba854290f7) (w 0x18dc3d2487f87a2 0x220e377800e9103 0x3a442c4b10811 0xf442a148878de6))))) (q (q (q (q (w 0xc0c18287569113 0x22361e885469117 0x1b6c348488f8aea 0x2246373800e8d23) (w 0x1a02449c4b10259 0x72c09346818db6 0x225e1b28316912b 0x24244cc1f70599)) (q (w 0x85411d489b8546 0xd9c173489d8546 0x228610882ec913f 0x5f404848a3801e) (w 0xb9a140c281114b 0x85444f48a78422 0xd8e1b18090913f 0x14f2454c36b0c5d))) (q (q (w 0xaa415f48ab8a56 0x22be1088232915b 0x1822458c36b05d5 0x16ac30348b38bee) (w 0xb4245bc5f1116b 0xc0c07088b99036 0x22f610c82389177 0x10f621f843d0c29)) (q (w 0x147c294817f039d 0x23060fc8238917f 0xb0a461c2870121 0x85404848c58026) (w 0x23261af82ea918f 0x232e11d81df0479 0x23361b6836f0121 0x1394467c32d0c31)))) (q (q (q (w 0x234e235852891a3 0x121a46ac337071d 0x16ac30648d787a2 0x8541b882e691b3) (w 0x23761ba82ea91b7 0x139446fc3270c31 0xc640be88c291c3 0x18a2461c179062e)) (q (w 0xd841b148e389de 0x23962df85e486c7 0x19fc20d86570d6d 0x239e0e081268caf) (w 0x242474c49b0f1d 0xb421bcc37706f2 0x13fc31848eb83fe 0x23be04b839291db))) (q (q (w 0xbaa357c6af0835 0x83c0f248f1866e 0x23d631c861691e7 0x23de1e885910a85) (w 0x177247cc5910c39 0xdcc18b48fb8b7e 0x17ac30448fd8282 0x24062e2862491ff)) (q (w 0x18a2481c34f05b9 0x17f418549058bd6 0x24262958558920f 0x242e1fa809907e5) (w 0x243604b80950721 0x174414782890629 0xaac160490f8b12 0x244e2f886069223)))))) (q (q (q (q (q (w 0x24561f5857307d1 0xa8448bc4670bcd 0x246e36d864a9233 0x18aa48ec52b0a75) (w 0x106a48fc5bf09de 0x242324c6490d5a 0x18ba356c0af0506 0x126c3a3492186da)) (q (w 0x1641e984089247 0x24960fc854480b3 0xe2a493c3d10805 0x79c15d4929868a) (w 0x24b607f80909257 0x24be10083db0a8d 0x23d2498c56f1119 0x1d1442948f58656))) (q (q (w 0x19c2499c74f10a7 0x1c06986470db2 0x24de0578090926b 0x24e633586d10d2d) (w 0xb3249dc07f06ba 0xc141db493d863a 0xc5a49fc1c7054a 0x6040a1494186be)) (q (w 0x17a430349438636 0xf416f49458a76 0x15c411a49478076 0x252e2d2881e9293) (w 0x2492422c1b91089 0x17a429d49258ae2 0x151a4a7c60b129b 0x6040a2495187aa)))) (q (q (q (w 0x106c32986b292a7 0xba2359c6bf0ca7 0x46c11949558422 0x255e22281608237) (w 0xba24acc5710a89 0xa741c9495b866e 0x257e0cd838c92bb 0x1452358c6b10835)) (q (w 0x11042a4496188c2 0x259617f82cc92c7 0x68c1c9496783fe 0x25ae10c82e892d3) (w 0x5124b6c27d04a5 0xf041fa4185830a 0x25c607282ce92df 0x155a4b9c0e1059d))) (q (q (w 0x25de1f089758a56 0x1fa4bcc29d12d1 0x129c4b046678cce 0x25f60ce851492f7) (w 0x156a245c48b07ed 0x3d416e497f87c2 0x21b6108886c9303 0x260e07880ed1059)) (q (w 0xe224c2c2a90575 0x14cc41143898672 0x85417449878a62 0x262e2fb88b49313) (w 0xbb4175828b1149 0x136c2568486914b 0x263e24d87ee931b 0xce44c049918fee))))) (q (q (q (q (w 0x265615482de9327 0xb2a35bc6b70835 0x1334304499785fe 0x121a4cdc5f71333) (w 0xbe444f499d896a 0x197636b865c913f 0x4324cfc0eb0921 0x1b5c35149a181ea)) (q (w 0x1b6432380068d47 0x268e2f886288c8f 0xaf24d2c4eb0919 0x18411d49a791fe) (w 0x26a62c6825080c3 0x18224d5c6ef0121 0x11842f349ad8be2 0x26c602e80b4935f))) (q (q (w 0x26ce1bd837d0121 0x24244dc2a51135 0x123a4dac36906ce 0x16e431349b781d6) (w 0x3fc46349b9866e 0x15aa463c2eb05d2 0x1e3a2b5c45708a6 0x26ee3c8879909de)) (q (w 0x19aa4dec2d90921 0x24e403f466b8da2 0x21e24dfc35b1273 0x149a43cc0430082) (w 0x23b24e0c45508a2 0x172c31748ed8c76 0x27162ba854a9387 0x1a1e33286d90d0d)))) (q (q (q (w 0x15b20d6c07f035a 0xfbc24649c78b72 0x1a1c03f49c98a1e 0x13dc27a886e8d0f) (w 0x27360a183169397 0x182a4e7c5890c5d 0x18c09749d18be2 0x26ae3c689aa93a7)) (q (w 0x2756021804505cd 0xbc24ebc0110c9d 0x1a0a4ecc043008a 0x4ec326c0070c9a) (w 0x3ac10282de8d07 0x14ec2f682be93b7 0x277e2f6853a93bb 0x18d2140c0af0501))) (q (q (w 0x14843ea49e189d2 0x279602a823293c7 0xb7a325c64b000d 0x24e41ac49e781ea) (w 0x24e62dc863486b3 0x19e6003891b0cf1 0x123a335c66b00fd 0x18ec1db491b81ea)) (q (w 0x27ae2df890893d3 0x278a4f6c46f0121 0x50a4f1c45508a2 0xa244d4415582aa) (w 0x140622a85009353 0x174a281c4550a05 0x115c2e845d388ae 0x173e22b85ce8ba3))))))) (q (q (q (q (q (q (w 0x402081c0430205 0x114423841018086 0x11d6228847488e3 0x1ab2239c45108e5) (w 0xdd431a46ad88ae 0x3f601d80fc93df 0xf8a234c44908d1 0xfc1f243e3807e)) (q (w 0xf9e01f83e687cb 0x142027c039009d 0xeec1e440518072 0xf2e1dd83ca8793) (w 0x13e227dc44d09f5 0x113427e44f9889a 0x172622785c889fb 0x3ea106c03d0419))) (q (q (w 0xf410540fb8076 0x227617c889c8417 0x162481c2b11205 0xe442040598962) (w 0x230e04688c29083 0x261a487c457121d 0xec4c14987877e 0x231e17e88c69307)) (q (w 0x2722476c36511d9 0x194400349c98932 0x1946334807e800f 0x1fa332c66500fd) (w 0x1ad420d407f8cda 0x199636c86648837 0x1a82334c6db0ce5 0x1b6c325466d8db6)))) (q (q (q (w 0x19ce36d86ae8c97 0x19ea350c6d70d51 0x1b5c345467b8dae 0x1e36880068d17) (w 0x197a354c6c90d8d 0x1b2403f465f8d92 0x106e364841a80ff 0x198a330c69d0cc1)) (q (w 0x1a7433b46638d3a 0x19fe34e867e8cef 0x1a3a342c69d0d09 0x1a7434d468f8d3a) (w 0xf8e1de83e28d37 0xf9a1f2c3bd07c9 0x112c1f143e7877a 0xf9622583e487c7))) (q (q (w 0x3a1f3c44b07cd 0x114c1f4469d8dfe 0xfae22983ea87d3 0x3a357c6f5001d) (w 0xdc00746b5808e 0x1b2637e800e8d8f 0x2452368c6ff0845 0x1be400746d788a6)) (q (w 0x1b6e38b800e8db3 0x3a37fc70b001d 0x1c3c00746e38dc6 0x27c6381800e922b) (w 0x3a4f9c6eb001d 0x1c4c00749f58dbe 0x27e6383800e93ef 0x2582461c0891185))))) (q (q (q (q (w 0xaa416d49fb894a 0x27fe15482dc93fb 0x1ac2500c1030249 0x181c26384cf0be6) (w 0x14b42f74a038c1a 0x2d602a80b4940b 0x193a503c3750629 0x1c92504c2ad055e)) (q (w 0x1caa505c4a9094a 0x1c92506c49f0956 0x1f32426ca0d109a 0x1f42506c7350956) (w 0x128c3964a0f8936 0x1c72508c80b0fce 0x27c2509c77b0952 0x1f5250ac9f50946))) (q (q (w 0x1b244164a0f941e 0x8940944a178d5e 0x81416f80eb024e 0xa642ca886e844b) (w 0x1f4c382882c9433 0x172c2b14a1b8f6a 0x287e14e85e6943b 0xf9e225883907cd)) (q (w 0x56a41cc0f50f45 0x117c437486390c6 0x2860d380a09443 0x288e27684f310dd) (w 0xf92512c52b0ab5 0x189a513c6510d42 0xf7c1f94a298b7e 0x28b62de86729457)))) (q (q (q (w 0x28be231845b1445 0x582518c33f0715 0x17f45144a33865a 0x28de2fe88e2946b) (w 0x1d2251cc7770845 0x40251dc1a90336 0x28f617482ed030e 0x108a51fc5890b9d)) (q (w 0xcfc4714a418ebe 0x16c45204a438bfa 0xd243284a458b66 0x16e42b14a47868e) (w 0xe40864a4987be 0x1e842114a4b8076 0x293e274848e949b 0x187211fc23f04c5))) (q (q (w 0x15bc2a14a518b62 0xd4c31443cf879e 0x164c296853a94a7 0x29562df86248b27) (w 0x18a252bc33f1469 0x8144e34a59867e 0x29762e1862694b7 0x28b252fc5fd06a2)) (q (w 0x28b62f385df08be 0x294e2fe84f314a5 0x1892530c3bf0bdd 0x6c2531c44f089a) (w 0x5ac31441b18d0e 0x19e407e4a6582d2 0x1dac31c875681fb 0x65419e838c94cf)))))) (q (q (q (q (q (w 0x1124226851294d3 0x112422785e494d7 0x220644087ac94db 0x29be31c863d0fed) (w 0x1cf2538c2f3059d 0x43a539c32b065e 0xe3253ac03b0072 0xaac1864a778346)) (q (w 0x28b4233866694f3 0x68428a4a2d8bce 0x29f60cd810a94f7 0xb3253fc1710215) (w 0xd543334a8185e6 0x3ac1754a8386ae 0x2a1e3f08422950b 0x1722544c36b05d1))) (q (q (w 0xd3416e4a8b8d9a 0x2a3e0ca838c951b 0x2572548c1a50ca1 0x1c244374a938336) (w 0x177254ac7d70f6e 0x1ba254bc449089e 0x11342874a99928e 0x168c3024a9b8892)) (q (w 0x2a7e0b6830c953b 0x43a359c6b309a1 0xe4a550c19701e2 0x1ef44374aa3834a) (w 0x29744374aa58e2a 0x21ba52ec6731506 0x193a553c6e10e7e 0x2a32554c6b10a5e)))) (q (q (q (w 0x14e2555c2b101e2 0x5941864aad8a5a 0x14420b2c33d071a 0x17ba557c16702e6) (w 0xd2c3284ab1856a 0x117c4384ab3869a 0x21c62f385df08ce 0x1ada55ac5810bdd)) (q (w 0xc342bf813b0d0a 0x4ee18680bd0616 0x1a162468a490c49 0x1cea524c4ef0c49) (w 0x19b432d4ab78652 0xad43254ab98792 0x3bc4164abb8566 0x93c0f24abd81e6))) (q (q (w 0xbac10e892c957f 0x87617d89b505d2 0xaf2496c5eb0c4d 0x13fc4f64ac1819a) (w 0x256a4f6c5230a52 0xd1416e4ac3840a 0x78c1284ac58552 0xafe0fa82be958f)) (q (w 0x18ba563c285158d 0xe32564c28b051a 0x2b361a18acb8332 0xc6c18a831f0285) (w 0x1db42fb8780959f 0x2b4e0ff899695a3 0x2b560fe81f71105 0x21b256bc19d0215))))) (q (q (q (q (w 0xcac4b34ad985ea 0x2b7640b898295b7 0x220a56fc1fb1119 0xf842484ae181ce) (w 0x2b9607a84a115c7 0x70c573c2a50771 0x2bae0d4839295d3 0x1862576c5a10bbd)) (q (w 0x12742474aef8982 0x119c5104af181ea 0x2bce2fd86249443 0xb3a57ac2930465) (w 0xf0c1f94af781b2 0x2bee2fd886e95f3 0x28a431585f91445 0x6ac1c94afd8b7e))) (q (q (w 0x2bee2fc8afa95ff 0x2c0651485e90aad 0xbc2581c4610a25 0xf0429c4b058436) (w 0x13c449d4b07880a 0x17a43024b0989de 0x25de2df89769617 0xfda586c5bf12e9)) (q (w 0x2dc07d4b0f87c2 0x2c4e2e085e49623 0x23ea58ac2050ab9 0x11845874b1788c2) (w 0x170c2de886e9633 0x2c762f986069637 0x2c7e14c8a1910de 0x29522cac5951639)))) (q (q (q (w 0x16643584b1d89ea 0x2c2e58585389643 0xaea591c17b05d5 0x31c15e49df93be) (w 0x199c328864b1412 0xaec0678a08964b 0x17a429c4b278586 0x13c4275886e9653)) (q (w 0xd040d5886e9657 0x2cb61c58393159a 0x181c21884c30d61 0x168c3064b2f8c12) (w 0x17d43044b318992 0x183259ac4c31667 0x36c2434b378986 0x2cee2f586069673))) (q (q (w 0x2cf626184c90ce5 0x124a59fc6c109f5 0x168c50c4b4187c2 0x21ba5a1c2a11433) (w 0x6341db4b458b8a 0x1ac40ec864e968f 0x18342fa8a189693 0x132458f4a198c12)) (q (w 0x28661a18a190986 0x26025a5c1e91649 0x14dc2f74b4d8bd6 0x2d3e1f0848c8a6f) (w 0x2d4604c80950a25 0xf2a594cb290c0d 0x2c8c3564b53802e 0x2d561b583b30762)))))))) (q (q (q (q (q (q (q (w 0x179a0a5c14b0215 0x2425abc0970132 0x192a5acc1c3036a 0x193a5adc2bd0192) (w 0x17b429e4b5d83da 0x123c3c74b5f8576 0x2d8e06482bc96c3 0x7b40fa8a0916b5)) (q (w 0x2d9624f878e96b7 0xba25b3c5ed1069 0xaa43b6821905fa 0x9bc135855896d3) (w 0x136447f879696d7 0x2db625784870982 0x30c06683c10e3e 0x1e4415d82c30a7a))) (q (q (w 0x2dbe0f88b6712d2 0x144404f81750ca1 0x1ac25b8c26d0a2a 0x2dc42628b738b26) (w 0x2db43c881a3071a 0x1c7c37687870f16 0x3441e083c30c9e 0xab415780c3019a)) (q (w 0x1e1c15d82c30a7a 0x7c43c48b670dda 0x2d963c48b6516de 0x14f429d842f0791) (w 0xabc06886470d3e 0x1e1c15d82c3055a 0x2d941f68b670dda 0x4bc0bd812a96cb)))) (q (q (q (w 0xbf407f812c96cf 0x2dbe04b893a96db 0xe4a11bc205046d 0x2dd60cf8b718542) (w 0x22f25b2c1f116c9 0x173449048bd85fa 0x191c34f83c89243 0x20842c8853a96ef)) (q (w 0x1e3c27589c896f3 0x1314276850e9393 0x2df60f882c296f7 0x7c415d85ed16f1) (w 0x2de65b287850c7a 0x16ac5bfcb3b0575 0x133c5904b8183e2 0x193c590c607098e))) (q (q (w 0x3442f582ad11fe 0x2e0e16182bb0192 0x17ac47f8a091641 0x2cce2638b329643) (w 0x280c2d485990d62 0x2c8415e80c90c9e 0x1e5c5c181ed03ea 0x1bb43c3878b16f2)) (q (w 0x229c02b88829643 0x26d404880ff16da 0x1e3437782a50546 0x133406689a696f3) (w 0x2e1626688d89707 0x18c209fc64d027d 0xaa441a464d8c72 0x193c4e486b0970f))))) (q (q (q (q (w 0xab415780d116ee 0xaec161842f0b36 0x1e2c0f8891d1156 0x2c843c886ed0f0e) (w 0xa944218b789393 0x18c258889d0476 0xc143c686ef0ae6 0x3fc17748438432)) (q (w 0xa8c4da809105df 0x26ea5bcc305054a 0xaec2878b6906d6 0x1e2411981e708c2) (w 0x1e4418288e91086 0x1e5410c8b791642 0x1e145c3876d1392 0x210e377878d16ca))) (q (q (w 0x1e54421805d0439 0x1bbc5c3876d1392 0x1bbe5b287850f1a 0x7d455784bf027d) (w 0x54c28882ad055e 0x12a456082c30216 0x1bbc38f80cd033a 0x2c843c886ed0f0e)) (q (w 0x3445048b72827f 0x1e1c3c581f10586 0x4fc26584c50dda 0x4fe41a8b210f22) (w 0x143a377c52d1551 0x864176484388c2 0x1314276851091d3 0x2aa60f889de9393)))) (q (q (q (w 0x2c862f985990c0d 0x1d8438d8ae50eb5 0x7ec1664b658ea6 0x258e222896296d3) (w 0x2dce143828b03c9 0x18a20bcc179126d 0x17a43124937868a 0x2e261f084ef0aae)) (q (w 0x108a5c5c033001d 0x1ad42b44b8d8e8a 0x26625c7c20103f2 0x2ac11c4b918be2) (w 0x86c17640ab846a 0x33c02581109727 0x36c2588486972b 0x15941ff856c972f))) (q (q (w 0x2e660c0810087ff 0xc2c0ed82691059 0x161a5cdc1ab070e 0x18c22ecca210bb2) (w 0x24446683b702fe 0x115c22a862c82ff 0x2e7e2798628973b 0xec25d0c59f1239)) (q (w 0xd3c51a4ba386be 0xc7c5ac83ae974b 0x2ea614e87a8974f 0xc5a5d5c29d0f45) (w 0xc8c1674bad864a 0x7dc0fe86da975f 0x2ece0ff888c9763 0x27d25dac5f11451)))))) (q (q (q (q (q (w 0x10ec23a4bb783fa 0x16c100823c9773 0xd1c2e386269777 0x2440c08940977b) (w 0xba410a8ba7054a 0x2e9e1af831f05d6 0x101a5dfc5a51225 0xba202dc05b07aa)) (q (w 0xa9a5e0c21506f6 0x3a153c2350156 0x1141764bc381ce 0x79c57a4bc58086) (w 0x2f1e07389f495eb 0x16845e4c1f11239 0x7dc0fe89f69797 0x16ec1228586979b))) (q (q (w 0x2f461ba862e979f 0xba25e9c5f10c49 0x12320c3c2ed030e 0xf1c4114bd589de) (w 0x14ac4bf4bd78786 0x2f6e231851297b3 0xb325eec2130ac9 0x16fc5c44bdf83fa)) (q (w 0xecc1518b5897c3 0x2b0c48f4be38762 0x168448e4ac39212 0x2f9e5f0876097cb) (w 0x22425f4c4ef1605 0xc9c30e4beb81c6 0x8541b882e897db 0x2fbe1af82e886e3)))) (q (q (q (w 0x185a1f4c04707d1 0x15c42b44bf18b62 0x271e4e385dc97e7 0x2fd65f18ae91369) (w 0x2fde2d082970bbd 0x15925fcc39b0c29 0xa944f24bfb8ae6 0x2ff610c8bf293cb)) (q (w 0xf5402d8bb90a95 0xc8431f454b8aea 0x2b3a5dcc3af076e 0x11ca0c0c31b0302) (w 0x176c2ec4bff886e 0x2f9e5f3875a8bb3 0x4b2600c7e50845 0x300e041805d0206))) (q (q (w 0xe32602c46107e5 0x127456b4c078672 0x2d9c0814c0981ea 0x30360fe82d09817) (w 0x6ac3284c0f81ba 0x30461c583930676 0x1b5a1f5c04707d5 0x1e3421146d7808e)) (q (w 0x220653788809827 0xf9a461c0831185 0x15d45dd43e7807e 0x16e2ba805a94df) (w 0x2eca5ddc2ab1581 0x344364bb38aea 0x2e3e2b88b8e90db 0x2a9a452cbc51149))))) (q (q (q (q (w 0x1f8c5524aa78e86 0x2c762fd8b1c954b 0x2fd25bbc3bb16ed 0xbe45d34bf585f2) (w 0x152e100854a974f 0x285a511c44d1445 0x27044f646c78d8e 0x272e22689ca93db)) (q (w 0x2caa50bc03b1579 0x11245104abd889a 0x2c6e2278b1a9443 0x28ba584c44d1611) (w 0xeec5eb4a2f889a 0x5fe5ce817e9657 0x1762438ca6d10e1 0x298c52e45d98892))) (q (q (w 0x29b61508b1e94bb 0x49256cc00d15b1 0x6ba58fc30500ba 0x3645d741af8d0e) (w 0x79414383808d0f 0x1df25d7c18705d2 0x5825ebc7fd068a 0xc5260ac1c300da)) (q (w 0x93418a4c178b16 0x9ec312424d86c2 0x96430343618c52 0x306615583110576) (w 0x10c42bf84bb0d65 0x7dc0fe89f28aff 0x10de21b84869837 0x143a60ec3650629)))) (q (q (q (w 0x17ec27686250baa 0x30860688a08983f 0xb6a611c4e11471 0x110c30c4c25869e) (w 0xaa44c044438c2e 0x30a62f888e2984f 0xff61fe856507d5 0x2742615c3370715)) (q (w 0x19e45884c2d8b3e 0x2c1408b82e88cf3 0xdc404841178436 0xd8c5f14b05830e) (w 0x2262574c31f15d2 0x18e45ce4be385fe 0x2f8c5e5875e985f 0x20a2618c7a1064e))) (q (q (w 0x1bc0b08c338186 0xeac2728087083a 0x2c17c877711c2 0x21e1938be30ebe) (w 0x15d418a81e30469 0x118457e87c1066e 0xa4c14f829708be 0x1bec22385df0bba)) (q (w 0x1f540fc85bf0f62 0x187430c85910c7a 0x21c2728c2f0fca 0xc9c3d08c310fb2) (w 0x30c631c8632810f 0x18f40e284df0a49 0x177c2ec85dc986b 0x21e04387dc8bb3))))))) (q (q (q (q (q (q (w 0x1f42612c2b11849 0x3b416f4c3781ea 0x115c31a4c39856a 0x7f434e4c3b88aa) (w 0x30f65f182ff059a 0x1a721c4c19b0711 0xb3c44c82cd005e 0xcdc31a4c3f85ea)) (q (w 0x30ae61582e89883 0x310e154834505b5 0xb7a622c29b10dd 0x72c4e04c47816e) (w 0x312639489c1895e 0x19ba625c3210c2d 0x39441e4c4d8356 0x115422b8c40907b))) (q (q (w 0x2bfe14d8afe9883 0xc941674c4f948e 0x5540f082d298a3 0x108418a831704a2) (w 0x29da0aac08f011a 0x26043e84c538672 0x186e193861a98ab 0xb3a62bc2fd12a9)) (q (w 0xbdc1684c5985ee 0x317625b860898b7 0x28f262fc32f15ed 0x3741654c6183be) (w 0x319626089ac98c7 0x3162633c32f10d5 0x30841614c5981b2 0x31a60a381429843)))) (q (q (q (w 0x114c22b81e30ad9 0xbec0df83ae98d7 0x1f8431e89c098db 0x30be61787e49383) (w 0x1f92637c30112e5 0x115c19b834f1862 0x16943034c3188aa 0x115c1b2863498e3)) (q (w 0x108420e8c1308aa 0x168c267860c98e7 0x20b60ec882c98eb 0x1f6263bc5710ad5) (w 0x2541fc4c79916e 0x115c2b8856298f7 0x31fe3ee8c7d88a6 0x15aa640c8b50fb1))) (q (q (w 0x31044024c838432 0x310663885f10fca 0x59430484bb14d9 0xb9a0b2c30d0716) (w 0xb6419b877705f2 0x157451480eb040a 0x1e8424f83e115c6 0x32162df85f11882)) (q (w 0x1f542568c650a3d 0x17c422884551492 0x319664287c10b7e 0x31943ee8c7d1901) (w 0x3a632c7d10be2 0x31fa640c2d103ee 0x12b43e887c1190a 0x187c3018c650c7e))))) (q (q (q (q (w 0x32143e84c6598f2 0x321663c8c7d0fba 0x114c2288575124d 0x249c64287c0924f) (w 0x1952632cc7918ca 0x1e8263cc0c7019e 0x31943f28c4118e6 0xbe41744c419296)) (q (w 0x1f0402d869c98cb 0x114c22887d107c2 0x814484855d0fb2 0x1f742df895518ca) (w 0x30ec3f282f912d6 0xac461882da88a7 0xc52632cc410fc2 0x31943c68321158e))) (q (q (w 0x1ddc62087e10842 0x318a632c453040a 0x2f8c34e8c7383fa 0xc1462087e10656) (w 0x18cc51b87e48d3b 0x79c11983ad0fa2 0x4940e587d50576 0x30c4158845508ae)) (q (w 0x1d7c1828c410fc2 0x122c3e843ad8d3a 0x1f5450784611606 0x1f04024818d0396) (w 0x2c643e8445780c6 0x1f7424b84af0faa 0x115c63e87c10252 0xeb43ec804900c6)))) (q (q (q (w 0x20a415d80c303e2 0x1a743af89ff01d6 0x30c41588c65060a 0x31043f084530eee) (w 0xeb462a8728875b 0x31043f082b11862 0x1aaa1d6c4530eee 0x21c0a144538caa)) (q (w 0x23c046842104a2 0x21e62087e1070a 0x10840438c6b04a1 0x1f841908315011e) (w 0x1e3419083171882 0x21e62087e1075a 0xcb43c68bbb0e89 0x1d7c62087e10642))) (q (q (w 0x30f462087e10656 0x14e40f68b2a875b 0x23e437d84470a76 0x15c42b987d90f82) (w 0x1d7c4fe82050ad6 0x143c39484c10d3a 0x3e407b8a2101ea 0xd7c24785c30eee)) (q (w 0x17ec31587dd0642 0x247c3c685e90bf2 0x283c51b88e309de 0x1f843d886fb0faa) (w 0x115e04383371882 0x1d7a245cc411381 0x1ca407a89ff075a 0x21c22b83370916)))))) (q (q (q (q (q (w 0x18f45dd8c48875b 0x11542288c350e8a 0x30fa245cc410fc2 0x1e34245875f0656) (w 0x115c1d6877706be 0x1f440438c410fc2 0xeb62338a7a810f 0x31043f08087185d)) (q (w 0xcfc61d87e4810f 0x1792245c33708af 0x16f42c3456b8132 0x1a7635083e28b0f) (w 0x1ec604388050f41 0x30123e8c5731905 0x10742da491f87c2 0x25724e0c5350842))) (q (q (w 0x115c3d04a7b831a 0x115e3d88337010e 0x2c663ea81a313f5 0x1d12617c5a11551) (w 0x130427284d91632 0x1ca258ccc410fc2 0x66c3ea89e3095e 0xa741c98969031a)) (q (w 0x31043f083270e8a 0x16fc63f4c319632 0x11843ea86370fca 0x164414e85df0bce) (w 0x2c6461886190c3a 0x1f843e08c2f0fb2 0x1e3404387a11882 0x1a2c52347c188ae)))) (q (q (q (w 0x24242ef820b0542 0x1f7448e85bf03da 0xd141a387770fa2 0x147c3ec86370fca) (w 0x114422a84ad124e 0x31043f086fb088e 0x1f043d880870f42 0x11462588728888f)) (q (w 0x1ca422ac1a912b9 0x27043ec89270962 0x1f543e080870f42 0x278a223c591088e) (w 0x6340d1819b08a2 0xc9c3a2829d0726 0x31043f084470c3a 0x115c3c680870f42))) (q (q (w 0x25e43ea44478f82 0x111c27284d90e8a 0x21c3d08c410fc2 0x114614e88d4888f) (w 0x122c1c7415582aa 0x122e3c6829d08af 0x68c245832502a9 0x139426c87450faa)) (q (w 0x55662087e10f42 0x1f72245c3390715 0x187c52b838112d6 0x1e343d0808f011a) (w 0x1d7c04381548df7 0xcbc62c4155888e 0x68c0d487450e52 0x1f945ce86370faa))))) (q (q (q (q (w 0xa7418386fb08ae 0x1e8417a8c410fc2 0xb340ff85b488af 0x1e34192861d0df7) (w 0x108420e82f508ae 0x1bea22bcc410fc2 0x1f841928421083a 0x216c3ee46fb9882)) (q (w 0xe0c18a8ac718ee 0x23c04684210c3e 0x42a046c7a1053a 0x283c3ea81a9186e) (w 0x30c04687e50c6e 0x10842da81ff05a6 0xc9420e87a10eee 0x1ca42c88c410fc2))) (q (q (w 0x187430c86fb0606 0x115c62087e1064a 0x234403878c811b 0x1d7c0aa84570eee) (w 0x21e04387a1088e 0x2b8a046c0f50921 0xcfc1c6408f81ea 0x13942708b8c82ab)) (q (w 0x1d3c2718a86883b 0x10a42894421883a 0x139439c44478a22 0xf5400744578f02) (w 0x1ca607588c88df7 0x3a23a2c0c70ca9 0x2cc11d475f8012 0x2e3c4a44777815a)))) (q (q (q (w 0x1e8604384228f1b 0x108e04389cf0845 0x2421ecc3d9090d 0x21c1b14091810e) (w 0x1ec6043883286c7 0x22923e0c0871089 0x21c46347d1810e 0x1f6604388cc8fab)) (q (w 0x26ca1bcc08706f1 0x21c14047dd810e 0x1f8604389b48503 0x2d6210ec0870439) (w 0x21c5fa47e5810e 0x21160438ba69067 0x5e242dc08716f1 0x21c44d4179810e))) (q (q (w 0x22960438b049137 0x1e82043c08715d1 0x13843d048c787ae 0xaf246ac615119b) (w 0x16cc52649278186 0x26ce1e083f89293 0x2c924dac33705cd 0x5d458149c184da)) (q (w 0x283e0b8810e93c7 0x2ba63fb84df0ea1 0x1b42582cb551151 0xf4c2434b198b12) (w 0x2d6610d8a3c96ab 0x23425bcc3d3001d 0x172c4544b9d8c72 0x2e9e2d986149153))))))))) (q (q (q (q (q (q (q (q (w 0x16c43d04bf589c2 0x30d626e8ba69863 0x30de26b84ad11a5 0x300221bc4370a51) (w 0x231c2a34c3b89c2 0x30fe10a8090987b 0x16c4620c5b30f41 0xbc262ac8891893)) (q (w 0x10b41f94c5986ea 0x31ae2d8854898cb 0xbe4422804517dd 0x31de1968832908b) (w 0x15b2582c6391609 0x1b5c2b24c7d8b96 0xbf44744c7f8ada 0x320e0de812e91d3))) (q (q (w 0x2e6a642c05f0121 0x17c6414b9b8332 0x14e029812e80bf 0x1b6100806d0069) (w 0x1f52460c2111181 0x2ce2643cbc50fba 0x16e463f4c8989ca 0x321e17e8c869917)) (q (w 0x4ba646c2fd05d9 0x12bc0974c8f8902 0x324e05c89349923 0xe2a64ac1bd0121) (w 0x32661a08c978532 0x6de0e381b70121 0x326e10c885b0475 0x21ba64ec21910b5)))) (q (q (q (w 0x2e45cd4c9f95fe 0xfd4485804e9737 0x8640fb8bae9217 0x2a7c09d4ca185ea) (w 0x2a7e321886a8277 0xbb2651c0d713e1 0x15ec64f4ca5936e 0x329e26184c9193f)) (q (w 0x32a63f68a430f2d 0x32ae3a38a430e75 0x1eca610cc210575 0x289a656c3bd17aa) (w 0x2fc15e4a278896 0x2b2a657cb1101f6 0xc9c54f4cb18692 0x2d8e1578b629967))) (q (q (w 0x32d60c8819f0ca1 0x2f6a09ec13d0181 0x5c42474cb78342 0x8ec1498c2a9973) (w 0xbf410c80630ae6 0x324e00e8c929857 0xba465dc3371009 0x20aa65ec2fd0432)) (q (w 0x33063cc8cbf83e2 0xe32661c0d71121 0x331e0d18cc592b6 0x3292664cb030eb5) (w 0x1e8c2778ca58432 0x32f43d687a51997 0x1e4a65ec49705fa 0x32a445b87e91486))))) (q (q (q (q (w 0x333e22882ea999b 0xc52668c28f18fd 0x32120f1c2f103c6 0x6ac3354c858082) (w 0x32c4315838d0b8e 0x32bc33e867b189e 0xfc2494c4f9962 0xf843a04cd38076)) (q (w 0x124a66bc74d19ab 0x2d3c3ce4cd989e2 0x1e8c27784b119b7 0x337624b8cbd0f52) (w 0x2d3a66fc67d01f5 0x1fb43e58ce189de 0x339613d855c99c7 0x2962673c5090719))) (q (q (w 0xb9a52cc7950bfa 0x325261fc9d5187e 0x6f40924c958366 0x15c4514ce980ba) (w 0x1e3a451c2fd0082 0x554675c78919c2 0x36c4518125031a 0x290c3b048a385fa)) (q (w 0x17f46754ced8eaa 0x32cc4514ceb8c52 0x33844f848a3892e 0x2441b988a70db2) (w 0x236c020805700ba 0x213c0924cef85fa 0x123a677c2fd19de 0x23c46774cf1995e)))) (q (q (q (w 0x33843b04cef85fa 0x171435b4cf38eb6 0x2bec33789c90c4a 0x111c53587010e8e) (w 0x33de48282bc99eb 0x229c36c8b4f13e1 0x30c06f8cf7066e 0x125c67982fd19de)) (q (w 0x118c5a28b8899ef 0x111c3c4878f0dda 0xcfc1a38a6b0a26 0x29dc65881a31392) (w 0x228c6568cf71956 0x68c6674463892e 0x118c52c8cb30e9a 0xe2a231c2fd197a))) (q (q (w 0x17f418681551736 0xaec00e82ab067e 0x26ec451c2ab057a 0x1d8438087b31966) (w 0x2d1623184ef089a 0x34428a84cb130d 0x17b429882bd145e 0x188c17382050ab2)) (q (w 0x2d8c1c68337068e 0x1ecc3e187470346 0x125c3f587610e02 0x13bc276844d05fa) (w 0x118e65e8463168a 0x27c57d890110dd 0x12c42314901868e 0x28be2fe8b6088c7)))))) (q (q (q (q (q (w 0xcfc3c48b410f1d 0x28be52c8a2f0c52 0x1d8438087b31145 0x28bc4dd844d09de) (w 0xe341a38cf49377 0x1d1c0d18cb71962 0x32b42478b418f86 0x2d1424787ea968b)) (q (w 0x27c429989d6968b 0x8cc10282110ab2 0x1ecc3808c2103ce 0x275c14d8a4693af) (w 0x25a4149838d0c46 0x1c043a381a316c6 0x113427787eb0ec2 0x125c4dd8cb3168a))) (q (q (w 0x118c075811f0962 0xbaa231c2fd197a 0x268c3894b6185fa 0x2d8419b83730122) (w 0xbf406d8ce911b6 0x298c2e286569713 0x2f4c65784310986 0x32c448989ad0be2)) (q (w 0x29646768cad1952 0x2cbc3e54657945e 0x298c24685c507c2 0x30c15e85eb1492) (w 0x2d04657867b19de 0x4146798cad1962 0x2e443a64a2f85aa 0x2e245a28a2f0ffe)))) (q (q (q (w 0x195e16a81050cae 0x14241c6833716c1 0x195c27787ed135a 0x195e2318cbd092e) (w 0x171443781ab17b5 0x2ef465884c90986 0x1f0c2f889ad17a6 0x123c3e787ed0e02)) (q (w 0xd846534a2f995a 0x26b45e989131962 0x1c343ed87ff0be2 0xe4a517ccad145e) (w 0x181c4d685091686 0x1fb438087b30be2 0x113427684f309de 0x12c432b80eb145e))) (q (q (w 0x118e65e849708c6 0x24232bc1ef0c9d 0x33a446d8b6106e6 0x242517c2fd01b6) (w 0x35c67481250366 0x336c3d14a6380ae 0x32f43d484970962 0x13bc3d14b4388c6)) (q (w 0x338a231c4631686 0xb3c19288f11346 0x125c23182fd01c2 0x1e4c1028bd89687) (w 0xcfc173878f0f12 0x125c5a18ceb066e 0xbf407082d103fe 0xc943ff4b4388c6))))) (q (q (q (q (w 0x1fe452188b70f2a 0x13bc4f84b898fd6 0x7f40ff8b891686 0x38416782d103ee) (w 0x12c423182fd197a 0x2e2617e88b89687 0x2e6e0fb81fd13e1 0x2d0c02181191711)) (q (w 0x221a08cccdd08c6 0x324a231c1f703fa 0xc34417830b03b6 0x17f419f82ab1056) (w 0x51c51787911687 0x1c1c38287b5020a 0x192c344820a9713 0xab45de855b17b7))) (q (q (w 0xaec06885eb0bda 0x229a649cb630586 0x2c541734ca786e6 0x286a654c3370c46) (w 0x261c2ad8b6b03b2 0xfdc1fa84270042 0x6340cf81250092 0x324c654838d0716)) (q (w 0x2d8c24684f509ee 0x1f141f08b890e92 0x1ed43e982fd05aa 0x12c43f384970e0a) (w 0x84457a838a995f 0x1d244fc8ca91926 0xf8406d80df091a 0x1ed417e82d50f8a)))) (q (q (q (w 0x48c3f384970e0a 0x48e3f984b1195e 0x1f9c24b8ae30f89 0xf54036854a95eb) (w 0x26c14a81ae87ab 0x2bd22a5c38d0716 0x1d8c09180eb0962 0x4643d28cbd0fe6)) (q (w 0x7dc0fe89f88247 0xbf407082d115eb 0x295208cc1230232 0x114461f41239396) (w 0x33a4092818d0366 0x2f2c3fe41b385fa 0x7642ad4caf8aea 0x336e4c38935199f))) (q (q (w 0x336c66ec0b70921 0x20ac41784270042 0x1243cc83f507ee 0x4140a381b3145e) (w 0x1c5c3f187bd0e2a 0x13c433c41b387c2 0xaf4246849101a2 0x8142ad85ed0a66)) (q (w 0x2d8c1c6833705ce 0x4140d987510346 0x1ef438a82fd05aa 0x267a0d9c3e1134a) (w 0x12c43e6867987c2 0x229a517c4971002 0x1d4436d81a308a2 0x28bc0d980db01be))))))) (q (q (q (q (q (q (w 0xbf424b84b10f9a 0x1fdc65e87ef1002 0x1ff2228c1190f5a 0xb440f381ff17ca) (w 0xbf4228876b01c2 0x46608c8cbd1002 0x268c1c681a30e9d 0x13bc24d848e88a3)) (q (w 0x27e04f8512945f 0x144c22388111201 0x126c1c98cb1071a 0x2dda480c1a309de) (w 0x13bc52a4cbd885e 0x338e2f887a319b7 0x1d52675c3250599 0x2e443a34ced9486))) (q (q (w 0x33ce24d8cef8fda 0x315267bc5a50c19 0x19f46784c558ade 0x2efc3d5467d8cd6) (w 0x1d345f0874099e3 0x2b0e2df8ac299f3 0x313e3768c4f1375 0x322430a85b1118d)) (q (w 0x33ee08c864309ca 0x1fa43fc8be10f8d 0xfac1ea4cfb99f6 0x15d4460800f01ae) (w 0x17a1eac2fd00c6 0xc9c47e809101b6 0x1edc451879306e2 0xf543b287d70e12)))) (q (q (q (w 0xbf45e2811919f6 0x1744eb8a469147 0xcdc31187d50126 0x2d8c149838d1682) (w 0x1d1c40689690346 0x1fac3e787010f66 0x335a4ebc2fd0ec2 0xbac19b8bd514ee)) (q (w 0x13bc4068b4501d6 0x2f144ebc9d705fa 0x1bec2044b4185fa 0x18c17e85751182) (w 0x1d2c48087e88df7 0x1fe43eb87090f6e 0x228c5a083eb0df6 0x228e17e8bc50232))) (q (q (w 0x23063f581f11155 0x112c6598c4f14b1 0x2304277848d1486 0xf0416a8105101a) (w 0x3382460c1191912 0x1d9c3ad8761101a 0x2f144eb88a31182 0xf0429f48c185fa)) (q (w 0x163c2c88c8913af 0x2ebc143828f03ce 0x8541b887d50f42 0xf4c1e68091001e) (w 0x36c644805f16ce 0x228c17e8bc50232 0x33d2143c8c100c6 0x81404985590c46))))) (q (q (q (q (w 0x2dac19b82e90faa 0x32c40d18969071a 0x2b0c65682fd0e8e 0x291a311c52b05fa) (w 0x814049855b0d3a 0xe3419b82e90faa 0x1f3c38087470346 0xbf429586230936)) (q (w 0x2de4202462387da 0x144c19b845912aa 0x13bc24d81a3071a 0xbf431187eb0e9a) (w 0xa1c5e283eb00c6 0x46417e88a31182 0x188e020812a850f 0x10261e885750811))) (q (q (w 0x174641469d80c6 0x61c174828f0122 0x86417e80db18fe 0x46414382fd178a) (w 0x13bc17e8ca4830f 0xbf466387469147 0x126c45148c18432 0x2e3c45e48a39182)) (q (w 0xa1a460c2190ae2 0x221a0c3c1871146 0x2284095828781be 0x1e744db806305fa) (w 0x1e8c277849b169e 0x332a52cc1190f52 0x2964561c7a30936 0x1f420c3c2fd030e)))) (q (q (q (w 0x36c17e812919d2 0x26ec1ea8ccc94b3 0x4bc0de809106e2 0x3fc07580db05fa) (w 0xdc44dd41bd94b2 0x6f402e80630122 0x2f1452c80eb01fe 0x6f60c382fd0232)) (q (w 0x10242f888b50fd1 0x126c40687ed00c6 0x61c1f58119037a 0xbf44788450837b) (w 0x33cc67784ef136e 0x2f4a0dec187037a 0x26b466285091916 0xf5642e82190fda))) (q (q (w 0x6341b881550f1d 0x18c02f812f0122 0x3fc1ea849b101a 0xbf406d8a5901d6) (w 0x4640de8bc51146 0x1ea20dec18705fa 0x6f456187ab19c6 0x1f520c3c2fd030e)) (q (w 0x152c3e2833700be 0x123c24884f707c2 0x41406d8b8901d6 0x1c1c38287d305fa) (w 0x51c3f987630f4a 0x6f60c381190fce 0x6341b881550f21 0x17c5b3812f0122)))))) (q (q (q (q (q (w 0x6f440680db00c6 0x1e9438382fd0232 0x213c09641bd830e 0x2d3c1f0899f1952) (w 0x156c2e28b4887ab 0x109c01089870aae 0xf5402483f507ee 0xf845a78c9309ea)) (q (w 0x1fc21eacb6305aa 0x18c20484519796 0xfac1ea87c51147 0x1f4c17e81190fce) (w 0x1fcc3d287050f6a 0xfac451880c87ab 0x4640de874907aa 0x6f60c387f30ec6))) (q (q (w 0x27e40488cd112a9 0x15c02e82ed01fe 0xf5610c870705fa 0x63409780c316f9) (w 0xfa45f987f1198a 0x8643d282fd1856 0x61c3b181bd07aa 0xc4c0f241878232)) (q (w 0x6f61088955175e 0xc4e2ac85e914a9 0x4ac16880431035 0x38464043d581c2) (w 0xf561ea80570082 0x4640c388a385fa 0x23c659e8666830f 0x24d24ddc5950c12)))) (q (q (q (w 0x6ca52cc01d03b2 0x4ba0d9c3e1133e 0x6cc3e6806314f6 0xbf440087ef1322) (w 0x36c451876b0fee 0x2b0e0f88b5e94f7 0x200a59ecc890782 0x2fcc3fe8b3d1702)) (q (w 0x29ec10c8c2b07d2 0x1eb408c88a30ed6 0x12940d94a7b830e 0x229a0d9c8a30ed6) (w 0xbf406f86db133e 0xf841c683370366 0x68c3e684a50fde 0x32bc20541b39002))) (q (q (w 0x4bc5b381d30162 0x18c451876b05fa 0x1b6c0f388ae967b 0x2cf406180df0586) (w 0x18c1f583930526 0x68c17e88010366 0x1dac53d87510fee 0x61c3d681191146)) (q (w 0x46410c8cc48233 0x1fdc53d87510346 0x4660c382fd0f5a 0x61e1a2833f0ed9) (w 0x6ce2f786210ab1 0x159a53dc3e715f1 0x27a57cc5b9040a 0x2740d7409f8136))))) (q (q (q (q (w 0x114e22983e4967b 0xf725a0c5f1126d 0x13bc5a0402d805a 0xaf400f83ca9683) (w 0xec01e82e0968b 0x2de60cc8c4c9693 0x18aa5c4c34514ed 0x1ba52dc9fd14b6)) (q (w 0x60c0a14bd58106 0x18a42fd8b1a9857 0x16fc1894c4d8c56 0x26b467389368627) (w 0x2882627c5f1068a 0x2054315851304f2 0x17ac2fc85fb05b6 0x126c2778345126e))) (q (q (w 0x1da45a087609903 0x320e62787ec9683 0x30ae18a8c2b0631 0x324e3dd85f114c1) (w 0x210a4a4c5b11291 0xaea652c4ef0932 0x27ca654ca0903d2 0xc0c1928899181e)) (q (w 0x7a40f78934995f 0x113c226862a998b 0x2bde1818af6998f 0xb2a62fc30318bd) (w 0xc0c19780d91736 0x226463988869997 0x33360ec820c98e7 0x287a668c0570255)))) (q (q (q (w 0x19f266bc5a108c2 0x18ac1c5826f013e 0x1de427787750dd2 0x2d6c610467d9962) (w 0x1ce25adc6670ca2 0x289c2464a9f953e 0x24041c98be9013e 0xd241a38a9f0346)) (q (w 0x1de4404867d09de 0x1dd43b886e9020a 0x25e439c49018232 0x202433e8187064e) (w 0x240608c81051202 0x261452cc0b714b1 0x32b46218ac514ee 0xd141548947057a))) (q (q (w 0x4144808497153f 0x24040828a9e97d3 0x2b1452c882899c3 0x1b8439f82bb1886) (w 0x2e1c3f44a598552 0x2e2452c8c8907a2 0x2404082849b101a 0x1dca480cce117d2)) (q (w 0x1db252cc77917c2 0x1d4c3bc8caf1486 0x332c53b87469487 0xc9c6764be98ec2) (w 0xd145f4864310d6 0x317c48081191486 0xc0c6288caa97d3 0x24045f4873701c2)))))))) (q (q (q (q (q (q (q (w 0x240408c8a431712 0x290e18182ce9203 0xf525c4c5fd126d 0x33e43a343d58606) (w 0x292464f891297d3 0x13242618349068e 0x1de42f889ad0cfa 0x1ba43b887750f02)) (q (w 0x2d065a087528cfb 0x320a33ec8090cf9 0x19f40828a9f0936 0x240408c8b41020a) (w 0x38437588b88cfb 0x2e243cb48098606 0x32040d1874f0d0e 0x1eec38887ed09de))) (q (q (w 0x19f44048c4f0606 0x151a33ec1191202 0x32dc5ad48098ae2 0x20243d381ed126a) (w 0x740f38a5b06aa 0x3e43d482bd0576 0x123424783e101ee 0x1e6c3cf810508f2)) (q (w 0x126c27782a90de2 0x1e7408c876f0f46 0x240625883e90cfa 0x24d43258cb70ccd) (w 0x76407b80f904f2 0x13bc4fe89ff0c56 0x7a43254a5b803a 0x1cf465b8b630cce)))) (q (q (q (w 0xd5c1aa87851966 0xaec00e8a5b069e 0x1e6c3cf8105057a 0x126c27782a90de2) (w 0x19f408c876f0f46 0x10240f887a694b7 0xaec031848d07be 0x4643b782a90936)) (q (w 0x13bc4808a5b0f3a 0x144a480c67d0f46 0x20d43d34a5b98f6 0x1d5c4808cf0953f) (w 0x19f437988bb0cfa 0x226460789f88cfb 0xa745184901864a 0x240618189009683))) (q (q (w 0x64404d80d11435 0xaf405b81d904d6 0x27fc621838b071a 0x1d241548345130a) (w 0x4643bd8cb31713 0x152a607c67d0f4a 0x51c3f3893709ee 0xd1438287d3020a)) (q (w 0x19f43d281190ef6 0x303c3c885fd1712 0x19f408c877b0f4a 0x24de2a683ea8a97) (w 0x2d6a580c5bf1601 0x201c3c84b898322 0x152c3b187a51202 0x152e08c867d0ef6))))) (q (q (q (q (w 0xd142f785511885 0x81464545518552 0x24061a28c430c4e 0x24022a8c5f10aa1) (w 0x1dec2a887f30be2 0x152c3fa87a50232 0x22ec3b1454b8cfa 0x152e33e87070a96)) (q (w 0x27f404d826b1059 0x199a04dc38b071a 0x15460f4864b15fe 0x261407b801d0135) (w 0x264415e89ff102a 0x1f8c3de87150fde 0x1e6233ec7f70552 0x1eb433e83391966))) (q (q (w 0x19f62a581190f06 0x2612416ca770fed 0xaf45b180d10aa2 0x1d4441683430682) (w 0x1f8c3de87150cfa 0x1e0c3d682a90fee 0x24c233ec1190a96 0x318c36d482d90a2)) (q (w 0x22ee18188991762 0x1e62480c30311d5 0xcbc192875118a6 0x1e0c3d687f71176) (w 0x152c33e876b0232 0x9742d78b2c8cfb 0x27fc05b809a9323 0x17d44c8409b803a)))) (q (q (q (w 0x2614304860d0be6 0x26463f187bd0e2a 0x2b342ca8c451659 0x261404d8341181f) (w 0x264426484c3159a 0x1f8c3de8715057a 0x19f440182a90fee 0x152c3d681190f06)) (q (w 0x310e14a8c0e9323 0x17cc2fa85af165a 0x1ef438a86090c1a 0x4643c187f70fc6) (w 0x152c3d6867d1006 0x1e64621848a965b 0x1ef438a88bb0646 0x132426187510fc6))) (q (q (w 0x26443b58b2d099a 0x19f440181190f06 0x4662a587f70f5a 0x152e2fd84ed0c51) (w 0x19f604b80151649 0x43a45dc6a30791 0x16cc30e499196a2 0x310e13b8558965b)) (q (w 0xb3a5dbc1f7176d 0x139c5964c4585ea 0x313e0d28666965b 0x155a629c1fd0dc5) (w 0xe3a631c3bd077e 0x3fc642438f8536 0x12cc3e08129025e 0x2bb614e8aec98f7)))))) (q (q (q (q (q (w 0x272a640c05d025d 0x12c01149cb88ba 0x26a011c06703e6 0x1b2c27c4c8382ce) (w 0xeec1df8538990b 0x7760ee820c9917 0x175c1c54c9f8616 0x2a460ca8a908baf)) (q (w 0x2e22655c4df11bd 0xe2c1c682a10532 0x2e260ca8c4e8543 0x207433986890419) (w 0x313e29c8aad0a5e 0x17c431385d70c0d 0xe3e0d2838e8baf 0xe344148c831309))) (q (q (w 0x2aec16e4c83958a 0x332e0cf83929967 0x8ca670c2af0579 0x11040164ce380ba) (w 0x11061958be2805b 0x330a5f1c6371869 0x71c58f4c3581b2 0x330e1948970963f)) (q (w 0xfa2513c03f144d 0x15403643fd87fa 0x1b626b843680ab 0x31ca21bc00914c5) (w 0x17fc5e74a638606 0x22965e288a4979f 0x2cf2377c3bf0ddd 0xbe464d4b3d8892)))) (q (q (q (w 0x8e1e3802298e7 0x30625e7c597179d 0xc946154c198bee 0x6f60fc81bc9857) (w 0x1542011c0cb0045 0x32bc3a9455183de 0x8fe2c8823e9937 0x5bc0b6890505b9)) (q (w 0x17f464f8c24995f 0x17ac16e4c258562 0x179a532c16714ca 0x24b44c04c9f967a) (w 0x22644ea8860925b 0xc9417a82cd059e 0x275617a896a90c3 0x156a673c21905e1))) (q (q (w 0x150a677c03f007a 0x5ec0804cf1918e 0x294459687a099e7 0x14a67cc32719eb) (w 0x1c66f405381be 0x33ee0f4882299bf 0x121a67ec5bf0aad 0x2d5267fc3db01be)) (q (w 0x2be41704b5581be 0x124257cc0f5125a 0xa645484d01820e 0x341625b848c9a07) (w 0x1b8a683c32312e1 0x39c4fb4d0981ce 0x34362d186b29a17 0xe601f803907ed))))) (q (q (q (q (w 0x24a201fc0f50fd9 0x3d453e4d0f853a 0x3446298855694fb 0x344e3f68be10f95) (w 0x16762d7859d0d6d 0x26b42ca84310d65 0x130c2ce4d159226 0x7a432a859c9a2f)) (q (w 0x346e15889809a33 0x33e268eca510f41 0x162c18c4cf989ca 0x13cc482830c8633) (w 0x1fa268fc5fd026a 0x7e435a4d219302 0x349647f89809a47 0x2bc2693c5bf15d9))) (q (q (w 0xc9430e4d2989de 0x2bbe57785109a57 0x260a42cc49d10b1 0xb6c16e8209040e) (w 0x34be00489f49a5b 0xb0a654cca90c9d 0x90c4834d3183de 0x167c4a24243856e)) (q (w 0x241e13d85de856f 0x1aa4a2c58d158d 0x6613182610032 0x1ae3d9870110dd) (w 0x2a8a130c87513dd 0x1aa551c86f14da 0x17cc551406b8f9e 0x5a453f4aa38bea)))) (q (q (q (w 0x66139801894ff 0x173a699c1a516e1 0x1e02144c58d0512 0x255c30e4d358672) (w 0x144c2dc89e092af 0x25c4204d378bca 0x2ba4197861c9a73 0x2ec41664d3b8ea2)) (q (w 0x34fe60b8ac69a7b 0xba26a0c2f51789 0x1b1427d4d4386ea 0xaa4155876c9a8b) (w 0x35265f18c309a8f 0x22d26a5c8290ef5 0xa5469c4d4d8bd6 0x17642ff886e9a73))) (q (q (w 0x2d760fa8b5c8bb3 0x7a44c281ef1649 0x76c1234d4f930a 0x2a8c219826304ca) (w 0x16542d2860d0c0e 0xaf40638ca8848f 0x2a8e21486b284cb 0x2d2e19d80cf1695)) (q (w 0x17ac35884c30c11 0x9926a8c2bb164e 0x17d459742659412 0x30143d74d538d62) (w 0x15226aac3bd0776 0x3344144d57918e 0x181c25d8d0c9ab3 0x5640c285229a1b))))))) (q (q (q (q (q (q (w 0xa6c50c8830830b 0x91a50cc1a90726 0x26ea123cb890d22 0x2eec686469194d2) (w 0x16542fb8c191166 0xd041a182469377 0x91e4a588050726 0xe4c1a181a51a9d)) (q (w 0x33ea6a7cc99100a 0x354406780c70986 0x5d453f84470a22 0x33c4174cfb8352) (w 0x33ec328893b04ca 0xa6c14a88310b2a 0x33ee25481a90726 0x159c2d5891d0e1d))) (q (q (w 0x26a435a86ff001e 0x25c418a822b043e 0x79c0ff81f703fa 0x123a10fc83d0646) (w 0x3d4251866b1a8a 0x123a115c7470e86 0x3d425185f518ba 0x8aa35ac747154e)) (q (w 0x1b842ca86b50826 0x17d427d848e8457 0x167425b848e8d6b 0x1b1435a86090c0e) (w 0x3d435ac66b0cde 0x2d2435786c91736 0x20f419b81f703fa 0x1abe282861f043e)))) (q (q (q (w 0x1b2639c8c1b1079 0x17dc158833904ad 0x1d0e158899284af 0x1bb43c5829d048d) (w 0x7f450a42478f0e 0x8ac41e86af03ee 0x41412b82471932 0x6540cd85050c3e)) (q (w 0x2b44303422b834a 0x16944028337043e 0x25740cd822b0e72 0x8ae1de8490843f) (w 0x1ad4225844d0925 0x1b941548946848f 0x128c1158c99048e 0x7bc593425781ea))) (q (q (w 0x9dc672426584ca 0x1ecc6a787608d5f 0xe143808bab0f9e 0x25740ca81a504ae) (w 0x26ec483893a84af 0x25746998805032a 0x1f9c07a82468d6b 0x1eca3c5c7b50e0a)) (q (w 0x29d450c83bd1032 0x2a3a4c9c1a914d6 0x264c3c549bb8686 0x28444dd8c991a66) (w 0x20dc364478b820a 0x187c183893b02ea 0x1a42364c7750dd2 0x1dc4364876d15a2))))) (q (q (q (q (w 0xa6c0d487750dd2 0x1a464188aeb052a 0x1e2c282821f04ad 0x284c34842578c3e) (w 0x87e10f81050ef6 0x1ad2131c43304c5 0x1d4c2d2829d19f6 0x1ba43b8861f043e)) (q (w 0xfe210fc2570eea 0x283a1e2c04b078a 0xbcc174443382d2 0x7240db81188d23) (w 0x1b260b989fe8d6b 0x5923c5c0e11921 0x15fc30441658bee 0x17dc303830b061a))) (q (q (w 0xbd46a088b88aff 0x264e4558792906f 0x1eac3c2898b0f4d 0x284617a8c0c941f) (w 0x5840a2802b17a9 0x146c3174a1382b6 0x162c129451b8c6a 0xb8e1bd82e303ca)) (q (w 0x1c2a547c0e5106d 0x22e456a8bcd1316 0x394167832f03fe 0x15c00746878d0e) (w 0x1a1c1684ad58082 0x10c311468781ca 0x2bae605812a8c47 0x27da5eac21f1799)))) (q (q (q (w 0x3140884c0b9296 0xd7407a822a981b 0x10ac2f985f710de 0x19ac34b860d0c12) (w 0x19ac362851509fa 0x14440ba8a6b14ea 0x17ba115c1a90952 0x43c00980d50176)) (q (w 0x38c44344fd8216 0x18ac1368afa8d8b 0x3e45134c5d8c4a 0x182a648c48f091a) (w 0x246a305c5ab0bee 0x9d43134ce589de 0xb0a13ac3510616 0x118c3ab835183ce))) (q (q (w 0x93c18a4cfb8186 0x14de29b86069a8b 0x353e15585f71056 0x2bb26a8c3cd0f41) (w 0xbd44754d5b8b72 0x1e842d985489abb 0xd8c60b4d5f98d6 0xe340c88a6c9ac3)) (q (w 0x34426b1cb330716 0x13243584d118b76 0x1c626b2c5950c1a 0x31ac3d04d67907a) (w 0x35ae12e85e49ad3 0x17925f6c4e517d9 0x18a2203c40708b2 0x5be1a9830d02de)))))) (q (q (q (q (q (w 0x21226b6c4ef0925 0x18ba424c931125e 0x1ae26b7c3150512 0x166430246b98d46) (w 0xc8c39e45998be6 0x35ce41587849ae3 0x30226bac47d0c29 0xf6c2434d77819a)) (q (w 0x267c1764d7981c6 0x1e14193873c9af7 0xaec16182ab019a 0x35fe00e8b249afb) (w 0x1b6c2208a930f59 0x1cd4072875101ce 0x11ac45f4d8181c2 0x162c12987a1010a))) (q (q (w 0xfaa6c1c4d9095a 0x2a420684050ac2 0x10f4469846b117e 0x62c108837e8ac3) (w 0x18dc564862f0c5a 0x7942b087a10b12 0x12b426c86371042 0x27cc6a0800e8ac3)) (q (w 0x1b8c443829d0712 0x360c2b08ae1178e 0x186443d83250592 0x39c6c086371042) (w 0xb2626c80e101ca 0x28fc206855f0809 0x11ac0e780850152 0x16243d0843d11a6)))) (q (q (q (w 0x12b4318862f09fe 0x2a631b882109b2 0x27b20e7c29d0721 0xddc0748009109e) (w 0x136425680a9066e 0x287a054c6371956 0x55c1bbc52908b2 0x164425680a90662)) (q (w 0x136431b86191042 0x2f8c1e88d688153 0x1d5c67d8aa90f4e 0x18dc41085910152) (w 0xe5461b84228153 0x208430c80a9074a 0x20820abc4d90c6e 0xfaa1c4c637139e))) (q (q (w 0x9c0bf84051242 0xe9c0e680e90012 0x12b421e88d308d6 0x2e7426c86370c32) (w 0xe643af89ec804f 0x9c3d0838906da 0x12b40548b9d02ae 0x9e26c86370c32)) (q (w 0x11bc43c87d90c5d 0x72c26c86370a52 0xe5431740a9895a 0x30dc3d085890152) (w 0x18dc41086190396 0x31f438740a989b2 0x1c2c37383fd1796 0x11bc4e78379008a))))) (q (q (q (q (w 0x1bca0abc5890a52 0x273c19b8379039e 0x16c40ab818d0392 0xde431741578c6e) (w 0x103402383eb0abe 0x11ac0e48121080a 0x55c3d0843d11a6 0x9c06d80a90662)) (q (w 0x12b431b88210c32 0xd442a4402789b2 0x1ff4054cc4907a2 0x9c3b580c316fa) (w 0x77c63f40278592 0x55e0f882c08243 0x7920bfc1f10a7d 0x73e29f81e70426))) (q (q (w 0x73c400852b0a71 0x1b6c2c8858b0ffa 0xf441e687a107a6 0x9c26c84870782) (w 0xf5439a41cf895a 0xb0669d829d10ae 0x22041608ac30ed5 0x14143fe81cf1042)) (q (w 0x9c24383d10782 0x27b20e7c4ad09b2 0x20143d3836d0732 0x164431b817f0e16) (w 0x84c3b342c1866e 0x14e40f3852b03ca 0xb0444887650a7e 0xf441e983c10b22)))) (q (q (q (w 0x186425684d9090e 0x20842c4862f0b16 0x121c1e687a10c6e 0x3a160c4ad09b2) (w 0xb445e28c7b18c2 0xb26256848707a6 0x221c3718a9313e9 0xb2416282e305ee)) (q (w 0x12b424383d306f6 0x3c0fb81e4858b 0xb141bf808b0516 0xb0443d8325065e) (w 0x13fc30c858b07a6 0x20842c4862f0c5a 0x18dc24383cd0f42 0x9c0e784d9095a))) (q (q (w 0x1a744978d22804f 0xaea0e7c88f0aea 0x29b4665428b9a8e 0x16545998c7510de) (w 0xb041a18d628583 0x22ea162cc9918ea 0xb2663a8a030042 0xd8a171c63911bd)) (q (w 0xd461dc83b1038e 0x161a1bcc4cd19ed 0x14da122c5fd048a 0x8e21bfc5f70556) (w 0x2dfa1c4c0630ae6 0x337449a43eb8b4a 0x10360638ce087fb 0x212a211c3d11319)))))))))) (q (q (q (q (q (w 0xf345cb443d8bee 0x394622453789c6 0x15860fb883e8abf 0x123c24680ef08a5) (w 0xe34681838a88a7 0x2d745934587948e 0x1d7e699840d0b0e 0x1faa3ecc3451905)) (q (w 0x19f4088484f8946 0xd241a382ad0586 0x3344af82bd0726 0x2dbc088467d8336) (w 0x29fc15582a904da 0x19f44af82bd0726 0x1ee438680cd0336 0x20ba427c84f0fb6))) (q (q (w 0x32ac3ca882b1696 0x25743f981950c6e 0x1c34699880508aa 0x21e640087db0f72) (w 0x17d4139826309a1 0x181c30686bd1522 0x169422a826512ba 0x1ee43868ba90716)) (q (w 0x181a131c3850fb6 0x199a45fc6091a2e 0xe2c1c98c9902d2 0x26140f481ef0c96) (w 0x17d42868aa291a7 0x1654303860d0bce 0x33e43ff498d8b4a 0x1ee43a6898d139f)))) (q (q (q (w 0x36c51949ed8fb6 0xf442728b969467 0x2a8e17c8954948f 0x2b2619c8acd0135) (w 0xbf41088ce3190d 0xd4e1a98d1e95c3 0x2c9e0fb81fd1229 0x18525a5c9790e99)) (q (w 0x2b6448a4b6f9862 0x2c9c16880e701c2 0x16ac5944b2785ea 0xecc1b4889a9653) (w 0x136443d4b7f8772 0x170c5fb4c318c7a 0x30de07382ca97ef 0x2f7e44c8bdf1229))) (q (q (w 0x17c43ca83651001 0x13943a64c618bee 0xc7440f879498f7 0x2f7c19587ff0b4a) (w 0x3c40c7810a97bf 0x2f7e17f8bde831f 0x1e52641c59113a1 0x17f44394ccb9296)) (q (w 0x2c9c403877e90e7 0x33863ca8bdf0f52 0xc0c4b48d070e99 0x1c3414e8a190e62) (w 0x33843bf87db0f72 0x338e5ef87a9164e 0x2002681c4af07a9 0x66c1c6834504ae))))) (q (q (w 0x2c9c3bf8d030e62 0x1ea467187f30c06 0x22dc400425797be 0x20f40ff8bd50ff2) (w 0x1ea43018b270e62 0x338412b874d17be 0x338c68187f284af 0x198436a425784ae)) (q (w 0x1ea42728b4a8cc3 0x1ffc26c87f317be 0x2ea41c94b4b84ae 0x1cc25eacbdf0f52) (w 0x68c0d4874d15ee 0xc945ef87a917aa 0x2f5667082570ffe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(12,663568504858282274705457250320),(17,454903696485195781),(19,139103322054782),(22,125357748953229),(28,48383880929287),(31,1134975279509479447),(39,1188963496839159812),(40,1188989885118226436),(41,7969822190145161535621),(42,8449491577607535337605),(44,1044945627757355141),(45,1031438677367636101),(47,65289410679056260041703569),(48,8560194574893215694993),(53,32039855021072293331976208),(54,9445746394416463216788),(63,14942214005766452543494),(67,9445602263284059447430),(70,396364600662482969),(71,3800425643785031442457),(72,95668115996806),(77,12961311758887716257744121076692197382),(79,436900846807425041),(80,29319402820893078164963336),(84,1139536613295431700),(85,1044936279761125521),(90,7674638256168252833925),(125,10256632915856673923090),(126,1744450650320982405170890815881220),(128,10604445847),(129,12215107735),(139,8523251546599267180693),(140,139653010686105),(141,55617081703874596701413527),(144,130857387204771),(145,21103969149531606364571132310583377926),(157,166075907614470545595699802427335911899159),(158,5719862354968111621945484153880595),(159,837725059920863261),(165,28110772063616335471624212),(170,69823350923296),(171,55528894382100),(178,2535494342074613157980039253737478),(183,572024226845179935),(188,797232802361991302),(191,59380406452277),(192,869299194237894807),(194,5192853998051395959656150228697228),(195,837769594772398143),(199,3246874671996763054100),(214,1582186419313723367543556622385158),(215,1947304454500553425822304321011718),(216,1947304459941199242945950717706246),(217,4685936919364143300646),(219,869290396399902854),(222,76775239019109756221972643),(231,125908578541721),(238,1324114368627302439),(241,7010609527556194721942),(261,1324087980348203042),(262,1324114368627269666),(270,8523265057397478129798),(271,9408974484761915957273),(274,65288156192370657375739954),(277,20937876475001057692959566288476381200),(283,1044931881580167207),(287,130303603900428),(289,69823149596707),(290,572016533485404219),(291,171523084062916350590101265776237648936966),(294,1058452027922145455),(299,126455984922726),(304,9408911437119804899483),(305,69517846773262504610201625),(306,1787965339506778118),(314,572024226845179951),(320,105015240040582),(323,864780199165861952),(324,16040902827),(325,102266795630628),(336,250087464424392286592387227654),(339,8560154042496435142820),(347,8389435428),(351,454892702778163205),(352,309508586310090530989908664326),(354,37781809852305973625200646),(356,309517653696491036321939496989),(369,9408979009256828657821),(375,7010591510957521100953),(393,69825901346854),(396,1067482316921069722),(424,633883637721729152618023035014),(425,572010482949677085),(428,1582186424452580546205703156662278),(432,69827176415279),(433,869299743993495686),(440,102816686727343),(443,77379554481080112495034433),(444,8389402653),(447,563005482718371877),(452,8523301086745125486745),(455,35738288857105),(470,436899747295633425),(482,3246987287279167545349),(484,1459208065542299652),(485,1459221259950268420),(487,1062976521022054601),(490,14496997529),(492,990910679035838597),(497,179226167279687),(498,179227241021511),(499,3763523139640452431888),(500,1638599),(501,8389042212),(510,14623272696601146327750351938570469380),(511,1071983719471456422),(515,70125114020586610859294768),(516,1031443075414147208),(518,3556974611),(525,14942340130748496445506),(526,139103926198300),(528,128657692524572),(529,1031448023216136340),(537,396351403905458184),(539,6789185531782209126533),(542,15905824827),(544,139101174407331),(545,140754468577468),(547,436900846807654432),(552,1026943867255783477),(553,16949563710664164343975340509948329988),(554,6510092313),(555,995395581528948764),(561,105565264322624),(564,12396644407632368042000),(568,123159329734856),(569,114912656949392),(570,123159329734800),(581,35738087776304),(636,12913153249393756520478),(637,12913288357932669026334),(638,5598247137599376111516679091200022),(640,15034212510),(641,17047478430),(653,1148548761964232865),(667,112713432015001),(677,69825498669118),(680,16118471640268921975052720241322901510),(687,103366375415965),(688,103366241050781),(693,60476360892425),(703,309514026919005166987890802716),(707,119688341966159517262675974),(713,7181475876),(714,1024107),(716,68726658211932),(718,15053106174029839581250),(740,13503584176538450182190),(743,131407344877742),(744,139654017663150),(745,139654017630382),(747,69827377504318),(748,82321638443396995189692431426499704070187890371592198),(773,68726255484987),(781,9445872506202152722589),(785,972878684850651271),(803,14351864145614343290884),(804,14352044320389790793794),(805,14499438098204019703812),(806,1148557008100139198),(807,14647012050793696116740),(808,14610172612439680614406),(809,14794766178158820032578),(810,15089733908562725355524),(811,119988322805680798748000262),(814,3252489),(815,3318025),(816,3006729),(817,3350797),(818,14351918195407746891782),(819,14462598659850004201478),(820,3219733),(821,14794640053176776130566),(822,3219781),(823,15089787958356128956422),(825,14499618272979467206722),(827,3350805),(828,680100174488068169),(829,3252503),(830,2576083920687165116235796510351366),(831,3350807),(832,3219739),(833,1825580282690812405835944039596036),(834,70126220505434775140106327),(835,101167217746073),(837,3252519),(839,3350823),(840,869299193969549478),(845,3350847),(846,1031443075414147225),(848,3252551),(849,3252549),(852,3318111),(854,1076457628526428294),(855,56629546967087),(856,14610298737421724516418),(857,262472305979671133941301526556),(858,9371729704300569567366),(859,15053020595190753755202),(860,2761029),(866,864780199434297408),(867,401132468977764085492573405188),(868,427876053152079903),(872,15705145479),(875,1908935),(876,109962035494984),(877,139648849444990),(881,89070911914012),(887,250093812170447533423001124868),(893,69218973071709751813021830),(895,125355198283876),(916,869297544769232919),(929,391848905669009433),(930,1012654901366972714194714017796),(943,314467298233421208022820265990),(955,1044950024864448657),(965,8301863595017275383944),(966,1040457420353437862),(976,1917132),(984,1013416030708703366),(992,1013405584475758726),(1000,828762947555868816),(1002,855784544783171718),(1004,38386272762113288212750342),(1006,1148522920622030982),(1008,869299743725060230),(1010,869290396399935622),(1026,532542),(1027,4362559543),(1028,127008962543780),(1029,10201342041),(1030,15034024025),(1031,13422567513),(1032,3579078226250094084125),(1033,436897547534204957),(1034,436897548205482015),(1035,56631425949743),(1036,436896997308817433),(1037,12148056198),(1038,54429986775078),(1039,8389492795),(1040,140754468831457),(1041,2150158270771006118228631549427716),(1042,864796144299327633),(1043,9408699769036830310556),(1044,3691421716),(1045,3959857188),(1046,1040457421494329478),(1047,3959857172),(1048,53330676531225),(1049,9445602263833748152454),(1050,6778429490),(1051,12282405012),(1052,864726316518416407),(1053,495452587550883862),(1054,102816485245085),(1055,103366241058973),(1056,23576710020813959689478148),(1057,436900847076180041),(1058,106115422937245),(1059,101167217803417),(1060,1044962122512539782),(1061,15905824890),(1062,13423018073),(1063,8485961676806070444057),(1064,125906229436550),(1065,1139541013221834780),(1066,139104060145821),(1067,35737349365785),(1068,4685909894469454659609),(1069,7121267468501616107654),(1070,572010484896292886),(1071,130857387729062),(1072,1139515171880231093),(1073,4462595626620964525075888362446898),(1074,129757741351045),(1075,1139516820946329753),(1076,129757741351061),(1077,140754468438173),(1078,101167352012952),(1079,2150158270771006118235229424582662),(1080,267426181904570926632681062406),(1081,69825297080375),(1082,14966554779),(1083,76472860116369143835926688),(1084,626467178905875409053805879321),(1085,1153060607593291957),(1086,129757741654212),(1087,15839568073),(1088,1157564200911634496),(1089,102265454100538),(1090,8560194582591139160200),(1091,105563988983872),(1092,129757943210185),(1093,101715093749812),(1094,127558718398628),(1095,15369576612),(1096,98966919217204),(1097,7416419867933875028104),(1098,68010047216041584393093256),(1099,1148524020469555354),(1100,103366442524835),(1101,106114751643782),(1102,1044941228704391304),(1103,106115154436246),(1104,101167352012950),(1105,118759538204825),(1106,842274297670320272),(1107,855785096552407190),(1108,9445881512852389896375),(1109,56631627382820),(1110,30240126828564),(1111,6789226074624954228872),(1112,1148524020201087126),(1113,8389361723),(1114,8389607525),(1115,8523849829),(1116,101167217672326),(1117,1787970838340345860),(1118,8560329682331475583112),(1119,15053106181177134923842),(1120,1040457420286140552),(1121,103366643687583),(1122,29139474128901),(1123,15705350341),(1124,869297544769233046),(1125,1044936280432205960),(1126,16980459741),(1127,1153060607593291933),(1128,140754468479133),(1129,1582191376817089912567174162153478),(1130,140754468831466),(1131,1031445275444060308),(1132,8389435484),(1133,842274297670394006),(1134,1148520721666203798),(1135,1153060607593242781),(1136,140754468429981),(1137,572024229395619902),(1138,69825901232176),(1139,68010047053911997807755400),(1140,127005875183766),(1141,125906430894228),(1142,1148541612991144095),(1143,35736275525641),(1144,20771337609745775615846075549136060422),(1145,96218677280931),(1146,1148557009039663285),(1147,127558718398573),(1148,139102986403949),(1149,69826236964944),(1150,846779546565075101),(1151,8389361715),(1152,125906229338260),(1153,69822948237334),(1154,69825297104947),(1155,59377856151599),(1156,60480052568102),(1157,79792351050323758680309764),(1158,35738288791561),(1159,1144045712897966267),(1160,32439150084116),(1161,8523849836),(1162,126454709911654),(1163,59380137852945),(1164,59380137992209),(1165,423386749323370521),(1166,59380540940324),(1167,3800466176732373262404),(1168,1153061707843117231),(1169,85768417255452),(1170,129757876101283),(1171,9999654962),(1172,69823350890544),(1173,11073396786),(1174,4685968438514153873433),(1175,15571132549),(1176,127008962584740),(1177,1067479016238186524),(1178,163418362088262686699541282820),(1179,1630311),(1180,140202632265839),(1181,2555776747748960717202868393869318),(1182,869297544769216676),(1183,1153027620230865041),(1184,869298094726373530),(1185,855786744947376279),(1186,16040419495),(1187,3691397127),(1188,1139541013222129728),(1189,1024059),(1190,67627213692964),(1191,563009333827960868),(1192,1044961021121560709),(1193,12483518615),(1194,104465954168995),(1195,76472675581359015945543828),(1196,129757876101284),(1197,101167352037439),(1198,532512),(1199,35738288889881),(1200,436899747295993888),(1201,125907840041101),(1202,106115490029732),(1203,125907034931381),(1204,53330676416541),(1205,127006345199799),(1206,128655344148651),(1207,887257510003130376),(1208,103366442524829),(1209,103366442524825),(1210,60480052568134),(1211,572013784303591497),(1212,6510092317),(1213,436899746289025049),(1214,3579082729849251667993),(1215,463924643527991334),(1216,391847256133091353),(1217,1582191373794443236556237485244420),(1218,3691421732),(1219,255045572327589054522597621764),(1220,104465954169007),(1221,8389435451),(1222,4612037335485428015132),(1223,139646433239129),(1224,29319919509874975954878481),(1225,8412553023771659157540),(1226,30240126844950),(1227,869298094323564692),(1228,68727664812061),(1229,68725986779165),(1230,8265132246904217993364),(1231,83019034189894),(1232,3247018800378709966856),(1233,69827377741886),(1234,436899197540294726),(1235,68725651185684),(1236,16040419490),(1237,837765198806908986),(1238,8523849820),(1239,59380138057776),(1240,7674638256168789745804),(1241,887257510472917000),(1242,828762947891413055),(1243,83019436851287),(1244,131404458352762),(1245,35737819144217),(1246,3247018808627597598759),(1247,2555776748051376657561661292544006),(1248,106179065888221067641339624942728562917380),(1249,1153061708111863998),(1250,1062975419631304868),(1251,1040440376714690640),(1252,4685909893919765954589),(1253,21103644603738431148913084906686513158),(1254,855787295844057244),(1255,8486533701035935891558),(1256,69827377856604),(1257,7969898764533436194964),(1258,127006345191605),(1259,108309143920676),(1260,12752183431),(1261,91819354808370),(1262,486444288650280980),(1263,59380406329380),(1264,140203706007647),(1265,3579064707203264151583),(1266,7121271966053795242117),(1267,391843407506751513),(1268,77077322904564973222363296),(1269,69825901404198),(1270,69521684078856145153040412),(1271,1148548761762881719),(1272,10872717398),(1273,100066430844982),(1274,89070643478552),(1275,138549337817212),(1276,123156175028320),(1277,53332488560672),(1278,34088551882790),(1279,34088551882774),(1280,55617303037778584380014728),(1281,14610384315710249123869),(1282,67077390770226),(1283,1148521271623344298),(1284,14647012061241271173124),(1285,109961364119641),(1286,1144024266716463193),(1287,1135032463309357120),(1288,100617461858437),(1289,544755279439181199009454989460),(1290,89070643478617),(1291,1764762774112797123438590556241924),(1292,309514329150460072294183280646),(1293,554626153516774707917492453380),(1294,1148547113166889158),(1295,7248412737),(1296,262472608100405034160608231430),(1297,2576128492272046993798200480104454),(1298,56631627399206),(1299,3763460089245669244944),(1300,69827176489022),(1301,896264709727658052),(1302,21103685173510305193048165337413173254),(1303,69825498636310),(1304,69823350923312),(1305,76472675527300427052949644),(1306,69825901084731),(1307,572010484828979259),(1308,128656552149046),(1309,1008892082800304153),(1310,101167352037528),(1311,131407546204334),(1312,128656552132660),(1313,103366240968852),(1314,1139541013222031412),(1315,1139536613296283801),(1316,572024230268117079),(1317,48380189507591),(1318,128656552230976),(1319,122601452789782),(1320,1139539913710731452),(1321,69825498406943),(1322,69827176489054),(1323,69825901109307),(1324,7379517354441903448118),(1325,29319919509901367455547409),(1326,21103969149527676949783973099494047750),(1327,8523309103),(1328,8187830322),(1329,864794494696104000),(1330,571991241227771935),(1331,9482765963556937007156),(1332,35738087579673),(1333,53332220174368),(1334,2535524053240387856300673834663942),(1335,1031434827935907973),(1336,869298094457921684),(1337,1139514621720789020),(1338,48380659310599),(1339,53330676531229),(1340,549473243359518746),(1341,16949705687531087969410870700553781264),(1342,26599578057754881600725012),(1343,396351403905458196),(1344,869298094457921700),(1345,118479416146543790589607942),(1346,104465954168855),(1347,138554170245244),(1348,1148524020201087142),(1349,14462814868371346866222),(1350,265742617940320278),(1351,12282405021),(1352,119686534126683053747281926),(1353,4362313753),(1354,564532698138107373520033136656),(1355,884815),(1356,12214222855),(1357,53332488683599),(1358,68727664771149),(1359,1026926272452141106),(1360,3579064697305511960584),(1361,106115624263843),(1362,628911625031406149845175746576),(1363,386269332112014665571836854288),(1364,7248584757),(1365,32439284260889),(1366,59380809375812),(1367,436899747295649815),(1368,67076786413587),(1369,119686534117683002794442758),(1370,67077659254834),(1371,7121294495048188510236),(1372,1193495687527440388),(1373,14499438109751106387972),(1374,2150175607069896720337866078683142),(1375,1058448727910678691),(1376,29140413816857),(1377,6778552373),(1378,571992890495377430),(1379,15704875175),(1380,16118471640268922196454190319046664198),(1381,53330676531231),(1382,53330676473887),(1383,869299194237894814),(1384,1135009372893569078),(1385,1031430430157873300),(1386,10872889481),(1387,3579064683011458121748),(1388,100617461981336),(1389,139103590424757),(1390,17115798315010545161176011238201753604),(1391,1044961021121700003),(1392,9408663733091710558361),(1393,463919145969852438),(1394,463918595274367001),(1395,9445602263833815285905),(1396,9372085521654668328988),(1397,7969822202239789465736),(1398,7382802497),(1399,77380587354567626782867488),(1400,436900846740365337),(1401,69826371108955),(1402,123157450367072),(1403,103366241001625),(1404,574474000999981850562608422937),(1405,2576170576490284032236265043787782),(1406,21103583761458660083450233115375697926),(1407,6510092305),(1408,69825901150270),(1409,436900846807621664),(1410,77078355922232001445683334),(1411,534852968530387144605004767330),(1412,1967628966458137380985054450286598),(1413,563009333827960900),(1414,69825901404230),(1415,3800425643785501351944),(1416,10256632915856673923093),(1417,56630217932847),(1418,91816603738182),(1419,572016533216960585),(1420,131407545991303),(1421,314470320990737138909272211462),(1422,69825901322327),(1423,869278850789572753),(1424,8389484645),(1425,855785096552390815),(1426,12961311729172318836749695477174288388),(1427,126456119599206),(1428,8389435460),(1429,2150185509078721673959301611405318),(1430,1139536613564973213),(1431,119688268377364150849486914),(1432,8389402701),(1433,8389353501),(1434,8389402715),(1435,68726725288027),(1436,990910678431932569),(1437,8389492787),(1438,237708969987889299084955287558),(1439,14462814860124271362078),(1440,8523358267),(1441,314456719652852702304954155014),(1442,11953940561512599298098),(1443,9445602264933327044641),(1444,4161200135),(1445,126458669736038),(1446,553990587083579417),(1447,463922444571959369),(1448,436900846807162889),(1449,1459221259950268425),(1450,990910678767444101),(1451,7247896585),(1452,1040432681274597528),(1453,2048716508564178817836828718137350),(1454,119989614136321549866778630),(1455,55529901039652),(1456,104465886814358),(1457,3557007379),(1458,7379517383582249967668),(1459,7969822189595405746312),(1460,1031427681110368419),(1461,56631425900591),(1462,7969817686545936883848),(1463,1153060608197492940),(1464,4362338321),(1465,105015105847459),(1466,4362313745),(1467,22972247214591635689095172),(1468,123616244075262640916799494),(1469,4685909893919766347805),(1470,6778429460),(1471,77378373745326616365760646),(1472,8389435445),(1473,563003283292266521),(1474,68726255525917),(1475,6778445877),(1476,118477608307068424572575750),(1477,108312969625734),(1478,128656551936028),(1479,127008962298021),(1480,69827377766429),(1481,1040432681274597526),(1482,3246955748884884955141),(1483,990902432094724249),(1484,10403119255),(1485,12148056150),(1486,140204712665245),(1487,572024229395415071),(1488,68726389776420),(1489,77378373745328265700499632),(1490,69825901060151),(1491,1153060608197492941),(1492,126456722931761),(1493,12885606449),(1494,1139515171880214682),(1495,628931575259332240216985731235),(1496,139650124783742),(1497,15369576629),(1498,69827377815614),(1499,99516876521496),(1500,628941246924170598080312639648),(1501,32439150026777),(1502,572024229798092847),(1503,1040509),(1504,140200082071727),(1505,99516675170438),(1506,12349530247),(1507,815240603197677592),(1508,59380540940341),(1509,6913040437),(1510,138550613155964),(1511,58830785101883),(1512,1153061708312830135),(1513,69827377872990),(1514,126455984734305),(1515,9371972910221762240575),(1516,463926292795432998),(1517,163424407381511107640194809860),(1518,130857454854307),(1519,126456790687846),(1520,572013784035156041),(1521,1148557008570163405),(1522,6913040420),(1523,7379508347242648707124),(1524,8486403079602298429468),(1525,810737003905851444),(1526,139104060137629),(1527,869297544769233062),(1528,1153060608600219836),(1529,127008962560166),(1530,140754468774093),(1531,8523653167),(1532,9335115471768325185725),(1533,130857387499686),(1534,127008962560183),(1535,114912388489360),(1536,139653681873022),(1537,7969822202240259268753),(1538,436897547266080836),(1539,35738087776288),(1540,3579060193705750372372),(1541,138549337817147),(1542,3246771088105553420296),(1543,20771155050723648655206415468081823750),(1544,980477830443131674390876635142),(1545,128656552181818),(1546,66498041368780108037496965),(1547,1067482317055295675),(1548,68723436593178),(1549,100067706183734),(1550,1148524020469555370),(1551,4685963940414098202712),(1552,14647012061240264728582),(1553,1139539363417735222),(1554,88860733674071217379139630),(1555,391847256133115929),(1556,572025878663061566),(1557,1139513522210029724),(1558,69827377799260),(1559,827445),(1560,139103321989301),(1561,9999671349),(1562,729669461565677620),(1563,846777897163456645),(1564,30239120105491),(1565,1144053409278304382),(1566,128658431582372),(1567,7010591510956984156304),(1568,139104127631589),(1569,495452590436769839),(1570,103366375415956),(1571,247725469846380563),(1572,16980484325),(1573,1153060608667033787),(1574,314465182539449904476115304454),(1575,147018932215537896646305129084232128716846),(1576,1139513522411446420),(1577,815242253136265244),(1578,139103724937417),(1579,104465886896281),(1580,1148520721598955670),(1581,824258248618221716),(1582,21103725730898245409430911948840632326),(1583,139100368904345),(1584,8486371573646226317414),(1585,7382818883),(1586,3431490758462818295878),(1587,140754468380829),(1588,10604470301),(1589,1139539913710534820),(1590,58337681405931214381228185),(1591,106115490029721),(1592,1024122),(1593,70126220802705889611022470),(1594,8389238813),(1595,9445872482560169451654),(1596,123615100264523036400721926),(1597,1139537164393824284),(1598,1148547113099509926),(1599,15973802150),(1600,7969822190145161560209),(1601,130300651741276),(1602,15052975561944064507934),(1603,140200014717072),(1604,1139529466135158937),(1605,7248584771),(1606,100616455266454),(1607,7969880750134926712968),(1608,252568181017997329591599218704),(1609,138546988474418),(1610,783714856385847430),(1611,4362584111),(1612,4362526767),(1613,9334894774493177626676),(1614,8523265057399088816262),(1615,2190737936190730283264697402851334),(1616,76775312806084401725612195),(1617,729669461565677654),(1618,572010485164728393),(1619,6899911046515062464662),(1620,14647012061239056580612),(1621,1153060607928787101),(1622,69825498644547),(1623,571991241227755547),(1624,69825498456095),(1625,118779397026608461018873860),(1626,119686534126683053747314694),(1627,3579091737048036646929),(1628,423386749323436063),(1629,1564737),(1630,32945885226412326380421124),(1631,6778478645),(1632,1144016568390033461),(1633,106115221594269),(1634,163424104817965265562871414790),(1635,8523472958),(1636,60452932245498840981340192),(1637,126456320467046),(1638,1324114368627269669),(1639,463924642386845731),(1640,7969822186296669536389),(1641,51682952798215),(1642,7379400247656378327068),(1643,55531847360577),(1644,3579064714900315299862),(1645,572024229798355031),(1646,396364600662204435),(1647,1338772741642229448518014897012740),(1648,126456320925798),(1650,4685909892270431592473),(1651,127006345191574),(1652,6789108968389319229585),(1653,1139513522411446436),(1654,56221692011957276891422772),(1655,6913015815),(1656,129758077452517),(1657,10805772439),(1658,1139536614571606173),(1659,1024092),(1660,139103590375581),(1661,105564190449728),(1662,69825901379654),(1663,1031445275443667077),(1664,3247018808625047183369),(1666,418884799030812742),(1667,102816686710941),(1668,815240603466113052),(1669,1135006622772535420),(1670,2535603289866120849307957889040411),(1671,8523358263),(1672,7181492294),(1673,9298059802902398820449),(1674,38388006891177951170674716),(1676,20771398439638892106258059170104262660),(1677,391847256401567769),(1678,1139536614571737276),(1680,8412165691662844444697),(1682,4612100397426022998041),(1683,69825901404225),(1684,572010484828921881),(1685,1139540462862295221),(1686,2089281327771814240621441486815236),(1687,89070643503128),(1688,3556933637),(1689,4362280977),(1690,9297978736455878959163),(1691,77076031200078167252795424),(1692,23576710106392798909505540),(1694,1144017671794630782),(1695,8744612478234171629735),(1696,12282404999),(1697,1148520721666203814),(1698,1058450378654703779),(1699,102266795630643),(1700,1148557009107067105),(1701,1008906378532003860),(1702,8389435443),(1703,68726255214645),(1704,15705120965),(1705,119688268305301607734149186),(1706,109957673058371),(1707,129758077427876),(1708,30240126771225),(1709,16039845953),(1710,125906363785364),(1711,139103590449316),(1712,71637525651179516816654470),(1714,119688268314308807794212930),(1715,6899897525270080618520),(1717,60480455049253),(1718,4685909892270431715350),(1719,9445881510100859322555),(1720,7084401007450525270044),(1721,864793387331919908),(1722,140754468831429),(1723,3579060193707361017881),(1724,1031445275443699845),(1725,6789226069122295193670),(1726,76471642491565117270163481),(1727,106179065685379636817495466535520273825798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc31b8d0f1001 0x1dfc5a5861917aa 0xc945ef87a9164e 0x95e67082570ffe) (w 0x5c404b80151381 0x42c088838d0726 0xaf415682c30352 0x2c9e0678d309383)) (q (w 0x24525a5c2ab0621 0xd7c6364bd58402 0xc141a84bdf863e 0x33861af831498db) (w 0x3fc089889b1771 0x350c08c835f114e 0x141438782fd0422 0x1d9a5dcc0df122a))) (q (q (w 0x1dfc671c2571052 0x9425dcc0c31772 0xc5455182f911b6 0x1dfc3fc835f14a2) (w 0x18742c88ce31552 0x1cc422a87a90642 0x2a8a671c2570ece 0x3ac6714aa386be)) (q (w 0x1cc406184a90216 0x29446204ce39772 0x1dfc45681f10ff2 0x1d3407189151546) (w 0xc8430e8ce3033a 0x95c3b384550f52 0x2ee65dc87310186 0x2cee2d28b3b0579)))) (q (q (q (w 0x95c3b38bb90ffe 0xaf43b34bb98186 0xaac0618ce384ae 0x95c3b38bb90f2a) (w 0xaac0ab87f89773 0x18620abc2570ece 0x31742ef4d038642 0x8b42a14d179636)) (q (w 0x348e1968cf49a3f 0x1ac431c8b7b1001 0x16442cb85a70c2a 0xf2a698c7db0f72) (w 0x13c0c983f91026 0x179c14b829f0ca2 0x196423084a51a62 0x193c32387c90d4a))) (q (q (w 0x7a4064888f0caa 0xaec67181e7003a 0x1ee438682ab1776 0x95c3b385350fb6) (w 0x2944620861c99c7 0x338c3ca4d318642 0x12c434e4ce39a62 0x6dc08e889e9a63)) (q (w 0x22be0fc88ae823b 0x338e6718d230e99 0x46436a861f0b91 0x9ec398859716f2) (w 0x115450f895d0bca 0x1f6c3868ba9100a 0x1ea43e484610a0a 0x34ee67183d11a47))))) (q (q (q (q (w 0x348c22a84b10e61 0x338c3d48d3b090e 0x5d44374bb99772 0xe1c4b08b030986) (w 0x23c445949618532 0x2a2a478c33d0676 0x244c30684c90ce6 0xa5c545cb370b2a)) (q (w 0x11842d285e70bba 0x1ffc3ed87b90f92 0x2cdc6b24ce39772 0x2e5c39885a504ca) (w 0x1ee43868ce307a2 0x1ffc12b87670fb6 0xde43a64ce39772 0x2ee65dc87ff19c6))) (q (q (w 0x1fe412b8c2f0ecd 0x31742f24bb99772 0x144c65b81931636 0x2dec65284ef0996) (w 0x7c44ee4c5d88c2 0x348e5c087f899c7 0x2ee469dc4c119ed 0x1ffc2728bb89ac7)) (q (w 0xd7c60b4d699ac6 0x1dfc3ca83211896 0x33415e82a90556 0x95c3b38d690e9a) (w 0x358c3ff84e10f42 0x213c3b34d819772 0x1ea46c2c2571b07 0x35a66b4874d1b02)))) (q (q (q (w 0x36062728d850e99 0x95c3b380cd18f5 0x4c40ce815298f7 0x184427289410e9a) (w 0xaac3ff877f0f2a 0x1d9c15e8d630552 0x35a45dc84c104ae 0x31ec6b187fe82a7)) (q (w 0x19120a9cbb902a6 0x2ee428287a91b02 0x4ba0a9c1531ad2 0x2f52241c483090a) (w 0x1e842418c6b03f2 0x347c635448589c2 0x121402483f90782 0x6340d187a9060a))) (q (q (w 0x1cc426089fb094a 0x1184272874d02a6 0x1e842d8887f0f92 0x358c3ff8bb909c2) (w 0x121661787f882a7 0x54e12b876702a6 0x8ca326c36b0c99 0x2efc40047c98092)) (q (w 0x18f43ff863b1773 0x1ffa5eac1530fe6 0xdc43d84bb99772 0x1dfc0a987f30e1e) (w 0x1d9c15587950552 0x31c43ff47b184ae 0xd7c3d883b30642 0xaa4155877f0f2a)))))) (q (q (q (q (q (w 0x2f5412b87670bd6 0x1ec612b8767057a 0x3d416f834b0419 0x343460c4c7b9302) (w 0x1ffc2ca85f71166 0x31ec3bf8833065a 0x7a432586890fd6 0x21c3ca82ab0576)) (q (w 0x33406780c70e9a 0x1ee4387870d0f62 0x1d9c39881530fb6 0x1e523d8cbd504ae) (w 0x21e465587eb9682 0x1d9c398884f0e9a 0x20ce0a987f304ae 0x305c18a8ac705d1))) (q (q (w 0x66c3a6832710aa 0x1f641c983370efe 0x1ee4386829d100a 0x95c3b387310fb6) (w 0x54c3f986371002 0x1fac3d887a91066 0x1fcc41986371002 0x213e3d887a902a6)) (q (w 0x1d9c398885704c5 0x1ea43ff8ba904ae 0x1ec63d8884f04c7 0x20a406688cf0e99) (w 0x54c3f984d90c7a 0x1ec417c877f0e62 0x332a427c2570ece 0x226c1da4879863e)))) (q (q (q (w 0x1e5440081410c76 0x31c460c891318c2 0x56c098870f0b4a 0x71426d87ff10f2) (w 0x30c39880cd0e9a 0x1ec417c877f1052 0x1d9c0a987f3109e 0x180c13147b184ae)) (q (w 0x360c39842638f62 0x213e12b87b10f52 0x1f6c3dc870d0ebd 0x18dc40087670e62) (w 0x1ec43d488330ff2 0x1ffc0a987f304ae 0x98c4e7473184c6 0x1fac398884f0e9a))) (q (q (w 0x1ffc41986371002 0x1fcc3d887a904c6 0x2d04400426382a6 0x1fe23afc7950e63) (w 0x1ec612b8767197e 0x54c3f9875f1a92 0x20843f9475f8f2a 0x1cc23afc75f02a6)) (q (w 0x1e540a987f30c6e 0x6341bb47318ebe 0x12bc0a987f312ba 0x20842c884d904c6) (w 0x30821bbc1530fe6 0x195e5b18cb50cae 0xe4c402834713da 0x1cc43ed87b90e1a))))) (q (q (q (q (w 0x18dc40082570ece 0x24540eb8377053a 0x136413184af19fe 0x1d9c24281530fe6) (w 0x33fc48a437784ae 0x98c0a987f3095e 0xf6606f83d8890b 0x1cc61bb8d3b0ffd)) (q (w 0x1ffc12b8d230ecd 0x984320475f86ee 0x21d43e085230512 0x121418a83170492) (w 0xe141bb870f0ebe 0x98c0a987f3095e 0xb12130c7311976 0x1ffc3ed87b90e1a))) (q (q (w 0x1d34130877f06ee 0x18c443a831684c3 0x95c19a8260890b 0x208a12bc377070a) (w 0x32446c81ed099e 0x2ccc414898501a2 0x9ec59e42619642 0xe4c2ef85e702d2)) (q (w 0x41438685a5100a 0x54c1318257028e 0xddc3ff83851752 0x95e1bb87ff1996) (w 0xd441d982a506c5 0x1fca1a8c3050642 0xdde1318153095e 0x244c63089e91001)))) (q (q (q (w 0x95c3d481cb0c0e 0x1c360a987f304c6 0x95c3d4870f1135 0x18ec27f85228e63) (w 0x98c0e583771772 0x54c3f982570f52 0x1e5447688008e9b 0x54c3f988b3135a)) (q (w 0x13043ff82570f52 0x1694386474d8e9a 0x98c12b87a9060a 0x1c363ff874d0e62) (w 0x1e843ca85b102ad 0x185430c843b0642 0x72c26c88770c7a 0xddc0a987f304c6))) (q (q (w 0x30c12b87a90e1a 0xc843d8879482af 0x1e8430a86190b62 0x72c26c815700da) (w 0x1c3431e837704c6 0x54c3f982570f52 0x31c076813c82a7 0x1a54349864f0d02)) (q (w 0x1bac37a803706b6 0x3400486db18b2 0x22c4d58043008a 0x144a09ec0890102) (w 0x305c1284157834e 0x341938855062a 0x32ec44342578116 0x10c02282f106be))))))) (q (q (q (q (q (q (w 0x2044d5800d0012 0x98e375808b0112 0xdde0408c870dd5 0xddc1c0c38105e1) (w 0xe14183808b0112 0x114375804304c6 0x1a0619b89d886ef 0x1acc4c3857b0aad)) (q (w 0x54c37c83e11a0a 0xdfc3858bfd0846 0x1bd437e80370a0a 0x1b8c21886eb008e) (w 0x2400682631776 0x27e434088308847 0x20ac06180cf0846 0x1bac15582bd081a))) (q (q (w 0x2450a86090c0e 0x17dc381800d1a5e 0x3504373442384c6 0x1c4c37583770846) (w 0x1bac1798bc486ef 0x130443186e28847 0xaf44d680c3019a 0xdac17d87171a5e)) (q (w 0x2f1419b839d072a 0x34004804305e2 0xaac2fb86eb008a 0xddc37984230dce) (w 0x1b421bbc2630e26 0xe763858be30b62 0x34ba211c33714ed 0x221c37582fd08aa)))) (q (q (q (w 0xe72340c00d0012 0x3504373882b03e2 0x18dc41082630dd6 0xddc00680090db6) (w 0x10c17686810e0e 0xe02176c6eb008a 0x11402182ed0c3e 0xc1c375808b0112)) (q (w 0xbe45e2426384c6 0x1be2131c2630dd6 0x188a176c703093e 0x1c0a1bbc0e10606) (w 0x241c0c9f90936 0x1f64443439d801a 0x2469583210dce 0x1bd437e8037001a))) (q (q (w 0x17f42f7468184c6 0x1a0430e46938562 0x1bae22c88fa8d03 0x164429c83c1080a) (w 0x14ac34989ab0d02 0x22404080470082 0x9c26c82630116 0x11644e34693892e)) (q (w 0x11c0228041080a 0x11458c856c8e0f 0x164438383cd008e 0x21cc24489028e0f) (w 0x1c3c38386811106 0x3400487030d26 0x9c26c849704c6 0x20a43734027873a))))) (q (q (q (q (w 0x30c50a80e10913 0x98c006800911ae 0x1c2a340c4d9092e 0xbb41ce8681004e) (w 0x1be434e870a804f 0x1c0c371849f04c2 0xaf406181270382 0x2402186e70552)) (q (w 0x1bd437e8037001a 0x125c13180470082 0x125c1bb80270e26 0xe040068009142a) (w 0x123a013c00d0012 0x2242804261816e 0xe06322863085db 0xe344d5833704ae))) (q (q (w 0xdc0df88871592 0x22404086f50dfa 0x3400489f90116 0x30c093818d05da) (w 0xaa415d80410086 0x74a176c2630dce 0x22404082ed060a 0x10c06181270c46)) (q (w 0x1b9c15482bd0082 0x20a413142ed84c6 0x6341d58aee873b 0xe740618623024e) (w 0x10c5c887130642 0x9c43989ab0082 0x224040808b04c6 0x36c0df8126873b)))) (q (q (q (w 0x464277839d0dc6 0x10c37382ed0e2e 0x3400489f90082 0x123a176c3770e06) (w 0x98c07a810b0a12 0x1c2c2cf85dc873b 0x18d42dc858d118e 0x123c28384ef0db6)) (q (w 0x340048487159e 0x1c5a283c4c10112 0x141c38982e310ba 0x1304006800913f2) (w 0x22428083370e06 0x18e44a5871285c7 0x240c311c6db0c62 0x7540e882e31106))) (q (q (w 0xe7406180f50102 0xcdc00489f90e06 0x34bc01380890a02 0x746131800d05da) (w 0xce448186230de5 0x98c00680091106 0xe0436d41d5866e 0x1c4c2838887068a)) (q (w 0x22428081d5066e 0x1c0c07a839d0186 0x98c1768d2f004e 0xb8e006800913f2) (w 0x50c0668bad0dcd 0x22400680090dc6 0x141e222806e8703 0xe0419381610c3a)))))) (q (q (q (q (q (w 0x14040e881d505c6 0x3d426080890102 0x9c381839d0186 0x27e41768d2f04c6) (w 0x74619b800d0012 0xe345d683650de5 0x51c26681430e26 0x4c003867501aa)) (q (w 0x1b6c37389ab021e 0xacc15a82b10a12 0x26045788d29184e 0x22404086f5006e) (w 0x1c0c13180f50116 0x744006800913f2 0x244fc8703073a 0x9c00682ed1a5e))) (q (q (w 0x74631c887a81ab 0x1b8a0eac2ff059d 0xca444187131336 0x34004831d0656) (w 0x244fc81d505c7 0x9c672439d801a 0xf5c243462384c6 0x1b8c2cf84e30e16)) (q (w 0x18e43898b830c0a 0x31f428086d10c62 0x309c19b8047008a 0x188c36d808904c6) (w 0x34bc06a839d0dce 0x3400489f905da 0x28840d3851489c7 0x1c4c45985f3137e)))) (q (q (q (w 0x13c427586310c72 0xdc271848f09d2 0x9dc19b86f50dfa 0x309c07a82a905be) (w 0x188c36d8263004e 0x354379839d0dce 0x244fc82ed1a5e 0x33c15f44e3801a)) (q (w 0x1be409e84090e16 0x123c1f084f109d6 0x9dc02380411032 0xaa416f8207184e) (w 0x193a09ec26301ea 0x1a54085810f0026 0xdc4df835b034e 0x4f215fc6f50dfa))) (q (q (w 0x1b8c5ce87131166 0x1b6c27181531aee 0x1bcc1ce86e70c46 0x354013800913f2) (w 0x341768d2f04c6 0x1c4c12b8380827b 0xce41a089ab0456 0x22c0448081066e)) (q (w 0x9ac333422b84c6 0x8ac1708cb30722 0x145400984eb0132 0x2164085810f0a22) (w 0x3d409e81a9102a 0x27e437a86fd006e 0x341768d2f0012 0x1c0c06a8263004e))))) (q (q (q (q (w 0x30c244826281ab 0x302407286e2827b 0x30c131800d0012 0x244fc813d0e06) (w 0x35400682ed1a5e 0x4f62aa82de81ab 0x14e2115cce504c5 0x2642176c91d0042)) (q (w 0xb8c5694381834e 0x6a4373870b0de6 0x5c08588ad0a7a 0x98c0138013002a) (w 0x2e744598712873b 0x1424379835b0dc6 0x2436d81a9033a 0xdc3358697001a))) (q (q (w 0x20ea204c6fd04ee 0x2436d82631272 0x101a271c337001a 0xe742ba8841012e) (w 0x138c13b85550aa6 0x11c02086fd07a2 0x123c27884e907da 0x244fc822b1032)) (q (w 0x9c07a80d5096a 0x101e0068d2f04c6 0x155442080970ad5 0x138e1f686fd04ee) (w 0x1b1c15f8b8911dd 0xad41588abb04f6 0x138c16f883b0566 0x101c385852b073a)))) (q (q (q (w 0x8ac37a86fd006e 0x12d424784f11032 0x9c69780f501aa 0x3400489f904c6) (w 0x1142b98568857f 0xafc203c70f008e 0x101a15fc0d5096a 0x1c4a203c2630412)) (q (w 0x1bcc26084cd03a2 0x26433a851509fa 0x1b1c00381a7121a 0xad43738407073a) (w 0xb842f585ed0566 0xdc15f8981184e 0x13c411586db0dea 0x3d406a84b5091e))) (q (q (w 0x27e413180271a5e 0x98a159c00d0012 0x102416f42bf9a4a 0x98c07a82bf11fe) (w 0x1c4c28481a709e2 0x1b6c0d486f3173a 0x24006819d0dc6 0x3d424782b3021e)) (q (w 0x9c4fc8d2f0456 0x8ae006800904c6 0x302437180e50911 0x244fc822b0186) (w 0x8ae131800d1a5e 0xace44b8b9d10e9 0x31bc115c22b0e05 0x3400489f905c6)))))))) (q (q (q (q (q (q (q (w 0x49434381d2857f 0x10c07082bf0606 0x8ac04480810082 0xf845f9870e857f) (w 0x2e1c2a8870b19ba 0xaf415d809b0682 0x1bf401b8887102a 0x27e402380450dea)) (q (w 0x12c437c800d0012 0xaa406a822b0e06 0x98c01382bf0dce 0x1bf401b8d1885c7) (w 0x2ccc5b1860d0dea 0x3400489f9099a 0xaa415e82bb003a 0xe7613182bf0dce))) (q (q (w 0x1b8c0df83051401 0x10415e80c3073a 0x3400482d50112 0xafc37382a90456) (w 0x21521cec2e304c6 0x6fc2728a330a0e 0x1ada203c0810012 0x54c40983e11a22)) (q (w 0x8e40c685711022 0x1c2c32a8305024a 0x10c5b1883503d2 0x10437a86fd006e) (w 0x3400489f9008a 0x8ac38184b10df2 0x79c06182e301aa 0xaa415e82bb003a)))) (q (q (q (w 0x98c15f86e7004e 0x1b8c196840681ab 0xb8c1ce871301aa 0x356115800d0012) (w 0x8ae0e583010f15 0x34bc07a8027091d 0x3402080d50456 0x1b2a15fc70304c6)) (q (w 0x9dc27d835b0d36 0x12f44c082df02ea 0x252c63885eb0be2 0x8ac69780f50a0a) (w 0x98c006804101aa 0x8ae37982bf0e06 0x1bcc1158c310e25 0x95c4e6422b81aa))) (q (q (w 0xc9430c86370706 0xb54045808909b2 0x1c2a12bc38504c6 0x87c0ff8717116e) (w 0x1c4c13182d5107e 0x25c1a28246857f 0x43c1c689bb04da 0x25e371819b0726)) (q (w 0x1bd401b800d057e 0x2412b87130a0a 0x1c0c07a87431356 0x22c044822b04c6) (w 0x91e01380d50102 0x1c4c1238323012d 0x3d43a189ab04ae 0x1bd401b800d0012))))) (q (q (q (q (w 0x22c04480d50a0a 0x9c11587030102 0x2240a1409784c6 0x1b7c25783768287) (w 0x221a04bc0d5012e 0x49c0c681cb180e 0x1b7c15e84af0186 0x3400480431776)) (q (w 0x1b9c15480d50082 0x239a115c263012e 0x612123c0410086 0x71431d806d00de) (w 0x1d0c48186f30db6 0x1c0c1238d2f01ea 0x1b8c26d82630102 0x2400688830456))) (q (q (w 0x355c385406d81aa 0x79c1bf8c7d0b22 0x17dc415870f0c0e 0x1b6c5ce8713011e) (w 0x3d43a189030de6 0x12b469786f90e06 0x3540238045095e 0x98c01380970dce)) (q (w 0x24006822b0dc6 0x116061882e804f 0x25c373802700da 0x9e00680091106) (w 0x2252023c1670719 0x10c06686df095e 0x91a036c0c30082 0x9445674185895e)))) (q (q (q (w 0x309c19b806f083e 0x5840c28d2f0e06 0x22c044808109b6 0x1b8c18f81c50186) (w 0x98c15482bd00da 0x3406a80970dce 0x1b601386f30012 0x50c18d89a90a35)) (q (w 0x49c0c6838d066e 0x1b7c25780410086 0x1bd43ec86db019a 0xaf406186fd006e) (w 0x1b4004800d0dc6 0x98c04b86e70552 0x32aa020c0d5004e 0x61436f40438c6e))) (q (q (w 0x98c16a8713043e 0x1f6406186db0086 0x9c0368041057a 0x35404b86e70552) (w 0x1bf401b800d0012 0x15da004c2630dea 0x15342e9400d8a9a 0xde2b18152804f)) (q (w 0x54a020c56502a5 0x15b40a940438ace 0x2062a685ce80db 0x54a044c56f02a5) (w 0x15c40a9408b8ae6 0x35610c8152812f 0x54a0a1c5cb02a5 0x86c0a941858b9a)))))) (q (q (q (q (q (w 0x84e10981528433 0x54a10bc21702a5 0x24940a9421b9262 0x91e50e81528457) (w 0x54a128c3cf02a5 0x1a140a9421d843a 0x98e45e815284af 0x54a15fc92102a5)) (q (w 0x2fcc0a942e3971e 0xdfe1ff815286ef 0x54a1cec78d02a5 0x31540a94117822e) (w 0xffe63f8152879f 0x54a203c8e902a5 0x22a40a9440998e6 0x138e4e181528913))) (q (q (w 0x54a27ec96b02a5 0x2d640a9450790be 0x146e64e81528a13 0x54a29ecca102a5) (w 0x23040a945519726 0x158e2a68be88aa7 0x54a2b2c80902a5 0x2ff40a94567905a)) (q (w 0x15ae4ea81528ad3 0x54a2b6cbdd02a5 0x2be40a9456f99ce 0x15ce2a68a3e8ae3) (w 0x54a1c4c38902a5 0x15346b7457797f6 0x17364ac81528b97 0x54a090c12102a5)))) (q (q (q (w 0x153414441539092 0x3e004800e8513 0x2c021e2c45d0789 0xf8457180eb136a) (w 0x173e0668ad68a9b 0x325a07ec03b01f9 0xaf45348d7f0676 0x174e15582bb03d2)) (q (w 0x22cc60c84bb0b39 0x174a25dc5f70c0e 0x32465445d39a66 0x26144148a0303de) (w 0x24600480908c0b 0x1ab21b1c00906c5 0x243ea46238012 0x19d600487dc8cd7))) (q (q (w 0x1f82140c0090501 0x2410e46818012 0x1a1600487e4843b 0x216a343c0091035) (w 0x240bc46938012 0x1a76004889a82f3 0x2f0a043c009010d 0x2420446ad8012)) (q (w 0x6de00481b68813 0x2c1228dc0090a35 0x2437d46c78012 0x1b4600488b88d97) (w 0x2e2a2b3c0090acd 0x2464a46df8012 0x1bce00488508dcf 0x54a37ac0091ac1))))) (q (q (q (q (w 0x2435a41538012 0x1be60048c6c8d6b 0xd4208ec0090239 0x2463b43518012) (w 0x260048b7e8df7 0x219a37ecc150de9 0xa944d847038602 0x1c2e12488f28e0f)) (q (w 0x9fc0bd80af0121 0x26e4174417b8766 0x91e1f4824684ff 0x26a386c0f51205) (w 0x17046214047808e 0x1c3e07f80908137 0x1c4e17e80d50711 0x1a7238bc2fd09f9))) (q (q (w 0xebc18b87318282 0xf8458a854c8e9b 0xbbc34e475f8b7e 0x27fa3b3c3050742) (w 0x16c430a477f81d6 0x1e3634083b68f17 0x5e237cc3210df1 0x25040048ba304fa)) (q (w 0x5e6190835f062a 0x1e5617c82ab0f22 0xc5a3d4c0d505cd 0x31243f847b186c6) (w 0x9cc12f47b9985e 0x67c0a7864b0cce 0xabc67c874901a2 0xb0c15d8791055a)))) (q (q (q (w 0x1c143da87d31056 0x203433c414f82d2 0x1dec17e88dd0fce 0x234a12fc7910f8a) (w 0x9ce14e88290192 0x20bc19d80c91435 0x1cb4447827304be 0x1ed43e9819b033e)) (q (w 0x6ba0cfc1690e0a 0x1c143da87d3164a 0x1f9c4068b0e835f 0x2743968a470f8a) (w 0xcec0d781a5012a 0x1d2442a83270f22 0x79c0f781e9033e 0x1fc41c98169029e))) (q (q (w 0x53e617829d100a 0x64619e81910719 0x1ee41c2814f0c85 0x46451d872c833f) (w 0x51c14e814f0726 0x139430a414f870a 0x6bc0a78748835f 0x1fc20a7c7b9033e)) (q (w 0x6be620819f985e 0x30bc3f8809719e1 0x8ac36f41af835e 0x16c404b85cd0a86) (w 0x1fd40a781af033e 0x1fc429585ee829f 0x15220d7c80d10fe 0x4b212fc5b303f2))))))) (q (q (q (q (q (q (w 0x2b44d84273836e 0x1a0446581b70146 0x8444aa869306ce 0x97c0cf47b9860a) (w 0x2142e8806c833f 0x1fdc3af821d01aa 0x49407f85010c9a 0x125c3f38305023a)) (q (w 0xd44b187f084bf 0x1dec4c281e703e2 0x12c43e283e904be 0x3c1ec80df00ae) (w 0x67e3d2841f033e 0x20d40f38c6b0fe1 0x121a12fc2a9130a 0x12c40e743d9924e))) (q (q (w 0x1c1c34089548f83 0x1f56182807313f2 0x35405a802b13c9 0x19343fb875f043a) (w 0x49407f869d0a02 0x19363f3830500ae 0x284c08f86930465 0x2284108832d108a)) (q (w 0x47432689f90faa 0x11c43e2830508f6 0x44c450464d901a 0x322406f89f90faa) (w 0xc14238864d090e 0x1ee45e5808a8c9b 0x73c5aa87f113f2 0x97c3bd864d0962)))) (q (q (q (w 0x67e3d2819f0f42 0x6dc0e383670cd5 0x174340866a839f 0x11fc0e7812f06cf) (w 0x1fc20e7c30508ee 0x11fe2d88477970e 0x23340e7825f0ef5 0x19362d8887e84bf)) (q (w 0x67a349c87f0fe1 0x11f40cfc7a504be 0x22045d2879084bf 0x97c30e86150642) (w 0x1a4a12fc7a508fe 0x6bc3af87c51796 0x22043c885fd0556 0x1e9430e86150642))) (q (q (w 0x16c422841af8fce 0x6be3d28305035e 0x1f9c3e2880d0ebd 0x6be23e81ae88a3) (w 0x67c0d7825f0ef5 0x16c449585cc835f 0xf041548ac30fe2 0xe7606a839c84bf)) (q (w 0xe7423ecac30fe1 0x6bc12f877b0a36 0x67c1e087a5060a 0x6bc463847c835f) (w 0x1fd40a7819f0782 0x6be60b88cc833f 0x139465f8cf50fe1 0x215469f82e888fb))))) (q (q (q (q (w 0x11f43c8835f19c2 0x21fa23ec2f9065a 0xba45638451182e 0x338444087f109fa) (w 0x1e540f8832106be 0x2eec15e82c30f22 0x1cb406687a505f2 0x5e617c817888a3)) (q (w 0x1e9423e84510e91 0x1d240668d4a88a3 0x11f639687a511a2 0xc8442a8ac10e91) (w 0x2e943f887910b62 0x150a23fc2a91796 0x97c23b85b1012e 0x1dec39687a508fe))) (q (q (w 0x11de2978b7684bf 0x31c4ce853b07da 0x22b41e0801f0186 0x1c140f88ac30b42) (w 0x21f44ce447f8e5a 0x1fc41eb85b3124e 0x23343d0842508fe 0xaa423e888104be)) (q (w 0x224444425f8ef6 0x67c228825e88fb 0x30da0a7c14f0fea 0xbfc22089f915ea) (w 0x1fd40a787630656 0xa641a08390833f 0x114651d895c84bf 0x201c3c88af51079)))) (q (q (q (w 0x1d8c197855f0ef6 0x67c3d287f5029e 0x67c3d2872d08a2 0x11fe1818846833f) (w 0x2bd40a78763033e 0x189a0a7c14f0ec6 0x79c447419f8be2 0xddc44683e88abf)) (q (w 0x7c43f88693812e 0x1e564c2820503ce 0x24d42f3829f1a59 0x2dc411860d0852) (w 0xaf430285f30bea 0xaa416e85a50c0e 0x26140f789fd040e 0x1ed438289fd0f2a))) (q (q (w 0xe4a103c14f0fa6 0xb142dc85e3167a 0x1f4c3da87050c5e 0x53c30183850c8a) (w 0xa741a183410232 0x4142d28337070a 0x1cc40ad45e3829e 0x6fc18f84c1075e)) (q (w 0x30c3a487910c1a 0x181c15e86050bee 0x1c142f187a5060a 0xcdc15487d30f6a) (w 0x178e0a785a5040e 0x16dc48982470fed 0x86c2e68547087e 0x1fc42d28603012e)))))) (q (q (q (q (q (w 0x1f9a123c14f1702 0x5d416f8555092a 0x10a41ad85dd02e2 0x208c10f88170c1a) (w 0x17a42f985f50fee 0x91c30389130976 0x7bc0f486550d2a 0x2614206826503ce)) (q (w 0x180c3e987b50e0a 0x169410382a905aa 0x5c62f1872d029e 0x1e92103c9371a61) (w 0x1ac44228429143e 0x207c3a485f50f22 0x280c2ca86070c1a 0x1ed438285a504ca))) (q (q (w 0x5c43bd814f0fa6 0x8146a142478e5a 0x207c2f487910ab6 0x19aa132c14f0c0e) (w 0x1f9a16fc36b127e 0x53c2d2826507c2 0x5c43bd87c505fa 0x1b2c3f84265848e)) (q (w 0x53c49b84b11702 0x9940b8877b048e 0x178e03183e884cb 0x154a34acb81029d) (w 0x1a543f885690bc6 0x91c0b8877b04ca 0x22dc2b487f084cb 0x10222f1c14f07d2)))) (q (q (q (w 0x178c204c08b00c6 0x53c47b86068bc7 0x203457146958aea 0x22dc3f886950f8a) (w 0x17c407587e70bc6 0x2d8c07d45e3829e 0x19fc27b8d1515c6 0x2d3c27a89130b3a)) (q (w 0x1f4c3da87e7101a 0x1fdc3e2814f020a 0x1fdc08c85e3080e 0x17c434a40fb8ef6) (w 0x99407d87f7029e 0x1fc207dc171048e 0x9943fb80fb116e 0xbdc17540fb829e))) (q (q (w 0x5c607086d08233 0x12c457542478602 0xbde18186d084cb 0x3202203c0fb0ec6) (w 0x38420345e3838e 0x14ea203c0fb0ec6 0x181c2f485390592 0x19fe34082e88593)) (q (w 0x181c2fb883d0f21 0x1b2e40f87908d2b 0x1b2a34ac695029d 0x11443d28965063a) (w 0x1694203872d028e 0x3ec3b18af5029e 0x101c34a8748880f 0x3ec3b185a515ea))))) (q (q (q (q (w 0x1ae423440fb829e 0x330a0a7c4270792 0xbcc168440785fe 0x11a617a82d088a3) (w 0xb7234ac05d190d 0xaa44c282bd008e 0x85408d889e808f 0x1284587411b836e)) (q (w 0x3a600580e88d73 0x130c2648cb114d9 0x29fc5cf46cb935a 0x2d441b083588e0b) (w 0x1c1407e84ef11c6 0x20a42f582ad002a 0x67415e81110586 0x12a42e78bbb019a))) (q (q (w 0x1442194015881a 0x258453680cf0cba 0xe4c41889c11aa6 0x13240d48a6b14ea) (w 0x3f62548aff0986 0x3f430685db0a29 0x3f625481a90726 0x176e225844f0aad)) (q (w 0x2d3a396c48d0f9d 0xd146634731893e 0x12a40d48a6a8e93 0x1efc39887ce8ec7) (w 0x17742c8887c8ef7 0x1f5c227844907a2 0x11343bd85db0a56 0x1134225872c8893)))) (q (q (q (w 0x176e24f87ce889f 0x113a396c3210c39 0x1d8c393444f8bb6 0x1dee61787d68bb7) (w 0x113c3df808b02a5 0x9420a9c4490ef6 0x12b407d42518b66 0x18f631e80fa895b)) (q (w 0x3ea0e2c1c501f5 0x18dc07d463b8c76 0x136626c80fa8c6f 0x3ea257c4af01f5) (w 0x137c07d45178a2e 0x7060e080fa89bf 0x3ea26dc4db01f5 0x137407d446b88d6))) (q (q (w 0x135e26b80fa89bb 0x3ea27fc4ff01f5 0x11bc07d45198a32 0x11b623680fa88df) (w 0x3ea259c4b301f5 0x72c07d451d8a3a 0x6ee0dd80fa8397 0x3ea0dcc1b901f5)) (q (w 0x72407d41cd839a 0x14a629480fa8393 0x3ea28fc51f01f5 0x149407d45238a46) (w 0x148629080fa8a4b 0x140207dc52701f5 0x141423845018a0a 0x11d6282847488e3))))))))) (q (q (q (q (q (q (q (q (w 0x190a293c5050c89 0x141425a46438a0a 0x74e28281d2896b 0x2d52282c5050c7d) (w 0x21435a463f8962 0x2617c80088c8b 0x178a35ac1c70e0d 0x5f459145e3860a)) (q (w 0x1c1e0df8a3282fb 0x2f6a08dc3050235 0x5a4532477b807a 0x5be2fe816e8f23) (w 0x241a13ac5fd04e9 0xd3c612479584da 0xb262cf82c88f4b 0x17623daca971a2d))) (q (q (w 0x23e454b45d9952e 0x126c03547b98656 0x1ee42608a9a80d7 0x1ac0a9875d0c7a) (w 0x1f403d80790c7a 0x1ae20b8415081e 0x2a5a3dcc4d90c31 0x1d7419586170b22)) (q (w 0x1ee2035c06b02a6 0x176c25647c58656 0x1d8c3cf45db8962 0x2a4c3cf476380d6) (w 0x18dc6338aa700d6 0x1ec03c87270ec6 0x105c20a840f00fa 0x112c24647638fc6)))) (q (q (q (w 0x32ec27147d3889a 0x18dc26c84871aa2 0x3843e787d30936 0x1ac3cf85db0ec6) (w 0x128c24645db8fc6 0x4623b1c44d0896 0x331c0758775066e 0x113422584950e92)) (q (w 0x1ac3cf87630e4e 0x1d72035c5db0f9e 0x1efa035c06b02a6 0x1ae224806b089e) (w 0x265a08cc63d0f89 0x2a520a9c1fd01ba 0x1e42c8859f08fa 0x1054207807d00f6))) (q (q (w 0x112403587df082e 0x1ae54b844f0f7e 0x173203cc0e105ed 0xf8c688407b83fe) (w 0x1b0c36086a10ce6 0xa5c2f2407d80d6 0x5b466f440f8b82 0xcac540416d8076)) (q (w 0x105e06a8506882b 0x260a224c06b1275 0x1ac501444b80d6 0x113e0358650889b) (w 0x199224ac06b0d61 0x1ac03f450780d6 0x176e035866680ff 0x1ada328c06b0cdd))))) (q (q (q (q (w 0x1ac339466580d6 0x194e03586528ccf 0x106a324c06b0c91 0x1ac359441b80d6) (w 0x19ce035886e8cdf 0x6c2358c06b1505 0x1ac55941b180d6 0x1ade0358a2c8d67)) (q (w 0x285a360c06b15b9 0x1ac4df472780d6 0x4ee035813a8e93 0x2cba3aec06b1649) (w 0x1ac57e476380d6 0x1e7e0358b2a8eeb 0x32d23dfc06b1821 0x1ac0d647cf80d6))) (q (q (w 0xd660358358835b 0x1bba3e9c06b16f1 0x1ac57d46ef80d6 0x1f5e0358c0e8fab) (w 0x2a423ecc06b16b5 0x1ac62747db80d6 0xa8603582a08fbb 0x208a3efc06b1a59)) (q (w 0x1ac2ce47e180d6 0x1f8e0358a188b3b 0x5923f2c06b1a71 0x1ac160416580d6) (w 0x15fe035857e8583 0x27023f3c06b1ac9 0x1ac47847eb80d6 0x181603586048fe3)))) (q (q (q (w 0x174a3f9c06b1319 0x1ac25d45d380d6 0x1fd60358a8a8977 0xb1232bc06b0cad) (w 0x1ac62e42c580d6 0x161e03585868fef 0x22fa33ec06b0cf9 0x1ac16447f980d6)) (q (w 0x11e03580468593 0x52365c06b0d95 0x1ac6a9401580d6 0x25604a81b080d7) (w 0x2dba0d8c5b9006d 0x30023ffcbf509b2 0x1df2400c5b30b62 0x9ec16048098b42))) (q (q (w 0x5a42d285df0fe6 0x2ae402842c18726 0x205631f89f2901b 0x1ce44bc84410edd) (w 0x206e07380e513e6 0x6c14f84670141 0x12342298a27002e 0x14fc1b087050a5e)) (q (w 0x6e277894d0a76 0x1e0c00d81e7132d 0x1ba43b881d10656 0x1dba00dc8090efa) (w 0x6e00d80a188aa 0x1e0c31c81430c59 0x1dbc288885909d2 0x308c22b8979033a)))))) (q (q (q (q (q (w 0x1d4a0e8c6030982 0x206c00d436199c6 0x1de41b083ed03a2 0x125c258871d095a) (w 0x1dba00dc77d1012 0xde439c8455080e 0x20241b0801b0f02 0x1df425684b10e3a)) (q (w 0x206e35184948037 0x7c26488218792 0x79c2c9853f129e 0x1db43a98739107a) (w 0x252c5c08379166e 0x208e3be88090ee2 0x30c36882ff0141 0x1e0c2778452905b))) (q (q (w 0x14ec39c8b9d0a5e 0x7c406680cf0ede 0x1e04416875308aa 0x1dc425a83ed1046) (w 0x125c3be88090dd2 0x26cc2434453820a 0x118458184b50212 0x42608280c307da)) (q (w 0x208e5968a511471 0x284416c32b132d 0x114c00d40a183ce 0x4142438779096a) (w 0x39c22089f28037 0x1dbc3be880906c2 0x1d4a229c0c312f2 0x2863be81f10142)))) (q (q (q (w 0xf0400d81d10ef1 0x2024254891d0a7e 0x114c00dc0a10efa 0x30c07283608143) (w 0x202405087390036 0x351c15e401b8efa 0x115c19688228143 0x1dbc00d86030e72)) (q (w 0xacc31941d188aa 0x18e460e83651352 0x51c07480150f06 0x1dbc05081d10642) (w 0x1ba43b8875308aa 0x1e62050c0c3020a 0x38447540e98bee 0xace26e87a083a3))) (q (q (w 0x1aea1b0c6370f71 0x242229c4d30c92 0x148a22bc1bb039a 0x13fc31846bb8312) (w 0xcf4565437d86fa 0x208e1f480369013 0xec41d981bb0d39 0x4e43f0483385fe)) (q (w 0x1aa427c4139826e 0x1e94186868d097e 0x22354c2b10bfa 0x2aa3d2c681039a) (w 0xfb4512800d040a 0x79c0f9814f07de 0x168448e85390bce 0x1a7241dc52b0126))))) (q (q (q (q (w 0xbfc1d883b31186 0x137626e86149083 0xe2a422c3630629 0xce402342c18582) (w 0x213e1f085569093 0x76c3ed801d0c9d 0x20ac417840d04d2 0xaac185838b071a)) (q (w 0x1f6c5b8844e83b7 0x136430a47db96ba 0x35e06b86da90a3 0x216e010801f0585) (w 0x34c425b8b4f0f99 0x1a7c3f789370c92 0x10b429a87bd0796 0x1914048485d90b6))) (q (q (w 0x11642ea8b0690bf 0xce44af873490c7 0x1cd43de88310afe 0xb122bfc2b10672) (w 0x1e0c3d687bd0e2a 0x21be5d8883c90cf 0x1e62433c8670ea2 0x34f418e88759296)) (q (w 0xcac69e487785fe 0x25743d6487985fe 0x1e6243ec80310f2 0x66c3a8886f0e86) (w 0x21e43d6878310fa 0x200c3f780790e6a 0x15fc433879890df 0xe14437878300f2)))) (q (q (q (w 0x15fc43b87ac8aff 0x21b436d457f90de 0xbd403c846901ce 0x3a2bfcbb10afe) (w 0x219e23480e715b2 0xff2437c2e30435 0x15a432b887787c2 0x1c543f783e9093e)) (q (w 0x1f342bf876b0f7a 0x79c0f781e9111e 0xe2c2e9882b0676 0x1ef438a882f0726) (w 0x21e614e857f0ed6 0x127c1f0804912dd 0x12bc3f7812f090e 0x2cb45288c0090fb))) (q (q (w 0x21f43e6488d864e 0x1d440668735111e 0x15fc3b580c3111a 0x26c1ae487d89b2) (w 0xabc0f780070d2e 0xaf416185ed055a 0x1b6a003c7bd0e2a 0xd7643e81f90402)) (q (w 0x190c4b488e10ea1 0x63427e800706ba 0x20141c9833702d2 0xe1443c8799053a) (w 0x1e16a857f0ed6 0xd762be857b109d 0x1dac3de859501f9 0xd7430340fd8afe))))))) (q (q (q (q (q (q (w 0x7643bd435d8be6 0x2dac4bf801d19ba 0x17ac2f482bb057a 0x2174602457d87c2) (w 0xf841ae857d0c12 0x3f439a8d310f9a 0x1ef43f789370936 0x15f62bf876b05aa)) (q (w 0xd743f886af0891 0x66469887cd07c2 0xe4c1c587350356 0x1fbc49b857d01fa) (w 0x200c16a87bd0e2a 0xb8c1534007800e 0x105c04b839d0506 0xe1400380fd81aa))) (q (q (w 0x10b43cf8b76800f 0xaf429c860d0192 0x17ac2f485f30bea 0xadc0f681f50c0e) (w 0x2fba0f6c7150b3e 0x2ce20fac2f901aa 0xa0e1e084af09b6 0x25608580950219)) (q (w 0x6ec086c69d0761 0xbe431e80090f4a 0x187411f8314854f 0x27e277809e847f) (w 0x179a1cec1ad1605 0x143c35386670862 0x17e42468a2107ca 0x32b4471809f0bf6)))) (q (q (q (w 0x15f603a84ef0936 0x114a34bc09d0a1d 0x2d440d083f9085a 0x143c2898c290afa) (w 0x9e424685551442 0x123c07c890505b6 0x2d24656862b0bf2 0x13bc24d88e30bf6)) (q (w 0x13c000820c8afb 0x1964346842d07f2 0x141c03f8c910faa 0x1554510850f0afa) (w 0x17e416d848d04f2 0x18ac48280f90bf6 0x2d24656848f11c6 0x669484ef0936))) (q (q (w 0x1cba2bec1fd001d 0x24f43cb45f995ee 0x1c822fdc7ab179a 0x38407389f50882) (w 0x18c258812e8d4f 0x1d6c69887648d5f 0xcac3c247a58e36 0x1a1c16947f1864a)) (q (w 0x123c16c831290bb 0x21e600084ef0936 0x21f62f4854f1491 0x123a446c4ef091a) (w 0x10c465242d785ae 0xd541ab87d51922 0x13bc6698cad0002 0x1fdc1ce48958936))))) (q (q (q (q (w 0xe762778cd3195a 0x111c28784cb0359 0x225e2de8b1b1442 0x226e277839d1921) (w 0x1c8234bc6970a21 0x1872454c30305fe 0x1cb42c8873b065a 0x186c39e472d8b22)) (q (w 0x164439687850c86 0x130428985e70342 0x226c04f869708ce 0xd3c1a284ef0c3e) (w 0x21e4000835506ae 0x10230dc49b1a52 0x339438d472d8b72 0x27442668737172e))) (q (q (w 0x126c04488890b22 0x21e61e8861b0ed2 0xb5c249813d1491 0x126c49b87a501ea) (w 0x1da42f8800109de 0x1304641413d8c36 0x4f404488791112 0x14d41f6861b0ed2)) (q (w 0x27c2cf86b6827b 0x30b426184c91636 0xd541ab849b1492 0x4f43b285f10002) (w 0x1d64372861b0ed2 0x1e9615181b6827b 0x144434b891b0359 0xd5c1a284ef0936)))) (q (q (q (w 0x181a43cc00106aa 0x169435b48898af6 0x13245248b1b013e 0x4f43ad8ca50986) (w 0x1d6437287690be2 0x41aa83570936 0x167c2fc413d8c36 0x27c0d386b703fe)) (q (w 0x130c2648a5d107a 0x41aa83570936 0x20f648d87328bf3 0x17e43d583b30602) (w 0x186c0008345066e 0x2c0c0c68cd3195a 0x1cf22fcc49b09de 0xd1419b85f91082))) (q (q (w 0x69c52e45f98002 0xc0426184c90e3e 0x17e43c287970766 0xd5c1a78345066e) (w 0x334c656861b0002 0x126c2778b03031a 0x17e655b8784834f 0x17e62fc831d1ae1)) (q (w 0x17e465285bd034d 0x4310834f068a 0x69e30f861b0a0a 0x17942ee809f1129) (w 0x69c5f084611492 0x2e442fd409f8936 0x186c000834f068a 0xbfc3d541a7813e)))))) (q (q (q (q (q (w 0x186c00083451722 0x6ca04fc1a7013e 0xd5c513888d0aaa 0x69e27782d706aa) (w 0x4f434b809f091a 0x6ce000849b09de 0x1e5c399831d18dd 0x6740d98bd30f56)) (q (w 0xd3c1a284ef0a22 0x4f424d861b0002 0x38460487328367 0x1e5c18e81d50186) (w 0xd140d984cd0f56 0x4f430d8001069e 0x1eac203874e8367 0xe040d3849283ab))) (q (q (w 0x12521c0c4ef01ea 0x21f42c083e50d42 0x1a5c26484c30bde 0x17c409e809f034e) (w 0x2f4c00082d7195a 0x22a216bc4ef0936 0x75424d8bd30702 0x186c09e809f0366)) (q (w 0x27e2778001068a 0xe0638f8d070e31 0x35b21f2c5f912e5 0xf941c080f505ae) (w 0xd1424d81d5013e 0x4f430d8001069e 0x13bc41e409f8366 0x27a0d9c49b0c36)))) (q (q (q (w 0x111c58d41d59866 0x13bc0d381ad134a 0x69e1aa8357068a 0x24216bc8891441) (w 0x6340ad8141042e 0x16e402182d70a26 0xf7c2464043863e 0xd5c045804285af)) (q (w 0xb5c26185f106aa 0xd3c38f87190126 0x1a5c26083450e42 0x6cc5e98b91034e) (w 0x186c64982d51532 0x34a439280010552 0x126c277809f03aa 0x10c44685ee8087))) (q (q (w 0x126c0d985f10552 0x296c1ce4043813e 0xf04277849b08c2 0x21e425a84c1090e) (w 0x754694804307da 0x41aa8357068a 0x2e4416a82a91532 0xeca021c09f0366)) (q (w 0x14420d3c505060a 0x69a0d9c697035a 0x186c3d583370c3e 0x69e0218001068a) (w 0x119c44b87d51491 0x144c3a784c509de 0x6340df8511088e 0x324c1aa835709de))))) (q (q (q (q (w 0xb54154849b1532 0x1eac0218105013e 0x75630d8001068a 0x113c4478cb70f95) (w 0x20d40f4864f0ff6 0x1d3c06480d103ce 0x69c18f82bd0576 0x13bc3d5879703aa)) (q (w 0xd541ab834f068a 0x2a6430d8c930002 0x27c16a82a90936 0x19dc13080d2834f) (w 0x244c00e857b0cca 0x123a0eac2bb057a 0x130c0ea40f781ee 0x2f4c5c881b30992))) (q (q (w 0x2a640218105034e 0x186c04f82a91926 0x41a2835706aa 0x27e16a849b09de) (w 0x18620d3c5b31719 0x1cea0eac4d90c7a 0x148c1a884e910e6 0x1cf2130c1cb0c7a)) (q (w 0x136425782611a1e 0x2efc3a74261813e 0x274a130c2610703 0xf14659439d8966) (w 0xe3c2ed8b1b144e 0x155413c84f709ea 0x23449682e1091e 0x128c370873f068a)))) (q (q (q (w 0x236130871901ea 0xc9404681d50e79 0x3d4481873b013e 0x2361c082610e32) (w 0x335444788350e95 0x8340f382a90922 0x764063864b0d12 0x2b1404a80cf0e7e)) (q (w 0x26541ab83550dc2 0x128c046873713fe 0x27c130871901ea 0x23439b82a90576) (w 0x25632787ce811b 0x113a130c3d3001d 0xffa14ac29b052a 0xa543df42e181aa))) (q (q (w 0x20ac40481e90c9e 0x1e842738956852b 0x34c449b855286ab 0xf846bd438180c6) (w 0x3f617e80fd0422 0x7241c7c1b90121 0xfca1f2c225078b 0x2192203c42f0856)) (q (w 0x7e4447442f8402 0x13de26c861c888f 0x11222aac58907fd 0xbec081458194fe) (w 0x20c056812f024e 0x15a2056c48717fe 0x1743c642fb87d2 0x17ee17e82330236)))))))) (q (q (q (q (q (q (w 0x1fec30dc94b0f25 0x19de2e883fe8c43 0x174420f8471095d 0xac05a812f05c2) (w 0x146c204800f005e 0xdac10e81c7010a 0x2532204c2fd0e2e 0x1872313c6270b42)) (q (w 0x73e38b81cf17f2 0x22d2313c6271005 0x188431388b701d2 0x16240e7855303ea) (w 0x102409085b90ba2 0x79c38b833706d6 0x872074c21d010a 0x3a607481cf80ba))) (q (q (w 0x146c07481cf0465 0x27da074c2fd01aa 0x1d7c3f641cf81be 0x102640187cb043b) (w 0x146e4588505095d 0x12bc28285010c69 0x47c11982150ae6 0x3a4307851b01fe)) (q (w 0x146e17e839b0752 0x22bc2a9c42f001d 0x146c17e83a9023e 0x146e17e839b05d6) (w 0x27c436c8be10db5 0xe6e1cd8b608ae7 0x1ff2313c0df0ae5 0x8f234bcbd917c2)))) (q (q (q (w 0x146c1cd811f001a 0x47e17e83a901d2 0x47a1cdc9eb0fd1 0xe6c3f7411f8962) (w 0x11c421d85488737 0x3c0188029016a 0x844172800d024a 0x1a0402e8233047a)) (q (w 0x47c08e82fd075e 0x19aa018c0e90962 0x12bc01882a50742 0x4765f0863c8063) (w 0x18f208fc49f0812 0x47e08f87cb145e 0xbf43b383670465 0x178c3878128847b))) (q (q (w 0x27c21d0c1b705fa 0x37c00743a981be 0x85401883a10422 0x127c5714031847a) (w 0xe865b6869c847b 0xeda16fc03105bd 0x46a1d0c2fd0742 0x13bc189411b8f4a)) (q (w 0xb7c2b980e88627 0xb9449f80908813 0x15c092851b81fe 0x85410886270812) (w 0x46c16f80e905fa 0xe5c17742df8062 0x2417e85fb0d3a 0x146a1cbc0310236))))) (q (q (q (q (w 0x10261cb82150062 0x224a16fc2df072d 0x46c17e82df00c6 0x12cc09642df8812) (w 0x88c3c644b380c6 0x46c01882fd00ba 0xb7c2574031872e 0x102417e8031025a)) (q (w 0x158c3a840318236 0x88e0fc800c8237 0xbf444f81b70249 0x9ce44f827285bf) (w 0x7e41cbc00d01d1 0x8041cb44098062 0xe5e01884090db2 0x72c28dc4af025d))) (q (q (w 0xc4100800c8ac7 0x2f84074457381d2 0xbf424f854c8bf7 0x153607480310442) (w 0xc42a6822313e1 0x88e2b980e9072e 0x18c41db85010395 0x302a1cbc36b05fa)) (q (w 0x3fc44183970c72 0x1b6c1b582e717de 0xbf42b982230812 0x88e01882210452) (w 0x178c202843908e9 0xbc258863f0ac6 0x140a019c9370066 0x120c29485210c76)))) (q (q (q (w 0xe5e17e81cb16da 0x22ac4c989110ec9 0xe841d785050642 0x36c03986b50d02) (w 0x79c17e86af0186 0x12c445180e90062 0xe862fe8a4880e7 0x22ac3fe87e90f26)) (q (w 0x227c14885b90302 0x1cc0e381b70d02 0x1ce074803103ce 0xe5c039836b12a9) (w 0x1b7c20083cd03c2 0xc411082290782 0x1ce17e84b10aea 0x9ca0c0c2fd1511))) (q (q (w 0x11bc33f422985fa 0x24dc258840505fa 0x23ec3fe427381d2 0x28d43c94291923a) (w 0xd7c14885a10ffa 0x79c0748c57066e 0x28bc36d42918062 0x9cc0c0829113e2)) (q (w 0x101422c822901d6 0x24dc01984b100e6 0xbf411082230aea 0x232a019c0e90062) (w 0x1645b6800f0d3a 0x22740db82fd0962 0xbba039c0e9126e 0x77c465869d06d2)))))) (q (q (q (q (q (w 0x47a0c0c03105fa 0x8f43e387cd116e 0x1d845e587e8823f 0x20431a411f823e) (w 0x47c238841f0a02 0x8ec05a82e5127e 0x3ac07f869d0122 0xbc01582df0ac6)) (q (w 0x1cc00781fd0402 0x6dc01880e905fa 0xae0198181113a 0xaa017cbcb0ed5) (w 0x2ec65e402b86ce 0x7dc11c4031855a 0x37450840338422 0x2ee0708c5a80e7))) (q (q (w 0x20d456180311239 0x48a018c1f116fa 0x10ac04e85970faa 0xd242f283930bbe) (w 0x276402829d068e 0x1f0c2df87af0dee 0x272074c02b0f3a 0x29c643409d8b7e)) (q (w 0x1f3406f83db006a 0x8e4006823301d2 0x11e4097411f85fa 0x48e2c585490902) (w 0x7946a1828112da 0x3408f86d912aa 0x1f3417e82330472 0x30bc3e3411f81d2)))) (q (q (q (w 0xa744b484ae8303 0x1540528741025e 0x37c0c083db006a 0x37c5088c870eb6) (w 0xbf408f82110db2 0x3a43e6802b0f3a 0x1d6c01887c6814b 0x1bdc00881fd0402)) (q (w 0x7e45f287c68063 0x2940f380310db2 0xc607487cd0d2a 0x2962fe833f14f1) (w 0x3a617e899f19d1 0x47e17e899f0249 0xa6c0758b090925 0xe4c1c6826711b6))) (q (q (w 0xb540c686e70382 0xdcc048418185fa 0x844452422191b6 0x3a408f80570db6) (w 0x127c3cc818105fa 0x9e43bd40e98e2a 0x7bc08fc84f12fe 0xb0c0eb85ed055e)) (q (w 0x1ef406180d7057a 0x20ac66e8cc481af 0x127c06b80e9105e 0x1c5408282d507c2) (w 0x35e3f787510f7a 0x8140dc80070d2d 0x191417e82e7187e 0x6341c68337133e))))) (q (q (w 0x47a003c49f07c2 0x30c15e85ed055a 0x1c24880eb024a 0xbf416a801100ae) (w 0x127c5b183e10f7a 0x267c17e88a0800f 0xf8424f80070db6 0x1e3a003c0d70fde)) (q (w 0x27c41088d43105e 0x1c17e801101a2 0xe4a003c0eb047a 0x4bc0c680d79756) (w 0x1a54257802b05fa 0x1d3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010484828979255),(3,30409193986145286126110231966548992005),(4,1153027620096893088),(6,128108407095399),(7,1327236),(10,314466088864870721826681200646),(12,663568504858282274705457250320),(13,9335079422074141720601),(17,454903696485195781),(19,139654017171559),(21,12953510041),(22,125357748953229),(23,1144013269855166565),(24,900820541056540744),(25,8560118013150130102408),(27,130857454583910),(28,48383880929287),(31,1134975279509479447),(32,130857454321766),(33,684616968858951735),(34,9999704117),(35,2435262985793991778310),(39,1188963496839159812),(40,1188989885118226436),(41,7969822190145161535621),(42,8449491577607535337605),(44,1044945627757355141),(45,1031438677367636101),(47,65289410679056260041703569),(48,8560194574893215694993),(53,14610384314612012646466),(54,130855172620390),(57,100617461899397),(60,1482905),(61,129757741490278),(62,106087041105834144812302402),(63,1823983139865886726),(64,131407344418919),(67,1153027620029792413),(68,128108474212454),(69,15638012006),(70,702631366697082908),(71,3800425643785031442457),(72,11678236816),(74,1338799979950018800216235059494916),(75,15638241382),(77,56631426015279),(78,4685936913317030797318),(79,69825498636343),(80,76471273516197978629914649),(82,571992890763812890),(84,1139536613295431700),(85,1044936279761125521),(86,544758906991466359780726218900),(90,7674638256168252833925),(93,100617461989529),(106,12282290278),(107,105558888161312),(116,77075773197895700874707009),(123,423386749323370515),(125,9445732883617782431840),(126,567034573184288169939687891017),(128,10604445847),(129,12215107735),(132,66494499170541652645453845),(134,9445602264933595545758),(139,7010586996361904955494),(140,139101174407264),(141,9371846795138746294300),(142,77682818832005775491784777),(144,130852958003302),(145,581901036256473691554927812744),(156,2150123604822501335320604474130436),(157,20272937941218944191049868701333684247),(158,6641399877020267503668),(159,837725059920863261),(161,140203773485158),(165,28110772063616335471624212),(167,3542139693309100163076),(169,869298094323474565),(170,69823350923296),(171,3579091737048506376209),(178,309507981847180732473360662534),(182,163424406938735201178414628868),(183,69822948196383),(184,12349513881),(188,1153060605781303479),(189,633883637795520632512555835543),(190,101167351996575),(191,59380406452277),(194,140203772993638),(195,837769594772398143),(199,3246874671996763054100),(200,35738087579677),(207,69827377872958),(211,9335119983066949582876),(214,158470228893074475671022075910),(215,9335119975917507018939),(216,127556637286502),(217,16118796223202414173910427583037767686),(219,106114550341785),(220,88521357598816),(221,106113677910112),(222,76775239019109756221972643),(224,88521223381088),(226,106113677893728),(228,88520954880096),(229,106113677860960),(230,106113677795424),(231,1134996176808091772),(232,125906430894233),(233,7084274890716363227233),(234,139101174464608),(237,302077319260012413655057637382),(238,1324114368627302439),(241,7010609527556194721942),(246,9371513511723756068893),(250,106115422937190),(259,125907571515495),(261,1324087980348203042),(262,1324114368627269666),(265,11208515686),(267,11745419366),(268,100616522457190),(269,125907571605606),(270,623977397139614287798200893513),(271,9408974484761915957273),(272,7047498510454718906512),(274,65288156192370657375739954),(277,129757741342822),(283,1044931881580167207),(286,56630687899670),(287,76472675513805023346032652),(289,69823149596707),(290,572016533485404219),(291,12953493657),(294,1058452027922145455),(296,1139536613565079654),(299,70122383560138450300239959),(303,35737819275296),(304,13490495650),(305,8560113499103262998630),(306,7416419880028502917256),(314,69822948196399),(319,8818372430181056897146),(320,12819243169),(321,86321931223109),(323,864780199165861952),(324,16040419431),(325,102266795630628),(330,240180317295729885810335465476),(336,30527812208255180518694918),(339,1139516821214781536),(345,139103926198368),(347,8389435428),(351,1153061705292832870),(352,562986241667497990),(354,4611983291740613484550),(356,563005483590893597),(363,109407715917911),(368,15973408870),(369,125905222803558),(374,486445391383642117),(379,12147957908),(381,125907504652390),(393,572013784035156006),(396,1067482316921069722),(424,9445872482560437911705),(425,572010482949677085),(426,9335106446974669529236),(428,158475367750253137817556353030),(430,563008784206323785),(432,140204712624224),(433,106115691405456),(440,102816686727343),(443,125907370295398),(444,8389402653),(446,1153061704621613152),(447,1071976021816033382),(448,125907571761305),(452,7416419871233148133478),(455,783714856117338208),(461,1144039656590589990),(462,7416419867933875011680),(464,572017632325853243),(468,89070710726742),(470,436899747295633425),(482,95668317397088),(484,1459208065542299652),(485,1459221259950268420),(487,139103590490214),(490,14496997529),(492,990910678431080498),(497,179226167279687),(498,534842691406339167857802666034),(499,3763523139640452431888),(500,1638599),(501,8389042212),(510,14623272696601146327750351938570469380),(511,15973269606),(515,490940743062986822),(518,3556974611),(519,6912868399),(522,1139516820879220900),(523,130857253134438),(525,1824016129241743426),(526,139103926198300),(528,128657692524572),(529,105009870544925),(535,15839568005),(537,396351403905458184),(539,6789185531782209126533),(542,15905824827),(544,139101174407331),(545,140754468577468),(547,15369576611),(548,311979932621640291905047756806),(549,163424709612943488351884935172),(550,1783494179163750429),(551,1783450743219552262),(552,869295345544495252),(553,37480611536681379310354460),(554,6510092313),(555,106114550341728),(561,105565264322624),(564,100617461989524),(565,114912724066400),(566,114912723607648),(567,114912455172192),(569,114912656949392),(571,250093811653911673913078759428),(574,129757741654118),(575,12148048025),(578,9445881488110492541084),(580,9445881512849839677542),(581,35738087776304),(586,1783483732595408962),(598,14564270176),(599,14563876960),(601,7416419867933875028064),(602,119310434631777),(605,1837537371873566773),(619,14832738400),(620,16980353120),(621,14832345184),(622,1153060608667132000),(623,139103053258848),(625,1153061708111528038),(635,139104060145760),(636,12913153249393756520478),(637,12913288357932669026334),(638,104465954168934),(639,140202699120736),(640,14966571105),(641,17047478430),(642,141304291885153),(643,1751925545827958790),(644,828762947690102886),(651,141302211223648),(652,141302211158112),(653,6789122479188067024992),(654,141301808111712),(655,9445732885817342951520),(656,8191345279406278180960),(657,9445732885817342558304),(658,9445732885816805687392),(659,141304157175905),(660,9445723876418527690848),(667,112713432015001),(670,76773873933023405214556262),(677,69825498669118),(680,828762947690086502),(681,15839568034),(682,130307899834470),(687,15369576485),(688,103366241050781),(690,125907236061286),(691,125907571744870),(692,125907370434662),(693,104465887043686),(694,130857454297190),(695,104465886789734),(696,574464024742419781414476505113),(699,130855373946982),(702,12148056226),(703,17047134334),(704,20937125941655522712030134606579761158),(707,14610393299266446688262),(713,7181475876),(714,1024107),(716,68726658211932),(718,1837537374759501890),(740,13503584176538450182190),(741,9445881488110492541031),(742,129757741351014),(743,3579064696205866115094),(744,139654017663150),(745,2435262984144589889542),(747,69827377504318),(748,10049028130297484764361797100387636133305906233350),(749,1765436344710070278),(753,972883632652976273),(764,851279839670779932),(765,58337422993857403861786697),(770,37782916656944898505940998),(773,68726255484987),(781,125356808839268),(784,138553767444580),(785,131403519107230),(795,141304359002208),(797,141304358510688),(798,141304224292960),(801,141304291393633),(802,139648782508177),(803,14351864145614343290884),(804,1751958535203815490),(805,14499438098204019703812),(806,139103993372873),(807,14647012050793696116740),(808,1841997538375368710),(809,1806001730732261442),(810,15089733908562725355524),(811,163427732185800990100757389318),(814,3252489),(815,3318025),(816,3006729),(817,3350797),(818,1837526928123854914),(819,1769972933713297474),(820,3219733),(821,104465886814352),(822,3219781),(823,32040076413534073833144348),(825,262470491963644309505084358662),(826,140200551833744),(827,1144042959890858086),(828,680100174488068169),(829,3252503),(830,314463368781781092510665482246),(832,106115691372688),(833,1825580282690812405835944039596036),(834,106114550341789),(835,1482917),(837,3252519),(839,3350823),(840,869299193969549478),(841,125905222795366),(842,140200014717065),(845,3350847),(846,12953460894),(849,3252549),(851,1139510221526794264),(852,21103563476578314656859276219336998942),(854,12148031637),(855,905324690909896852),(856,14462819345579271913478),(857,14610105065593773359110),(859,2576133444032019622832671102844934),(860,3800421136337113128968),(861,77379369995594190497701984),(864,2089330845373127306826069313716228),(866,864780199434297408),(867,9408978994413086113975),(868,427876053152079903),(869,38388006895668355785957382),(872,12349513876),(875,1908935),(876,109962035494984),(877,139648849444990),(879,13221798050),(881,89070911914012),(883,95668317429913),(885,114907488813159),(887,30529029805961730265759748),(889,15369412773),(890,8744815142966249611408),(892,9445872482560438042777),(893,1153060605781270685),(894,4807512974381951388001302459089029),(895,125355198283876),(897,139101174407321),(898,38387896215216005874655252),(899,9335043399328464052364),(901,102816082591907),(902,572004985391734809),(903,824254399589310608),(905,905324141422518374),(907,104465886814310),(915,215421515808933400127878594564),(916,869297544769232919),(918,127554489802854),(920,56631157776457),(929,391848905669009433),(930,1012654901366972714194714017796),(932,311980235037580650697946431494),(934,58337681405933413941379229),(942,1338770269389075937576639440928772),(943,55617339782617703163551817),(945,14610384323408709820482),(954,2576121064631110260203554825437190),(955,1044950024864448657),(957,19949268479188367631859716),(959,83017289097269),(965,1153060608600219868),(968,69822679621663),(970,7248273455),(975,262473817026188621641226010630),(976,1917132),(978,106114751668377),(980,855785096552300646),(984,869298094726135952),(986,2576133443125325303167590026313734),(988,140754468438112),(991,119687235102965002542497798),(992,15369576601),(994,1153060605781254240),(996,828759099600830473),(999,14610114065644726231046),(1000,828762947555868816),(1001,15089873537195483340806),(1003,2535541388027715310468410349305862),(1004,250083837167232510801697964038),(1005,16782842246766628977134978689918976006),(1006,17946646998967028325384162886027763758),(1007,255035597656455968619560566788),(1008,262470491963644302907209203716),(1009,37782510828580774588129286),(1010,2656623907530002735108),(1011,14610384315711524388930),(1013,240186966424658276016449552390),(1016,1139514621720789050),(1017,562986240526524444),(1018,37783027526586366589157422),(1019,314466089676631054858930331654),(1020,1837537375631974466),(1023,140754468773984),(1024,1144053409479696510),(1026,532542),(1027,4362559543),(1028,53330676506655),(1029,10201342041),(1030,2804229396311247495172),(1031,13422567513),(1032,3579078226250094084125),(1033,436897547534204957),(1034,8117472716023735197750),(1035,56631425949743),(1036,436896997308817433),(1037,1463728159052103746),(1038,54429986775078),(1039,8389492795),(1040,32039854976034099578814468),(1041,130857454600294),(1042,864796144299327633),(1043,9408699769036830310556),(1044,3691421716),(1045,3959857188),(1046,1139516820744863892),(1047,3959857172),(1048,53330676531225),(1049,9445602264933595521120),(1051,12282405012),(1052,864726316518416407),(1053,68915560772931565669580848),(1055,103366241058973),(1056,9445602264933595570357),(1057,436900847076180041),(1058,869298094726267024),(1059,101167217803417),(1060,2435262984144724336646),(1061,15905824890),(1062,13423018073),(1063,495452590436966473),(1064,140754468831328),(1065,1139541013221834780),(1066,139104060145821),(1067,35737349365785),(1068,4685909894469454659609),(1069,4630945797),(1070,12617949332),(1071,1144009973669544089),(1072,1139515171880231093),(1073,534850852799243117640429617233),(1075,100617461989528),(1076,129757741351061),(1077,140754468438173),(1078,101167352012952),(1079,125907571621990),(1080,267426181904570926632681062406),(1081,69825297080375),(1082,139650460008573),(1083,140210958444130675733473800895476468334596),(1085,1153060607593291957),(1087,15839568073),(1088,1157564200911634496),(1090,8560194582591139160200),(1091,105563988983872),(1093,101715093749812),(1095,15369576612),(1096,98966919217204),(1100,103366442524835),(1104,101167352012950),(1105,118759538204825),(1106,842274297670320272),(1107,855785096552407190),(1108,101716972797976),(1109,56631627382820),(1110,30240126828564),(1111,8449437548707537248392),(1114,8389607525),(1115,8523849829),(1117,1787970838340345860),(1121,103366643687583),(1122,29139474128901),(1123,15705350341),(1124,869297544769233046),(1126,16980459741),(1128,140754468479133),(1130,140754468831466),(1131,1031445275444060308),(1132,8389435484),(1133,842274297670394006),(1134,1148520721666203798),(1135,1153060607593242781),(1136,140754468429981),(1137,572024229395619902),(1138,69825901232176),(1146,1148557009039663285),(1148,139102986403949),(1150,846779546565075101),(1151,8389361715),(1152,125906229338260),(1153,69822948237334),(1156,60480052568102),(1157,79792351050323758680309764),(1159,1144045712897966267),(1161,8523849836),(1163,59380137852945),(1164,59380137992209),(1165,423386749323370521),(1166,59380540940324),(1167,3800466176732373262404),(1169,85768417255452),(1172,69823350890544),(1173,11073396786),(1175,15571132549),(1177,1067479016238186524),(1178,163418362088262686699541282820),(1179,1630311),(1182,869297544769216676),(1184,869298094726373530),(1185,855786744947376279),(1186,16040419495),(1187,3691397127),(1188,1139541013222129728),(1189,1024059),(1190,67627213692964),(1191,563009333827960868),(1192,1044961021121560709),(1193,12483518615),(1194,104465954168995),(1197,101167352037439),(1198,532512),(1199,35738288889881),(1203,125907034931381),(1204,53330676416541),(1208,103366442524829),(1210,60480052568134),(1211,572013784303591497),(1212,6510092317),(1213,436899746289025049),(1214,3579082729849251667993),(1215,463924643527991334),(1216,391847256133091353),(1218,3691421732),(1220,104465954169007),(1221,8389435451),(1223,139646433239129),(1226,30240126844950),(1227,869298094323564692),(1228,68727664812061),(1229,68725986779165),(1232,3247018800378709966856),(1233,69827377741886),(1234,436899197540294726),(1235,68725651185684),(1238,8523849820),(1239,59380138057776),(1243,83019436851287),(1246,3247018808627597598759),(1250,1062975419631304868),(1252,4685909893919765954589),(1253,21103644603738431148913084906686513158),(1256,69827377856604),(1259,108309143920676),(1261,91819354808370),(1262,486444288650280980),(1263,59380406329380),(1264,140203706007647),(1265,3579064707203264151583),(1267,391843407506751513),(1269,69825901404198),(1271,1148548761762881719),(1272,10872717398),(1273,100066430844982),(1274,89070643478552),(1275,138549337817212),(1277,53332488560672),(1278,34088551882790),(1279,34088551882774),(1280,55617303037778584380014728),(1282,67077390770226),(1283,1148521271623344298),(1284,14647012061241271173124),(1285,109961364119641),(1286,1144024266716463193),(1287,1135032463309357120),(1288,100617461858437),(1295,7248412737),(1296,262472608100405034160608231430),(1297,2576128492272046993798200480104454),(1298,56631627399206),(1299,3763460089245669244944),(1300,69827176489022),(1301,896264709727658052),(1304,69823350923312),(1306,69825901084731),(1307,572010484828979259),(1310,101167352037528),(1312,128656552132660),(1313,103366240968852),(1314,1139541013222031412),(1315,1139536613296283801),(1317,48380189507591),(1318,128656552230976),(1319,122601452789782),(1320,1139539913710731452),(1321,69825498406943),(1322,69827176489054),(1323,69825901109307),(1324,7379517354441903448118),(1327,8523309103),(1328,8187830322),(1329,864794494696104000),(1331,9482765963556937007156),(1332,35738087579673),(1335,1031434827935907973),(1336,869298094457921684),(1337,1139514621720789020),(1339,53330676531229),(1341,16949705687531087969410870700553781264),(1342,26599578057754881600725012),(1343,396351403905458196),(1346,104465954168855),(1347,138554170245244),(1350,265742617940320278),(1351,12282405021),(1353,4362313753),(1356,12214222855),(1358,68727664771149),(1359,1026926272452141106),(1360,3579064697305511960584),(1361,106115422937251),(1362,628911625031406149845175746576),(1363,386269332112014665571836854288),(1364,7248584757),(1365,32439284260889),(1366,59380809375812),(1367,436899747295649815),(1368,67076786413587),(1370,67077659254834),(1374,2150175607069896720337866078683142),(1375,1058448727910678691),(1376,29140413816857),(1379,15704875175),(1382,53330676473887),(1384,1135009372893569078),(1386,10872889481),(1388,100617461981336),(1389,139103590424757),(1391,1044961021121700003),(1392,9408663733091710558361),(1393,463919145969852438),(1394,463918595274367001),(1395,9445602263833815285905),(1396,9372085521654668328988),(1397,7969822202239789465736),(1398,7382802497),(1401,69826371108955),(1407,6510092305),(1408,69825901150270),(1409,436900846807621664),(1411,534852968530387144605004767330),(1413,563009333827960900),(1414,69825901404230),(1415,3800425643785501351944),(1416,10256632915856673923093),(1417,56630217932847),(1419,572016533216960585),(1421,314470320990737138909272211462),(1422,69825901322327),(1423,869278850789572753),(1424,8389484645),(1427,3556974597),(1428,8389435460),(1430,1139536613564973213),(1432,8389402701),(1433,8389353501),(1434,8389402715),(1435,68726725288027),(1437,8389042196),(1438,237708969987889299084955287558),(1439,14462814860124271362078),(1440,8523358267),(1441,314456719652852702304954155014),(1442,11953940561512599298098),(1443,9445602264933327044641),(1444,4161200135),(1445,549471593689333786),(1446,553990587083579417),(1447,463922444571959369),(1449,1459221259950268425),(1451,7247896585),(1454,119989614136321549866778630),(1455,55529901039652),(1456,104465886814358),(1457,3557007379),(1458,7379517383582249967668),(1459,7969822189595405746312),(1460,1031427681110368419),(1461,56631425900591),(1463,1153060608197492940),(1465,105015105847459),(1466,4362313745),(1467,22972247214591635689095172),(1469,4685909893919766347805),(1470,6778429460),(1472,8389435445),(1473,563003283292266521),(1474,68726255525917),(1475,6778445877),(1478,128656551936028),(1480,69827377766429),(1482,3246955748884884955141),(1483,990902432094724249),(1484,10403119255),(1485,12148056150),(1486,140204712665245),(1488,68726389776420),(1490,69825901060151),(1491,1153060608197492941),(1493,12885606449),(1494,1139515171880214682),(1495,628931575259332240216985731235),(1497,15369576629),(1498,69827377815614),(1499,99516876521496),(1501,32439150026777),(1502,572024229798092847),(1503,1040509),(1504,140200082071727),(1507,815240603197677592),(1508,59380540940341),(1509,6913040437),(1510,138550613155964),(1511,58830785101883),(1512,1153061708312830135),(1515,9371972910221762240575),(1516,463926292795432998),(1519,7121285486199331594393),(1520,572013784035156041),(1523,7379508347242648707124),(1525,810737003905851444),(1526,139104060137629),(1527,869297544769233062),(1528,1153060608600219836),(1530,140754468774093),(1531,8523653167),(1535,114912388489360),(1536,139653681873022),(1537,7969822202240259268753),(1540,3579060193705750372372),(1542,3246771088105553420296),(1545,128656552181818),(1547,1067482317055295675),(1548,68723436593178),(1549,100067706183734),(1551,4685963940414098202712),(1552,14647012061240264728582),(1553,1139539363417735222),(1555,391847256133115929),(1557,1139513522210029724),(1559,827445),(1561,9999671349),(1562,729669461565677620),(1563,846777897163456645),(1564,30239120105491),(1565,1144053409278304382),(1566,128658431582372),(1567,7010591510956984156304),(1570,103366375415956),(1571,247725469846380563),(1572,16980484325),(1573,1153060608667033787),(1574,314465182539449904476115304454),(1576,1139513522411446420),(1577,815242253136265244),(1580,1148520721598955670),(1581,824258248618221716),(1583,139100368904345),(1585,7382818883),(1586,3431490758462818295878),(1588,10604470301),(1589,1139539913710534820),(1591,106115490029721),(1592,1024122),(1594,8389238813),(1596,123615100264523036400721926),(1600,7969822190145161560209),(1602,15052975561944064507934),(1603,140200014717072),(1605,7248584771),(1606,100616455266454),(1607,7969880750134926712968),(1612,4362526767),(1613,9334894774493177626676),(1615,2190737936190730283264697402851334),(1617,729669461565677654),(1618,572010485164728393),(1619,6899911046515062464662),(1620,14647012061239056580612),(1623,571991241227755547),(1624,69825498456095),(1625,118779397026608461018873860),(1628,423386749323436063),(1630,32945885226412326380421124),(1631,6778478645),(1632,1144016568390033461),(1636,60452932245498840981340192),(1638,1324114368627269669),(1639,463924642386845731),(1640,7969822186296669536389),(1642,7379400247656378327068),(1643,55531847360577),(1644,3579064714900315299862),(1645,572024229798355031),(1646,396364600662204435),(1648,869298094726373546),(1649,59380406329364),(1650,4685909892270431592473),(1652,6789108968389319229585),(1653,1139513522411446436),(1654,56221692011957276891422772),(1655,6913015815),(1657,10805772439),(1659,1024092),(1660,139103590375581),(1661,105564190449728),(1662,69825901379654),(1663,1031445275443667077),(1664,3247018808625047183369),(1665,1153060607593291963),(1666,418884799030812742),(1668,815240603466113052),(1669,1135006622772535420),(1672,7181492294),(1673,9298059802902398820449),(1677,391847256401567769),(1678,1139536614571737276),(1680,8412165691662844444697),(1683,69825901404225),(1685,1139540462862295221),(1689,4362280977),(1690,9297978736455878959163),(1691,77076031200078167252795424),(1693,1810557),(1697,1148520721666203814),(1698,1058450378654703779),(1699,102266795630643),(1702,8389435443),(1703,68726255214645),(1704,15705120965),(1706,109957673058371),(1707,129758077427876),(1708,30240126771225),(1709,16039845953),(1710,125906363785364),(1711,139103590449316),(1715,6899897525270080618520),(1717,60480455049253),(1718,4685909892270431715350),(1721,864793387331919908),(1722,140754468831429),(1724,1031445275443699845),(1725,6789226069122295193670),(1726,76471642491565117270163481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d208fc4a51605 0x145c28c812f0052 0xe4c149811f0392 0x17043e7402989d2) (w 0x16e431a8bd10052 0x15641ba870105fa 0x350c4aa820513e2 0x2824643878f06ea)) (q (w 0x1c0417e85ed0556 0x1122014c6950f66 0x68c53b826d13c6 0x24c0748969094a) (w 0x187c16a8307190e 0xa5407440b58e02 0x32406887b30e02 0xaf406180b50f1e))) (q (q (w 0x1c46e40b58062 0x2d415580290f1e 0x1e30f803105fa 0xa64f883a919a1) (w 0x30c41782210f1d 0x634096812900ba 0xa44538337071a 0xbf41b8402985fa)) (q (w 0x2940a4882e816b 0x17404840a582aa 0x3a617e812f016a 0xabc0f78bbd0129) (w 0x30c15e82c30bd6 0x35c0eb818d01d2 0x1e3c3d987010056 0xdc404840d7814a)))) (q (q (q (w 0x15c0978645023f 0x3fc06b89f10752 0x2943c782fd0052 0x5f461f40298fde) (w 0x29617e88dd0c8a 0xea40528ad50249 0xbf453b8337114e 0x24465389f0814b)) (q (w 0x236c06d8ce9086e 0x2943a340d785fa 0xac3d180a581ae 0x4a402e838e81af) (w 0x236c06b84af0256 0x29425740d785fa 0x24402e8645025a 0x35c1d488a706e6))) (q (q (w 0x1e8c17e88dd11b6 0x256c15040a58056 0x1c0417e802901aa 0x35e01587a30f66) (w 0x32c41a38aff0fb1 0x1c0406b84af14ee 0xac3d187ef0f66 0x12bc5d5896881af)) (q (w 0xe041f485690052 0xac3d180d70fd2 0x35e0708d5c8053 0x1d840708b9b05a1) (w 0x1fb2014c2fd0052 0x35c62f87e9116e 0x35e01487470fde 0x35c0aacc2f0ec1))))) (q (q (q (q (w 0xf6c02a811e82fb 0x239208fc0db05fa 0x22bc257829308c2 0x244373805d01d2) (w 0x47c4f881f90e16 0x2d0c3c780a501fe 0x36c1f487c30ad2 0x1d840be87e90702)) (q (w 0x1fbc014874701ae 0x1ecc38082fd020a 0x152014c02b0f46 0x27c46438ca307b6) (w 0xa417e837512aa 0x29bc059805a814b 0x1d840528747000e 0x255449b89f100e6))) (q (q (w 0xbf41ba8c870e2e 0x16e014802b0f46 0xf6c02a80070e8d 0xa401587a30752) (w 0x1cc3b083e90ad2 0x1e4f88029190e 0x8cc12980af0245 0x1a546438bc103ca)) (q (w 0xbf4003821103f2 0x1e1c0805b0052 0x15603189371109 0xe2402dcb9b02a9) (w 0x1fa417e805501aa 0x16c1314055800e 0x321c02e80070fd2 0x2df43b0405b8052)))) (q (q (q (w 0x146a039c0c301ba 0xbf40398cd70392 0x1c3f4802b0f46 0x1d82039c05d0f86) (w 0x1fa417e80331796 0xa4643805d000e 0xcc03989f08067 0xce02d8029190e)) (q (w 0x356c1ff405580aa 0x1c3f480d500b7 0x1012039c02b0f46 0x2e6c11980b30962) (w 0x1fa46438bcb0ec2 0x1cc00680630dae 0xbf40148055000e 0x179c25888628053))) (q (q (w 0xa4102852b1212 0x1684039800d00c6 0x15436b802b1756 0xa613080070fd2) (w 0x1c014800d0065 0x16a019c0d50053 0xac3d180330052 0x2ea014c0070fd2)) (q (w 0xa45e5876103ee 0x1e00387e900e6 0xa639b8c3519d1 0xce02e81c90259) (w 0x1560038ced0ed5 0x37c1b9885f0249 0xbf4448805500ae 0x1566468211042a)))))) (q (q (q (q (q (w 0x1ce18485eb061d 0x17a418640a584d2 0x25fa05dc97f0bda 0x2ec09b816d0a66) (w 0x4ac258875b047a 0xb54448801101be 0xcdc3ac8007020a 0x23743aa80d5040a)) (q (w 0x15433a802900ba 0xa617e8c8d0422 0xd61ed82010069 0x1d92014c02916c1) (w 0x2b8202ac75b19ae 0xf4c455889103ce 0x2bc05884050782 0x2552058c4b100c6))) (q (q (w 0x36c44887370846 0x321c05886af00a6 0x1b5c02a84b10116 0x1dda029c76505fa) (w 0x16420588910422 0x15602e82fd0962 0x24dc02a8cd70eb5 0x1cb457640558eca)) (q (w 0x14c3b2805501aa 0x26dc0144053990e 0x14c3b584ef0936 0x8f42b44053800e) (w 0x14c1c083e90eb6 0xa6003802901d6 0x162c2578c8f0a91 0x79402e81c904a6)))) (q (q (q (w 0x7e45e08c871a86 0xa417e876b1122 0x14c108889080a7 0x15624f875e80a7) (w 0xe041f4875b0ad2 0x14e029800705fa 0x1c202cc667167d 0xd426b84db0392)) (q (w 0x12bc06f8cff025e 0xa417e805300ae 0x8cc140866a806b 0x4bc0e48091042a) (w 0xbf401484af16ce 0x1d54305876880a7 0x121c1b884c109b2 0x1d9400580530dbe))) (q (q (w 0x4bc0e48091006a 0xbf401484af16ce 0x79c45583fe8017 0x19ac1b88baf051e) (w 0x1da426c84870782 0x2244643876b116e 0x72404882150016 0xac17e8b67025e)) (q (w 0xa425780350eca 0xcc421f861c8017 0x136424380b507ba 0x15c03184af0056) (w 0x15e17e8bc080a7 0xa402988b70ed1 0x15c3b580350eca 0x2d44a940538016))))) (q (q (q (q (w 0x4a4243802d02b2 0x12bc17e81c109b6 0xa401a805300c6 0x6e409440538016) (w 0x174029809101fe 0xa425782fd0016 0x14e34786648017 0x171c2e283c30416)) (q (w 0x13d4512855707ea 0x14ac1f0849f169e 0x1d6c64385510ed6 0x124031805d022a) (w 0x1d6400382fd05aa 0x22440eb80350eca 0x4b202bc00b01be 0x12bc17e80330fa2))) (q (q (w 0x1baa019c0570052 0x140c30e85210b22 0x12bc01583710662 0x22dc3b484d90226) (w 0x36c643876b0122 0xbf4005803301fe 0x1c601480350eca 0x1c408b828f07fd)) (q (w 0x37c44882110122 0xce01980ff0016 0x84401a805b0ec9 0x16e00580df1122) (w 0xa411d82931075 0x37c44882110eca 0xcc02b82fd0016 0x32005c03500b6)))) (q (q (q (w 0x1684583407188de 0x14ac49b84af001a 0x16c00580710eca 0xd401480570066) (w 0xa61e088aa8017 0x1862019c3e900d9 0x35451e40358c6e 0x1a0434e806080af)) (q (w 0xcca02dc2f906d2 0x1861db83b1038a 0x1402038ccf305d5 0x3cc59f40b18316) (w 0x34142488b4f0cce 0x3a05ac4a107c2 0x98424340bb8406 0x37626c84ad01af))) (q (q (w 0xb44070886d0d59 0x292074c2f50d0e 0xe2c0d2875d0d06 0x257c0ed8601071a) (w 0xaac15e80c7019e 0xcec3ed40a594d2 0xcec3ec40a5814a 0xabc42d8cbc81ff)) (q (w 0xaec5af89df055a 0x229417180aa8227 0x2ae17e809701aa 0x15a40c4808113dd) (w 0x1c2c62c83e90202 0x7e41088abf111e 0x156c13c820a8103 0xfbc2ee41158aae))))))) (q (q (q (q (q (q (w 0x14ac2df8b0d0a72 0x354045805a822f 0x1a141428bee80b7 0x5ec1d8411f99c2) (w 0x4ae1958a708247 0x18c25989db0471 0x1f427c41378aea 0x55615a8c4680fb)) (q (w 0x17cc0acc5f50929 0x27fc0758b1e82db 0x265413b820c82f7 0xaa407a898115ca) (w 0x2ab429585c882fb 0x2c431741818a72 0x183c2ee85b90c5a 0x6c42ee40b18b22))) (q (q (w 0x14a20c5c5910a82 0x3e466c40ad815a 0x2d5c02786590a0e 0x11842ee826f07ee) (w 0x69631b8bf481f3 0x6a448c844b0215 0x123c0ba84fa8363 0x726345844e8373)) (q (w 0xd20edc77f0249 0xc0c357403589be 0x168c0b2422181c2 0x17dc19c82b10c0e) (w 0x7c00b811082cb 0x75c22542238792 0x32bc27981768453 0xd0440e40f181e2)))) (q (q (q (w 0x2ad2104c8170412 0xf1429042398b06 0x98625a84868477 0x27ea131c4cd12f9) (w 0xd5c0784269833a 0x1e941a840f1832e 0x121c28e816084e7 0x2934140c43f088a)) (q (w 0x21ac42a84e501ca 0xa3e23285e6850b 0xa043d380c319c5 0xa143ab8a4d165a) (w 0x21ac42a859109ca 0x35410b83828503 0x305c18c85550306 0x164465f8bc90f0a))) (q (q (w 0xa46343883e8307 0x29443d381830eae 0x75442a80350502 0x2944526403589ca) (w 0x3dc3b74183965a 0x14bc06a8abd126a 0x164c1ff83c3078e 0x24744ee853f0a76)) (q (w 0x16e40c187a703e2 0x179c2ee829f052e 0x164423084b5020a 0x121c24b88550f46) (w 0x1bc427283ed028e 0x5fc3d342818f36 0x139442a81830b22 0x1d5c01a82810782))))) (q (q (q (q (w 0x13940c142818522 0x2fb42c889dc8307 0x1e9c0f88cbf0f0a 0x1d5c14080c30306) (w 0x28438e42818522 0xad655187988143 0xad458b82190065 0x17742dc88290142)) (q (w 0x118406182b907da 0xd402288550b22 0x3c06d8281173a 0x9340a2404581c6) (w 0x5840af81b50d0a 0x9361f684e5005a 0x944a983050249 0x960df815b0dfa))) (q (q (w 0x2f7c6a2839f1401 0x20c05380a3028a 0x56c012800f00de 0x121c25a8707037e) (w 0x234427285b5049a 0x1c1c25a402587da 0x139421f8445090e 0x28e2728d1c80df)) (q (w 0x1e3c3cc809f0ed9 0x1bc0518024814f 0x85c119402587da 0x114012885480df) (w 0x1d82012c281006a 0x84c1ff4045827a 0x4945f58260824b 0xeac037412589ca)))) (q (q (q (w 0xd64471406f8d0a 0x1c14022831107ce 0x5840ae80c30262 0x9542f685e900de) (w 0xfcc29c804903ce 0xf0401683f90a7e 0xa4c14f88d1024a 0x17742f385b90b86)) (q (w 0x1b943b285a1162e 0x1394148876b0e36 0xb62308b9d07da 0xb4037cb2d0145) (w 0xa040128035094a 0x27c2fd8752805b 0x2e74381876b0ec2 0xd41408025005a))) (q (q (w 0x17340c58564804b 0x7a449a8cdd07c2 0xaf415d81e7003a 0x12643cd86f108c2) (w 0x4143d183e9153e 0xb615583ed028e 0x2c41f983e10b99 0x121c27783c10f5a)) (q (w 0xfb43d184b50212 0x30c2308721094e 0x1e9c15e82bb03ce 0xaac272802d197e) (w 0xcbc3ab83270f0a 0x34041fa402d865a 0x2c62128a4c806b 0x1e9c1e08b4518d6)))))) (q (q (q (q (q (w 0x15a40be876e8213 0xfa4084803507c2 0x192c35286890f46 0x7bc15e840d18f2) (w 0x1e9c15d81e703d2 0x1bc41f684ab197e 0xd63c282ab0f36 0xcb41978757064e)) (q (w 0x21dc1154109804a 0x75c15e82bb003a 0x231c00785b1093e 0x51c65f87a71af2) (w 0x1e8c155879b0de2 0x12bc27280db090e 0x1d5c01681090e42 0xc9c197832d0f0a))) (q (q (w 0x1143a94025804a 0x12fc0f78682805b 0x18a452982bb017a 0xaa4481830d0486) (w 0x13a429240bd8bfa 0x47c1af874c8213 0x2f2c3c9411f85f2 0x336c3b04125905e)) (q (w 0x2df43c9415d824a 0xd7c5cc81e282fb 0x1fa4672801b1282 0x1644671872f0ffa) (w 0x2e74417817d17da 0xbe4284422b9016 0x1d84533813d0ea6 0x394071800f0456)))) (q (q (q (w 0x2b1c1bf422b8186 0x57c0a2890f062a 0x21540da83a3088a 0x944115848706aa) (w 0xf3429b841f09ca 0x51646881d5173a 0x1d84533813d0ea5 0x1fa4021877c827b)) (q (w 0x1c409e8bcb0ffa 0x2cb41d583a312e2 0x10e5ce841f06aa 0x4f434282490249) (w 0x8c44aa83af03ca 0x10141178227045a 0x2154596843b0806 0x394061893708f6))) (q (q (w 0x234402180e3001e 0x1c629b83cd03aa 0x4963aa8b2d02f9 0x1d8453385bf0741) (w 0x43f4415f905e 0x28419b8bcb0ffa 0x2a8c5968071027a 0x38c007815f024a)) (q (w 0x51402180c301ca 0x14dc0ea8b9d11a2 0x33c23b853a8003 0x338c0f8817f018e) (w 0x215459685910f4e 0x1d5c021c6f1084a 0x338c3d34071951e 0x2cb43ab80c30b22))))) (q (q (q (q (w 0x12b4142848710aa 0x4961e6841f09ca 0x27c021829114cd 0x21ac09280710ede) (w 0x14dc00087210f46 0x30bc3fe4001804a 0xb545ce809f027a 0x1bf42b6800e8087)) (q (w 0x29c5f685b5121e 0x22b404580c3197e 0x4f43f481f11796 0x402182d509ca) (w 0x40518291173a 0x20bc67187928087 0x4840f240718186 0x1d542fe815d0432))) (q (q (w 0x3c670807114ce 0x16442da85890b16 0x28407180c310aa 0x1c72050c0a301b6) (w 0xa7c48b40a78036 0x297c52a8a2701c7 0x126c277848d14a6 0x299c3aa87610bfa)) (q (w 0x29c06a837e8243 0x2f2c1e08b97090e 0x1b2053c4e502fe 0x13bc16b8a5501aa) (w 0x1e4c3f485fd0936 0x48405387fd0efa 0x12c402f4121973a 0x1bd400d871d073e)))) (q (q (q (w 0x16440908ce1062a 0x16d442a858b0b12 0x10c05180a110aa 0x6e1488001004a) (w 0x1dbc5038071014d 0x10e3d388550b22 0x7c29788191269 0x5fc29d83df02aa)) (q (w 0x15dc01b82050f46 0x10c5e588ad0116 0x16d40f885890b16 0x1e6c37881470f4e) (w 0x28c00088550b22 0xa4400d87570c86 0x7540c1401b8002 0x247410c8554806f))) (q (q (w 0x30c36288ad0ede 0x121a021c1f10b22 0x1d5c0f8804313ae 0x372021c591095a) (w 0x16d402180e50ac2 0x75442a80370f4e 0x21ac00084e50036 0x1dcc04f87c28003)) (q (w 0x1f3465f8789023e 0xa443ad401b973a 0xc3200dc7c70036 0xde15585fd069e) (w 0x1e740ea806f0035 0x1e9a000c0250002 0x1c8465f8d7d0abe 0x291c65f87a68037)))))))) (q (q (q (q (q (q (q (w 0x1d5c19387850036 0xcb43ce832d065e 0x1dba000c0250002 0xfbc0a7401b81d2) (w 0x190c2ef85dd053e 0x168430f85bf161a 0x228441c876e8087 0x674254810b01d6)) (q (w 0x2604354405f9102 0xac45558873146a 0x14e2037ca5f069e 0x14f429582ed0086) (w 0x187c321806f0ede 0x439e85a100be 0x27c3d140438e42 0x39c021888680bf))) (q (q (w 0x1fc406182c701c2 0x10e6178757064a 0x177c2ec82550a75 0x43c2dc86ef16ae) (w 0x18d406280cb1026 0x13a42758c09033a 0xd2c24787ad1102 0x260407a8337069e)) (q (w 0x1b444548aab0946 0x16843cd86f10f46 0x10c074876f0562 0x1cf461787570fe2) (w 0x23c45440438002 0x220425286d10f46 0x223c2e6879d174a 0x1be6ae81ff0ede)))) (q (q (q (w 0x1fc4037846310d1 0x16fc427406f8c1e 0x35f42f681e70b9a 0x1c639080cd057a) (w 0x2ac24f82fd0ebd 0x154a038c75700e2 0x1d72050c2fd12aa 0x7a4079804d052e)) (q (w 0x173c5ca81111a6e 0x1c84066819d1afa 0x220441384610142 0x1e8c24f80710f5a) (w 0xcc4307879b0de2 0x1cf403787570f3a 0x33ec2a440718ede 0x2712050c3d111ae))) (q (q (w 0x12c43908d7d03ce 0x242a050c3d10142 0x192c1f083c10cb6 0x7a424f85cd0a92) (w 0x34415d87a303ce 0xaa441480cd0192 0x1d5c050879d00e2 0x183c02187a700de)) (q (w 0x1cf43cd86f10c22 0x68422740438002 0x1bcc3ab406f8326 0x35d42a481e7130a) (w 0x1852038c9490c22 0x1c64a480710086 0x32a42f581ef0575 0x1a32050c7e70c0e))))) (q (q (q (q (w 0x28e08a890b0cbe 0x2692053c2770415 0x1a2c08a40f387c2 0x6640d585da8243) (w 0x4f625b8512824b 0x143a0a2c4ed15e5 0x14520aac4bd0972 0x326c3b6413d827a)) (q (w 0x57e3c0815d8e3a 0x5f62cd85ad0ccd 0x5fe1dd881b0795 0xe6c189802f0ff9) (w 0x1b1c0fa8861054e 0xbe41af82e9040a 0x1ebc00a8724805f 0x1ecc00a41838dee))) (q (q (w 0x60c08e872b0e02 0x1f3208ec38517ce 0x46c08e873504d2 0x16c452884c110fe) (w 0x47c174802f158e 0xd7c0fa886119c2 0xbe4363802b02f2 0x2eec3cc402f854e)) (q (w 0x15fc3b5802f0237 0xac17c86c70e6a 0x1d441c28000823b 0x47617c86c7023a) (w 0x1a7208fc08d0e8d 0x5e61d983b906de 0x60e6298c370dc5 0x32fc39b844105fe)))) (q (q (q (w 0x32fc39b41a18e96 0x1d2c1c281a114e6 0x17dc45a874a8343 0x60a0d0c1a10e9e) (w 0xa8c1d841839132 0xc140bc81b706da 0x18e41b2848482f3 0x6060c085de83eb)) (q (w 0x1d8210cc32103a9 0x132454e42278946 0x130c60f8b368457 0x326459887d6845b) (w 0x26bc64f422f966a 0x169414e82c50726 0xb1426842319932 0x165432986bf045e))) (q (q (w 0x8be3ab86e50eb2 0x287a121c4b918e1 0x90c11784290b5e 0xb02117ccf70eae) (w 0x26f44bf4243853a 0x9361f0849f0bd2 0x62128c4f11971 0x9441ad807704da)) (q (w 0x132433286630d36 0x6659b85950c1a 0x94620b80d504fd 0x2f3a130c3db18d5) (w 0x28842ee427f8a62 0xa162d285de8503 0x29f2148c8130ce5 0x394397808d0946)))))) (q (q (q (q (q (w 0x5da153c0c301c2 0xd5c5578caf0f22 0x2d4c1f9417789e6 0x2c3a942b587ee) (w 0x179c13785dc85af 0xb3467d82ce84df 0x1eb422a873485bf 0x11544b4871885c7)) (q (w 0xc840fa42e5853a 0x27f4138807283eb 0xa6c3ec42e78696 0xcfc38f83250e36) (w 0xe4c658838d068e 0xbbe0d186dd0e46 0x1cd2183ca370e55 0x51c17242ef85de))) (q (q (w 0x1c6c5a1871e8613 0xc2438c832f11c2 0xe1432186dd0e46 0x2fc446643098c3e) (w 0x190c184830f8c32 0x1cca184c61f070a 0xc261848313977e 0x3542b4886f07d1)) (q (w 0xcc62ca86728633 0x33ac17a89290e39 0xd2638f829d176e 0x2d041a48c2f0e35) (w 0xd24624872e8693 0xcfc514807a8697 0xd2c695871f0bfa 0x1ee26c83490e5e)))) (q (q (q (w 0x195c3e781e91841 0xcfc38f8bed0e32 0x1c8c402895d068e 0x1ec38d834b0dba) (w 0xd1c2eb407b8626 0x1fe43e983928627 0x1c8c18985f10d96 0x185a189c07b0dba)) (q (w 0x1cba0d7c619035e 0xcdc0d782ef0612 0x190c470871914ee 0x1ccc03d861f070a) (w 0xcfc18341af8626 0x6be03d81af0e3e 0x226101808912a1 0x44e66b81f10225))) (q (q (w 0x1cba101c1a516dd 0xc1e2d982ef985e 0x1e8207fc19101fd 0x6461598615060e) (w 0x13640c8878b05dd 0xa3e14f828e8323 0x1c820c8c1910e35 0x18dc31e873500f6)) (q (w 0x1c82159c7b900f7 0x644159832b100a 0x3a40c8430780f6 0xce4183430980f6) (w 0xcac39083250e3e 0x1ee03d81910566 0x1ee03d83090e39 0xaf406880c90529))))) (q (q (q (q (w 0xaac03d86dd0e46 0x26ba0c8c0e90e36 0x223c2a987250b22 0x79c0f8829d0e5e) (w 0x15a214ac07b1056 0x142c392804f161e 0x123c447865d07be 0x202c1c987bf0922)) (q (w 0x79c404829d0e56 0x75c00e8935016e 0xaf439186dd052a 0x6444158aff0556) (w 0xbbc03d80e90e36 0x1ea05bc0e90e36 0x33e438c419192f2 0xbbc05b871f0322))) (q (q (w 0xba05bc0e90e36 0x32fc38f402f8642 0x64605b8721005e 0xa0214ac6a70255) (w 0x3240a287e10b4e 0x16fc13f801d03d2 0x9d4128882b057a 0x94615585fd02de)) (q (w 0x64439780010e32 0x1b1c39a82950e36 0xbe403d86dd0e46 0x2dc390802f0e3e) (w 0x27d413087a08323 0xdac0f38bf512aa 0x94439a82bb0c72 0xbe403d86dd0e46)))) (q (q (q (w 0x1c6c155832d0e32 0xbc38f81910656 0x1cba128c0b70e42 0xcac38d8251197e) (w 0x1c84017871f0322 0x35ac14040b7816e 0x6bc39041919442 0x2f1c5db882c84a3)) (q (w 0x18dc3ff42618882 0x80e31b82028503 0x1d1a0e8c30103a1 0xc4214ac71901ea) (w 0x96612c85a70272 0x1cca159c2270e35 0x1c3bc42ef84c2 0xc1e003876e8603))) (q (q (w 0x1b22184c49b0ef1 0x9ec4fe431182ea 0x18e40bc427984f2 0x9ce13986f88627) (w 0xd2619082491089 0x14542bc84f31441 0x20542608c230a22 0x1de21a5c7710dd2)) (q (w 0x27241a587730fee 0x1dc43c187390612 0xc84189802b0dd2 0x9cc0df818d0c7a) (w 0x6dc0e3834904ce 0x179c14f8b1a8693 0x204c28984f30bba 0x1ecc3e184611392))))))) (q (q (q (q (q (q (w 0x1e821a5c61d0b22 0x5dc3d78a210af2 0x130427089fb0a2a 0x27c13389c90696) (w 0x17220bbc09f0e8e 0x19cc3668b57161e 0x177411c85dd0cce 0x130430e85910fde)) (q (w 0x2c0c4fd813d0622 0x1d443e6881308c2 0x251c13381770f7a 0x18f419083130552) (w 0x6dc13981bf031a 0x9cc31e880f0692 0x83c12581e482ef 0x8e61f08376841f))) (q (q (w 0x1d1205ec34f0179 0x20bc25d81e903de 0x1674050424b8576 0xaf40f480c718f2) (w 0x31e15482bb166a 0x259a125c2ab0495 0x32a40b64349863a 0x48a1a8c5af0697)) (q (w 0xd7c5f788c9063a 0x1fb457287ca86ab 0x2a321abc7810e66 0x11a21acc2b1155e) (w 0xac39a43678d5a 0x16145a543698f5a 0x340a1b9c2ab0bde 0xd443b1437f89b2)))) (q (q (q (w 0x28605085951952 0x3be07780c50215 0x60a1c1c1f9001d 0x5cc02c43898bf2) (w 0x5ce2ff8a0480b3 0x268a08fc11f0ea1 0x18ec24241098212 0x3a439c438f86ca)) (q (w 0xc9414e873b0916 0x60e39e81830e9e 0xe5e39f86e10485 0x1ce20c1c1830e7a) (w 0x1d0c3a3411f823e 0xbd439c439b8e76 0xe7a1d0c807073f 0xb1c1b08751011a))) (q (q (w 0x78c39c439f8e8e 0x42c19b80eb052a 0xa741cf81a90722 0x1d1c25182c70186) (w 0xe8439d80e10e32 0x78e3a7873d0306 0x78c16981e11855 0x1cec1cb874f064a)) (q (w 0x78639e81830742 0x784356857d05a5 0x1cec1cb874f064a 0x60e0c1873d0742) (w 0x19da0f0c3250735 0xbc44a18249049e 0x201449483370e72 0x187c5a0873b053a))))) (q (q (q (q (w 0x18dc19a41e38426 0x404172831706fa 0x92662c87171732 0x26143a581e70d25) (w 0xcdc1248739170e 0x1cf40c18737100a 0x1cf40f187510426 0x103453480a483c7)) (q (w 0x30bc3a540a58e32 0x84c1f483770493 0x1ce438980a4858f 0xb1c10d874b1092) (w 0x78c39d882b03ce 0x60c39b873f0dc2 0x6c2052c1d70e7a 0x1d420d8c1a904be))) (q (q (w 0xb9469985870502 0x445048935020a 0xb0c39f86e1001e 0x1d3c15d82af055a) (w 0x1cdc124873707d6 0x25c49786e28023 0x29400881f10e96 0x4639e81830e6e)) (q (w 0x1d02052c63710a1 0xb944d78183840e 0x177c2df8751014a 0x1b84160874f10a6) (w 0x4439e829d0e7e 0x1c154873883c7 0x5541f0854f0bde 0x81c3a084a5056a)))) (q (q (q (w 0x494553866d0a6a 0x4437085c10baa 0x201414e839302d2 0xb940f185970b4e) (w 0x60a0f1c73d15fe 0x1cf4172801108c2 0x60c0f185e48307 0x1d1a0c1c73d053a)) (q (w 0x60c0528751013a 0xa74160874f10a6 0x1cf4008873f0dc2 0x6942d88b8c8307) (w 0xc9447c40a5814a 0x16fc52b85df0e76 0x136414e80a50ea2 0x60c39b873d0022))) (q (q (w 0x19bc2148c64814b 0x16424841e39a0a 0x2941cb874e80b3 0x357439b40a58e7a) (w 0xbd4450425f8306 0x6a4254810b01d6 0x30c07086ad0e32 0x60c39b80a504be)) (q (w 0x824225425f8e7a 0x42c3a0804b009a 0x6a4254888f0222 0x1ab438c81d703f6) (w 0x4439f80c301c2 0x1cf40c18737014a 0xb4a140c25f0e72 0x7fc3f1874f03c2)))))) (q (q (q (q (q (w 0x1cdc052873f0dc2 0x97c39c873d0306 0x240438c40a58502 0x60c39b8281014a) (w 0x118425283f8814b 0x786216866e8307 0x135435e88bb0a71 0x168448e824303e6)) (q (w 0x14ac39e873f0dc2 0x104c052874b0022 0x7cc0f58b7684bf 0x1684140c53b0a72) (w 0x97c24d848f017e 0x104c37087470e62 0x1d2c29585ef096e 0x2fe25c8011014a))) (q (q (w 0xa212fc4b11145 0x38462d848703ce 0x2942d0874a8053 0xa601488668583) (w 0x1a8c35e859509a5 0xb1e21683c91042 0x335c29d853903e6 0x44295873d0e7e)) (q (w 0x2ac2172c0a50e96 0x1a2c32781150b06 0x1d1c35e8cd5109e 0xb1c33784d107da) (w 0x14e417681eb085a 0x14ac39f86e10a76 0xb94052874b0022 0x28f205fc0bf0582)))) (q (q (q (w 0xb1e01482f5095e 0x1ce4572847f0e31 0x14ec39b81e7058e 0x81429582c11792) (w 0x1d2c008874717b2 0x1d0c38c42c7814a 0xa439d80e10e72 0xf042568325090e)) (q (w 0x14e43a0873703ce 0xb1c3a38bc90a76 0x1d3c26c83610582 0x44295873d11b2) (w 0xb0605f80a50e96 0x30c07081b10e31 0x7ac0f9873f090e 0x14ac29c83c10a76))) (q (q (w 0x441608bc90e6e 0x6c639e80a50e96 0x145421380991019 0x1c6414a81a9021e) (w 0x14e405f81b10962 0x1d04295853b03e6 0x2943a5801119ae 0xb043a3849b0e7a)) (q (w 0xd9c258886c8133 0x26439c802905ea 0x1cdc295853b03ce 0xb0466b87411792) (w 0x1cf4052874b0022 0x109c27588208053 0x1c6204cc5150a22 0x6c60c681a90442))))) (q (q (q (q (w 0x1c6425480990e8d 0x10842bc81b108fe 0x1cdc0f381f30052 0x1cfc5e4853b0a72) (w 0x4466b87410a56 0x1d2c05f82c111b2 0x1d2c2d0873d014a 0x349c0084029814a)) (q (w 0x2943a580290ea2 0xa601580118e7a 0x2da42a4843d0bf1 0x2ec228409983f6) (w 0xe1417980991a12 0x2c9c05040998022 0x26439b80a5881a 0x1cfc37080290e32))) (q (q (w 0x2612014c3d1166a 0x645a640998abe 0x74438c85a50c0e 0x1ce404680990e6e) (w 0x1cfc00883850052 0x33543fa40199296 0x118413785dd056a 0x18343f384c90d46)) (q (w 0x1cfc00c87410b4a 0x248c3a38b350a6a 0xa64a585f88033 0x23600883850e6e) (w 0x138c2a383d70b6d 0xccc1b280970b9a 0x79c15c80110c76 0x180c39c82a90576)))) (q (q (q (w 0xbea046c08d0032 0x135c2368529095a 0x12241be8091171a 0x18ec15f8457011a) (w 0x1cea046c0190022 0x44046838f1296 0x2efc3a8408d8032 0x33540f1408d811a)) (q (w 0x121c44784970e82 0xaf415d80c303ce 0x181c30685eb0982 0x1cfc2ca87470b4a) (w 0x26600c8737011a 0x10ac0098cdd0695 0xfd43068609134e 0xd7424f81e307e6))) (q (q (w 0xf443a0874719aa 0x1b8439b80990782 0xa404680190e7e 0x1d42014c011070a) (w 0x640088913071e 0x169440f873b0052 0x4ac5b48d088033 0xa600882f30656)) (q (w 0x1cda046c63d10a1 0x312c539873b1056 0x26600883850c2e 0x2a9c58181690c55) (w 0x18e43a881451446 0xa7c12e82970132 0x11842ee85e50b4e 0x23439f86e1094a))))))))) (q (q (q (q (q (q (q (q (w 0x247c3a340998022 0x79c63585cd0782 0x23425282ab0576 0x643a785b10022) (w 0x130465287468177 0xc840fa8a510ea2 0x1d3c2d88011011a 0xa408f40bf8032)) (q (w 0x1cec05d873711ea 0x643a785b1017e 0x19343a040298022 0xa600c874f0052) (w 0xc8405dc1a70c39 0x643a7841d0022 0x107405d40bf8052 0x2ee00c874f0052))) (q (q (w 0x47e1e08a2b0315 0xaec0f388c70ac9 0x1cdc05f873b0556 0x441c280bb14e6) (w 0x4ae00c874f0052 0x1d420c5c0191265 0x185404c86390b7e 0x1d04095827f0316)) (q (w 0xaac15d81e7111e 0x1cec05d8a730e6e 0x1d3c014841d017e 0x6600883850032) (w 0x177c135826d13f9 0x64124402984f2 0x68417f83888133 0x1cdc00c8011070a)))) (q (q (q (w 0xbfc3aa40118132 0x346c3cb4019827e 0x4204cc7330fda 0x2fc461d40bb838a) (w 0x4ae5498010817f 0x1792072c0e50021 0x2fc30c418b88ba 0x68624c891e817f)) (q (w 0x78a0b5c16b0359 0x2d43f741a787c2 0x4a402e870e8363 0x1daa0e2c3c5025e) (w 0x154a0fac57f1a9e 0x127c303859101fa 0x1ff42fb80070f9a 0x200c3c1802b03ea))) (q (q (w 0x200c0fa87fd0702 0xdc40e241f58f06 0x92626d801083f7 0x1e6417e84af03f5) (w 0x7d63c180c303ea 0x7ee2bf8b7d0ed5 0xd7408a8d0500a5 0x7ec3fe80ab07c2)) (q (w 0xaac30387990862 0x269c2f585ed055a 0x1ef43e6849f057a 0x1dac3c180071006) (w 0x1e0a029c1f50afe 0xe72055c0530702 0x7b400881c101b6 0xbf402980ab0ffa))))) (q (q (q (q (w 0x15fc3b588030f06 0x15fc5c0876a80a7 0x24bc223800e8157 0x200c05587fd0aea) (w 0x12540f78a088157 0x2ccc63a82bd0586 0x16543de8715019a 0x1cd4401857f0ed6)) (q (w 0x10c40d8411580a6 0xaf44d385eb0c0e 0x15fc3b585950f7a 0xd4430641b19006) (w 0x1fbc1f081e30c12 0x10343de8715019e 0x1f340d8857f0ed6 0x200c0558a0d0b2a))) (q (q (w 0xbec08a80530e6a 0x56208ac0ab0f06 0x2ca445a8b5d0786 0x165408a87fd056e) (w 0x1cd405587cd081a 0x1ef438a880300a6 0x1daa029c57f0ed6 0x1daa055c57f03e2)) (q (w 0x237a08ac57f185e 0x1ff20acc01115d2 0x3f436d41b1822a 0x12bc3e68cff093e) (w 0xac00384d90702 0x3f602981b10f06 0x215c53f826d0891 0x7d60668bbb12be)))) (q (q (q (w 0x1c542e98cf90f31 0x1cd42bf876b0f7a 0x7ec0fa801083f7 0x1c544408a0d1a66) (w 0x14c0d8857f0ed6 0x5620fac0fd0e6a 0x174c4ae87990336 0x15fc3b587bd0e2a)) (q (w 0xbc08d801082b3 0x7d40ac87ad0df6 0x14c3c1857f0ed6 0x150a07ec0fd0e6a) (w 0x24dc20187a10876 0x15d432683d1095a 0xc640d8805301fa 0x42029c7830362))) (q (q (w 0x3f619682ab1582 0xbc08e83690f32 0x15fc3b58783070a 0x30ec5d38c008237) (w 0x1b6c10083db18d6 0x115439a82fd037a 0x14c3c18643017e 0x1eb205fc11b0f5a)) (q (w 0x1ff43e6805319ae 0xbc660411b817e 0x2fc3fe87830236 0x44a05fc57f0ed6) (w 0xac3d680530e2a 0x44e2bf876b0f06 0x1e0c08983810ff9 0xcb408e40bf817e)))))) (q (q (q (q (q (w 0x1e0c05f805305c6 0xbc3f587ac8227 0x440668bbb0f32 0x1ef438a84a90226) (w 0x14c3c1857f0ed6 0x29205fc0bf0e6a 0x1ef438a80a5966a 0xac39a857f0ed6)) (q (w 0x2fc40180530f06 0x1ef438a824280a7 0x2fc40180530f5a 0x16545988aa480a7) (w 0x2cd457f8c99159a 0x21c43a40bf80a6 0xc1467b84cd0022 0x180c28280bf0f5a))) (q (q (w 0x2fe4708010810f 0xa7440389690f32 0x44e02987ad0c86 0x17241e5891f0fdd) (w 0x17942d3859704f2 0x14c2bf876b0bce 0x1740ed411b88c2 0x5661d7833706c6)) (q (w 0xc840bb811b0526 0x193c36780c3060a 0x1ef40f486550d4a 0x1c5441480d116c6) (w 0xaec0f3888f0f9a 0x44c1c280010022 0x263c15480871006 0x1ff42bf876b00a6)))) (q (q (q (w 0x4d4039411b822a 0xa7c12a86b30bb6 0x180412c4177852e 0x179c2d38597092a) (w 0x118408d879902ee 0x223c327864b0f9a 0xaec06881e703d2 0x40088b631052)) (q (w 0x1ef438a8113070a 0x14c2bf876b0552 0x4543fe80871006 0x2afa089c4d9010f) (w 0x30c3cc870b07ca 0x1b6c0fc82bd1092 0x1ef438a84af19fe 0x14c2bf876b0552))) (q (q (w 0x44c04386151102 0x1b6c0fc8d56822b 0x44c04384af19fe 0x44e0d88801022a) (w 0x72c00882c50f59 0x14c3de87150382 0x4560898803010e 0x8c208dc7c10f99)) (q (w 0x1eb416e81b18686 0x4bc093830501d6 0x1c5408d82bd0186 0x41402982a90f7a) (w 0x44c401857f0ed6 0x21c257411b822a 0x1c540d88046824f 0x14c2bf876b0f7a))))) (q (q (q (q (w 0x33dc26080ac825f 0xaf4061812f0f5a 0x49c08d80630f9a 0x41402982a9022a) (w 0x200c2bf876b010e 0xa0c008411b8226 0x1ff4097c1ed1652 0x44c40180870236)) (q (w 0x4ba08dc57f0ed6 0x1dac0898803010e 0x8e4248412f8afe 0x1f341f480eb093e) (w 0x30c09b8129044a 0xaa415d882903ce 0x15fc3b5808700a6 0x19041828127022a))) (q (q (w 0x4bc3fe811b0226 0x115400040878fde 0x21c39a80cd0022 0x200a089c57f0ed6) (w 0x1ef438a8113018e 0x1cd4029857f0ed6 0x1dac15482bd010e 0x1d72089c0530afe)) (q (w 0x309c69983430682 0x33400887ef0002 0xaec414801d03d2 0x14c15487bd0e2a) (w 0x15fc3b580870e6a 0x181c2fa81b88003 0x28343f78c2701ea 0x7a432786c3111e)))) (q (q (q (w 0x20a420681e7003a 0x440185a50576 0x1dac15487bd0e2a 0x21c39a80530afe) (w 0xaec05587fd0226 0x15fc3b580530552 0x14e0b389fe8003 0x42043cd590021)) (q (w 0x9f404840ab81b6 0x4560e080108227 0x1da208dc43b0b69 0xeba093c753045e) (w 0x21a094c3050546 0xa4c5a34087865a 0x4de2998cce825f 0x168c25b817500f9))) (q (q (w 0x244c52a89ad18c6 0x1f62f88a290b7e 0x18ec1b2831d0b95 0x252c3c741b18952) (w 0x41415984a30362 0x12ac254807c8363 0x6c4000407d8946 0x27c203ec2b900fa)) (q (w 0x11ac3d041b181ce 0x41442641b98a3e 0x70604f87e8837b 0x127412b41ed8efa) (w 0x58400841f589de 0x7ee0fe899682c3 0x9606680250021 0xb2a117c5a70bcd))))))) (q (q (q (q (q (q (w 0xac0f642318656 0x2d8c06880a08473 0x1c243db8829166a 0x44015877d0eca) (w 0xc4c3fd81790c76 0x1d460c835a8143 0x13c05c81db00ee 0x19c40c180d30092)) (q (w 0x19240bf86990cb2 0x742ca8b310836 0x1f1c41482bb166a 0x51c0df80db0d5e) (w 0x5e43fd863b0142 0x1edc1c280010626 0x1d941548305020a 0x2efc03ac02b0efa))) (q (q (w 0x2860fb86fe80ef 0xc7c06dc81f0f25 0x1dc2d283790022 0x1c243db85d280ef) (w 0x17dc1558a6082f3 0xb54090831883b7 0x4268821f0d7a 0x51c2d28bbf0c1a)) (q (w 0xefc00283bd0c06 0x2e043db84190822 0x4b2002c12b08aa 0x88c0c041218312) (w 0x141c03f869f0da6 0x4ae191801080ff 0x7a41a080c90129 0x26543744095803a)))) (q (q (q (w 0xbaa01ec03b007a 0x48e17986910246 0x4b606880c90fc1 0x16020c4c6370001) (w 0x257c15e82990556 0x3341c98d330cfa 0x1fb210fcd590336 0x1c2412142578946)) (q (w 0x4042b7426b8f6e 0xcdc5eb85bf11fa 0xa7440285df0002 0xc9c30e83610b22) (w 0x41426d826b0ff6 0x5e43c98a930022 0x2a20bccc2f08aa 0x2a626c88d70186))) (q (q (w 0x95c00287010485 0x12a425181bd0152 0x87a054c179092e 0x2a400280cd1496) (w 0xa743f9895c8153 0x1e02002c0a9000a 0x161c64c80010102 0x5e4082864f0eba)) (q (w 0x1eec388840d1a66 0x2040c1d7000a 0x27439885b913c2 0x164404b87cb0bbe) (w 0x10bc49787ed095a 0x1e5c040800f1af2 0x5e438887bb0ba6 0xe1c0ca8337000a))))) (q (q (q (q (w 0x25740cd801109b6 0x42002cb2708aa 0x1e2c609408199f2 0x136c0bc8637034a) (w 0x27418c40a988aa 0x1e3c0548001030e 0x2a60bc87870dda 0x115426d820302f1)) (q (w 0x419f80a8832b 0x440028081032a 0x20140bc895d0336 0x11842d287ca800b) (w 0x1d5a040c5e50bbe 0x215c05f40a99552 0xa74617848b0eaa 0x5e62d0807b0152))) (q (q (w 0x28420cac27103b9 0xc7442041a581ce 0x80e179835483bb 0x203210fc5970489) (w 0xeec4104245802e 0x71617e81c484af 0x32ca136c5ff06e5 0x1400a42719692)) (q (w 0x9f640487be802b 0x962141c52b05d9 0x18e400042598b2e 0xafe1ba8000852b) (w 0x2160c36b0001 0x61400042c786ca 0xb2e1bd8000830b 0x2171c36d0001)))) (q (q (q (w 0x50c00042e586de 0xbb631d80008287 0x217dc4ff0001 0x18bc00043138c66) (w 0xcce31880008647 0x219ac62d0001 0x187c2e840018c6a 0x9e30f80268683)) (q (w 0x190a1a5c61f0a09 0x50400843518c3e 0xd5627380108283 0x4206cc0d90021) (w 0xcb400843298652 0xcbe1978010865b 0x4218fc31f0021 0x13940084327864e))) (q (q (w 0x6fe0df801086b7 0x420e1c1c30021 0x137c00841b5836a 0x460ad801086bb) (w 0x1f720a3c14703a5 0x344405a415b9916 0x13a419941d387c2 0xd962dc832286c3)) (q (w 0x18621aac3551499 0x13a419a436786b6 0x12844d043698b72 0x69456c888686d7) (w 0x2ac124848686db 0xdce15f832286df 0x208a1bacc690635 0x4c0c1437b8b12)))))) (q (q (q (q (q (w 0x35344c0401f803e 0xb5402a830686fb 0x1c4c5e587a68703 0x1d5c1438cfb088e) (w 0x31ac129438981c2 0x1e9a129c1e50902 0x252c3d5825316fa 0xba415f82cb0f0a)) (q (w 0x84417e8cfb0186 0x94e0708757050e 0x7945b9858d0681 0x94c1c084fd00da) (w 0xbf467d83ed07d2 0x1e720f2c2870422 0x23e20f2c1e50712 0x1da42ef835b064e))) (q (q (w 0x1b94121829d1526 0x6fc1dc42118eb2 0xcb41b34253860a 0x5411c872e850f) (w 0x1a41e184348473 0xcca034c5ad0996 0xb8c04843818582 0x16439842e385ca)) (q (w 0x17d424f83e10786 0xd1402340598be6 0xe3e09582d28713 0x1e045e683450132) (w 0x1ccc0cd80e501d2 0x25721cbc079071a 0x1e021c3c397070e 0xe1c494839781d2)))) (q (q (q (w 0x1b41fd8040870f 0x13dc169858903be 0xd4430c406d81ba 0x121c0368d5083bf) (w 0x77a036c4d9095a 0x5720efc8590982 0x24a44ae80e90336 0x57615c8b41053a)) (q (w 0xcbc0728d2700d9 0x7dc169406d82ba 0xa9c3f440dd81ba 0x1ab444c82f50efa) (w 0x1e4a0aec06d01ba 0x1b40ae83251682 0x3840318aea80db 0xb3a0aec4ad0606))) (q (q (w 0x29dc197819b81ca 0x1b417a84fd066e 0xc940ef877883ef 0x6a44188345030e) (w 0x1e412841df870a 0x1b40fb838503be 0x7b60f6806c83bf 0x20c40c6822104a1)) (q (w 0xb4a0fbc385071a 0x2472153c0e51836 0xa6c0f385db02fa 0x19c3f2417d85a6) (w 0x5f4061811102a2 0x6a41c982a71392 0x57c19281310952 0xcfc0c38bad0ee2))))) (q (q (q (q (w 0x7dc19b8347068a 0x33bc1f682b91962 0x77c03681ed0a56 0x11540d74067870e) (w 0xe1c036806704be 0x1e2402a878e80cf 0xcdc17a84fd10c2 0x2a4c0af406d867e)) (q (w 0x19c1c382b900da 0xa9a033c33f068a 0x19c19780e5188a 0x19e4028345070e) (w 0x1d4a036c42704ad 0x16e414e892905c2 0x4463b28d2715da 0x944003809d0e2d))) (q (q (w 0x201419b8385000a 0x1c243db83890efa 0x19e0338111185e 0x1d7204ec3270c31) (w 0x342a088c27502de 0x57e18e81319132 0x30c09888290ed1 0x113a098c02b0f02)) (q (w 0x4b432784c5075a 0x324068898503d2 0x13a40d9416f9052 0x50400880010982) (w 0x9e42bd85a702de 0x118404085e70b72 0x1abc1a587cb094a 0x1a740db81630766)))) (q (q (q (w 0x4141c282930546 0x1da43c087bb0e22 0x4c60158131059e 0x2eec2e787290f2d) (w 0x5f601582f90e66 0x204c15a83e10fd9 0x1bc0d7c461094a 0x7a432a864f0d4a)) (q (w 0x103c00f80c90576 0x11843dd87111052 0x2f2c3b487810552 0x6ba037c7690f96) (w 0x1c443ec86510d4a 0x144c14c81750f76 0x2bfc0d1896914ee 0x1294037817d0f56))) (q (q (w 0x1be3b487cb08c2 0x5f616082ed076d 0x15142db81431045 0x1e5c19c87aa8347) (w 0x209419941af8132 0x77e69a87968367 0xc320f6c2fb0d39 0x7de3f081390c02)) (q (w 0x27da034c45b00d1 0x199a0d2c1a512aa 0x9d62ed85a70b2e 0xcca13cc19d0a21) (w 0xa661db869d05f6 0xba214dc0ef0fc1 0x7f405042a3928a 0x7f607282f68143)))))))) (q (q (q (q (q (q (w 0xb4c095832f0c41 0xbaa153c0e50142 0x9ac3fd42b9857e 0x1e4549872e84d7) (w 0xb9428042a7854e 0x8c2174c3350646 0xa94171423181ce 0xc0e07381fa85ef)) (q (w 0x36a192c3290335 0xa9c3d385a50406 0xcd60e68ae681b7 0xce63c982b11a41) (w 0xee426080b30211 0xce41b181cd135a 0x1df419b82a70f4e 0xb1c30d40b381b6))) (q (q (w 0x20cc15387a70166 0x242059c2a70f4e 0xb0409140db8386 0xb742d7813a8213) (w 0xac44cd881f166a 0xcdc16387930bee 0x48e15387a70f6e 0x1e4c46181131089)) (q (w 0xec41d980af1296 0x1e9c084877d0246 0x1ada089c0b3054e 0x2442d28267045a) (w 0x1df45c881b501e2 0x12a43db87090406 0x2bc14981130166 0xa9c3d383b10766)))) (q (q (q (w 0x8ac58d40af8c36 0x24c078854b033e 0x1e4c1af83630efa 0x17c405783371296) (w 0x1edc38480b30226 0x186a057c2a70f4e 0x1e9c05780b3863a 0x2efc17640af854e)) (q (w 0x2be15387a7015e 0x44e3d881410121 0xc7405783790335 0xa9c3d3894b0f26) (w 0x48e0e183ae815f 0xa1209dc05b0ad5 0xbfc057419b8b7e 0xc8a057c2a70f4e))) (q (q (w 0x31bc397419f830a 0x2cc15387a7015e 0xb32057c2a70f4e 0x2bc3fd832b0142) (w 0xa52050c2a70f4e 0x1e9a057c7e9013e 0x28605082a705fe 0xb9c0fb81491025)) (q (w 0x192c32785db0d66 0xd6441583ad03d2 0x126c4178b6301a2 0xaac3db87090fd2) (w 0xac3be80a10eca 0x185c196808d0af2 0x1e4c46a86150982 0x2b0439740b39896))))) (q (q (q (q (w 0xaac30b832d0166 0x2843b28c4b0f26 0xe7425780ac8167 0x72c3be88290186) (w 0x2843b2802b060a 0x2b45dd872e815b 0xcb419086130f26 0x2cc050876503aa)) (q (w 0x80e4d787c6815b 0x5dc101806304c9 0xaec0f4864b0c9e 0xaf45b180c301a2) (w 0x2843b287b70e12 0xcb4015877d060a 0x9cc6a3879300ea 0x2cc2c887650056))) (q (q (w 0xd6a03ac0ad0142 0xaa404386191582 0x1d439780a10eca 0x47407e87928167) (w 0x1cbc059877d005e 0x1d6050876500ea 0x432059c0ad0382 0x240e181b50d02)) (q (w 0xcb4059877d05f2 0x1c2405680750472 0x1d605087650f6e 0x440a0869d02b1) (w 0x18f2056c305037e 0x16a057c075015e 0x55a02dc337146a 0x1fa408884ef08ce)))) (q (q (q (w 0x20bc15d80cf03d2 0x12a401787930556 0x2bc3be802b0e5e 0xa543b287b70e12) (w 0x1d605080750c7a 0x2fa057c04f0305 0x1e9c30180670312 0x2544c240b380ea)) (q (w 0x1c241c980471052 0x28414e87650f6e 0x25605980750f4e 0x1c5c041828906e9) (w 0x1df415f83730cd6 0x1439780b3012a 0x19c0c480a10eca 0x20e30180750f4e))) (q (q (w 0x1d943db87091091 0x1e4c03a87a70142 0x180433940958106 0x119459e859704b2) (w 0x17942ef87c708ba 0xc8c17e85b9073a 0xcec19e81ef03d2 0x30c402882b066e)) (q (w 0x1c241c9882f031a 0x624002872f0f6e 0x20c3c982ab053a 0x2543be80a10eca) (w 0x180c03a87a700ce 0x1d43d389790107 0x584032823e812b 0x2ac1ad829d064e)))))) (q (q (q (w 0x201419b895d031a 0x1d43d380050e5e 0x2af2032c0a10eca 0x123c13682030b4e) (w 0xbf458880b90d5e 0x7bc0f4867b0c9e 0x20bc13e833b0efa 0x1943c988071056)) (q (w 0x6340d58199100a 0x1fa4055849b12ba 0x1439787b70e12 0x2843b2829d0106) (w 0x19604a80750f4e 0x1d617e8c810cd5 0x2ffa041c2cb0cd5 0x25618285e3073a))) (w 0x14a2059c2e30645 0x12bc124836f012a 0x2560df80ab05da 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,130856783429758),(2,4362510361),(3,12282175574),(4,1153027620096893088),(5,824257698123489332),(6,128108407095399),(7,1327236),(8,8117414157133414563868),(10,38386973738381490360885254),(12,7121280983694181875741),(13,105565263495222),(15,53331213066245),(17,454903696485195781),(18,9334381299257760227349),(19,131403317502055),(20,59377319321647),(21,12953510041),(22,819754096751550516),(23,139101174456503),(24,900820541056540744),(25,130855306838118),(26,76471642478059266928713753),(27,571989591960494106),(28,48383880929287),(30,12214247431),(31,1134975279509479447),(32,130857454321766),(33,1157564205341581376),(34,810717758425063476),(35,2435262985793991778310),(39,1188963496839159812),(40,1188989885118226436),(41,279253417023774751),(42,6789226047682825085001),(43,101167351922790),(44,20937876539377264687771275219471736898),(45,7416460417374964670523),(47,864760953953583159),(48,5192920838652308857113610638721120),(50,16980410468),(51,125352849408065),(52,454916893846347805),(53,14610384314612012646466),(54,3911115112127941615620),(55,76169706144067231387754525),(56,9335083931177501327415),(57,34088820228122),(58,7969849224387779305620),(59,68915892971978368800817249),(60,1482905),(61,139098422247448),(62,7121258432710830661657),(63,11510529771710280420157842052223862012999607910406),(64,1135017064642912304),(65,824254949345067134),(67,9334921799932655869977),(68,1031434827734229094),(69,15638012006),(70,139104060186720),(71,3800425643785031442457),(72,11678236816),(74,869278849178533916),(75,15638241382),(76,9297996766251510644791),(77,56631426015279),(78,1153060607593242652),(79,69825498636343),(80,15302303844),(81,17115798339771462120623402879513985028),(82,4612122903878683533318),(83,1324092928687398946),(84,864790091750219840),(85,10268876828),(86,4462608014484944943357755467931676),(87,79792683091715982987755524),(88,128655745982528),(89,1153052359443742846),(90,20937491124075077819245240001363460121),(91,139100503080984),(93,106113677393948),(94,314466088864848204929666613254),(95,140754468429852),(99,37782510828575276895772678),(106,12282290278),(107,990910678767517844),(108,99516071190556),(109,869290396399943708),(110,9334957828188375515232),(113,7248551953),(114,12147925020),(116,1499317),(119,3247018787734594723859),(120,572010482681241625),(121,3800466178381707927625),(123,423386749323370515),(124,147018101184361777074798442408541253844996),(125,9445732883617782431840),(127,2048686797701373507247487576047622),(128,10604445847),(129,12215107735),(132,9445602263833748349054),(137,7121289991997847896092),(138,88520954478620),(139,572016533216993353),(140,139101174407264),(141,130307833233617),(142,1139516821214781566),(143,71637304308217745167220809),(144,67405584265705722054123656),(145,58337681405931764136943644),(146,14462684238689358585862),(147,1135012671428919348),(148,7121298999746925691033),(149,103916399665180),(150,2150158270166174214993048353546246),(151,9445602264933326004257),(152,41874596842752396110739179467063656545),(155,56629546754083),(156,2150123604822501335320604474130436),(157,905329640255955046),(158,436899197540237344),(159,837725059920863261),(160,102815008776220),(161,131407411134566),(162,69826371133531),(163,7084274890715557535773),(165,28110772063616335471624212),(167,3542139693309100163076),(169,869298094323474565),(170,553996086588145744),(173,2190752807491092324875996177555502),(174,905323592807555168),(175,76169447921208387429376124),(178,4611983291740882132998),(181,235227951974585175261384409094),(182,1783494180170465346),(183,144295842248967032570053571526378865795078),(184,12349513881),(185,58830650564658),(187,980566988021306936996978204678),(188,633901771756565781850708770871),(189,58336316166704876407414837),(190,58337460022480482365063264),(191,3911160153072286081028),(192,110621361560689433949634606),(193,53331213451272),(194,131403384602726),(195,837769594772398143),(196,141304223744096),(197,60478307508272),(199,3246874671996763054100),(200,2231327529009784084103368118878214),(202,161635054739495),(205,69827377815600),(207,1153025969956569190),(208,463924093772177476),(209,623991905946896937086419452006),(210,9298014798246166569084),(211,2150190462652821014788448889356316),(214,158470228893074475671022075910),(215,9298023806542852096055),(216,99516675170390),(217,77379443674498389473632382),(218,106113677910044),(219,106114550341785),(220,77379886531482841303818336),(221,106113677910112),(222,13422501913),(223,106113677860892),(225,106113677795356),(226,7969817694242115584096),(228,1328587180855132166),(229,106113677860960),(230,106113677795424),(231,1134996176808091772),(232,125907034874009),(233,2555838654725854418757746973753369),(234,139101174464608),(237,68723973513269),(238,1153027620231143605),(239,9297996782744185086015),(240,32040076413534073363382300),(241,2150173130585392182801594914979868),(242,864791744037953600),(246,1004408831655002208),(250,70122383560138450501558297),(251,144292352579230421448645721714231200497668),(253,869298094323433605),(254,12147957788),(259,125907571515495),(260,56629211357231),(261,1324087980348203042),(262,1324114368627269666),(263,129204361658531),(264,6899892991977801023513),(265,11208515686),(267,11745419366),(268,139101174456416),(269,125907571605606),(270,623977397139614287798200893513),(271,69826169815099),(272,110513066606745),(273,97926238358055094761816089),(274,65288156192370657375739954),(275,98962019614745),(276,403588402112406638434845851652),(277,68727664812109),(279,5369339952),(280,9334921797192333426821),(283,1044931881580167207),(285,67103500528896231798415456),(286,56630687899670),(289,68723906453510),(290,342313158729400329),(291,12953493657),(292,14831845404),(293,4611983288441944350726),(294,4538362960727824130103),(296,105563317854232),(297,9445602263833278357532),(299,3911115109379162546180),(300,20272937881792683780209839237488492548),(303,110513200996505),(304,1139516820744765464),(305,4612122915975123410969),(308,436899746289000473),(309,138553766740033),(311,7248412719),(312,14499438113599665651716),(313,1153060605781303449),(314,32946549295694778917322758),(316,3579091739248066535449),(319,7181492283),(320,32644723813292426802642950),(321,59380540940293),(322,8389509168),(323,140754468479004),(325,102266795630628),(327,7248355345),(328,144295842289561562337967625523155840401414),(330,141304224292990),(332,77378373754333814076719200),(333,1182062011797487275804666682501970981290033156),(336,30527812208255180518694918),(337,1076464776895717547),(345,98966247776308),(346,97926681133960457836109894),(347,8389435428),(348,842274297670189182),(351,105015911309438),(352,106115691372670),(354,4611983291740613484550),(355,106115691405438),(356,563005483590893597),(357,105015642808446),(363,810732049928732724),(367,864794494897659968),(368,15973408870),(369,106115691053182),(370,106115691176062),(372,1153052359443595361),(374,141300197212256),(375,869294244086382616),(379,106115691323518),(381,122606217838688),(384,10268360758),(385,106115490029701),(387,864775246866546742),(388,100062068416566),(391,140754468774076),(392,52230493741087),(393,1153052361390276734),(396,15369429094),(399,106115557187612),(401,140753461821566),(402,106115221594140),(403,139100906020892),(404,106115557138460),(406,139101174472732),(407,139100905971740),(408,309512213456488759951251079174),(409,140752388079742),(410,9445602263833815162976),(416,131407344418943),(420,125907034923189),(421,141304156643425),(425,572010482949677085),(426,9335106465118758109212),(427,9298059833140847804519),(429,16980353052),(430,139103052759068),(432,140750240071775),(434,140750240071791),(435,140754468438044),(436,140745944981599),(437,3210062261836507676680),(438,864791745917026368),(439,972885281919991836),(440,102816686727343),(441,1153052359041409150),(443,125907370295398),(444,8389402653),(445,1067482319873966182),(446,4612140929822669332505),(447,1153060605781303392),(448,1153043563351040126),(449,15369281668),(455,842272647127662620),(459,138550612820022),(470,436899747295633425),(482,95668317397088),(485,1459221259950268420),(487,139103590490214),(490,14496997529),(492,990910678431080498),(497,179226167279687),(500,1638599),(510,14623272696601146327750351938570469380),(511,15973269606),(515,490940743062986822),(518,3556974611),(519,6912868399),(522,1139516820879220900),(537,396351403905458184),(544,139101174407331),(545,140754468577468),(547,15369576611),(550,1783494179163750429),(551,1783450743219552262),(553,37480611536681379310354460),(554,6510092313),(555,106114550341728),(561,105565264322624),(564,100617461989524),(569,114912656949392),(574,129757741654118),(598,14564270176),(599,14563876960),(601,7416419867933875028064),(619,14832738400),(620,16980353120),(622,1153060608667132000),(635,139104060145760),(638,104465954168934),(640,14966571105),(643,1751925545827958790),(657,9445732885817342558304),(658,9445732885816805687392),(659,141304157175905),(660,9445723876418527690848),(690,125907236061286),(691,125907571744870),(693,104465887043686),(696,574464024742419781414476505113),(713,7181475876),(714,1024107),(716,68726658211932),(740,13503584176538450182190),(742,129757741351014),(743,3579064696205866115094),(749,1765436344710070278),(764,851279839670779932),(770,37782916656944898505940998),(785,131403519107230),(798,141304224292960),(803,14351864145614343290884),(804,1751958535203815490),(805,14499438098204019703812),(807,14647012050793696116740),(808,1841997538375368710),(814,3252489),(816,3006729),(818,1837526928123854914),(819,1769972933713297474),(820,3219733),(825,262470491963644309505084358662),(828,680100174488068169),(835,1482917),(837,3252519),(846,12953460894),(849,3252549),(855,905324690909896852),(856,14462819345579271913478),(857,14610105065593773359110),(860,3800421136337113128968),(861,77379369995594190497701984),(864,2089330845373127306826069313716228),(872,12349513876),(876,109962035494984),(887,30529029805961730265759748),(901,102816082591907),(902,572004985391734809),(915,215421515808933400127878594564),(920,56631157776457),(932,311980235037580650697946431494),(943,55617339782617703163551817),(954,2576121064631110260203554825437190),(957,19949268479188367631859716),(970,7248273455),(975,262473817026188621641226010630),(976,1917132),(980,855785096552300646),(986,2576133443125325303167590026313734),(988,140754468438112),(992,15369576601),(994,1153060605781254240),(996,828759099600830473),(1001,15089873537195483340806),(1007,255035597656455968619560566788),(1008,262470491963644302907209203716),(1009,37782510828580774588129286),(1016,1139514621720789050),(1018,37783027526586366589157422),(1023,140754468773984),(1027,4362559543),(1029,10201342041),(1032,3579078226250094084125),(1033,436897547534204957),(1035,56631425949743),(1037,1463728159052103746),(1039,8389492795),(1044,3691421716),(1047,3959857172),(1049,9445602264933595521120),(1051,12282405012),(1057,436900847076180041),(1059,101167217803417),(1060,2435262984144724336646),(1061,15905824890),(1062,13423018073),(1063,495452590436966473),(1064,140754468831328),(1069,4630945797),(1070,12617949332),(1076,129757741351061),(1080,267426181904570926632681062406),(1081,69825297080375),(1083,140210958444130675733473800895476468334596),(1085,1153060607593291957),(1088,1157564200911634496),(1091,105563988983872),(1093,101715093749812),(1095,15369576612),(1096,98966919217204),(1108,101716972797976),(1114,8389607525),(1115,8523849829),(1122,29139474128901),(1123,15705350341),(1131,1031445275444060308),(1132,8389435484),(1151,8389361715),(1157,79792351050323758680309764),(1165,423386749323370521),(1166,59380540940324),(1173,11073396786),(1175,15571132549),(1178,163418362088262686699541282820),(1179,1630311),(1182,869297544769216676),(1184,869298094726373530),(1189,1024059),(1190,67627213692964),(1191,563009333827960868),(1194,104465954168995),(1210,60480052568134),(1211,572013784303591497),(1212,6510092317),(1213,436899746289025049),(1215,463924643527991334),(1216,391847256133091353),(1218,3691421732),(1220,104465954169007),(1221,8389435451),(1227,869298094323564692),(1228,68727664812061),(1234,436899197540294726),(1235,68725651185684),(1239,59380138057776),(1252,4685909893919765954589),(1253,21103644603738431148913084906686513158),(1256,69827377856604),(1267,391843407506751513),(1269,69825901404198),(1272,10872717398),(1273,100066430844982),(1274,89070643478552),(1277,53332488560672),(1285,109961364119641),(1287,1135032463309357120),(1295,7248412737),(1297,2576128492272046993798200480104454),(1298,56631627399206),(1299,3763460089245669244944),(1300,69827176489022),(1304,69823350923312),(1312,128656552132660),(1313,103366240968852),(1314,1139541013222031412),(1319,122601452789782),(1320,1139539913710731452),(1321,69825498406943),(1322,69827176489054),(1323,69825901109307),(1324,7379517354441903448118),(1327,8523309103),(1329,864794494696104000),(1337,1139514621720789020),(1341,16949705687531087969410870700553781264),(1343,396351403905458196),(1346,104465954168855),(1347,138554170245244),(1353,4362313753),(1356,12214222855),(1360,3579064697305511960584),(1365,32439284260889),(1375,1058448727910678691),(1382,53330676473887),(1384,1135009372893569078),(1389,139103590424757),(1391,1044961021121700003),(1393,463919145969852438),(1398,7382802497),(1407,6510092305),(1408,69825901150270),(1409,436900846807621664),(1413,563009333827960900),(1415,3800425643785501351944),(1417,56630217932847),(1419,572016533216960585),(1422,69825901322327),(1423,869278850789572753),(1424,8389484645),(1428,8389435460),(1432,8389402701),(1433,8389353501),(1434,8389402715),(1435,68726725288027),(1437,8389042196),(1442,11953940561512599298098),(1457,3557007379),(1458,7379517383582249967668),(1459,7969822189595405746312),(1461,56631425900591),(1466,4362313745),(1469,4685909893919766347805),(1472,8389435445),(1473,563003283292266521),(1474,68726255525917),(1475,6778445877),(1480,69827377766429),(1484,10403119255),(1488,68726389776420),(1490,69825901060151),(1493,12885606449),(1497,15369576629),(1498,69827377815614),(1499,99516876521496),(1501,32439150026777),(1503,1040509),(1509,6913040437),(1510,138550613155964),(1516,463926292795432998),(1520,572013784035156041),(1523,7379508347242648707124),(1528,1153060608600219836),(1531,8523653167),(1537,7969822202240259268753),(1540,3579060193705750372372),(1542,3246771088105553420296),(1549,100067706183734),(1553,1139539363417735222),(1559,827445),(1561,9999671349),(1564,30239120105491),(1566,128658431582372),(1574,314465182539449904476115304454),(1576,1139513522411446420),(1585,7382818883),(1588,10604470301),(1589,1139539913710534820),(1594,8389238813),(1602,15052975561944064507934),(1605,7248584771),(1612,4362526767),(1636,60452932245498840981340192),(1638,1324114368627269669),(1643,55531847360577),(1646,396364600662204435),(1655,6913015815),(1659,1024092),(1661,105564190449728),(1662,69825901379654),(1663,1031445275443667077),(1665,1153060607593291963),(1672,7181492294),(1673,9298059802902398820449),(1677,391847256401567769),(1693,1810557),(1698,1058450378654703779),(1699,102266795630643),(1704,15705120965),(1706,109957673058371),(1708,30240126771225),(1711,139103590449316),(1715,6899897525270080618520),(1717,60480455049253),(1718,4685909892270431715350),(1721,864793387331919908),(1725,6789226069122295193670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471839 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28403280770ff5 0x1941354095812a 0x254067c7a70173 0xed40a0869c812b) (w 0x30c163831f0022 0x1e9c4a582bd0f26 0x1fec0508765000a 0x92405d82ed00ca)) (q (w 0x2843b280050f4e 0x2843b2872f0552 0x1c2404a872f018e 0x1d9403287fb0f6e) (w 0x1fea008c77d0142 0x4404ac065177e 0x71416580748023 0x1d608a80ab095e))) (q (q (w 0xeba063c6790571 0xc7c08981c3054a 0x1cbc125879306e2 0x33c160802b05f2) (w 0x2843b287b70e12 0x2efc00880650ff6 0x1812008c0650ff6 0x1edc38480fd8b4a)) (q (w 0x1d9400880650ff6 0x115a086c77d0142 0x44616082f91312 0x1a7408ac2fb0701) (w 0x566088815782fa 0x1e9c0b0c2f905da 0x25604a810d0172 0x445c180770e5d)))) (q (q (q (w 0x1943fd80a10eca 0xd92008c0cf012a 0xcbc30c4065866e 0x1cca04ac35d00ef) (w 0xa8c18d40a180f6 0x183205cc373057e 0x1fb2067c4cf0b52 0x2ccc096410d9302)) (q (w 0xf545c387568383 0x80e3b784af0022 0x20a116cc2f0ead 0x80c0f281c5010a) (w 0x118c1694083895e 0x39440f85f9010b 0x1eac2d58b810eae 0x1dc0bc42038022))) (q (q (w 0x20c3b780110406 0x62410141798492 0x1e54106417982f2 0x1e8c1be805913ce) (w 0x25340b681eb0d16 0x2ca445a80cf0bd6 0x1eac2d5879b0592 0x1dbc390801100b3)) (q (w 0x246a0b6c1790106 0xac44c0833706c2 0x6f405487a30fe2 0x1ee43b780830e42) (w 0x440b688510b22 0x8fe2518a4e8473 0x1c843b787a301ea 0xc4c2c481b88497))))) (q (q (q (q (w 0xac44c083370496 0x1c8405487a30fe2 0x16443dc84d90ede 0x5b411c84ad10a2) (w 0x1620b6c0830022 0x1dbc0bc816d0312 0x16604187210022 0x283c15c8b990171)) (q (w 0x20c5c0875705ea 0x2e63d5801100b2 0x442c880e90151 0x2a602c80b910a2) (w 0x25340f8836d0ead 0x6243d585ab116a 0x4404180590152 0x20e08184b280b3))) (q (q (w 0xb540088c2f024d 0x17ac26083d88153 0x2ca445a88d90782 0x71205cc4af0022) (w 0x3fc3cb8371039e 0xa845ba833712aa 0x1d417e87bb0e22 0x12bc00880b90f02)) (q (w 0x16403c80a905ae 0x1ccc121805880eb 0x1d603a86dd0e46 0xb22054cc2f0021) (w 0x90a05ccb290776 0x3fe00885ab1916 0x165464581e11651 0x16ac30385f511b2)))) (q (q (q (w 0x17ac54c80fe8207 0x442d582d50c0e 0x4ac42e40ff80b2 0x41407281af0257) (w 0x1d400280ff0ed2 0x16403a8a9300b2 0x40e081801081ff 0x40c03a8a9300b1)) (q (w 0x40c1cb87688207 0x16403a800501fe 0xe2c0328aec80eb 0x16403a8189053a) (w 0x5cc33940598022 0xc5c17d8c6880cb 0x1d6176831d0666 0x300a07fc1430645))) (q (q (w 0x7342578103860a 0x2ec18f83b48287 0x61410b83fe82db 0x65409a81c882e7) (w 0x4d6185830d0482 0x188a0bcc2ed0665 0x6561d983b10376 0x1d5207fcae301fd)) (q (w 0x6be2d5881f1702 0x1c7a0dccb810e35 0x1e3a0e4c1431296 0x17ac2fb8ad11302) (w 0x7262d581c90c0e 0x620d7c2ff035d 0x4fc3aa40199316 0xcdc0e48010827f)))))) (q (q (q (q (q (w 0x16417182c1058e 0x5b40d783b68393 0xbec0bc40bb8176 0xbb405d81af8d3a) (w 0x3b40a580c08177 0x840f5864f018a 0x1b9415987530bd6 0x22d459482b7089a)) (q (w 0x322c5c081b919ee 0x77405d859f060a 0x1a24666402185da 0x199c0e9894d13ce) (w 0x1d8426385eb0be6 0x22d406787590ea6 0x99c5c088d90172 0xedc0e584570372))) (q (q (w 0xbb40ee8021035e 0xa12010c0bb0b3e 0x1a7417d83130b72 0x16417683b70526) (w 0x207c38f40b98392 0x1f62cf817300fa 0x1bb438f829b0f1d 0x133c0f581f30f0e)) (q (w 0x25342fa85f70be6 0x167c03e88b511b2 0x18422b81cb031a 0x6405c81bb0d3a) (w 0xbb400880bb0042 0x1d8200cc1c900b2 0x5f2010c4e91236 0x6417c8111035e)))) (q (q (q (w 0x1da200cc0590392 0x4402c82ff185e 0x50c05040618032 0xac419b87ed1302) (w 0xb8c3c082c70f2e 0xa6203ec0590032 0x2a1a05cc2ed0396 0x12b426b87cb01fe)) (q (w 0x178422c80fb0a4a 0x128c1db82930b42 0x3d411f83130b72 0x1f2408740bb85da) (w 0x168448e81e70183 0x115c1d38185051a 0x8fc18980bb031a 0x1da441984a301ea))) (q (q (w 0x1ccc3f682ed185e 0x1e04030807d0172 0x6600880590032 0xbb400c82f902b1) (w 0x16242da401980b2 0x1ee2030c6170886 0x1f600c805905da 0x30bc3a98d1b0ec1)) (q (w 0x33e40b86728177 0xbb40bc81ed02d9 0x14942c4811a81db 0x1d8448d84e90626) (w 0x136461787530566 0x1f41ca83a5011a 0xbfc18282f900f6 0x6402c82ed0022))))) (q (q (q (q (w 0xbb40ca832280fb 0x3ee176833505c6 0xbec041810308e5 0x1364294843b0a46) (w 0xac0e584af011a 0x6402c82ed00f6 0xbb40ab407b80fa 0x4fc19b80ba81ff)) (q (w 0xcac0088321065a 0x1ec03e80ff01f6 0xbb414c80590032 0x30205dc07d00b2) (w 0x3d44f381e7040a 0xacc3b082b1123a 0xe9c0cf8bcb0ea6 0x63422b81110732))) (q (q (w 0x4fc08285a10176 0xcac196807b0642 0xbb400c807d01f6 0x88a00cc01100b2) (w 0x14ec264852d1036 0x12a459b894f0a7e 0x16640368b0a80b3 0xb72036cb370a2a)) (q (w 0xa40d6816902ce 0x59438e40298552 0x3946b384690e3e 0x177203dc6dd0e46) (w 0x1f62308b0306d2 0x2e043ab888b0da1 0x2ee00887ab0156 0x7f4005c00b024d)))) (q (q (q (w 0x2ee00880bb185e 0x1ea060c4550e35 0x30bc0608455176e 0x1ec22a873280f7) (w 0x4400c80bb0406 0x1c74002875280f7 0xcbc072885c8177 0xe2c19b8d448183)) (q (w 0x12c424380d71aa2 0x335c3aa875b064e 0x30bc14e82d7100e 0x1ec008835b0156) (w 0x36452140d78032 0x35e03d80d7065e 0x35c06cc22d0021 0x3ec1978a6281f7))) (q (q (w 0x14206bc07b01ae 0x91400981810cc2 0x9ec03f843314fe 0x119c22f839115da) (w 0xacc0d48a1f08c2 0x30bc14e871b0dca 0x6406b80110b42 0x1d5a009c07b0182)) (q (w 0x1ec00980a90182 0x1ee00c89790027 0x1fe3ab888b02e1 0x38c14082451819) (w 0x12a40ce85391026 0x6ca06bc52b0b42 0x2d9c02181470a02 0x88412f8a6318a2))))))) (q (q (q (q (q (q (w 0x30bc3ab888b01c2 0x1bba070c0630962 0x3bc60482810196 0x3a440988110ede) (w 0x67461787570f46 0x1bc407087210952 0x1eaa070c5a107da 0x4407080ef86f2)) (q (w 0x38603d80130032 0x3ee3ab888b108d 0x19cc062813302a1 0x1c840ce813d0f3e) (w 0x9bc2dd825b01f6 0x14e407185dd0bce 0x24740f381eb00d2 0x1e6c378852b1796))) (q (q (w 0x118400885a1094a 0xb843b740fb8f3a 0x16e403f81f1130a 0x1fe23085a10bba) (w 0x39c0858229110d 0x56c1e3885d0186 0x16e40218001066e 0x1774137807d09d2)) (q (w 0x1314265851301c6 0x1e6c074876f04d2 0x1c840ce84610b42 0x129403f8c2f0eae) (w 0x3843ce80fb01de 0x64008801300f6 0xecc17b82528027 0x6fc1828295065a)))) (q (q (q (w 0x6fc05586ae80f7 0x71c081407f860a 0x16e405980e18056 0xf0420284590bba) (w 0xa5425889370a72 0x442d080630a56 0x2e143b440b38026 0x4c03f80b301df)) (q (w 0x1fe00880191796 0x1fa059c153001d 0xa1a03fc013048e 0x2f643b040fb852a) (w 0x179c1498235040a 0x118448e830503ce 0x16845e5800d0eb6 0x4403f80130032))) (q (q (w 0x1dca03fc013048e 0xf8a07fc7251ab2 0x25d42ee80f708c2 0xc8c19985b909d2) (w 0x1f7c355864b066e 0x2aac15886510bb6 0x40e141852b102e 0x7ac08180bf0ea9)) (q (w 0x1d4c2d0891d01c6 0x1d64159871b023a 0xa541968bcb0dca 0x168403e80d6817f) (w 0x1b94159871b033a 0x1fc00c80bf1796 0x2fe00982950022 0x1b408784c90489))))) (q (q (q (q (w 0x1d2413885da80db 0x3411b8a248207 0x1b402483ed07e2 0x58c0cb8aa10d3a) (w 0xe1440b86c10206 0x14ac29c80190026 0x1a74091400d8022 0xdc44a081410226)) (q (w 0x12618f82c705f2 0x38c024800d0ea5 0x79c0f581f30eaa 0x16ac5d08b851316) (w 0x1d64159871b0ed2 0x4405f8bcb0dca 0x3603f80130032 0xb8a036c35b10f5))) (q (q (w 0xa5403640bf8386 0x33bc4bd80d680db 0x14ac0368261033a 0x6403f887b0982) (w 0x4c00682950022 0xec405f83b880db 0x6d41d940bf8652 0x2fc152869d05c6)) (q (w 0x69205fc32905fe 0x3944cb41038582 0xca42d0891d03ce 0x44009800d0223) (w 0x19cc0ba80728237 0x1e5c2dd82550272 0x38c2ee85e704de 0x1a449e8b03027a)))) (q (q (q (w 0x118401181e703d6 0x67406b82ff123a 0x1c4439987bb0952 0x46c5c280238b42) (w 0x3403f80130032 0x242006c01100da 0x67c19981b70242 0xa5403180e105c6)) (q (w 0x4a036c4b100c7 0x4c41d7407381f6 0xebc152811280ff 0x1d54163831f0252) (w 0x2460df83051296 0x16206bc1b501b5 0x176a06dc94f0a1a 0x8ac333819704de))) (q (q (w 0x25342c9805901b6 0x1662d580e3166e 0x2ca45908b3104ad 0x16ac59b805903e6) (w 0x177413787f480b3 0x24438d805908c2 0x4c2d587590dca 0x1cc3b48011001a)) (q (w 0x1d6a02cc0190152 0x18e24b84a500c6 0x4d2036c06d0eb5 0xcdc2e482db0bfe) (w 0x16e432883230daa 0x1f42ee826f0326 0x38c031806d08c2 0x9cc3a9813f0562)))))) (q (q (q (q (q (w 0xa5437283050056 0x3d43b040638b42 0x196c297864a80db 0x32c06280510502) (w 0x1ea2028c10b021e 0x1b43a982c105f2 0x38c03e805101d6 0xacc38d819d1026)) (q (w 0x4414a85a100c6 0x1b9400680130032 0x3bc05480590eb2 0x16405480190022) (w 0xcac03082e880b3 0x1640098019052a 0x18e160856a80c3 0x164036c2ff0649))) (q (q (w 0x91c02c40738026 0xfc028407d8026 0x204c3dd871107da 0x168407184a9033a) (w 0xac45558064807f 0x9bc5e6893d0f2e 0xfc3e58461027a 0x12a40ce881301c6)) (q (w 0x1c443dd87330f02 0xde42d0806305fe 0x3402c801900fa 0x4403080730026) (w 0x4e14a8366801b 0x1fb200cc3111605 0x37c448403f811e 0x16633386b080a3)))) (q (q (q (w 0x982030c32d03a9 0x18e19584410166 0xbfc18e815f059d 0x3445b801080cb) (w 0x12cc35d808280e7 0xa7c0a7407d8396 0x1b62041c53903e6 0x1f2c19584410606)) (q (w 0x34033805e8167 0x3403380d880bf 0x27c0548760818b 0x14b410f40cb801a) (w 0x1d8206cc00d0022 0x168448e808b03ea 0x34015871b0022 0x1d843938d6c81b7))) (q (q (w 0x7cc10589eb144e 0x113c34580db03d6 0x17f45298a5f01c6 0xac3aa871b0566) (w 0x1d643b48753005e 0x442d080a90dca 0x31606580c5001a 0x440628c2f0eb5)) (q (w 0xb54182807c818b 0x2844c0876080fb 0x18f4158834f00fa 0x8643aa84d9095a) (w 0x177203ec7570ed2 0x14ac48e85df0106 0x3400885a10b7e 0xbe402d84fd0107))))) (q (q (q (q (w 0x8643aa807d0ea6 0x1d5c3ad8769018a 0x16e00680670152 0xeba022c0450019) (w 0x2dec19b818d065a 0x288c3398c4d0a26 0x1d4c06a803280fb 0x2c5c2ee85b9008a)) (q (w 0x3400885a108c2 0x13a4439403387da 0x12bc13985230eaa 0x136431e800d0396) (w 0x1c343b040458066 0x340c3aa80450142 0x1d5c019863d09b2 0x2a43b4800d00ce))) (q (q (w 0xa7c4e5404580b6 0x16e42ef85dd0c4a 0x1d844bb80d507fe 0x1143a980d914be) (w 0x136468187550bfa 0x1d6437280110b42 0x1d5c3b480330c7a 0x34033805b0152)) (q (w 0x6c40fd89f08067 0xcac006809f0882 0x27c3f6805f0066 0x27241484045801a) (w 0x6741a980d914be 0x38c16f8a730fe2 0xbd412f82510952 0x1e6c378879d0ede)))) (q (q (q (w 0x3403380110b42 0x27ca02dc0450066 0x27ca02fc02b02a6 0xbfc2208c1b0462) (w 0x79c48e80568153 0xbfc02f80a9082a 0xcac00885a10882 0x15e022803300b6)) (q (w 0x4ec01580230221 0x15c3d587cb0f02 0x340338011008a 0x1e740ae80238066) (w 0xb54019800d00ce 0x2afc1a08040808b 0x39c00782130e16 0x1fc404580dd19f6))) (q (q (w 0x1e8c38680830f0a 0x1e7401180450142 0xcc00680670f56 0xcc00680670036) (w 0x8c08c80328037 0x72c11040418036 0x11408680a0808b 0x1943cb82b1069e)) (q (w 0xcc00680410f96 0xe5a00dc01b0046 0x6e00d80330082 0x2dec1a98a230f69) (w 0xcc53987f100d2 0x19c378879b0f56 0x16f413780e3094a 0x118400885a10bba)))))))) (q (q (q (q (q (q (q (w 0x2eaa011c00d0036 0x11842f3876f013e 0x19c00885a10036 0xbd416f4041801a) (w 0x3403380230082 0x168408b40238066 0x1e8a020c00d0022 0x1fc404240458e1a)) (q (w 0x1a2c1068c3880af 0x16e2ed844f0c96 0x17e0068bf70021 0xdac026804b00b5) (w 0x63c44387a303ae 0x15c06180e701ca 0x1bc43cd876f008a 0x284255805f0082))) (q (q (w 0x8c01987ab00f2 0x3a4006801b00ce 0x91c01940238066 0x29ec03e404b8046) (w 0x104252809f01e2 0x16f402f80e31916 0x342f382930bba 0x4600885a108c2)) (q (w 0x18c00880e90151 0xe400d803305fe 0x8c00d84a508c2 0x8c019832b03aa) (w 0x1e5c1a780988023 0x12c0088065072e 0x1cc019800d0046 0x460478760801b)))) (q (q (q (w 0x6e3b780450f09 0x8e3d1808f0edd 0xabc51482770ef5 0x1e22019c5eb055a) (w 0x76c3c34041805e 0x12e29a800c808b 0x3c12781f91879 0x1d54163831f062a)) (q (w 0x252c04b892f00da 0xb1c076404d801a 0x1365df804c80af 0x1d5416380210665) (w 0x1d4c11385a5103e 0xf5c0d1402185da 0x25c0ff805b8a8e 0x1d202fc00d0ace))) (q (q (w 0x17c0104063858e 0x860268bbf06f2 0x3a026c94b0ea9 0x1732032c00d0112) (w 0x342f881ff1096 0x1f8a033c021024e 0x1a640f87850dda 0x84093806700bd)) (q (w 0x151c24082d08043 0x3404b81ff05fe 0x16e02d800c80cf 0x15c2033c0670ed1) (w 0x7fc10d87ed07d2 0x1e043d58345012e 0x1da4033805f001a 0x84c1bb40218042))))) (q (q (q (q (w 0x25c497800f07d2 0x242033c00d0f82 0xe0c02d407386f2 0x3404b892f0f82) (w 0x1d6010871b177e 0x2174072837900c5 0x169440f871f063a 0x1d40108bbf03a2)) (q (w 0x94402f4063801a 0x8403a806300f2 0x1da403c873280bf 0x32010c02100be) (w 0x86010805f8632 0x32031c5450019 0x12c1e540758b66 0x20e100800c80fb))) (q (q (w 0x32042c1f90019 0x16c400640898a8e 0x246497800c811f 0x3204cca450019) (w 0x2b6c00640c594a2 0x3561e7800c8197 0x3206cc8c70019 0x33fc00640db98d6)) (q (w 0x3865d9800c81bb 0x32073cd5f0019 0x235c00640ed8aca 0x3c610d800c81df) (w 0x32086c04b1689 0x25c006410f8b9a 0x446103800c812f 0x32089c88f0019)))) (q (q (q (w 0x2fc4006407180e2 0x46e025817e822f 0x3208ec47d0019 0xc3c0064121888e) (w 0x12e02582b48247 0x32093c3490019 0x2b7c006411f823e 0x4c6434800c8253)) (q (w 0x1e22006c7ff0019 0x4a403241339296 0x4a6072812a80cb 0x43e087811f0111) (w 0x36208fc085001d 0x3c4031808906f6 0x26143c04089812e 0x845df808903ce))) (q (q (w 0x2cd459883308113 0x16a095cacd15fe 0x22402dc0f1012e 0x25c048811e81e3) (w 0x3a078c60301e2 0x261438d40838106 0x1c43b741358e3a 0x18c04780d88273)) (q (w 0x224031c0ed012e 0x25c048889081db 0x79c4c280850d0e 0x1dcc01282c28277) (w 0x79c09d87530176 0x1a1c06a81350d0e 0x22604480ed03ce 0x43a047c08f0f41)))))) (q (q (q (q (q (w 0x24408f80bb812e 0x24ac02d40d5812e 0x3c43c080210552 0x26408e40218112) (w 0x35202dc08b00ca 0x16c405875b08c2 0x18e343806280b7 0x484007405b80b6)) (q (w 0x4a032c0970122 0x943b9879d010e 0x2ea009c005019a 0xb0c3b981e708c2) (w 0x16c03280131052 0x18c38d405b9016 0x4844fa406380b6 0x2ea032c0970122))) (q (q (w 0x1c94230898503ce 0x16c031871d00ca 0x264428405b9016 0x1d404740638312) (w 0x16c0c4800c80cb 0x8602f80890042 0x16e1ad832d0c39 0x8202fc0750f41)) (q (w 0x5344fd402180ce 0x2f401b82bd0292 0x1ecc3e187010f1e 0x31402f4037813e) (w 0xd52033c61d00bf 0x14c5814087822e 0x2902029c311069a 0xcb4221832d022e)))) (q (q (q (w 0x22e2608d028113 0x27203ac07509b9 0x21c03b409186ba 0x20c0894077865e) (w 0xd2c00440838242 0x12417c837101ae 0x2e940104009863e 0x92407280ee8093)) (q (w 0x2eec3c74087895a 0x17c02d40978e56 0xaea02fc32d06b6 0x294c52f827f0322) (w 0x842df81450556 0xaa412e82ba813b 0x2043e58781162e 0x20c01085bf177e))) (q (q (w 0x2f65c8806e8177 0x12a05dc0bb0059 0x17c05d40d587c2 0x11846b58b1680bf) (w 0x16fc04180ff130a 0x5438e40d78042 0xf40418d5501ae 0x17c01680831416)) (q (w 0xa7c02c8774802b 0x179420785a70b2e 0x16fc0a28461162e 0x64c58140598042) (w 0x165c14f8a230ce6 0x2c5c2f2840f0b4e 0x2b4154803680bf 0xcb41ad80ab14b2))))) (q (q (q (q (w 0x1f0a01bc0210106 0x27c01e8c6300b2 0x17a02cc0210b7e 0x1dc43748461028a) (w 0xdc02c87730612 0xb401080830b7e 0x29200ac0bb002a 0x1f2c39287af0dee)) (q (w 0x1d6c2d28b16805b 0xde01080830ed2 0x210a02cc0bd0041 0x169c2cb8a2308a6) (w 0xa5c14f80390b4a 0xb40408461162e 0x318c0a2803700b2 0x540158a0b0b7e))) (q (q (w 0x2f9a01bc0210106 0x27202cc0210106 0x318c04180410dee 0x10601080590b7e) (w 0x2c5c2c8809700b5 0xbc02c804117c2 0xac01b80150042 0x5a45814015802a)) (q (w 0xa7c3ba86731446 0x179420785a70b2e 0x5142308b170072 0x1c92017c0210b7e) (w 0x1c6a01bc7cb1706 0x4625287530022 0x1cc01080830eb6 0x1e02020c0150ed2)))) (q (q (q (w 0x64c0674059807e 0xeb44fd871d0bd2 0x2cc44cc8595166a 0x1bc26680371706) (w 0xde0108d55007a 0x355401e80a500b1 0x19ca02cc0210106 0x2cd407180290032)) (q (w 0x1c742d28b310b2a 0x118420780590e66 0xf41c28037005a 0x282c01080831aaa) (w 0x2b200cc0410106 0x1e2406184c1063e 0x16944a588290c1a 0x20c3e5877306f2))) (q (q (w 0x19cc5b58b128053 0xeb428a85e90326 0x2cc42ca8b351332 0x3554230806f099a) (w 0x2ba01bc021094a 0x1a8c15d810d03de 0x199c03585eb0cb6 0x165459a80e30c0e)) (q (w 0x1fa02cc5a51662 0x16e0df8305063e 0x7c0f488770fd9 0x3554082882f130a) (w 0x7e01084a50106 0x7c3cb82c700b5 0x41401e80590f02 0xa425280831aaa))))))) (q (q (q (q (q (q (w 0x20c014803d006e 0x6600a80410032 0x179a008c0110041 0x12942038813025e) (w 0x269408d801f88c2 0x68458783e1002e 0x129414a80890ec2 0x84041875b08c2)) (q (w 0x2c7c04280508053 0x17410280eb0466 0xb8c16d82dd0d3a 0x9fc014833705ca) (w 0x9cc3aa82b1060a 0xa54041875b0022 0x843a980150032 0xa6117816e8023))) (q (q (w 0x1c7c029827f02ee 0x48c327864b0642 0x261400980d103d2 0xf45b182951052) (w 0x3fc230840f1aaa 0x27ea009c0210106 0x2eec0ce876d0116 0x3ec07f80130e3a)) (q (w 0x6414a80831416 0x103c0144013802a 0x1acc0fb40298042 0xde327845f08ce) (w 0x169c12c86010259 0x192c0bb80370bce 0x9fc14581e90c9e 0x1e2415e80d10192)))) (q (q (q (w 0x20c3d786f70ee6 0x12a01bc0211a8e 0x1e3c00fc3e1003e 0x8423084a5052a) (w 0xcdc0bd82e28083 0x9fc0bb80288097 0xc14025804100a6 0x3554230829504e6)) (q (w 0x8403d84a50106 0xa5400f87788053 0x7e0108461094a 0x204c020c193089d) (w 0xcdc17181f70126 0xa43b6827f003e 0x193c32586470d3e 0xaec06180d103d2))) (q (q (w 0x351c18282bd16c6 0x12940418d55007a 0x9cc01b8461081e 0x4c010807b052a) (w 0x4600a80190022 0x118413180090099 0x282c3b4875b0e36 0x4e04180110056)) (q (w 0xac00980830059 0x2943cb40198022 0x41c11e401f8e3e 0x1ccc3f680210d72) (w 0x355400f894b105e 0x642308a0b0072 0x20c008802b0012 0xde403740098026))))) (q (q (q (q (w 0x2601080830012 0x33240668a850215 0xccc274808305f2 0x2dc0ce82950582) (w 0x240418a0b01f6 0x440158011002a 0x12dc3288c848013 0x274414b829f02ea)) (q (w 0x17c40cd8a2914aa 0x25a008c0210b4a 0x443f680610432 0x463b080090e02) (w 0x2efc3f6863d04e5 0x441808ba50f1e 0x152008c0210012 0x2b8c07a875305f2))) (q (q (w 0x20c426875b0e36 0x17b415e40138042 0x1c743b980cd109e 0x1843e540158042) (w 0x20a407a80cd15c6 0x1d7a00cc0210106 0x1f2c3c0801f85f2 0x52014c0210106)) (q (w 0x8645dd8789003e 0x28400c802900c2 0x84041884d0b7e 0x440048bbf0026) (w 0x2c0416c855c8027 0x1f2c3c083e115c6 0x1e2200ac0210b7e 0x660108773174a)))) (q (q (q (w 0x1a24149818b0ccd 0xcdc16c80a7076e 0x2c04688855d0a66 0xf8458e8ae319fa) (w 0x5431e82730032 0x16fc0e5808318c6 0x5601083050056 0x127c3e582190031)) (q (w 0x2efc041802b002a 0x4600480110026 0x8401d8ae30ded 0x840418b648027) (w 0x20c02b8788802b 0x7e126878e8033 0x7bc022876d0fbe 0xa601085eb0576))) (q (q (w 0x1c7a016c00900ad 0x64147802d0052 0x442d2894b0c0e 0x269a00cc0150012) (w 0x3343b88779016a 0x702014c0211ab2 0x20a44c283e1026e 0xa4391871d0e56)) (q (w 0x6463a859501fe 0x240088015007a 0x440b080210106 0x213401f40158012) (w 0x18404187cb0f02 0x8400480150142 0x1da404c808c8033 0x1e02014c009002a)))))) (q (q (q (q (q (w 0x2eec414876d06fe 0xbb400c8029019a 0x2400a80a10022 0x56008800902c2) (w 0x2e200cc14305c5 0x4400a8019060a 0x2600a802b0012 0x2417f8379064a)) (q (w 0x5612380088023 0x1e5a00cc06d0011 0x32c00481270092 0x1e22014cbbf0012) (w 0xae0048083024e 0x245df80a90f01 0x45c61140298052 0xaa016c32b10f6))) (q (q (w 0x49c004402b9296 0x31d40e9878e806f 0xdc3c380bf19ee 0x84176802b0012) (w 0x1c7c343893c8057 0x241c2802b1152 0xae014894b0022 0xde00480830165)) (q (w 0x20c505802b007e 0x9a41b340398042 0xa54195887b0982 0xdc01480090072) (w 0xac00482ef0056 0x20c0158356806f 0xdc17687c50042 0xb201bc0290012)))) (q (q (q (w 0xac01b8781052a 0xa600a80290012 0x662f889990031 0x2404180cb1a25) (w 0x1fb200cc0190042 0x20c14a87cb047a 0xbcc16082eb01d6 0x8400c80290012)) (q (w 0x42419581028057 0xa400482f30056 0x402008c0190022 0xb0417582ed022a) (w 0x44014800905e6 0xae00a8bbf0033 0x4643e581bd0439 0x2401482f30106))) (q (q (w 0x8401580110142 0x1e72004c0150032 0x46004875b000a 0x243b480050f55) (w 0x1bc40528756802b 0x6a00cc0090f36 0x1a1c0728837071e 0x3941c7401b8012)) (q (w 0x20a401280108053 0x243ab876f0106 0x156404d877a8057 0x17ac2f682ad1452) (w 0x7bc15e80210b7e 0x20c00880250586 0x1d5c206802b05aa 0x245df80150f36))))) (q (q (q (q (w 0x295c10887548023 0x16fc1288011000a 0x942008c0090042 0x6e00480110036) (w 0xcbc5da8a310f2d 0xa441b82d3030e 0x1a1c00d829d01ca 0xca008c0210022)) (q (w 0x17b42ac82c303de 0x1d5c06682bd1052 0x2401085bf0f36 0x19427b401b9526) (w 0x6f43ce802f0272 0x1e6c128801b01c2 0x240088bbf0f56 0x944008801b01d2))) (q (q (w 0x10c27b401b8012 0x6a015c00910a2 0x2412880111526 0x6e01480688023) (w 0x1e14016c32700cd 0x20c3ce8025105e 0x1d5c00c801506b6 0x10c16940198012)) (q (w 0x2407286870a4e 0x1eac2d2801a804b 0x20dc3b7802500ee 0x1e6c00c868701ca) (w 0x9e200cc0090e42 0x43f084e9098a 0x8142ac85b90b76 0xab40f782bf05e2)))) (q (q (q (w 0x1e143b780eb0bda 0x173c20682bd0586 0x1e6c0668bbb1052 0x12a40ce88130de2) (w 0x8a000c0090042 0x24070879d0952 0x43ab80e90042 0x1c8400880190012)) (q (w 0x33dc3d540018012 0x24401a40198012 0x34440f180191102 0x6f43ce87a307c2) (w 0x84004879b0106 0x439080110eae 0x220404a40198012 0x252c01487848037))) (q (q (w 0x64343801b0f56 0x6600480010022 0x220403a808f0055 0x2cec3d5801b8022) (w 0x43908757019a 0x1e8a011c0090032 0x243cd879d03a6 0x183426780e10042)) (q (w 0x4400d87ab0b4a 0x8c00c80010e42 0x5439940018012 0x6622a8000802b) (w 0x6e39186dd0485 0x1c7a011c0010032 0x2dc38e8849005a 0x115439186dd0e36))))))))) (q (q (q (q (q (q (w 0x8c00a800106b6 0x90a012c00112f2 0xa600087590dca 0x401480050035) (w 0x5400280628053 0x9400080110142 0x30439940058052 0x25e400280190046)) (q (w 0x69c30440118002 0x843b88ad10ef2 0xe2c00f8606802b 0x5414e85a51296) (w 0x165407288370266 0x440948087109a 0x8400080050182 0x1e040ef8d1a802b))) (q (q (w 0x543f688370f2e 0x1407281290182 0x2a4c00040058002 0x6c0504005800a) (w 0x600080050022 0x2b3457f827510e1 0x4c2002c021053a 0x414000401180ca)) (q (w 0x242c0f788c4802b 0x1f200cc01507ea 0x1a8c32e801910b6 0x2400580008033) (w 0x84088879c8017 0x1dca00dc0090002 0x7e00080210062 0x1a7c010846101a9)))) (q (q (q (w 0x1e6c00d87a30c92 0x4446aa40238012 0x17a467780230486 0x16545988b350c0e) (w 0x9600080210b4a 0x1bdc00f82090255 0x1294041801b0f5e 0x1dba012c021004a)) (q (w 0x143a014cc3303ca 0x10b4071851502d6 0x68420780230b4e 0xf8423089a51a22) (w 0x1bc400d84a50f46 0x8e0048021002a 0x1e02015c75f018d 0x55400385ef0552))) (q (q (w 0x64332854f07c2 0x169c2cb87d3089e 0x11844d785e5081e 0x1f2c0cc81ab094a) (w 0x1c443dd81110726 0x8c14e80250ed2 0x3ca016c0210002 0x1d6c3b08005094a)) (q (w 0x8464c87590dca 0x126c27580f68063 0x104c08681830f86 0x34c0278003000a) (w 0x141c35286690cb2 0xf40f787d3024a 0xc415489851052 0x6ac0cc8c9905aa))))) (q (q (q (q (w 0xe00a829d0726 0x1600084b101dd 0x113a018c2d70001 0xf8420785a70032) (w 0x129423089af0026 0x6ac0cc801f0602 0x4010829d0726 0xd6c00280030062)) (q (w 0x40558023005a 0x46c06d80b08007 0x269468883c1002e 0xc1c1f08b0f0342) (w 0x6c23080250f56 0x1600080210012 0x16441f080f90bcd 0x1184378861d0f46))) (q (q (w 0x8400a80250f56 0xeb402040138012 0x193c00984c113f6 0x20a44c280d103d2) (w 0x103c378879b00e2 0x943d58b6308c2 0x4e0108009094a 0xbf40f380c71ae5)) (q (w 0x4c3b78307000a 0x6c3cd84a5005e 0x1d5c00080210012 0xc4bc80090006) (w 0xff2001c00100f2 0x1dbc4148985003a 0x75c042820f038a 0x364007849f07c2)))) (q (q (q (w 0x9241b787a301ba 0x1d5c00d86f10f36 0x8400a8003095e 0x35ea002c0010012) (w 0xbf424f83e1042a 0x1dbc1838013838a 0x6c378879b01fa 0xc25787570f56)) (q (w 0x240008021000a 0x400487570052 0x3140e28138800b 0x21407380d9041e) (w 0x12bc26c80dd110e 0xa400080090006 0x40048757000a 0x2afc0228242800b))) (q (q (w 0x36410783c5044a 0x12bc06e8487001e 0xb5401e82a90006 0x79c69d8001000a) (w 0x26002800b130a 0x192c49a8b750bb5 0x127c1f0813719ba 0x1f2c02383430fda)) (q (w 0x20a400e80090f76 0x8240058985007a 0x54088800505aa 0x8ea004c0010042) (w 0x1cc4107845909d2 0x21424f83e107e6 0x3c18083c101b2 0xc25780dd090e)))))) (q (q (q (q (w 0x840008111003e 0xf840ec80a28017 0x46c180897f093e 0x34463a82bb0bd2) (w 0x269c47f86091666 0xc4088801f0b2a 0xc12484c1000a 0x5600080150042)) (q (w 0x543c08013000d 0x444004801f0016 0x40108003095e 0xa740c3838a8013) (w 0x714013858f049e 0x3c0028085041e 0x340c4806501ba 0x1364257848701b2))) (q (q (w 0x2401080010006 0x1da416280308007 0x2cec004c7590dca 0xc05580050186) (w 0x127c015400b8002 0x44400f800705fa 0x30cc00587970f02 0x30c0028009105e)) (q (w 0x401080030156 0x22440428010800b 0x4002800301be 0xb0c0f38010800f) (w 0xc0618005000e 0xc03c80008007 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  intro h22 h28 h30 h52 h56 h58 h59 h60 h64 h73 h84 h105 h107 h109
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z906 84),Z1856,(R u57 Z3124 57)⟩,⟨(R u71 Z319 71),(R u71 Z1163 71),(R u106 (R u105 Z2152 105) 106),Z3443⟩,⟨(R (R Z541 u73 73) u107 107),Z1432,(R (R Z2430 u107 107) u109 109),(R Z3923 u107 107)⟩,⟨(R u71 Z742 71),Z1603,(R u37 Z2712 37),Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z1000 84),(R u101 Z1896 101),Z3226⟩,⟨(R Z360 u136 136),(R u56 Z1202 56),Z2232,Z3633⟩,⟨Z583,Z1530,Z2483,Z3945⟩,⟨Z773,Z1641,(R u56 (R u22 Z2766 22) 56),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u22 Z1025 22),(R u101 Z1938 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z410 u41 41) u137 137),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2329,Z3752⟩,⟨Z628,Z1558,Z2579,Z3968⟩,⟨Z797,Z1712,(R u56 Z2813 56),Z4104⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R u22 Z1098 22) u30 30) u150 150),(R u56 Z2028 56),Z3359⟩,⟨(R u106 Z482 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3897⟩,⟨Z704,Z1581,Z2630,(R Z4026 u107 107)⟩,⟨(R u65 Z843 65),Z1773,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z935,Z1868,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z327 71),(R u71 Z1171 71),Z2177,Z3500⟩,⟨Z557,(R (R Z1468 u30 30) u157 157),Z2439,Z3927⟩,⟨(R u71 Z749 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u101 Z2729 101),Z4053⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1009 84),(R u37 Z1907 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u57 Z1239 57),(R u60 Z2242 60),Z3645⟩,⟨Z595,Z1538,Z2487,Z3950⟩,⟨Z777,Z1647,Z2770,Z4074⟩⟩,⟨⟨Z141,Z1060,(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨Z446,Z1331,Z2343,Z3756⟩,⟨Z653,Z1563,(R (R Z2592 u113 113) u122 122),Z3973⟩,⟨Z802,(R Z1734 u42 42),Z2832,Z4109⟩⟩,⟨⟨(R u22 Z267 22),(R u7 Z1132 7),Z2033,Z3385⟩,⟨(R Z487 u73 73),(R (R Z1389 u89 89) u123 123),Z2382,Z3905⟩,⟨(R u7 Z713 7),Z1585,(R (R Z2644 u113 113) u123 123),Z4032⟩,⟨(R u22 Z869 22),(R (R Z1813 u97 97) u107 107),(R u57 Z2923 57),(R Z4141 u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z945 84),(R u37 Z1874 37),Z3200⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3519⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R (R Z2458 u64 64) u176 176),Z3935⟩,⟨Z761,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4058⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1016 84),(R u37 Z1913 37),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z369 71),(R u57 Z1248 57),(R u106 Z2264 106),Z3665⟩,⟨Z599,(R Z1547 u86 86),(R u57 Z2499 57),Z3955⟩,⟨Z782,Z1654,Z2784,Z4082⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z1072 u69 69) u86 86),(R u101 (R u71 Z1988 71) 101),Z3323⟩,⟨Z457,(R (R Z1338 u89 89) u122 122),(R Z2351 u42 42),Z3823⟩,⟨(R (R Z673 u30 30) u142 142),Z1568,Z2607,Z3979⟩,⟨Z806,(R u106 Z1752 106),(R Z2856 u120 120),(R Z4117 u107 107)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R u7 Z1141 7),(R Z2058 u120 120),Z3412⟩,⟨Z499,(R (R Z1393 u89 89) u123 123),Z2389,Z3909⟩,⟨(R u7 Z722 7),Z1590,(R u84 Z2677 84),Z4036⟩,⟨(R u22 Z882 22),Z1822,(R u57 Z3106 57),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u84 Z952 84),(R u37 Z1882 37),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z341 7),(R u56 Z1191 56),Z2228,Z3611⟩,⟨Z576,(R (R Z1498 u89 89) u125 125),Z2469,Z3939⟩,⟨Z768,Z1635,Z2758,Z4064⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1020 84),(R u101 Z1933 101),Z3294⟩,⟨(R u1 Z392 1),Z1288,(R u37 Z2284 37),Z3691⟩,⟨Z609,Z1554,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3963⟩,⟨Z791,Z1658,Z2806,Z4093⟩⟩,⟨⟨Z182,(R u22 Z1083 22),Z2011,Z3351⟩,⟨Z478,Z1358,(R u106 Z2367 106),Z3866⟩,⟨Z700,Z1574,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4020⟩,⟨(R u1 Z814 1),(R u106 Z1756 106),(R u56 Z2869 56),Z4121⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1148 7),(R u106 (R u105 Z2145 105) 106),Z3424⟩,⟨Z512,(R u84 Z1425 84),Z2404,Z3916⟩,⟨(R u71 Z733 71),Z1595,Z2700,(R Z4042 u107 107)⟩,⟨(R u84 Z894 84),(R (R Z1844 u52 52) u164 164),(R u57 Z3116 57),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4167,(R u1 Z16 1),(R u1 Z16 1)⟩,Z910,Z1865,Z3158⟩,⟨(R u71 Z320 71),(R u71 Z1165 71),(R u106 Z2154 106),Z3445⟩,⟨(R (R Z545 u73 73) u107 107),(R u84 Z1434 84),(R (R Z2434 u107 107) u109 109),(R Z3924 u107 107)⟩,⟨(R u71 Z745 71),Z1604,(R u37 Z2714 37),Z4049⟩⟩,⟨⟨(R Z61 u130 130),(R u84 Z1002 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3231⟩,⟨(R u71 Z361 71),(R u84 Z1213 84),(R u60 Z2233 60),Z3635⟩,⟨Z587,Z1532,Z2484,Z3946⟩,⟨Z774,Z1642,(R u56 Z2767 56),(R Z4071 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u22 Z1028 22),(R u101 Z1939 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z440,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2332,Z3753⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1559,(R (R Z2588 u113 113) u122 122),Z3969⟩,⟨Z798,Z1724,(R u56 Z2815 56),(R Z4106 u107 107)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R u22 Z1100 22) u30 30) u150 150),Z2029,Z3380⟩,⟨(R u106 Z484 106),Z1372,(R u106 Z2373 106),Z3898⟩,⟨Z705,Z1582,(R (R Z2641 u113 113) u123 123),Z4027⟩,⟨(R u65 Z849 65),Z1787,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z938 u20 20),Z1869,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z328 71),(R u71 Z1172 71),Z2188,Z3501⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),Z2444,Z3928⟩,⟨(R u71 Z751 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2736 101),Z4054⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1011 84),(R u37 Z1908 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z366 71),(R u57 Z1242 57),(R u60 Z2243 60),Z3651⟩,⟨Z596,Z1539,(R u57 Z2490 57),(R Z3952 u107 107)⟩,⟨Z778,Z1651,(R u22 Z2771 22),Z4077⟩⟩,⟨⟨Z156,Z1062,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨Z451,(R Z1335 u89 89),Z2344,Z3757⟩,⟨Z656,Z1564,(R Z2593 u122 122),Z3974⟩,⟨Z803,(R Z1737 u42 42),Z2843,Z4112⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1135 7),Z2048,Z3386⟩,⟨Z493,(R (R Z1390 u89 89) u123 123),Z2383,Z3906⟩,⟨(R u7 Z714 7),Z1586,(R Z2645 u123 123),Z4033⟩,⟨(R u22 Z871 22),(R (R Z1817 u97 97) u107 107),(R u57 Z2925 57),(R Z4142 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z947 84),(R u37 Z1875 37),Z3204⟩,⟨Z334,Z1182,(R (R Z2195 u59 59) u171 171),Z3608⟩,⟨Z573,Z1475,(R (R Z2460 u64 64) u176 176),Z3936⟩,⟨Z762,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2754 56),Z4059⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1017 84),(R u37 Z1914 37),(R Z3262 u123 123)⟩,⟨(R u71 Z370 71),(R u57 Z1250 57),Z2267,Z3666⟩,⟨Z600,(R Z1551 u86 86),(R u57 Z2503 57),Z3958⟩,⟨Z785,Z1655,Z2796,(R Z4087 u107 107)⟩⟩,⟨⟨Z178,(R (R Z1073 u69 69) u86 86),(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨(R Z462 u42 42),(R (R Z1339 u89 89) u122 122),(R Z2354 u42 42),Z3824⟩,⟨(R (R Z675 u30 30) u142 142),Z1569,Z2610,Z4017⟩,⟨Z808,(R u106 Z1753 106),(R Z2857 u120 120),Z4118⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u7 Z1143 7),(R Z2060 u120 120),Z3413⟩,⟨Z500,Z1421,Z2392,Z3910⟩,⟨(R u7 Z723 7),Z1591,(R u84 Z2683 84),Z4038⟩,⟨(R u22 Z883 22),(R (R Z1839 u52 52) u164 164),(R u57 Z3110 57),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z958,(R u37 (R Z1888 u5 5) 37),(R Z3208 u125 125)⟩,⟨(R u7 Z342 7),(R u22 Z1196 22),(R u60 Z2229 60),Z3612⟩,⟨Z577,(R (R Z1499 u89 89) u125 125),Z2471,Z3942⟩,⟨Z770,Z1636,(R u22 Z2760 22),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1021 84),(R u101 Z1934 101),Z3300⟩,⟨(R u1 Z395 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3742⟩,⟨(R Z621 u5 5),Z1555,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3964⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u56 Z2807 56),Z4099⟩⟩,⟨⟨(R u84 Z183 84),(R u22 Z1088 22),Z2022,Z3352⟩,⟨(R u106 Z479 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2368 106),Z3868⟩,⟨Z701,Z1577,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4022⟩,⟨(R u1 Z817 1),(R u106 Z1758 106),(R u56 Z2875 56),Z4122⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1149 7),(R u106 (R u105 Z2147 105) 106),Z3425⟩,⟨Z514,Z1426,Z2406,Z3918⟩,⟨(R u71 Z736 71),Z1597,(R u37 Z2703 37),Z4043⟩,⟨Z899,Z1847,(R u57 Z3117 57),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z917,Z1866,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z321 71),(R u71 Z1167 71),(R u106 Z2161 106),Z3449⟩,⟨Z546,(R u84 Z1437 84),Z2435,Z3925⟩,⟨(R u71 Z746 71),Z1606,(R u37 Z2719 37),Z4050⟩⟩,⟨⟨(R u65 Z62 65),(R u84 Z1004 84),Z1905,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u84 Z1225 84),(R u60 Z2240 60),Z3641⟩,⟨Z593,Z1533,Z2485,Z3948⟩,⟨Z775,Z1644,(R u56 (R u22 Z2768 22) 56),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u22 Z1032 22),(R u101 Z1941 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z441,Z1325,Z2333,Z3754⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1560,(R (R Z2589 u113 113) u122 122),Z3970⟩,⟨Z800,Z1725,Z2817,Z4107⟩⟩,⟨⟨Z247,(R (R (R u22 Z1102 22) u30 30) u150 150),(R u56 Z2030 56),Z3382⟩,⟨(R u106 Z485 106),Z1384,(R u106 Z2374 106),Z3903⟩,⟨(R u7 Z707 7),Z1583,(R (R Z2642 u113 113) u123 123),Z4028⟩,⟨(R (R Z859 u89 89) u113 113),Z1788,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z940 u20 20),Z1870,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3505⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),Z2450,Z3929⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2742 101),Z4055⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1012 84),(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z367 71),(R u57 Z1244 57),(R u106 Z2260 106),Z3661⟩,⟨Z597,Z1542,(R u57 Z2493 57),Z3953⟩,⟨Z779,Z1652,(R u22 Z2772 22),Z4078⟩⟩,⟨⟨Z159,Z1064,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨Z452,(R (R Z1336 u89 89) u122 122),Z2345,Z3820⟩,⟨Z659,Z1565,Z2594,Z3975⟩,⟨Z804,(R u106 Z1749 106),Z2850,Z4113⟩⟩,⟨⟨Z284,(R u7 Z1137 7),Z2052,Z3388⟩,⟨Z496,(R (R Z1391 u89 89) u123 123),Z2385,Z3907⟩,⟨(R u7 Z716 7),Z1588,(R (R Z2646 u113 113) u123 123),Z4034⟩,⟨Z873,Z1818,(R u57 Z2927 57),(R Z4145 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z948 84),(R u37 Z1879 37),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z339 7),(R u22 Z1184 22),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3609⟩,⟨Z574,(R (R Z1495 u89 89) u125 125),(R (R Z2461 u64 64) u176 176),Z3937⟩,⟨Z764,Z1633,(R u56 Z2755 56),Z4060⟩⟩,⟨⟨Z87,(R u84 Z1018 84),(R Z1931 u166 166),(R (R Z3263 u123 123) u125 125)⟩,⟨Z386,(R u57 Z1251 57),(R (R Z2274 u107 107) u124 124),Z3668⟩,⟨Z602,(R Z1552 u86 86),Z2541,Z3959⟩,⟨Z787,Z1656,(R (R Z2802 u86 86) u120 120),Z4089⟩⟩,⟨⟨(R u84 Z179 84),(R u22 Z1077 22),(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨(R Z465 u42 42),Z1341,(R Z2355 u42 42),Z3825⟩,⟨Z685,Z1571,Z2613,Z4018⟩,⟨Z809,Z1754,(R u56 Z2862 56),Z4119⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1145 7),(R Z2061 u120 120),Z3417⟩,⟨Z503,(R u84 Z1422 84),Z2394,Z3913⟩,⟨(R u7 Z725 7),Z1592,(R u84 Z2689 84),Z4039⟩,⟨Z884,(R (R Z1842 u52 52) u164 164),(R u57 Z3111 57),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z961,(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z343 7),(R u56 (R u22 Z1197 22) 56),Z2230,Z3613⟩,⟨Z579,Z1527,Z2480,Z3943⟩,⟨Z771,Z1638,(R u22 Z2762 22),Z4067⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1022 84),(R u101 Z1936 101),Z3306⟩,⟨(R u1 Z398 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3745⟩,⟨(R Z623 u5 5),Z1556,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3965⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R u56 Z2808 56),Z4101⟩⟩,⟨⟨(R u84 Z184 84),(R u22 Z1089 22),(R u56 Z2023 56),Z3353⟩,⟨Z480,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3895⟩,⟨Z702,Z1579,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4023⟩,⟨(R u1 Z823 1),(R Z1761 u97 97),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4123⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1158 71),(R u106 (R u105 Z2148 105) 106),Z3427⟩,⟨Z519,(R u84 Z1428 84),Z2408,Z3919⟩,⟨(R u71 Z739 71),Z1598,(R u37 Z2706 37),Z4044⟩,⟨(R u84 Z904 84),Z1850,(R u57 Z3118 57),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z932,Z1867,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z322 71),(R u71 Z1169 71),(R (R u106 Z2169 106) u122 122),Z3469⟩,⟨Z548,Z1447,Z2437,Z3926⟩,⟨(R u71 Z748 71),Z1614,(R Z2722 u181 181),Z4051⟩⟩,⟨⟨(R u65 Z63 65),(R u84 Z1006 84),(R u37 Z1906 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z363 71),(R (R Z1232 u86 86) u120 120),Z2241,Z3644⟩,⟨Z594,Z1536,Z2486,Z3949⟩,⟨Z776,Z1646,(R u56 (R u22 Z2769 22) 56),Z4073⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1049 u5 5),Z1958,Z3317⟩,⟨Z443,Z1326,Z2339,Z3755⟩,⟨Z652,Z1562,(R (R Z2591 u113 113) u122 122),(R Z3972 u107 107)⟩,⟨Z801,Z1728,Z2824,Z4108⟩⟩,⟨⟨(R u22 Z264 22),Z1129,(R u56 Z2031 56),Z3384⟩,⟨(R u106 Z486 106),(R Z1388 u89 89),Z2375,Z3904⟩,⟨(R u7 Z710 7),Z1584,(R Z2643 u113 113),Z4029⟩,⟨Z864,Z1791,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4140 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R u84 Z944 84),(R u37 Z1873 37),Z3199⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3506⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1471 u30 30) u157 157),(R (R Z2456 u64 64) u176 176),Z3930⟩,⟨Z759,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R Z4057 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1015 84),(R u37 Z1911 37),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),(R u106 Z2262 106),Z3663⟩,⟨Z598,Z1545,(R u57 Z2497 57),Z3954⟩,⟨Z780,Z1653,(R u22 Z2773 22),Z4079⟩⟩,⟨⟨(R Z162 u20 20),Z1067,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨Z454,(R (R Z1337 u89 89) u122 122),Z2349,Z3821⟩,⟨Z663,Z1566,Z2606,Z3978⟩,⟨Z805,Z1750,(R Z2855 u120 120),(R Z4116 u107 107)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u7 Z1139 7),Z2055,Z3390⟩,⟨Z497,(R Z1392 u123 123),Z2388,Z3908⟩,⟨(R u7 Z720 7),Z1589,Z2676,Z4035⟩,⟨(R u22 Z881 22),Z1819,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R Z4146 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z950 84),(R u37 Z1880 37),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z340 7),(R u56 (R u22 Z1186 22) 56),Z2223,Z3610⟩,⟨Z575,(R (R Z1496 u89 89) u125 125),Z2467,Z3938⟩,⟨Z765,Z1634,(R u56 (R u22 Z2757 22) 56),Z4063⟩⟩,⟨⟨Z88,(R u84 Z1019 84),(R u101 Z1932 101),Z3293⟩,⟨(R u1 Z389 1),(R u57 Z1253 57),(R u37 Z2278 37),Z3670⟩,⟨Z605,Z1553,Z2548,Z3962⟩,⟨Z790,Z1657,(R (R Z2803 u86 86) u120 120),Z4091⟩⟩,⟨⟨(R u84 Z181 84),(R u22 Z1080 22),(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨Z477,Z1353,(R u106 Z2366 106),Z3854⟩,⟨Z690,Z1572,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4019⟩,⟨Z811,(R u106 Z1755 106),(R u56 Z2863 56),Z4120⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1146 7),(R u106 (R u105 Z2144 105) 106),Z3420⟩,⟨Z509,Z1423,Z2401,Z3915⟩,⟨(R Z728 u143 143),Z1594,(R (R Z2694 u120 120) u124 124),Z4040⟩,⟨(R u84 Z892 84),(R (R Z1843 u52 52) u164 164),(R u57 Z3112 57),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z998 84),(R u101 Z1892 101),Z3211⟩,⟨(R u7 Z344 7),(R u56 (R u22 Z1198 22) 56),(R u60 Z2231 60),Z3632⟩,⟨Z581,Z1529,Z2482,Z3944⟩,⟨Z772,Z1639,(R u56 Z2764 56),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1023,(R u101 Z1937 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u1 Z401 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3746⟩,⟨(R Z625 u5 5),Z1557,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3966⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),(R u56 Z2811 56),Z4103⟩⟩,⟨⟨Z185,(R (R (R u22 Z1097 22) u30 30) u150 150),(R u56 Z2025 56),Z3357⟩,⟨(R u106 Z481 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2371,Z3896⟩,⟨Z703,Z1580,Z2626,Z4024⟩,⟨(R u65 Z840 65),Z1765,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1161 71),(R u106 (R u105 Z2150 105) 106),Z3430⟩,⟨Z525,(R u84 Z1431 84),Z2418,Z3920⟩,⟨(R u71 Z740 71),Z1600,(R u37 Z2710 37),Z4045⟩,⟨(R u84 Z905 84),Z1852,(R u57 Z3123 57),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
