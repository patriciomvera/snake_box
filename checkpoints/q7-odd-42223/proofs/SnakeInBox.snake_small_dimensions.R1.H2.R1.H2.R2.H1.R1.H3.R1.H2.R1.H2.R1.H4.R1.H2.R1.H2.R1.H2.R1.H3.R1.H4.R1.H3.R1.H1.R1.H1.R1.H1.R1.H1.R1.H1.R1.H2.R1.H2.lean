import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12550824083) (lf 15772442787) (lf 138550679928886)) (node (lf 117110136316053) (lf 1581121) (lf 16980484325) (lf 117110136316053)) (node (lf 1318945) (lf 15101206673) (lf 16980599003) (lf 1318945)) (node (lf 1044931881714614408) (lf 68725718605909) (lf 3187075) (lf 1044931881714614408))) (node (node (lf 13490004101) (lf 4161200178) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 118209782210711) (lf 125907840344261) (lf 16040911023) (lf 118209782210711)) (node (lf 123705863938193) (lf 117112149942421) (lf 139105000063196) (lf 123705863938193)) (node (lf 59926672416805) (lf 139103322218701) (lf 2080894) (lf 59926672416805))) (node (node (lf 11678236816) (lf 102816351084699) (lf 7047274569) (lf 138552827412566)) (node (lf 972865490711134344) (lf 6979919940) (lf 1007715) (lf 972865490711134344)) (node (lf 8338730055520019054755) (lf 9076770979996205891734) (lf 9408965512754617893054) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 123710025195679) (lf 105563585773596) (lf 16040452263))) (node (node (lf 29139004497941) (lf 106115691372719) (lf 15906726059) (lf 29139004497941)) (node (lf 121506572230805) (lf 14027432133) (lf 1728691) (lf 121506572230805)) (node (lf 11745419427) (lf 1008925627905540248) (lf 3326257) (lf 11745419427)) (node (lf 12953460881) (lf 141302345474257) (lf 105565196386356) (lf 12953460881)))) (node (node (node (lf 10000343173) (lf 3557179428) (lf 59930430971941) (lf 117660227125306)) (node (lf 117110136283269) (lf 141300197744817) (lf 16980484269) (lf 117110136283269)) (node (lf 53330676293657) (lf 14430150867) (lf 17114816699) (lf 53330676293657)) (node (lf 1400875) (lf 68725987057693) (lf 1409068) (lf 1400875))) (node (node (lf 13490135177) (lf 100617327796375) (lf 6980165730) (lf 125357748158536)) (node (lf 2147688468) (lf 125907571875973) (lf 16040960209) (lf 2147688468)) (node (lf 123708011454617) (lf 990910679573217428) (lf 69827176546398) (lf 123708011454617)) (node (lf 8707655931444491223180) (lf 121510330736797) (lf 100065759117336) (lf 8707655931444491223180))) (node (node (lf 14026940553) (lf 1126004372998013082) (lf 15638257893) (lf 126459138850916)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 811059) (lf 102815008792731)) (node (lf 12148056227) (lf 119311441764553) (lf 17249067233) (lf 12148056227)) (node (lf 20401496108) (lf 140202699612375) (lf 123155772080156) (lf 20401496108))) (node (node (lf 1243039678521868309) (lf 140200686117023) (lf 9224444023324234498218) (lf 1243039678521868309)) (node (lf 990878240020267148) (lf 15906480325) (lf 17114783927) (lf 990878240020267148)) (node (lf 15503581351) (lf 14967087323) (lf 3162443) (lf 15503581351)) (node (lf 1466419) (lf 9445746397716005191888) (lf 123157382692916) (lf 1466419)))) (node (node (node (lf 11074117765) (lf 3557064724) (lf 468429893160960036) (lf 138550948364346)) (node (lf 100615582834835) (lf 140750441922720) (lf 139104127393965) (lf 100615582834835)) (node (lf 123705863954589) (lf 14430134419) (lf 68727664902236) (lf 123705863954589)) (node (lf 102816082649251) (lf 123709890978005) (lf 1572928) (lf 102816082649251))) (node (node (lf 112710479126669) (lf 1107989974220161190) (lf 9076870068535266394278) (lf 117661971955796)) (node (lf 84122774184073) (lf 1026932878649892996) (lf 15906513073) (lf 84122774184073)) (node (lf 11208532131) (lf 1761367) (lf 140204578824415) (lf 11208532131)) (node (lf 11879702699) (lf 9298167940976811278492) (lf 117657945423896) (lf 11879702699))) (node (node (lf 7674638256168252833928) (lf 69823350956091) (lf 15638241481) (lf 7674638256168252833928)) (node (lf 102815008776339) (lf 1794253) (lf 2023651) (lf 102815008776339)) (node (lf 11611185285) (lf 119311441666201) (lf 17249050817) (lf 11611185285)) (node (lf 1450159) (lf 1144036915530088606) (lf 139648446742556) (lf 1450159))) (node (node (lf 99516339626131) (lf 140200551866543) (lf 68726792429645) (lf 99516339626131)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 2056315) (lf 12819112095)) (node (lf 11879637157) (lf 14967070931) (lf 3342667) (lf 11879637157)) (node (lf 12282405043) (lf 9445746396616225063072) (lf 139650057355316) (lf 12282405043)))) (node (node (node (lf 13221798021) (lf 99517749035156) (lf 1062977070778040516) (lf 117660629778496)) (node (lf 118209782161559) (lf 1613893) (lf 16040943847) (lf 118209782161559)) (node (lf 88521223381137) (lf 50583239802900) (lf 8389492828) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 121510733455517) (lf 1835104) (lf 1053937981860438178))) (node (node (lf 918828892453707908) (lf 9076653868811560468630) (lf 9076870067985174806694) (lf 138552693194836)) (node (lf 88520954912905) (lf 15436677319) (lf 1071986469257216176) (lf 88520954912905)) (node (lf 11476983971) (lf 770135) (lf 9445881521099734106302) (lf 11476983971)) (node (lf 11745452199) (lf 1576312652513886294) (lf 94568469331996) (lf 11745452199))) (node (node (lf 14161191059) (lf 106115691405495) (lf 7449976939) (lf 14161191059)) (node (lf 981871590655615122) (lf 7315529805) (lf 2056403) (lf 981871590655615122)) (node (lf 15369281669) (lf 123709622395033) (lf 3227925) (lf 15369281669)) (node (lf 1450157) (lf 53332622934048) (lf 109962706092076) (lf 1450157))) (node (node (lf 99516339658901) (lf 7084410014100092207262) (lf 16980484331) (lf 99516339658901)) (node (lf 14966579355) (lf 14027432081) (lf 8389615675) (lf 14966579355)) (node (lf 11879620745) (lf 16846119067) (lf 3178861) (lf 11879620745)) (node (lf 12550856883) (lf 15772459235) (lf 116560447045686) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 6863008549520194945170) (lf 1053968771944571042) (lf 105565599039546)) (node (lf 99516339626117) (lf 4362584112) (lf 15906676941) (lf 99516339626117)) (node (lf 35736342732825) (lf 1008921229187940496) (lf 16980598971) (lf 35736342732825)) (node (lf 127554490237064) (lf 68725987057749) (lf 3219847) (lf 127554490237064))) (node (node (lf 10268844169) (lf 450610) (lf 1892455) (lf 139650862661696)) (node (lf 819742003801809042) (lf 112713432342661) (lf 17114718383) (lf 819742003801809042)) (node (lf 123708011454621) (lf 119311307415701) (lf 140754468831452) (lf 123708011454621)) (node (lf 130303739076749) (lf 123709890863261) (lf 85772107743256) (lf 130303739076749))) (node (node (lf 10805715085) (lf 855786745484361882) (lf 7047258185) (lf 139652339056726)) (node (lf 972865490711117960) (lf 114912455614601) (lf 1007699) (lf 972865490711117960)) (node (lf 1351717) (lf 9076798002144061472918) (lf 17249067261) (lf 1351717)) (node (lf 16040583343) (lf 140202833862871) (lf 109961632350236) (lf 16040583343))) (node (node (lf 46731190542357) (lf 106115691372703) (lf 16846282987) (lf 46731190542357)) (node (lf 121506572181645) (lf 14832771277) (lf 1126035161941164210) (lf 121506572181645)) (node (lf 12282290339) (lf 1794139) (lf 3277119) (lf 12282290339)) (node (lf 1581233) (lf 141302345474209) (lf 109963242962996) (lf 1581233)))) (node (node (node (lf 11074084997) (lf 3557179412) (lf 59930162274341) (lf 123157785346106)) (node (lf 6641530511650192507012) (lf 141300197744801) (lf 15906480301) (lf 6641530511650192507012)) (node (lf 1297089471455658008) (lf 14698586323) (lf 16846250171) (lf 1297089471455658008)) (node (lf 102816082665643) (lf 68725718556749) (lf 1474612) (lf 102816082665643))) (node (node (lf 900803498022609028) (lf 105015642742935) (lf 7382827111) (lf 126457259802696)) (node (lf 204820) (lf 125908377247941) (lf 16040960177) (lf 204820)) (node (lf 123708011454609) (lf 972894631594852500) (lf 69827176546366) (lf 123708011454609)) (node (lf 1062946280693907596) (lf 139103053717661) (lf 102264782405656) (lf 1062946280693907596))) (node (node (lf 11879587985) (lf 1126002723126591642) (lf 15638257865) (lf 138553766936676)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 679987) (lf 102814874558611)) (node (lf 15369281699) (lf 119311441764505) (lf 17249067201) (lf 15369281699)) (node (lf 11879702701) (lf 140202699579551) (lf 125354795368476) (lf 11879702701))) (node (node (lf 86321931657363) (lf 105015911309487) (lf 1941613) (lf 86321931657363)) (node (lf 990879889489035404) (lf 13758931085) (lf 16577781975) (lf 990879889489035404)) (node (lf 15503646887) (lf 14832853203) (lf 3195211) (lf 15503646887)) (node (lf 3691421747) (lf 9445746397716005191840) (lf 125356405981236) (lf 3691421747)))) (node (node (node (lf 13221601413) (lf 12148162724) (lf 486445941139210276) (lf 139650460008506)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 1957999) (lf 118207768879251)) (node (lf 106113677910169) (lf 981902380739747986) (lf 8389607532) (lf 106113677910169)) (node (lf 129204361715875) (lf 139103322218715) (lf 1638472) (lf 129204361715875))) (node (node (lf 95118293049477) (lf 1107989974220161174) (lf 8781695141208057757862) (lf 123159530176596)) (node (lf 88520954929289) (lf 1026937276964839556) (lf 17248886993) (lf 88520954929289)) (node (lf 11476967587) (lf 6308946002) (lf 140204578824383) (lf 11476967587)) (node (lf 11879702695) (lf 9298154428528259072156) (lf 125354526933016) (lf 11879702695))) (node (node (lf 10134659219) (lf 69823350956087) (lf 1908965) (lf 10134659219)) (node (lf 120407194820755) (lf 1925325) (lf 2023635) (lf 120407194820755)) (node (lf 15369347237) (lf 123709622493385) (lf 141304224555201) (lf 15369347237)) (node (lf 12953460911) (lf 1843297) (lf 100067101294636) (lf 12953460911))) (node (node (lf 117108525670547) (lf 140200551866527) (lf 68726792429613) (lf 117108525670547)) (node (lf 14966595743) (lf 1712209) (lf 8523849851) (lf 14966595743)) (node (lf 11208532105) (lf 16846151899) (lf 3277149) (lf 11208532105)) (node (lf 12550840499) (lf 6913040483) (lf 102266795671606) (lf 12550840499)))) (node (node (node (lf 9731907717) (lf 12148048020) (lf 1062977070778040484) (lf 123158187999296)) (node (lf 100615985488019) (lf 55531042054213) (lf 17114718443) (lf 100615985488019)) (node (lf 106113677893785) (lf 46734747664404) (lf 1153060609606910172) (lf 106113677893785)) (node (lf 1053944579064430763) (lf 139103053766813) (lf 1867876) (lf 1053944579064430763))) (node (node (lf 1302673) (lf 1531963) (lf 1908841) (lf 139652204838996)) (node (lf 720660063086346376) (lf 15436792007) (lf 1153052362329948336) (lf 720660063086346376)) (node (lf 12013854883) (lf 9076798002144061571270) (lf 9445881521099733975230) (lf 12013854883)) (node (lf 12819226795) (lf 1576329145255452762) (lf 98966515908636) (lf 12819226795))) (node (node (lf 10403111059) (lf 106115691405487) (lf 16040960235) (lf 10403111059)) (node (lf 981886983952629915) (lf 6241755205) (lf 2056371) (lf 981886983952629915)) (node (lf 99517413499013) (lf 1008925627905638600) (lf 3211553) (lf 99517413499013)) (node (lf 106114751766673) (lf 53332488618016) (lf 139649520484396) (lf 106114751766673))) (node (node (lf 117108525703317) (lf 9371810785588751483038) (lf 15906726061) (lf 117108525703317)) (node (lf 12819095703) (lf 15101206729) (lf 8523833403) (lf 12819095703)) (node (lf 15637815461) (lf 9224371956933029675162) (lf 3211631) (lf 15637815461)) (node (lf 12282388643) (lf 15369789603) (lf 117659958689846) (lf 12282388643))))) (node (node (node (node (lf 1335443) (lf 1482805) (lf 1876069) (lf 109963645616186)) (node (lf 117108525670533) (lf 4362584096) (lf 15906676909) (lf 117108525670533)) (node (lf 53328528777241) (lf 1728595) (lf 17114816747) (lf 53328528777241)) (node (lf 127555161342088) (lf 53332555767837) (lf 1245208) (lf 127555161342088))) (node (node (lf 110511187435657) (lf 507959) (lf 60480119693410) (lf 116561655005256)) (node (lf 963857191877664914) (lf 125908377215173) (lf 140203773485231) (lf 963857191877664914)) (node (lf 106113677861009) (lf 121510330671253) (lf 2089087) (lf 106113677861009)) (node (lf 792728653582860428) (lf 139103322218653) (lf 94568200896536) (lf 792728653582860428))) (node (node (lf 10805715081) (lf 1126004372998078634) (lf 15638257893) (lf 138553498501216)) (node (lf 1269787) (lf 8560262142083443769540) (lf 1007667) (lf 1269787)) (node (lf 55528894341157) (lf 9076798001593970114710) (lf 141304359002337) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 123710025162911) (lf 116558702215196) (lf 8781505959783715651750))) (node (node (lf 46732801155093) (lf 140200686117047) (lf 16040943787) (lf 46732801155093)) (node (lf 990879889489084564) (lf 15906513101) (lf 17114783975) (lf 990879889489084564)) (node (lf 15503515811) (lf 6376104027) (lf 3350935) (lf 15503515811)) (node (lf 1450129) (lf 141302345441489) (lf 116560312827956) (lf 1450129)))) (node (node (node (lf 13221568645) (lf 29140413874196) (lf 486445941139456068) (lf 125356808634426)) (node (lf 7822122132367603810436) (lf 106115624206496) (lf 139104127590605) (lf 7822122132367603810436)) (node (lf 88521357631641) (lf 14295916691) (lf 16846119099) (lf 88521357631641)) (node (lf 102815948431523) (lf 68725718556701) (lf 1490998) (lf 102815948431523))) (node (node (lf 112709673787525) (lf 135802505322663) (lf 131407143297191) (lf 138551887888456)) (node (lf 262169) (lf 125908377182341) (lf 17248936169) (lf 262169)) (node (lf 7084274890716363292816) (lf 990909030104334484) (lf 69827176415294) (lf 7084274890716363292816)) (node (lf 1062944631225090188) (lf 139103053652125) (lf 109961363914776) (lf 1062944631225090188))) (node (node (lf 14027071633) (lf 1564735) (lf 1908967) (lf 139653278580836)) (node (lf 120407060603027) (lf 8560262142083443753096) (lf 67076786634802) (lf 120407060603027)) (node (lf 99517413499043) (lf 123709622509769) (lf 141304358772929) (lf 99517413499043)) (node (lf 106114751783085) (lf 1008928926708973726) (lf 126454307012636) (lf 106114751783085))) (node (node (lf 99516071190675) (lf 105015911309471) (lf 68726792478821) (lf 99516071190675)) (node (lf 10805829787) (lf 15906611405) (lf 16577781943) (lf 10805829787)) (node (lf 127005875298467) (lf 16846135515) (lf 3244363) (lf 127005875298467)) (node (lf 3959857203) (lf 9445746397716005126304) (lf 126455917625396) (lf 3959857203)))) (node (node (node (lf 11074183301) (lf 12148162708) (lf 125909316706469) (lf 109964048269376)) (node (lf 100615985504407) (lf 1153027620231053472) (lf 69826438324327) (lf 100615985504407)) (node (lf 123705863954585) (lf 1744981) (lf 8389607516) (lf 123705863954585)) (node (lf 129205167055019) (lf 123709890977949) (lf 1736788) (lf 129205167055019))) (node (node (lf 112711552966797) (lf 1107986125593821334) (lf 9076843046387410583718) (lf 125358553464916)) (node (lf 119307817394327) (lf 127008023060679) (lf 1153052362330144976) (lf 119307817394327)) (node (lf 12013838499) (lf 6308946002) (lf 140204578693311) (lf 12013838499)) (node (lf 12819243183) (lf 1826911) (lf 138548666662936) (lf 12819243183))) (node (node (lf 10403094675) (lf 69823216705591) (lf 15638241481) (lf 10403094675)) (node (lf 120409073901723) (lf 1925339) (lf 2023603) (lf 120409073901723)) (node (lf 12148056197) (lf 123709622493337) (lf 17248821441) (lf 12148056197)) (node (lf 12953460909) (lf 53332690051105) (lf 102266124582956) (lf 12953460909))) (node (node (lf 117110136283283) (lf 140200551833775) (lf 13429720636300764741676) (lf 117110136283283)) (node (lf 10671579287) (lf 14027432137) (lf 8389615723) (lf 10671579287)) (node (lf 15637733541) (lf 14967070875) (lf 3211615) (lf 15637733541)) (node (lf 12148170915) (lf 7181492323) (lf 105565330604086) (lf 12148170915)))) (node (node (node (lf 10268778629) (lf 1499191) (lf 1044961022799544484) (lf 125357211287616)) (node (lf 118208171532435) (lf 1459212463857270853) (lf 16040943791) (lf 118208171532435)) (node (lf 123705863938201) (lf 50583239688212) (lf 140754468946156) (lf 123705863938201)) (node (lf 1053944579064422562) (lf 123709890928845) (lf 1884262) (lf 1053944579064422562))) (node (node (lf 1433745) (lf 549473243359494186) (lf 7047274597) (lf 123159664394326)) (node (lf 972865490711134356) (lf 1646665) (lf 1153052362061512880) (lf 972865490711134356)) (node (lf 15235080355) (lf 8191327264458147414166) (lf 9445881521099197104318) (lf 15235080355)) (node (lf 16040452267) (lf 123710025195735) (lf 100066027552796) (lf 16040452267))) (node (node (lf 7748434236364146507923) (lf 106115691405471) (lf 15906726115) (lf 7748434236364146507923)) (node (lf 981886983952621714) (lf 7315497029) (lf 1859795) (lf 981886983952621714)) (node (lf 125906229436549) (lf 1008925627905638552) (lf 3277089) (lf 125906229436549)) (node (lf 12953460909) (lf 123710025212113) (lf 100067638165556) (lf 12953460909))) (node (node (lf 99516071190661) (lf 9371810785588483047582) (lf 130307900350637) (lf 99516071190661)) (node (lf 14966579351) (lf 123709085524113) (lf 17114833147) (lf 14966579351)) (node (lf 96768164659336) (lf 1810525) (lf 3285391) (lf 96768164659336)) (node (lf 12282388627) (lf 15772475619) (lf 123157516910646) (lf 12282388627))))) (node (node (node (node (lf 10872832132) (lf 29140480991253) (lf 59930162520101) (lf 116560715481146)) (node (lf 117110136348821) (lf 4362469408) (lf 16980484301) (lf 117110136348821)) (node (lf 53330676293661) (lf 5839167571) (lf 17114816731) (lf 53330676293661)) (node (lf 127555161325704) (lf 68725987057741) (lf 1277980) (lf 127555161325704))) (node (node (lf 13490069641) (lf 105015642841255) (lf 60480119693410) (lf 117661166649416)) (node (lf 1253401) (lf 117111478853765) (lf 1144045712696983726) (lf 1253401)) (node (lf 123705863905425) (lf 990910679573217476) (lf 69826438225983) (lf 123705863905425)) (node (lf 1062946280693907620) (lf 139103053717709) (lf 98966247473176) (lf 1062946280693907620))) (node (node (lf 11879456905) (lf 1126004372998078618) (lf 128108608659657) (lf 139653010145376)) (node (lf 87421711769747) (lf 8560226109437932765320) (lf 811091) (lf 87421711769747)) (node (lf 11611185315) (lf 123709622509781) (lf 141304359002305) (lf 11611185315)) (node (lf 1450033) (lf 140202833862815) (lf 117658213859356) (lf 1450033))) (node (node (lf 46732801187861) (lf 140200686117039) (lf 15772442795) (lf 46732801187861)) (node (lf 990879889489084556) (lf 14832738501) (lf 17114783959) (lf 990879889489084556)) (node (lf 12282355879) (lf 6241869907) (lf 3227973) (lf 12282355879)) (node (lf 12953460881) (lf 123709622460577) (lf 117659824472116) (lf 12953460881)))) (node (node (node (lf 10000375941) (lf 29140413874196) (lf 486445941139456036) (lf 126456320278586)) (node (lf 7822230220957683957892) (lf 140750441922736) (lf 130307497500845) (lf 7822230220957683957892)) (node (lf 106113677910173) (lf 14698602707) (lf 2072701) (lf 106113677910173)) (node (lf 129205167038635) (lf 105180088500219139439820828) (lf 1523770) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 9076870068535266394310) (lf 139651399532616)) (node (lf 2147688468) (lf 954875284611965060) (lf 17248919729) (lf 2147688468)) (node (lf 8265006124671624773776) (lf 990910679573102740) (lf 69826371108926) (lf 8265006124671624773776)) (node (lf 1062946280693858444) (lf 8265136760400524181660) (lf 116558433779736) (lf 1062946280693858444))) (node (node (lf 14027202705) (lf 35738356244535) (lf 15638257865) (lf 139654889193596)) (node (lf 120409073885339) (lf 181426532859980) (lf 2056439) (lf 120409073885339)) (node (lf 12148121765) (lf 123709622509721) (lf 17249050849) (lf 12148121765)) (node (lf 12953460911) (lf 1144037465621479582) (lf 138548935098396) (lf 12953460911))) (node (node (lf 117108257235091) (lf 140200551866551) (lf 68726792478765) (lf 117108257235091)) (node (lf 10805829783) (lf 14832738445) (lf 16577650871) (lf 10805829783)) (node (lf 1035927981531652258) (lf 14832853147) (lf 3260747) (lf 1035927981531652258)) (node (lf 3959873587) (lf 9445746397715736690848) (lf 138550545711156) (lf 3959873587)))) (node (node (node (lf 13221666949) (lf 99517749035156) (lf 130307497435301) (lf 116561118134336)) (node (lf 118208171548823) (lf 140750441808032) (lf 201218077835366) (lf 118208171548823)) (node (lf 123708011454623) (lf 50583239802948) (lf 68727664902236) (lf 123708011454623)) (node (lf 837765199746654370) (lf 139103053766869) (lf 1753174) (lf 837765199746654370))) (node (node (lf 918820095555379332) (lf 1107989974220062870) (lf 9076870068535266164902) (lf 126458065109076)) (node (lf 119307280507017) (lf 14362935495) (lf 1153052362330144944) (lf 119307280507017)) (node (lf 15235063971) (lf 712786) (lf 9445881521099734106334) (lf 15235063971)) (node (lf 16040468655) (lf 69825498701911) (lf 139648178307096) (lf 16040468655))) (node (node (lf 12013707411) (lf 1432213954964701238) (lf 1908937) (lf 12013707411)) (node (lf 120409073868947) (lf 15705260236) (lf 2056419) (lf 120409073868947)) (node (lf 15369412773) (lf 119311307448473) (lf 3285391) (lf 15369412773)) (node (lf 11879686289) (lf 53332622934096) (lf 105564659515436) (lf 11879686289))) (node (node (lf 86321931657349) (lf 140200551833759) (lf 15906726117) (lf 86321931657349)) (node (lf 12819095707) (lf 15101206733) (lf 8389615707) (lf 12819095707)) (node (lf 11879637129) (lf 14698569883) (lf 3277151) (lf 11879637129)) (node (lf 12148170899) (lf 15504023779) (lf 109963377180726) (lf 12148170899)))) (node (node (node (lf 110511187370117) (lf 4161200178) (lf 1062975421309026468) (lf 126456722931776)) (node (lf 118209782145171) (lf 117111747322053) (lf 17114718439) (lf 118209782145171)) (node (lf 106113677893777) (lf 119311307530437) (lf 140754468946140) (lf 106113677893777)) (node (lf 1417261) (lf 123709890928797) (lf 2064508) (lf 1417261))) (node (node (lf 1433759) (lf 549473243359494170) (lf 57731273498697) (lf 125358687682646)) (node (lf 972861642219094152) (lf 57179973951556) (lf 1153051262549885104) (lf 972861642219094152)) (node (lf 15235113123) (lf 9076798002144061571222) (lf 9445881518900173848766) (lf 15235113123)) (node (lf 12819226791) (lf 140202833862875) (lf 102265050841116) (lf 12819226791))) (node (node (lf 1220629) (lf 140200686117051) (lf 16846266603) (lf 1220629)) (node (lf 1286173) (lf 7315628109) (lf 1859763) (lf 1286173)) (node (lf 8412526040113556504708) (lf 977398781112287384) (lf 3260721) (lf 8412526040113556504708)) (node (lf 11879686289) (lf 123710025212065) (lf 102266661453876) (lf 11879686289))) (node (node (lf 117108257235077) (lf 9371806279240076607646) (lf 139104127639725) (lf 117108257235077)) (node (lf 14966841503) (lf 14027399313) (lf 16980599019) (lf 14966841503)) (node (lf 127555161342116) (lf 68725987057755) (lf 3252619) (lf 127555161342116)) (node (lf 12550824099) (lf 15504007331) (lf 125356540198966) (lf 12550824099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b403e8149000d 0xc9a328c213042a 0x4cc0034653854a 0x11340b581848cab) (w 0x19660aa80068caf 0x444020465b8292 0x141c16b465d8242 0x53c109465f8a0a)) (q (w 0x198e0ec84b68cc3 0x144a332c4f90a25 0x49414b466788d6 0xb5c1c9851e8cd3) (w 0x9e2335c479090e 0xb5a336c03b007a 0x832337c3930742 0xe9c16b467183d6))) (q (q (w 0x7ac1054673872e 0x19de18783448ceb 0x100a33cc1ed0411 0x41c1424137826e) (w 0x61c02484be8cf7 0x19f60ab845303ca 0xfb233fc3f3084d 0x55c10b46818602)) (q (w 0x1a1608482848d07 0x6bc0d581330339 0x1a260f6820a8d0f 0x5fa345c1e302fd) (w 0x774149468d83b2 0x1a4609c816e8d1f 0x822349c24d043d 0xbc0284695828a)))) (q (q (q (w 0x1a660a182088d2f 0x146234dc38907b1 0x87a34ec46b06fa 0x44c14a421f83de) (w 0xe3418c469f83c6 0x1a8e09380408d43 0x1452352c1f30425 0xc2419d46a7871a)) (q (w 0xe8c1ca82d68d53 0x1ab6184833e8d57 0x14a2357c1fd000d 0x7d400346b1876a) (w 0x112421846b383ee 0x140c27146b587ee 0x1ae608383d88d6f 0x1d410a46bb870a))) (q (q (w 0xc241a046bd83ee 0x137418f841c8d7f 0x8d407d80a4863f 0x135410a46c18462) (w 0x78c25e46c38102 0x11540ab81828d8b 0x1b260f184b68d8f 0x172365c5450c35)) (q (w 0x1bc00346cd861a 0xfcc21e84108d9f 0x1b4e17d82ca8da3 0x1b561ab806f017d) (w 0x1b5e0ec81e30bad 0x1b660ea814f02f9 0x7dc36dc06d0429 0xfec367832a8dbb))))) (q (q (q (q (w 0xb8415946df89ba 0xca2370c2cb0592 0x122428e46e38616 0x1b9e0fa82128dcb) (w 0x57a374c1490425 0x57e0c381850262 0x612375c1cf0081 0x8ba376c1cf02ce)) (q (w 0x3c402046ef84c2 0x8ba379c1b50de3 0x8da37ac16303f6 0x1bbc13086f789aa) (w 0x97402046ef82ce 0x1bee0f882128df3 0x8d237ec6d7030d 0x107237fc16303f6))) (q (q (w 0x3c41474701854a 0x53c0c34703852e 0x133c123470583aa 0x1452384c2330e0f) (w 0x13e428a470b8986 0x1c3e23985128e1b 0x13f428d471189e6 0x1c560b581828e27)) (q (w 0x1c5e17482e70a35 0x1c6627482770465 0x1c6e0a781d9030d 0x1c760ec8489097d) (w 0x84a38fc4810835 0x53410c4721829a 0x1c961fb84188e47 0x102393c14b0305)))) (q (q (q (w 0x7fc00347298376 0x7440c2472b8402 0x1cbe0c681a68e5b 0x8d2398c1670081) (w 0x964119473382c6 0x61409881868e6b 0x99c13480408e6f 0xbec1ac83f08e73)) (q (w 0x1cf628082d68e77 0x1c410a473f89fe 0x1d0e26e83288e83 0x1d160b3826b045d) (w 0x1023a3c26f0465 0x3c439447498396 0x1d2e123824b0e53 0x1be23a6c3b70a59))) (q (q (w 0x9b438446f984b6 0x92a384c1f90192 0x136419f474f831a 0x1abe0fd86ae8ea3) (w 0x1d4e1e184e70a75 0x1d5613882730081 0x8ca3abc14f0d49 0x9ac122475989d2)) (q (w 0x1d762b582ce8eb7 0xd123afc18b0081 0xa9420c4761856a 0x1d960df81848ec7) (w 0x91a3adc18b0eb5 0x1043b3c0c904da 0x131428a475b8eb6 0x1b962a786e48ed3)))))) (q (q (q (q (q (w 0x14b212ac2550441 0x132c18d476b898a 0xc1c19a476d8416 0x3e41ba83ce8edf) (w 0x11e4243873c8ee3 0x83a39ec5230a3e 0x13cc289420f83da 0xaec22782b68ee7)) (q (w 0x1dde1f9840e8eeb 0x6de02581b70081 0x12fa375c1e70dd5 0xa9c164477988ae) (w 0x1fc195477b803e 0x1dfe1fc84188efb 0x744020478188ee 0x1e1608082848f07))) (q (q (w 0x10723c3c4790969 0x10723c4c159055a 0x1e2e1fb82a5088e 0x3cc3c6c04b0081) (w 0x1e460ac81828f1f 0x4943c9c1e10529 0x1541b780d88f2b 0x1e6623082d68f2f)) (q (w 0x1e6e0fc8259048d 0x1cfa3cec0650421 0x1e7e39e851d05ce 0x1e8620784c10a25) (w 0x8d23d1c44902fd 0x45435147a58132 0xba400682ae8d47 0x1e9e0c1841b083a)))) (q (q (q (w 0x103a3d4c78902b2 0x10723d5c5170982 0x19bc28d47ad8552 0x672337c4d707f2) (w 0x15ba3d7c1b90272 0x15cc2abc2cf0aae 0x15ce0b182308adf 0x12fa3d8c0b302f9)) (q (w 0x40414347b383c6 0x1ede04c82328f6b 0x3aa3dcc0670d11 0x112420d47bb80be) (w 0x1efe12682308f7b 0xc6a3e0c29b0639 0x1f023e1c411098e 0x1f1e03387c5870a))) (q (q (w 0xc5a3e4c0990681 0x40c14247cb860e 0x15b62b682ce8f9b 0x16823e7c09f0469) (w 0x55c10947d189fa 0x1f5618383188fa7 0xa1a3ebc101015d 0x21c10a47d9820e)) (q (w 0x1f760a286788fb7 0x82a3efc24d0529 0x1023f0c32d00be 0x1b020e6c1db039a) (w 0x132c18c46c182c6 0x822106c20d0fc7 0x130c18c47e583d6 0x1fa61c183188fcf))))) (q (q (q (q (w 0xcaa3f5c4d50425 0x8623f6c21709c2 0x5cc10b47ef89c2 0x13e438747f1845e) (w 0x8cc0df86f08e1f 0xd2419446f1846a 0x18410547f38612 0x1fde1d583288feb)) (q (w 0x8623fcc1eb0445 0x15c416747fb83e6 0x1ff61c485148ae3 0x1f8c10547ff89f2) (w 0x2e401547e380ce 0xa3a05cc0450012 0xc3c1e7480183aa 0x10ba401c3410686))) (q (q (w 0x612402c4e5093e 0x15fc2b348078052 0x2026279852c8acf 0x612405c22b0309) (w 0x203e0f2880d804e 0x692408c18d0281 0x662409c147031a 0xfe4253481588ca)) (q (w 0x1da4105481787ee 0x206e0f182949033 0x1452402c3f71009 0x843c8481d89e6) (w 0x207e22884188f23 0xcda410c7690411 0x130c18b4823860e 0x106a412c515062f)))) (q (q (q (w 0x20a623b882787f2 0x19c105482b88a6 0x20be03387d4905b 0x14f629f84cf0a79) (w 0xa5a29fc02300a1 0x264060483183c2 0x9d413b80409067 0x98c1308040906b)) (q (w 0x1ac624986b0906f 0x20e617382e30589 0x12fc176845b05ad 0x59c118483b897a) (w 0x8c404a8730907b 0xdf440e483f8466 0x210e049833e9083 0x14ea422c50b05ad))) (q (q (w 0x139c1e1834d0ea2 0x211e03386748ea3 0xeca424c02700a1 0x127c25e43b381be) (w 0x1aac2df484b8896 0x21360a881868d57 0x90a34bc2ff0d2d 0xd0a121c24909b6)) (q (w 0x2062124c33d09a6 0x54c210433d80ca 0x114c25f4343890a 0x214601180ba909f) (w 0x108209dc13b09c5 0x1941064853890a 0xb8c17684ba841b 0x142c0c7824490ab))))))) (q (q (q (q (q (q (w 0x264124485783f2 0x216e1be870c90b3 0x217617682ef0355 0xdb61b683690a75) (w 0x8ca42fc4db0a75 0xe2430c4ef0142 0x14fc06182ef001e 0x15f42ae48638046)) (q (w 0x160c2bd455d8abe 0x125e16784970ad6 0x1a5a2afc3830e19 0x142c122456b804a) (w 0x15f60c682448af7 0x1f8a0efc1df0e91 0x15e423a4697871a 0xb3e16785690b02))) (q (q (w 0x144223ac09f0465 0x1324207456989e6 0x16061fd81408af3 0x1662025c04b0de5) (w 0xe0c28845558aaa 0x7123a4c46b0de7 0x194344486582d2 0x13ac15a842e90cf)) (q (w 0x183c220860490d3 0x9942a582948c1f 0x386070879690d7 0x1a423cbc1bd1029) (w 0x7d439046918372 0x1b1e01486c68e43 0x1c8a40ac1ef04a9 0x7e43a2472383ea)))) (q (q (q (w 0x1dde21e87768e8b 0x203a3bdc3570ef5 0x7e43ad480f88ae 0x160e2c1875c8eb7) (w 0x15822acc57f0ab1 0x63c16b45618aca 0x15fe06b80068acb 0x10ce21984d1086d)) (q (w 0x1c1a21bc1ff0495 0x6c028470789aa 0x9bc284824480a3 0x15fc123475d83f2) (w 0xba4196457f8a1a 0x14341bd486d85da 0x6342bd82d690df 0x7560ea828c8af7))) (q (q (w 0x10401181d702f9 0x8d4118809504d6 0x51c0b1814109a2 0x12fa0ebc1f9031a) (w 0xfc2438c3010a92 0xca2439c3010a92 0xba4157487589b2 0xee243bc41d0836)) (q (w 0x124416b48798aee 0x147c29184ff0a02 0x39c03880dc90f7 0x7dc3a040dd81d6) (w 0x21f6032820a8e83 0xb5a23fc47f05ad 0xa6c3e1487f890e 0x22061f984288f87))))) (q (q (q (q (w 0x1d32441c15d0f59 0xe1418c488589f6 0x40c2e4488780c6 0x9443a648898212) (w 0xc1c443488b89f6 0xa4413181cc910f 0x111c20c488d852e 0xa8440f488f8542)) (q (w 0x224613186ea903f 0xee2449c2510a59 0x150c31143b98aea 0x1b2c31145758aa2) (w 0x151c2a986468d97 0x154e0f882148a8f 0x1c4323c083000d 0x175e43d85d6912b))) (q (q (w 0x146a44bc2f707d9 0xed429648998902 0xbc601a82f09137 0x224614b88910521) (w 0xfaa3b0c4eb0ec1 0x88c2c643eb869a 0x227e44a85c8913b 0xe3a3acc2650eb1)) (q (w 0x7d4323438f8ade 0x15be109821b03ee 0x10a21f5c3c307d5 0x13e435348a1898e) (w 0x229601780ea9147 0x2072453c24d0a79 0xe0428a48a9871a 0x22b60ee82969157)))) (q (q (q (w 0xcaa457c2530a59 0xa9420e88b189ba 0x22d617984b89167 0xac245bc1f10469) (w 0x7e439a48b9802e 0x23600a808c8e6b 0x22ee0f582530441 0x6623c1c1e50f05)) (q (w 0x32c12341398272 0x7fc2be48bd8402 0x4e60dc81388afb 0xcaa45fc2ad000d) (w 0x114c38f48c186ae 0x230e27083288e3f 0x22fa462c3f70869 0x85c3f681f703ea))) (q (q (w 0x1e7c26b8418917f 0x2a2463c4810a3a 0x7d436048c9820a 0x148c27f86728d83) (w 0x140428f48cb8a3a 0x233e0448006919b 0x47c41848d180ea 0x19cc46682d691a7)) (q (w 0x23364658479090e 0x235628083970a3d 0x1d3246bc1eb10f9 0x1df246cc3350986) (w 0x3405f48db854e 0x109246ec07f0656 0x3fc43048df898e 0x9241a0880309c2)))))) (q (q (q (q (q (w 0x238602980a29007 0x238e1a0833b01fa 0x1fb242fc85f0465 0x41434d47ed8102) (w 0x694230819c8d37 0x540c1419d835e 0xc1c3f448e58012 0x3bc079885e860f)) (q (w 0x239e2bc820890bf 0x2ea474c4c10819 0xdfc2b648eb8202 0x23b628a851305be) (w 0x23be1bf84f70a29 0xcda478c07b065d 0xe0c1ec48f38996 0x1c2c3f448f58212))) (q (q (w 0x52444a470b8706 0x11bc28947e98ade 0x9c163446f89ea 0x23e622b84bc91ef) (w 0x14f418083c70081 0x228419948fb8976 0xf0c2a4853691fb 0x23a6474851291ff)) (q (w 0xa5a402c4451009 0x54c20d49018236 0x102481c3f7090a 0xff44344905821e) (w 0x47c48248698932 0xeb42438520920b 0x24262228724920f 0x242e27e85430a3d)))) (q (q (q (w 0x243610484c90821 0x61a38ec54f0e39 0xa6c3b6490f8052 0x5ac27682308edb) (w 0x30c07780be9223 0x245604a80c09227 0x2a248bc3850fc5 0xdf429140a98206)) (q (w 0x82426285129233 0x206248dc14508e6 0x1afa40cc38900c2 0x1afe04c84ef0696) (w 0x8da48ec0910da9 0x73c41b8041012a 0x154443d423783c2 0x24860f58694923f))) (q (q (w 0x131e18d84c70819 0x11cc491c14511cd 0x13d42368512924b 0x1f9e3f38510924f) (w 0x24a60dd81bf0281 0x1b12495c50d05ad 0x1304294492d8aa2 0x1bdc117492f884a)) (q (w 0x1bde0f98246845f 0x564498c14b000d 0x1f3e0fe87ce9267 0x16ba49ac4f30ff9) (w 0x60a49bc06700c2 0x1a023c17f008e 0x34159493983f6 0x2f400480c09277))))) (q (q (q (q (w 0x7ec0b68234927b 0x2506283853a927f 0x3d40524943877e 0x147426b841e814b) (w 0x61a07ac4810f3e 0x26c1194945804e 0x251e0fe88370082 0x252613384a30a71)) (q (w 0x6621ebc2f307ad 0x1d4003494b8376 0x15842b8494d8652 0xba617482b28ac3) (w 0x1ba22b8c5030ded 0x5640c346e983ea 0x2924a7c0210def 0x5ac11a405b80b6))) (q (q (w 0x8415482c6814b 0x22864508336858f 0x15ca4a8c4dd0659 0x2c0c2457383f6) (w 0x9d4118495382fe 0xb9c158495582ce 0xb5a4abc32b0652 0x1fba4acc3a90732)) (q (w 0xaba3f7c30d0cb6 0x3ec118495b802e 0x130c199495d846a 0x23661db88d892bf) (w 0x2202476c92711d9 0x32c0744961887e 0xc4404f834492c7 0xffc0b2843092cb)))) (q (q (q (w 0x6cc1fb816e92cf 0x239400b8187083a 0x24124b4c0030012 0x24161478291039e) (w 0x6e0f0801b030d 0x7e40b3826b0461 0x11c015818292d7 0x20dc4308040808f)) (q (w 0xf401586ec90c3 0x25b4005817e92db 0x2e3768167039e 0x73e27082290689) (w 0x2312114c37d0f81 0x234c41b48c58892 0x1cc00348d3920a 0x11543bf4905810a))) (q (q (w 0x11543c8477f854a 0x25b6277805a8f23 0x25be12c81f90461 0x23160b584ed1189) (w 0x92a46fc8df066d 0x416a857f1296 0x35e06b8201000a 0x96c12581330331)) (q (w 0xfcc21f840e8aff 0x252e1c1833c881f 0x92a4b8c2a50655 0x55410b4973831e) (w 0x21da4bbc07d12eb 0xa6c208497989a2 0x24aa208c3f3087e 0x151c365443f8a16)))))))) (q (q (q (q (q (q (q (w 0x1b2e24089088a8f 0x2592434c44b10d1 0x13bc3e7490989de 0x24ae241881e8f9f) (w 0x1ef2447c3f7111d 0x13bc3e447bd87ee 0x23fe27388fe8f93 0x25224aac4e912a9)) (q (w 0x11544a749498a96 0xb1e22a82c6929f 0x35a0e7c4d5039d 0x7b43fa40d78a1a) (w 0x22ae27b88aa8feb 0x1ea242fc27710bd 0x7fc2bd47918f22 0x1b0600286c08af7))) (q (q (w 0x23ea3d4c4451205 0xe0c40e48fb8a92 0x217e274885e9207 0x22c2350c0630d41) (w 0x25963b182a506ae 0x10624bdc8b10831 0x33c437497d89ba 0x122c23d82d690df)) (q (w 0x255c00080a292ff 0xc2435488e301fa 0xffc0a3881081fb 0x11dc16b46a983fe) (w 0x6ec13d48118906 0x238e4ae82310282 0x260623883870a31 0x260e32682530bfd)))) (q (q (q (w 0x852421c3111085 0x11e428e498583ea 0x262623c82d6930f 0x14344c5c0cf048d) (w 0x263e0c581a4931b 0x10da4c8c201000d 0x78c14b44378a16 0x145e23985169327)) (q (w 0xa5c14881e70e71 0x96c0ca8244932b 0xcc0d741958a16 0x266623c8522932f) (w 0xcca4cdc1e30519 0x5141084333876e 0x110c14d84c6933b 0xed41268808898f))) (q (q (w 0x268615c8344933f 0x268e25e82e5096d 0x19924a4c4db1291 0x1f4428f49a588d6) (w 0x96c12149a7874a 0x1434395874e84b7 0x7cc10a474f819e 0x1474176851e9353)) (q (w 0x70c0d184689357 0x3dc3ad827d1252 0x1d5420084370a16 0xd401782d70df2) (w 0x634001874f03fe 0x9f60b286a88347 0x1d3c01a81a30af5 0x51c0d641a38006))))) (q (q (q (q (w 0x1d3c4bf818d0346 0x17c3f341a38006 0x10de0a28776835b 0x1dda2bdc8f30441) (w 0x55c34546a98286 0x11ac3b9474f88a6 0x1bec046855291e7 0x24a60a88996811b)) (q (w 0x1fea4cbc1430435 0xe9429149ad829e 0x26c6281851c935f 0x1c7a4d9c4ef0f6d) (w 0x1f410d49b582ae 0x1f6e0f987da936f 0x3aa4dcc30d000d 0x1dba4ddc03300ee))) (q (q (w 0x25b411749bd876e 0x15fc123496d8462 0x26de0aa89b68aff 0x1ede27781f90f6d) (w 0x8d24dfc1f10fa5 0x94414249c183f2 0x18e44ac85ce9387 0x2716152832e92b3)) (q (w 0x138a4e3c3490ca5 0x13c0c2437386e6 0x1e4402349c98092 0x22e24e5c3f71266) (w 0x22e619383290e2e 0xc9e19380170651 0xcba4e5c4491395 0x5440c0800d0012)))) (q (q (q (w 0x1e8e49987a2801b 0xd024e3c309138d 0xb5a07ec30901fa 0x16c12349cd8a0a) (w 0x273e251804080b7 0x20d429d85390796 0x274623c887e8797 0x23fa3a3c1f90e8d)) (q (w 0x123c21049d3893e 0xaac16b448f8556 0xc3e187837a93ab 0x25621bdc9d50839) (w 0x138a4ebc3150ce6 0x11241fb87890d5e 0x5ac4a986ae93b3 0x10e43ba843092a7))) (q (q (w 0x1dd622c84968873 0x2fc025801502f9 0x1e424edc01d127a 0x12c05d47918892) (w 0x8bc11a895311ca 0x30a4eec01d02d6 0x4ba012c0250232 0x58c393412f807a)) (q (w 0x277e41a883e8e4f 0x12da0b6c16d0869 0x4642b5404f809e 0x23c61d588f08ad7) (w 0x1024f0c7830cad 0xa8420e49e38232 0x279e126828493cb 0x1cd2331c44d0cc5)))))) (q (q (q (q (q (w 0x44c02049e98132 0x5ac11b49eb824a 0x1df6156877c93db 0x8d24f7c16b045d) (w 0x27c60b589dd0d5e 0x10724f9c2f3057d 0x1e4435749f5802e 0x1a3c8c4df02d6)) (q (w 0x237604c834b11ba 0x27de003844d13b9 0x1abc399c733000d 0x27e636a80bf00fe) (w 0xffc0b649fb8052 0x85c0aa895682db 0x1743b8890893fb 0x1bc23b8c311013e))) (q (q (w 0x1dc00349ff8232 0x27fa501c06b1403 0x125c2944a05816a 0x257405b89e0892f) (w 0x10d426f8235016f 0x281e0b584ed089a 0x1ef2504c6bb0b9d 0x1b2c24082af0032)) (q (w 0x24fe276893e9417 0x282a506c3cf0689 0x240c2e74a0b85ce 0x165a508c917141f) (w 0x11344a94a139046 0x8d41268283038e 0x5ac276809913de 0xa0c0f487be942b)))) (q (q (q (w 0x6140a181c70412 0x13b4014844f0e2a 0x2dc4e047bf82d6 0x285e276816b03f2) (w 0x124c11884df0871 0x13b43a68529049a 0x163a21cc3b702d6 0x28662cb874d9116)) (q (w 0x2643e7893f13ed 0x281a4fbc16b09da 0x28543df8a1b856e 0x27dc44585e6942b) (w 0x28542f88a170bbe 0x1dc00e88ea942b 0x24fc1268007050a 0x5ac04c87cf13de))) (q (q (w 0x28542f487bf1436 0x18cc3dc860a91d7 0x286c04c834b1382 0x17a447585c90f7e) (w 0x17260b584ed142a 0x285c30184fb0871 0x186c31189f70c32 0x257c21c45c98b92)) (q (w 0x186430dc3b70873 0x20be1c2882e8c67 0x23ae036807d000d 0xa140838a0f0b89) (w 0x27de0ad800692bf 0x7c40b580b7116d 0x148205bc4ed0b92 0x24d431c45c98902))))) (q (q (q (q (w 0xe142e748b78b8a 0x2ec00e8006941f 0x28143b88163142b 0x281604c84ef046a) (w 0x28561ec81011429 0x8ba449c4fb1125 0x434020816713ce 0x7405d81010232)) (q (w 0x7f40fd8a17800e 0xd6c04c82b9140a 0x13bc3994a1b862a 0x1cce03580771272) (w 0xc541ad80991436 0x17b448b85cc9273 0x178c48b85c28b9b 0x1e163c280ba9437))) (q (q (w 0xae43b88007003a 0x8d40b1824d016e 0xd6c04c84ef0466 0x9443c24a1d862a) (w 0xe1400385bf003a 0x7e41a283b5142a 0x287427081fd03f6 0xd6c04c84ef0572)) (q (w 0x287605b8939062a 0xc14261889b0689 0x16fc28185c8943f 0xa6c2dd85cb0d12) (w 0xc6418d837d070a 0xc6e15c8a1b143e 0x2642778233049a 0x24e450e805f06b6)))) (q (q (q (w 0x16fa2e4c315016e 0xc6c12885df122e 0x287402f85c903f2 0x26427780b71272) (w 0x8ba18dc31506b6 0x115c0c145c98e62 0x286e40780409273 0xc6e18d83511425)) (q (w 0x2842504c8091411 0x202405d85ef1406 0x10412681630046 0x1d143db89c104da) (w 0x16fa50ec09909de 0x28241288611126a 0xf62399c0990e66 0x4044ff8809141e))) (q (q (w 0x7e43db8a1d049a 0x1dc21ecc09909de 0x285c2e7477183fa 0x1dc450a8383070a) (w 0x2dc15c83d90e66 0x13bc04c86ff0636 0x28121ecc31506b6 0x1c126895f00ee)) (q (w 0xd1448484e10466 0x26437f83d9076a 0x2dc15c835b09de 0x278a1ecc31b062a) (w 0x1dc605d8733821a 0x26f44afc9030c81 0xc6e18d83d906a2 0x28140fc88930c0d))))))) (q (q (q (q (q (q (w 0x13bc1a586ff1406 0x8c08c80ba87b3 0x1d1438480409127 0x181430782c093c7) (w 0x14b419684fb0532 0x1bd437f824d09a6 0x2362307c01d000e 0x270c2e48609049a)) (q (w 0x183c05d8101021a 0x1822307c07b1126 0x93429684fb11b2 0x7f436680c70b92) (w 0xeac44989e30c1e 0xc6c1ec835b00f6 0x1eda307c0b70572 0x270c1428607049a))) (q (q (w 0x23661a585c5020e 0x82a4f1c3390b2d 0x110447e476b8ed6 0x2826128858e93ff) (w 0x23644f14a0f8cf6 0x2812307c31b0c1e 0xd1437f84e11406 0xae42cb8a0389de)) (q (w 0x183c1db83b5016e 0xedc46c8596940b 0xc6c3078a05142b 0x28161ab85948c1f) (w 0x165a307c31b0c1e 0x26450bc9e3076e 0xf62307c60f143b 0xf6646c8a03076a)))) (q (q (q (w 0x93444987090b91 0xf544e182850c12 0x2854320807b103a 0xf641ad89e3076e) (w 0x183c18d80b70572 0x2de18d8a05143a 0xc6e00e80770ee1 0x57c17f84810971)) (q (w 0x1c243c180410ad6 0x18843a284570636 0x14bc40486030926 0x16421eac029110a) (w 0x1ba447540b7816e 0x190205bc0b70aa6 0x1ac00343d9903a 0x10ae293842a8ad7))) (q (q (w 0x5f2307c783129d 0x2dc2cc47098f06 0x3c4097827a816f 0x51c0ef817c825f) (w 0x1d1622088a084f7 0xf6a05bc0b70b41 0x11444b242f385e6 0xeac43a85208ee3)) (q (w 0x2f402286f0910b 0x23662778099017e 0xb124b2c01f0d5d 0x1ada4e1c2a508a2) (w 0xc244e08007027a 0x4f60fc84ef0132 0x236405f89650571 0x1ade27780991006))))) (q (q (q (q (w 0x18da4b2c3850fa9 0x122444245cd8b9a 0x264401488580f6 0x56404880069007) (w 0x46439b81870182 0x1d9c02087830046 0x114c0fc896b0a06 0x2dc15c88031432)) (q (w 0x280e1db89fe9383 0x270431f86490c52 0x270605b82b91006 0x2816048806b017d) (w 0x1c03b89130c1d 0xa450284550e4e 0x1adc37f8a008c1f 0x183c2cd4a018132))) (q (q (w 0x285a307c0b71382 0x270605b82b91006 0x23c20a805909c5 0x1344a78187059a) (w 0x140c3db86f10096 0xa404c80c103f2 0x1e3c4a7408f88aa 0x13843578167067e)) (q (w 0x2640608233045e 0x1b5409e44158052 0x4bc025808f129e 0xa404c80c1082a) (w 0xc2436a88dc811f 0x245c31a412f8132 0x23c2e5812f0bd6 0x2dc04c86b70dfe)))) (q (q (q (w 0x134378413d8052 0x1c35780910182 0x1c9c16582c90552 0xaec2cd802908aa) (w 0x2dc30789c1027a 0x10561db88fc827b 0x9403b84570dc1 0x25ac28187670082)) (q (w 0x183e014840503f2 0x222c307876f0c0d 0x183e15d8597076e 0x11ac47882990825) (w 0x50c0af84690876 0x238c02581bb0386 0x59c4b5883f05ae 0x104270830b000e))) (q (q (w 0x21d43a182a7053e 0x9448980c30652 0x1ec1d588f1110a 0x2dc5028a010c1e) (w 0x2704014813d080a 0xfcc21e8428804b 0x1bfc09785cd02bf 0x2644e08029027a)) (q (w 0x1cdc0034025804a 0x10f420a8596825f 0x9609e80250b3a 0x1fda09ec3b70671) (w 0x13bc2cb41bb80f6 0xb22012c025027a 0xb2601482a508aa 0x4ba209c527084d)))))) (q (q (q (q (q (w 0xa422b87830ef6 0x1adc0358a00825f 0x17ac48b85ca882b 0x276c00344278c6a) (w 0x2643e789ef0dfe 0x165a2e6c16b09da 0x2dc01285cd0c36 0x2dc2e68438804b)) (q (w 0x10e62e68597076e 0x183e22489330e29 0x2dc047815f0c39 0x200c20a82b909de) (w 0x187c05b84ef0d6e 0x185c18281ba811f 0xf520ddc76f066a 0x46408685c9049a))) (q (q (w 0x27fc30a80290182 0xedc0dd410d876e 0xcd603f80068377 0x25409743d58daa) (w 0x185c4fd861b8122 0xedc4ff8615105e 0x1bd4078812e8dc3 0xa406086d5000e)) (q (w 0x20bc30b88db0c36 0x6ec2e086e109a6 0x18641db89ff0c2a 0x2dc30f808f0576) (w 0x1734319408f8bc2 0x2dc012808f0377 0x23e50888b6804b 0x23c2dd89350bdd)))) (q (q (q (w 0x1bfc15c802907aa 0x26435b8803082a 0x18c2047c0b709de 0x1bc21eac13d12be) (w 0x2f4449801d0d5e 0x28622e6c07b017e 0x46430dc04112d6 0x173404a807b0186)) (q (w 0x18cc011861a8c67 0x2dc1ea85cd012a 0xf522e6c025011e 0xf621eac025011e) (w 0xca41be89e3076e 0x173426983d500f6 0xf56012808f016e 0x4f432089350b8d))) (q (q (w 0x10e4012808f07aa 0x13bc20a408f816e 0x240c097861687ab 0x27fc04880950c2a) (w 0xaec30c83b7021a 0x43630f80b707aa 0x188408689350b81 0x2dc012808f0376)) (q (w 0x1bc19a40258b32 0x1b404880be811f 0x7c432d8212821b 0x2de05b8025021a) (w 0x1b6c00e86e9000d 0x9605b802503e2 0x19e205bc9b912ad 0x942d0410d8286))))) (q (q (q (q (w 0x4be208864c804b 0x6ee4ab80190655 0xf5612982510be5 0x862158c0130561) (w 0x53439743d982b6 0x32c4b982d68823 0x25c12444158402 0x36607b80d88873)) (q (w 0x2752154c2a90841 0x36412545c1872e 0x274429040d9848a 0x185e3a0865a8b9b) (w 0x263a012c0250b19 0x94c11241cb8396 0x9445d85908c37 0x9630d80248c3f))) (q (q (w 0x1ba436e89b7000d 0x9435bc5e10c67 0x10f433f40258c3e 0x19fe481859e8c3f) (w 0x248a36ac2530509 0x55c4fe46db8886 0x1fe42c646e1842e 0x1c5635e865a8deb)) (q (w 0x1cbe04087278436 0x1d060fb806d042d 0x6023a1c1430fc9 0x85a3b3c14702ca) (w 0x942d0477b89be 0x1e3e03f86de804b 0x1b2a3fbc4910a41 0x147a401c8991416)))) (q (q (q (w 0x15432d483f8a06 0x942c248858426 0x2be03180ae9117 0x85245bc1f10cc1) (w 0x16fc0f887e98fd2 0x42405648dd87aa 0x1c22445c88b11c7 0x227c10a470992ba)) (q (w 0x166244fc1f10dd2 0x22144d4488b9116 0x6f434348858ae2 0x1a1e42e82ef10aa) (w 0xcfa42ac4710a21 0x12fa42ec311013e 0xa0444548f1890a 0x4c157488b8a4a))) (q (q (w 0xabe32385ce8027 0x10aa323c8890509 0x1c7a215c9ff0882 0x1b4a444c4810cde) (w 0x1bfc47546d388ae 0xd3c277809911b2 0x19bc20c48eb83e2 0x19be2a784530902)) (q (w 0x30247ec0230185 0x153c4444913812e 0x248e15d86d29113 0xaea4afc6dd0cb5) (w 0xa436980bf0132 0x251402040bf86b2 0x172369c4570f06 0xaca04dc09b018e))))))))) (q (q (q (q (q (q (q (q (w 0x208c32040c78e2e 0x10564228414928b 0x211621f898b05ad 0x90c0c5865d01cd) (w 0x173c03882ae81cf 0x258c01a8414855f 0x258e0ad87fa882b 0xb5a4b9c3a5107d)) (q (w 0x14724c5c4790726 0x1e62335c5030cd6 0x147c28e89ab06de 0x140c0f98571048a) (w 0x17621b7c24d07aa 0x1174201447f88fe 0x15c624489b088bb 0x21523ccc4ef0f49))) (q (q (w 0x40c05747a58716 0x21560508040815f 0xe4c2dc885705ad 0x1a4c7c3a50742) (w 0x26ee45e857d1376 0x5b2158c2eb0561 0x13a43a3416d89da 0x2176277885c8e8f)) (q (w 0x236a428c12510a1 0x7f404d48db86ae 0x26562a589948137 0x25a24e0c4ed13d9) (w 0x11244f8496982b2 0xf2e27483ca8893 0x19aa4ecc4ed13b1 0x13bc4f4466b8a9e)))) (q (q (q (w 0x27a62a888c693c7 0x11224efc4e913bd 0x13b44ee444989da 0x27b64fa887693bb) (w 0x2212452c65d1149 0x54003488583e6 0x29627680a493e3 0x8e246ec25111b9)) (q (w 0x284a4fdc4ed02d6 0x161444588eb91d6 0x1f40ae821693fb 0xa400e89569403) (w 0x7e442b884492af 0x215e24489ae908b 0x248a502c4130edd 0xd6401487b71222))) (q (q (w 0x282e00c80069247 0x104011880b0181 0x9b413587830d46 0x1c043c788b28d47) (w 0xbc23c7c2a508aa 0x2532178c2f70916 0xfd4212480b864e 0x120c20c43f588b2)) (q (w 0x11bc16f838e884b 0x1dd24a6c773103a 0x1dcc40e82df06ca 0x284624184208eeb) (w 0x92a50ac1430421 0xa7c16b4a1988c2 0x287e0f889b2943b 0x18aa0a6c14d13ed))))) (q (q (q (q (w 0x7e421e84431222 0x125a4fbc8810c57 0xf4c4fb85830772 0x1e941c0882309e6) (w 0x9342798927103a 0xee43db89448773 0x9442c2858f049a 0xfcc20989fe8773)) (q (w 0x1edc48886310c6e 0x181c312862b03f2 0x94412683b90b5e 0x19221dcc2530b1a) (w 0x1edc488863f0856 0x17fc0fc85b3049a 0x9441dc86290c1a 0x32c07343b984a6))) (q (q (w 0xd417882a3000e 0x22a42d188450346 0x16ac12687110b4a 0x16d412985a904a2) (w 0xa438d40e78b5e 0x125e0fc89228827 0x1696128858f049a 0xbc407582a30ad5)) (q (w 0x142c28682d7006a 0x16f408e81a31376 0x180438885d31152 0x94c12685a507aa) (w 0x181c24b85f8823b 0x94c128824d023a 0x1832073c3b901ce 0x39c2d985ff092e)))) (q (q (q (w 0x94c128824d0772 0x39c42085b481cf 0x1edc320411d9116 0x2074316829b0f96) (w 0x222c073837d049a 0x9340fc8923023a 0x184208ec11d1116 0xdf4128811d103a)) (q (w 0x192a08ec88b01ce 0x39c1be811d103a 0x2074300411d9116 0x39c1be8253023a) (w 0x2104073411d9116 0x39e08e86391116 0x944445866b0b55 0xed43b7411d81ce))) (q (q (w 0xee6442858e85e3 0x179c2f683f31409 0x7e412687b71222 0x17622b5c24d0c56) (w 0x1db410881450dca 0x140c445856b00ce 0x26344cc887e8ad7 0x16ec2a783a5135e)) (q (w 0x11ac4d785c28b4b 0x26342dc45b38536 0x2664291848910fe 0x24342d985788b73) (w 0x263c2dc45798412 0x222c2a78579028a 0x15ac2d2862b03f2 0x248c0fc824d1116)))))) (q (q (q (q (q (w 0x944073811d0772 0xee60fc888b049a 0x9343db88230c7d 0x9442c7811d0772) (w 0x115c38e85d2823b 0x17dc17d8211028a 0x16f21dcc0670eda 0xdbc2ee83b912e6)) (q (w 0x4744c183d50a9e 0x39c129888b0a4a 0x22a42f740e78b2a 0x115c351411d93fa) (w 0x22a431683591246 0x7e408e80670eda 0x4743dc858e86df 0x22a4325411d86de))) (q (q (w 0x4762c2888b023a 0xa140e4855d0215 0x167c388836f8506 0x474073888b07a6) (w 0x274425d411d8b36 0xe4c1da852f0926 0x71c080873b07de 0xd642a78283050a)) (q (w 0x23ac2c543b985f6 0x170c42b85d88a5f 0xee42c9455d8a9e 0x16222b5c0670eda) (w 0x161a2bcc90d028a 0xa6c2a7857910ae 0x1efc05f45798886 0x514108805f0b26)))) (q (q (q (w 0x2fc1dc855c817f 0x222c297856b0af2 0x166c2c2811d01ce 0x4761be886e817f) (w 0x89205fc0bf0b19 0x104a05fc0bf01ce 0x2fc2ca40e788ae 0xee61508a10817f)) (q (w 0x165c2c9842b0b39 0x7e43db84971222 0x94c126858d0b1e 0x104e445858504a2) (w 0x11bc08585830ab5 0x20741c0838b050a 0x104c44583d31152 0x22a41b7410b8b3e))) (q (q (w 0x42c209888b07a6 0x1144463410b8b3e 0x12043cf866e86df 0x42c05f888b0a9e) (w 0x4e17580128217 0x1d7a175c54f10f5 0x2862209c18b114a 0x5840a0442b8a16)) (q (w 0x14be0a78218892f 0x222a175c3a505d5 0x40c056455b8cd6 0x15ae03280aa8abb) (w 0x17c2a945798b16 0x237411280ab0b1a 0x18322c1c55b015e 0x17540a181451112))))) (q (q (q (q (w 0x16fc2ef82eb0f3a 0xbac433858a85d7 0x222c2ad85830aba 0x156e3ab858885d7) (w 0x2ac2cd805f0d05 0x156e2ad81f30e22 0xabc0a487eb0ae5 0x2bc2ad86010aa6)) (q (w 0x15e4129824d05d6 0x160e175859e8ab7 0x162432d8413034d 0x1a0c2cd4413838e) (w 0x32c0f984130e22 0x161c02f80e50192 0x1dcc1be846b0156 0x404141888b103a))) (q (q (w 0x167c2ad82850206 0xbae504857905d6 0x106a0e4c5610391 0x166c22981570ef6) (w 0x2ac02f81c90e22 0xe041c5846b08b2 0x13cc40e87730a56 0x160c2bc82eb0506)) (q (w 0x13d416e855685d7 0x22ac28a8519104a 0x95e12b85630703 0xe2e35384c30d41) (w 0xc4c3cb813f09c5 0x263445e8539048a 0xc43dd413f8a12 0xb5c1d180410156)))) (q (q (q (w 0xf0c2a081bd08ca 0x91c12280c909ce 0x161c2d08597131a 0x7cc12682eb0b32) (w 0x2b408481030202 0x14242d041039046 0x40e17581030213 0xf620dec3b511e9)) (q (w 0x1e0c42443138106 0x104e081858e87b3 0x104c127855f0bf9 0x14e41e389ce88b3) (w 0x95a232c5490a76 0x182c12bc38305d6 0x15243a98a128a83 0x14541c185988ab7))) (q (q (w 0x104c2ad856189f2 0xbac2d04413849a 0x2682209c4130ab7 0xf0c26784d90ea2) (w 0x19741d186808ac7 0xfb4251865c8af3 0xbdc1d185838a7a 0x15242d9c3c30b4b)) (q (w 0x1dbc1da85a48b73 0x1a9c2df85b90c12 0x174e2a484f10cbe 0x9342e9824f0b19) (w 0x16fa2e9c4130206 0x175632f85b90716 0x85c028805f0fad 0x136c0038659005a))))))) (q (q (q (q (q (q (w 0x15cc3c182d70602 0x2842828507099e 0x127c2b18855013e 0x15241e1853d0946) (w 0x14c43c188fa805b 0x115c43840a1878e 0x217c09681b706be 0x14f42c183ed07d2)) (q (w 0xbdc16b412d8a92 0xdf423580a1025a 0x29c4aa85150a26 0x141c27883150502) (w 0xb4050c4db0a0a 0xb62e98413049a 0x116410e81030a81 0x156c0168561005a))) (q (q (w 0x21cc1ec835e805b 0x252c2fe41038062 0x47416b412d8bba 0x1694269849b0702) (w 0x16ec29d853d0aee 0x1dbc1c583b50776 0x14242a487530bce 0x93c46b88ab0bbe)) (q (w 0xf4c016824d05d6 0x235c2c5411d8b1a 0x476016811d025a 0x14ec096c2f10bcd) (w 0x13a412685490ea6 0x16ea0dbc02d023a 0x4b42d242f19146 0x141416b85490b72)))) (q (q (q (w 0x14242ef82f10a0e 0x15ac016824d036e 0x47410e8256825b 0x157c016812d0bd2) (w 0xb6016812d0bd2 0xb408ec94b0b31 0x157c2ef402d825a 0xb6016855a825b)) (q (w 0x6de27e85090c21 0x26ac28e898b1215 0x6dc2a487530c82 0xbc624d82d684af) (w 0x14ec29c89ab0792 0x238c2cc435f8a86 0x93401682570703 0xb6016859e84af))) (q (q (w 0xbc21afc4e706bd 0x241c485853906da 0xc4c003436d8a86 0xbac3e8835e8627) (w 0x1c4a1afc02d049a 0x250c16b84870742 0x1aec31e438b8a86 0x126c1b685c70716)) (q (w 0x150c29d8539076a 0x17ec17584e90fa2 0x93c126802d06be 0xe8c081402d84ae) (w 0x14e44a1849b05ae 0x152401d81210602 0x13a4198831508ca 0xb6411802c8207))))) (q (q (q (q (w 0x95e4d589890a39 0x18021afc6750c01 0x1234392436d91ae 0xb42ad438b8e2e) (w 0x17f21ddc225005b 0x139c3a9853b037a 0x104e2a485fc837b 0x18042fd8685037a)) (q (w 0xbc20dec02d0776 0x197434083950af2 0x12361d1889688b3 0x13f629b849b05ae) (w 0x16f41e184590a6d 0x17f222cc5fb09ce 0xeec3aa84590d0a 0x1a1222cc271005a))) (q (q (w 0x15241c04531805a 0xb5a0dec1bd08b2 0x126c24686ab061e 0x139c1e185370b7e) (w 0x3dc3368040861f 0x23fc18787530386 0x182c14281010a92 0xb414086090a62)) (q (w 0xe063428644861f 0x12320dec1bd061d 0xf0c14281010a92 0x1a1430485bf0c16) (w 0xb40de85090cbe 0x1d4c10f85fa837b 0xb4110430f805a 0x19dc16b41ef83de)))) (q (q (q (w 0x274c24d848d0572 0x3ec28a837d07d6 0x14dc0e182790cba 0x17ec2de84e70786) (w 0x8ec140830f03de 0x6f2110c1bd09f2 0x16cc16b423b83de 0x141c11d85fb0b7a)) (q (w 0x12ea11dc2210a0a 0x11ac24682f70096 0x7bc2de82d70a26 0x141411d85330a6a) (w 0x6f427c82210a0e 0x7bc10f85fc83df 0x6f60de802d0d0a 0x1d4c4a185b91399))) (q (q (w 0x6f42cf41ef89ce 0x1a141dd8412837b 0x6f641181bd005a 0xc61d1803101b9) (w 0x22f409f818d0625 0x7c427485090eba 0x48401882d681bb 0x28429c84650936)) (q (w 0xc541e183c701ba 0xbc2018c4e91286 0x250c018853d0b4a 0x1b0444a403189d2) (w 0x28627483c30aa6 0xe5427e84f10a29 0x20d432e868106fa 0xc4050827509d2)))))) (q (q (q (q (q (w 0x227c2c38549014e 0x173a018c1bd0a62 0x6f40f880310fd2 0x286032876c8063) (w 0x175206ec3bb0b19 0xf2c43e850903da 0xdf43408549106a 0xb4142833d0202)) (q (w 0x208c2cb83c30a92 0x37606e80310b16 0x374298811d0bd1 0xdb42f740dd8062) (w 0x40c0f78640823b 0x7b40db861104de 0x474053887d0a92 0x3742e783810bde))) (q (q (w 0x161a018c02d0062 0xbac0188545134e 0xbac3e8825681bb 0xbac3e8851f0736) (w 0x37432380310a86 0x7b42f9402d805a 0x2bc016403183d6 0x2be17f8778805b)) (q (w 0x3762ec849108fd 0x156a081c7570bb5 0x10c072402d805a 0x514207411d81d2) (w 0x52c0bf413f88e6 0x6f6171883a836f 0x19d20f7c9d50849 0x7f423a422180c2)))) (q (q (q (w 0x9e623e88268477 0x162a171c02d0b29 0xbc62c682eb8ff2 0x92187c1f10461) (w 0x61a189c12713d6 0x183219ec15708a6 0x11cc28c43818da2 0xe8e0f88974872b)) (q (w 0x23c21ddc7150df5 0x58c13d43cb88a6 0x103e03a87fa87d7 0x285203ac0750cb5) (w 0x1d603a85e100be 0x107a209c0631191 0x7dc10c441f92a2 0xfd41674425800e))) (q (q (w 0xfd6289851505be 0x13cc40487750a55 0x12f2232c25108b3 0x194338447585fe) (w 0x50c0a286fc88fb 0x12362a3851e88ff 0x1e3c22a87891261 0x14c6018820889fb)) (q (w 0xa5c14781250df1 0xc4404983408a67 0x11344a989108127 0x6e0ac801a8683) (w 0x27e2154c4550551 0xa41a584ef0132 0x101c1b384cc8a6b 0xd9e28982df071e))))) (q (q (q (q (w 0x13e40f6870d124e 0x60a266c1ed10fa 0x1472227c029089e 0x11cc47445418aa2) (w 0x55402a86548a8b 0x1e6c12286a50aa6 0x86a02ac25903e2 0x1ba400381550112)) (q (w 0x7cc3e9455b8d7a 0x1c84467821a8ac3 0x261a0a6c6bd029a 0x15fa2b1c2d709fe) (w 0x1a9412e80e10856 0x27b2070c1f31352 0x15ce10d821309be 0x144228bc38d0a2d))) (q (q (w 0x14622bbc4f706fe 0x154429145798706 0xc241a583288b07 0x6de0b181b68b4b) (w 0x277a2d9c01d0ded 0x13a43ca89eb1292 0x16e60f1854b10d6 0xa4414b81e70df1)) (q (w 0xa440ed86f88b7b 0xd4441941db852e 0xb261ab82c88ba7 0x2d64f580b50ddd) (w 0x147a085c02d0215 0x78c42745d58aa2 0x1116222859c8bb3 0xae22f4c6570b39)))) (q (q (q (w 0x108c25342b98846 0xaee21182ba894f 0x16721fbc3f70b39 0x108c20143fd87fa) (w 0x4de21181368807 0x167224fc49f0b39 0x10d42ce442f885e 0x10c6218859c886b)) (q (w 0x5ba219c4330b39 0x108c348416f8846 0x112e225859c8bdb 0x1672223c4470b39) (w 0x11342ce44ed89da 0x13ae275859c889b 0x1672272c4e50b39 0xffc2ce416b82d6))) (q (q (w 0x126624c859c87ff 0x1672250c4a10b39 0x5942ce42b5856a 0x10b6216859c82cb) (w 0x16720b4c1690b39 0x212c2ce45fd8f16 0x182e432859c8c13 0x1672306c88f0b39)) (q (w 0x1b2c2ce462b900a 0x18f63de859c8c6f 0x1672322c8690b39 0x9f42ce46478f52) (w 0x19263b0859c84fb 0x167232ac9cb0b39 0x11242ce46578f46 0x19664ee859c8893)))))))) (q (q (q (q (q (q (q (w 0x16720b6c16d0b39 0x27bc2ce465d93b2 0x19ae4f0859c8cbf 0x1672331c6630b39) (w 0x1e442ce466d92a6 0x19c635a859c8cdf 0x167233bc9c10b39 0x183c2ce4681927e)) (q (w 0x1a46503859c8c1f 0x1672350c8030b39 0x23142ce46a38ece 0x1aae488859c8d4f) (w 0x1172052c0a50b39 0x259c2ce44238846 0x1ad64fd859c88bb 0x16721c5c38b0b39))) (q (q (w 0x113c2ce43418682 0x13b40b58434889f 0xbfc47b4435889a 0xd3c506459d88ae) (w 0x1af627787c90132 0xcea360c0611191 0xe2428c46cb8692 0xc2427584e28dcb)) (q (w 0x8e627682388def 0x140c681a301b1 0x3660f0853e800b 0x6360ff8191092d) (w 0x76c29981130399 0x6cc077878c83b7 0x25402041b38522 0x1bf60b5844e892f)))) (q (q (q (w 0x1bac389c095045d 0x9942dc42898512 0x1c5641b82948b73 0x1c5e1a08023106d) (w 0x2244147826113d5 0x1be4123471d83c6 0x3ec07782928e43 0x19ca051c0a301df)) (q (w 0xae435f40fb930e 0x27ac06045358a6a 0x13f61ab84fc8ce7 0x78c23c8499096d) (w 0x195a392c44d0aa2 0x195e0b5865d061a 0x196a2eac5010ba9 0x197610a821b03ee))) (q (q (w 0x14da39dc44d0865 0x7c45004751893e 0x1d56240863c8ea7 0x85a3abc1130dd5) (w 0xfdc271475d8646 0x22cc18f832c8ebf 0xfec003431f854a 0xc24037832a8ec3)) (q (w 0x52c0ac82bb000e 0xb26152878f0592 0x78c40788370681 0x10f43d0476782d6) (w 0x2923b6c473028a 0x1fc405d476f83e2 0x1bbc42889eb106e 0x78c299477583e2))))) (q (q (q (q (w 0xa3c09287388a67 0x49447e4739932a 0x1dee22a87ac8ef3 0x85a227c165089d) (w 0x114418f478b91a2 0x594226868a863f 0x1144380468b8292 0x1e361c687e68e03)) (q (w 0x1e323c7c4ed12dd 0x133433c478d88d6 0x1e4622b890e899b 0x3923cdc0910e8d) (w 0x672072c11d0e96 0x1c5c2f4411d8086 0x59c3d886ee833b 0x152c39c471793d6))) (q (q (w 0x1d2e04489628e73 0x1e7615283570dbd 0x1e7e2cc88e30b21 0x16443cf888b0b6d) (w 0x78c4034025804a 0x1e8622988c68f3f 0x14ca164c3570591 0x153c01245338aa2)) (q (w 0x12643c340258a86 0xd4e1a985988f0f 0x1662091c1230b31 0x153c2cc454d8a9a) (w 0xd561aa85988a9f 0x16621d2c3a50b31 0xe7c2cc41218242 0x15262a48598873f)))) (q (q (q (w 0x16621d0c3a10b31 0xbdc2cc439d873a 0xf0e1e1859885ef 0x16621dfc3bf0b31) (w 0xf1c2cc43c18782 0xf161e28598878f 0x16621eec3dd0b31 0xbec2cc43df87be)) (q (w 0xbf617e859885f7 0x16621f2c3e50b31 0xf9c2cc43018602 0xf861f0859887cf) (w 0x16621acc3590b31 0xd3c2cc434d869a 0xd1e1a38598869f 0x1662094c1290b31))) (q (q (w 0xf8c2cc43918722 0xe4e1c9859887c7 0x16621dec3bd0b31 0x4542cc4117822e) (w 0x4460888598822b 0x1662095c12b0b31 0xfc42cc4127824e 0xfa61f4859887e3)) (q (w 0x16621f6c3ed0b31 0xf4c1e643ef87de 0xf3e1e983ce879b 0xd82181c3d30605) (w 0xf4c1d7436187a6 0xec61e983b0875f 0xd6a1aec3d306b9 0x1544012435b87a6)))))) (q (q (q (q (q (w 0xd0e2298342804b 0x362189c03d0625 0x115c3cf40d9824a 0xf6601d83d887a7) (w 0xfc20f7c2d103dd 0x12fa2ccc3590252 0xfdc3b1479f85f6 0x55c41447a3888e)) (q (w 0x191450e82c48f4b 0xbec1a983bd056a 0x19160ab8740877b 0x1d0615a834d0589) (w 0xbf617e812b07dd 0x138a3d4c1e3051d 0xdca1bbc37706f2 0x37c045437186e2))) (q (q (w 0x114c24084188117 0x13fc28089d509ae 0xde626b871e86e7 0x160a27fc12b106d) (w 0x120426b841905ce 0x5ac33842e788a6 0x5ac3e782b68b07 0xb9c39f46718d4e)) (q (w 0x19e4085860685cf 0xde40a183730a06 0x42c2f247b18fa2 0xde41b987b102ae) (w 0x19e42f043738fa2 0x180c1bc814302ae 0xb9e17383730a06 0x77c14183c7114d)))) (q (q (q (w 0x15b2141c549038e 0x1d4214ec29d0ace 0x4ac3c9437389ca 0x1b2c22583bc86f3) (w 0xef618484eb056a 0x159e1ce839105ad 0x1b2e15289c70f02 0x194e18583910ca5)) (q (w 0xf3a1bdc82906f5 0xe8416b43cf86ea 0x33c07247518726 0x13b42c140e58a1a) (w 0x1e4e01381808b07 0x1e7a284c5090eb5 0xf9c38a475b88ae 0xc041f743e78602))) (q (q (w 0x1e7e17d82ca8e2b 0x12da3d8c4730eed 0x1b1c3d347b988ae 0x1b1e1fb8157088a) (w 0x1023d3c2e71131 0x12ea3ddc1170256 0x2e414b41df83be 0x20dc130811c8f7b)) (q (w 0x53c44888010dce 0x10c394411d83b2 0x1a32130c1af034e 0x1a360a7816b089a) (w 0x1baa1d7c2d5075d 0x1b9e1478291022e 0x22422b7c6170add 0x1ce230bc8370256))))) (q (q (q (q (w 0x13fc37347bf83c6 0x1ae41e144ff9122 0x20dc14746b9876a 0x45c1e283ee8f93) (w 0x1f2e1df8372822f 0x106c25b81c1102d 0x106417084b48faf 0x486090804085c3)) (q (w 0x183a11fc4fb047d 0x102224c4490122 0x24403588930136 0x26e0a1879080d7) (w 0x13ee03680910ee9 0x60c307c1d102dd 0xc00e85b30ea6 0x2574335400382ae))) (q (q (w 0x1cb20c1c1f102d6 0x265c3d5466b82d2 0x115c17d82cc8e5b 0x1d4e2aa88ac859b) (w 0xe1432787d10919 0x18c18e837d071a 0x16dc016856f0ba2 0x11cc081431d8c66)) (q (w 0xe3445187e70c26 0x16dc2b785d100c6 0x15d432741038c66 0x18cc2db802d0206) (w 0x1d041ee833a891b 0x13ac15a88c9069a 0x23943078186856b 0x84c02b80070012)))) (q (q (q (w 0xad43bb81430436 0x147423586e90532 0x1f543218319060a 0xdf42b785d100c6) (w 0xc7414d862f0a3e 0x18cc2db87d1091a 0xc7414d862f08ae 0x15c081864e80af)) (q (w 0x193c3c687d680af 0x114c4f4874f03c6 0x15bc2e8806302ae 0x16dc01686230c9a) (w 0x154432741038c66 0x40c01686231146 0x15bc35285d10c26 0x16dc02b864d02ae))) (q (q (w 0x156c31d40578c66 0x1e2a02bc0570207 0x15541f342b589be 0x193428b8102860b) (w 0xc6602b89bf0bb6 0x13bc41b883d10c1 0x155408e8318863b 0x184c3ff84f900ae)) (q (w 0x13fa08ec6230ba2 0xb4c1d743198a8e 0x138c21181370a42 0xc64443864309de) (w 0x1f4402c8053014a 0x1ba431d808d0aa6 0x16dc2ad89bf0df6 0x188c02b81f10c66))))))) (q (q (q (q (q (q (w 0x15402b408d8ba2 0x1cd4029865a80ab 0x15426786a50aa6 0x15c046864f023a) (w 0x40a02ac56f0c46 0x18cc2db8055005a 0x19bc4ae878280ab 0x15e276816b0cae)) (q (w 0x102046c4a10c15 0x296100872101a2 0x1b22068c16b0f1d 0x155c43c41038aaa) (w 0x4de2aa8616823b 0x78c09b8555051d 0xc660128570826f 0xcee2aa81290529))) (q (q (w 0xebe2d689010b85 0x1dea1eec5510f41 0x1f6c2d143e782b2 0x2272211c5af0b56) (w 0x354121448d83d6 0x90e2aa881a81ab 0xbdc1f680ff07a1 0xbec1f844ff85a2)) (q (w 0xc0437c451786a6 0x155e18a810a8a8f 0xc543e882e7017d 0x454020456f805a) (w 0xb6415f4115824e 0x19dc0ce42bf85ba 0x20dc38b828c833b 0x5dc11b42dd8046)))) (q (q (q (w 0x18e211bc4d505ba 0x89c14642dd866a 0x8dc0f1817d0e2e 0xcd61b483cc846f) (w 0xdc22b8c1e30f21 0x242435e82d50806 0xae41ad800700b2 0x2ec29f800f0d9e)) (q (w 0x8ac11684530966 0x8c0be818702c6 0x266c39c883704c6 0x67405a823703c6) (w 0x27d44bc400f8ae2 0x3e007855480b3 0x8c05ac8370519 0xa2438b817d045b))) (q (q (w 0x1de424b80bc846f 0x5dc05a428993d6 0x27ac00780c10046 0xa32007c23702ce) (w 0x1bac4f580b58456 0x8dc0b3800f012a 0x22443ab8716801f 0xd64060400f801e)) (q (w 0x134402c42378052 0xe417784fe80b3 0x8c41b822e85df 0x2ea201c00f02e6) (w 0x19ca259c6ef13d6 0x27c425944ff8dde 0x1bc25945718dfe 0xd5406145758122))))) (q (q (q (q (w 0x280c2cb45a38252 0x16ae0ce82b90d7e 0x1c742a8813f0c9d 0x16ac32685db027f) (w 0x3c0ac85b902a2 0x280c2f845ab833a 0x16e42d185ab0bce 0x164c0078155002a)) (q (w 0x16ae0ce82b90d7e 0xfc22dbca030339 0x155441b830110c6 0x3c0bd81470676) (w 0x1c5441b45d18252 0x182e094833b0aaa 0x168c03d85d1000d 0x165c2ba85b706aa))) (q (q (w 0x67415c86bf0b26 0x4fc2f845a38b56 0x5242dc85db0c9a 0x67400781470296) (w 0x15d42d585a3000e 0x280c09b413f8b26 0x1f3c3ac86310c76 0x168e0ce81fd0122)) (q (w 0x234c18082ef01b1 0x4a419d8555106e 0x18c42dc863b1406 0x1c09a81470f32) (w 0x3c0ba817b033a 0x20dc182853e81b3 0x280c094833b0186 0x16e404c863b0c62)))) (q (q (q (w 0x36400a80110966 0x6742c9813f0b46 0x366007817502f6 0x1b441c0820f0bd5) (w 0x36622b80d8826b 0x1c4a09fc575000d 0x1cdc375814784c6 0x612098c00f0262)) (q (w 0x12cc04a86eb016a 0x27ac007813f002a 0xd6a05ac1310dda 0x8ac3ca83e50b3a) (w 0x10415d818500a2 0xa2404a80990dd6 0x6400a80110966 0x1bb44f5800f033a))) (q (q (w 0xa32028c0d9016a 0x5d6007813f82e2 0x50c12c820f0c0d 0x5d4117417b801e) (w 0x1794259805f02f6 0x14400384fb0122 0x1bb44f58131016a 0x20bc320405181b2)) (q (w 0x4fa05ac385103a 0x366007816713d6 0x17ba098c20f0c21 0x177c09b85510abe) (w 0x13ec003413f84b2 0x3c00a8163027e 0x5d613285a0827f 0x240c00781430261)))))) (q (q (q (q (q (w 0x154412c8175026e 0x17c06c8891027e 0x59c4f580510966 0x59c4f5828c81b3) (w 0x3c0b880d90456 0xf4c1ad813681b3 0x4c606c8051062a 0xda441b830107e1)) (q (w 0x182c19d855507a2 0x51c37581290b72 0x18ba09fc13101b2 0x280c0974171937a) (w 0xa2c0e2412f82e2 0x1f0c313417193d6 0x30c02f88230c7e 0x50c38e84ad02e2))) (q (q (w 0x51c37581850876 0x4cc028813101b2 0x61422b800f0296 0x4ce06c81470dd6) (w 0x2d414d85330269 0x171c31f862700ce 0x55409785e70c86 0x50c1e985b9000e)) (q (w 0x24406c819d001e 0x4cc028813f09fe 0x14609880c30236 0x3c0288159000d) (w 0x4cc09884ff0122 0x13fc048813313e2 0x15c2028c00f0262 0x14404c84ef0f9e)))) (q (q (q (w 0x8b2028c00f01b2 0x1440bc84030166 0x20a40cd400f801e 0x76404a822f04da) (w 0x16040db81b10f06 0x1460fd81630296 0x134c4bc806f00b9 0x1e0c0bb895d01ee)) (q (w 0x2ce04881fd003a 0x5fa05ac10b0c49 0x8c05980f70e62 0x1344069837a8167) (w 0x1b3405982330b92 0x2440fe802300de 0x18bc0078615016a 0x14400381fd13be))) (q (q (w 0x8fa059c023003a 0x104135860503da 0x1bc36680c501ee 0x5cc117824d016a) (w 0x178c4ef862f0166 0x1c32281fd0122 0x3c30a801d0046 0x1e6c18940b380a2)) (q (w 0x59c33c80410c0a 0x1e0c0c381850286 0x1bc36680bb01da 0x2440fe843b0166) (w 0x10f431486450bc6 0x4340c340c58882 0x1e6c38c86050f06 0x178c06280b50c5e))))) (q (q (q (q (w 0x185432281fd0122 0x18a421d80b3001e 0x2502062c441087a 0x204425783c1106a) (w 0x2d421089170c5e 0x1fc02c80170c4a 0x5c3da80ba802f 0x178c04a831b0b86)) (q (w 0x71c0f2878303a2 0x1c0ac85b30006 0x18a402880b3018a 0x10ec220843d0c2a) (w 0x744264017801e 0x8cc126878480b3 0x24604881fd09d2 0x17c10584c90851))) (q (q (w 0x5c01185a10122 0xc440b3806a802f 0x1682048c1fd0f32 0x5e0fe801713be) (w 0x36a059c9170b29 0x3dc1ba83cf0e8e 0xc44035805d1212 0x1ae46c834f0132)) (q (w 0x164205ac44d0cb1 0x1c7c2e740c5801e 0x1c2e5855f02b2 0x1a069c6bb0b7e) (w 0x1712069c0d30636 0x1c2f2831b0166 0xae40e783b501a6 0x1edc277823b0dfe)))) (q (q (q (w 0x8bc0b389b309be 0x26432f8a1f0a6a 0x109a059c0c50b2e 0x174c39986af07ce) (w 0x26cc26f8a1f0052 0x197c29a822f02ce 0x57c05985970132 0x2ce2cb80990cbe)) (q (w 0x24f41e281270b91 0x2cc1a786af067e 0x13bc04c89b309c2 0x89c37840b38b2e) (w 0x26449e89db024e 0x165c1a780b309de 0x8c09380c081a7 0x3fc15c885881b3))) (q (q (w 0x1bc4020823701b7 0x1e640b3816b01b2 0x2641a780d30d5e 0x34e059859709de) (w 0x59c0b580db0081 0xa401186af0f32 0x165c04c80c1127a 0xa1406240d98166)) (q (w 0x3640598101049a 0x1a243a385be81b3 0x17c08580db8b42 0x41c05d85c50b76) (w 0x93406282850202 0xc6c00e80d30166 0x1c4bb879902ce 0xc4427780990dfe)))))))))) (q (q (q (q (q (q (w 0x165c06c834b09c2 0x15635c805481db 0xd1402a86b90be1 0x42c04c84ef01da) (w 0x245c2cb80d90696 0x1560698385018a 0x3de06289e70165 0x5f40ac80bf0b41)) (q (w 0x29c0b38275036a 0x3641a580b3018a 0x16ea07fc597003a 0x17c03e810b01b6) (w 0x40408380bb0b8a 0x7407f831b01ee 0x3641a580d3018a 0x1bfc00385970132))) (q (q (w 0x762cb809909de 0x5c2ca80550b75 0xd2c1a880c50a4a 0x1b40b5809101b2) (w 0x7f43e7816700d6 0x15600e85970166 0x1f62f2810b0be1 0x15403e876b002d)) (q (w 0xed41a8824d018a 0x26427780ed068a 0x1ac036805f02d6 0x2cc0fe87cf02ce) (w 0x165c06c834b003a 0x1f3c05a8006802f 0x5c15c816b0dfe 0x26427780d906a2)))) (q (q (q (w 0x7641180178b2e 0x662ce80190da5 0x15601483590f3d 0x27ca035c7110bdd) (w 0x7643c8406d8532 0x15622b805480fb 0x2032048c3fd08d1 0x26613188370dd6)) (q (w 0xf62059c96d0e0d 0x11540c340b585fe 0x140418588b88177 0xfec38040d3872e) (w 0x36e2a4860881b3 0x107a054c0610151 0x1c340a1805f06fa 0x1d6a076c6790d12))) (q (q (w 0x112c04c40f78aaa 0x113425e409982d6 0x4360d9828e81ff 0x1d7a097c5550dcd) (w 0x4a414b413185ce 0x1bac3ef41338aaa 0x13d427b856c826b 0x51e01287a6827f)) (q (w 0x3b627c866701d9 0x2ea05fc02d017d 0xd4c32940bb8052 0xc241a3832882ab) (w 0x5ce36b87b882e3 0x3e61ba80f90799 0x148a0bbc30906c1 0x5dc19741798452))))) (q (q (q (q (w 0x4f42f34177865a 0x5fe09e863082f7 0xc0a06cc14b01b1 0x444090404f809e) (w 0x48621185a68223 0x163a0c3c0611339 0x6e4218419b8fea 0x16ea0cbc797032e)) (q (w 0x7742c4419d920a 0x19c40b586548363 0x6d644685888367 0x16220dcc2e70d41) (w 0x4541f741c590a6 0x77633786aa839f 0x1240fdc73702dd 0x268c18189c9007a))) (q (q (w 0x54c2c44049897a 0x83e1ff800682a7 0x271418582ed05ad 0xbec2cc422792e2) (w 0x8ae0f384b88453 0x18dc3d385c10371 0x35612e80d4845b 0x16220e7c2fb039d)) (q (w 0xbcc25f4237890a 0x111c3d641c7838e 0xf0c1b9415d82ba 0x120c170423f8a92) (w 0x98e0ab89e484bb 0xe8439f854f0a39 0x153c39e875108f2 0x26604c81dc84cb)))) (q (q (q (w 0x31a07dc0fb0e79 0x236c3ce40c78546 0x1d4c2c441dd89ba 0x30a136c12904d7) (w 0x14b2060c0c100a6 0x15541da83c5026a 0xa1600b85f4826b 0x16220d2c1a50b11)) (q (w 0x64c0a0418b8316 0x22fa0b0c40102c2 0x10442c4419382ae 0x3961cd80e48513) (w 0x16220d6c1ad0e59 0x7642c4414f829e 0x56e0ad858883b3 0x16220a8c1510b11))) (q (q (w 0x122c2c442a38912 0xbb623d858885c3 0x16220d7c1af0b11 0x12442c441a7834e) (w 0xd601a858885df 0x16220d5c1ab0b11 0x67c0cc41a98352 0xce01985888333)) (q (w 0xe20c7c18f0b11 0xbc2c44039833e 0xc1636c8588805f 0x1622189c71b0b11) (w 0x1c8c2c4431b8e0a 0xd6e0cf87968677 0x16221b9c8130b11 0x247c2c441d783ae)))))) (q (q (q (q (w 0x7360e6858886eb 0x16220eac1d50b11 0x22b42c443818aca 0xe863478588872f) (w 0x162209cc19f0271 0x20042c443c58cc2 0x35e0cf80d6879b 0x16221e7c19f0afd)) (q (w 0x25fc2c443d18afa 0x36006858887b3 0x16220d1c1a30b11 0x123c2c443e58c8e) (w 0x9ee13d858887cf 0x16221f8c8b70b11 0x24a42c440e781ce 0xd0e1a1858887fb))) (q (q (w 0x162213cc2790b11 0x14bc2c441cb8396 0xf2e1e585888803 0x16221f5c3eb0b11) (w 0x67c07044038cc6 0x9f613e858881c3 0x1622208c6a30b11 0x1d2c2c44005800a)) (q (w 0x76e0ed8588883f 0x1622130c2610b11 0xa0c2c444238a12 0x109e34685888507) (w 0x162218cc3190b11 0x5342c44415882a 0x111e3fb8588829b 0x16220efc1df0b11)))) (q (q (w 0x1a1c2c44479935a 0x1f603e858888f7 0x16220cbc19f032d 0x56c4dc405980b2) (w 0x26e20adc33b0432 0x1626c841f000a 0x17d42fc802d0b51 0x316062858c833f)) (w 0x2bc2ce801905d1 0x198076 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8560320674031970852967),(2,65894316432335028151009324),(5,8560190076241860485272),(6,574470677118448055489123098668),(7,12953510041),(9,116561655931021),(11,12282175574),(12,633894216708157554252724945041),(13,1044961020584534149),(14,12282175573),(18,2105597),(22,5704785945),(23,86321394720812),(24,102266795630643),(25,86321126219820),(26,112710479093804),(28,918820095353978925),(35,8560190061397178253444),(36,633897239760571841378322800737),(37,12819243169),(39,633897239908289924001361887329),(40,1044961019913592985),(42,110514207400032),(43,1126025815219691622),(44,1044931880841945132),(45,75565759788164616591442071),(53,9297969730908307488813),(54,114912186400841),(58,959372284820365376),(62,110511925698604),(69,6641512495602214141981),(70,855780697969082470),(71,117108861247637),(72,9224444023324234039398),(73,9076770979995400216723),(76,1031434828539945062),(77,110512731004965),(80,454910296507981849),(81,77378373718300618474578066),(82,9224241334398873657488),(84,35737684910105),(89,74658179966225108746682520),(90,110511657197708),(91,68916741670850388150091908),(92,109961968525449),(93,1031434827398938777),(95,1026937271796539457),(96,972865490711109768),(98,10268180534),(99,633901773896604300175459557573),(104,106115422937190),(105,77380587534778690275287240),(106,986394433816969375),(107,120409073803309),(108,125908377215139),(109,9408776336827094974560),(110,9335119974268909715500),(112,619041656651832484551779065901),(114,9335038892431711117460),(115,110513066549292),(118,8449568160240133169205),(119,1153027619291390103),(122,140754468774052),(123,1062960025931481184),(124,122609909063777),(125,140754468946133),(126,4990037328446152376214733440073880),(127,1153052360450637926),(129,1071986469257093216),(132,16845856894),(133,116556756066369),(134,1153027620230979735),(136,95668317429856),(138,95668317397088),(139,77379222417164391754752096),(142,3911142141423495331916),(144,5608188532665729908760),(145,106113677893728),(147,88520954880096),(148,106113677860960),(149,106113677795424),(150,6862999512078866882612),(151,12953567328),(152,9335160512713541959782),(153,106114684493920),(154,67405547412749969133617248),(155,12953509984),(156,128654337433645),(157,9224480046622017118371),(158,8523620439),(159,217711691915340),(163,16980418780),(166,14295670828),(167,12148056108),(168,11074052140),(169,15369281580),(170,1031444725486919776),(173,7859263334439393067052),(174,8449626709787826757734),(175,843877),(176,1058443780712333475),(178,11208515686),(180,11745419366),(181,12282290278),(182,1044943977483362406),(183,819750800901554279),(184,990910129816895584),(185,9445804952206466089004),(186,106115691372670),(187,66498779292607692693209185),(188,77380587570742607315804180),(189,963869284827406388),(191,963886877013450836),(193,1107986125794902118),(195,454892702442692633),(197,102816082649132),(198,1017916331868324003),(199,129205167022124),(201,1031443076219314324),(202,1058452027854962863),(203,609136625364710828609026965549),(204,1053937981793255469),(205,102258138390553),(206,7859123712403637174300),(207,954868686333870134),(209,102815277228076),(210,792727003912568876),(211,1062946280492531756),(212,8707655929794820931628),(213,1062946280492335148),(214,54708505510026338682765397),(215,1062946280089681964),(216,12953460780),(217,1031434278112788582),(218,1153027619761160236),(219,1044961019913699491),(220,9445872502353325260902),(221,68916741670855888258506900),(222,9445777922363506663600),(226,1044961020786016300),(227,77379960363427504127877152),(228,477431043625197612),(229,842269348592713772),(230,106114751643692),(231,77379443782593026330927200),(234,106115624075308),(235,842273746572222508),(236,1450028),(237,1153027620029538348),(238,1031449123533430937),(239,9445804952206936621100),(247,8634121187518869840077),(253,70124412945220525546864743),(262,414377898519330841),(263,124804368728166),(271,4161232951),(272,30240126771225),(275,71637488919836350890975380),(276,9445723868171183792224),(277,8781713156155115053201),(278,9445872505103245181030),(279,104465886920854),(283,15906676780),(284,7010587004609114587238),(285,1108003718585311379),(287,1148555358362189920),(289,106115624075360),(292,999917878962077846),(298,69822948237362),(299,140754468946138),(301,869297544165146778),(302,9445804950009323208909),(304,8707723487087766544428),(305,8560320698774472695989),(306,2072672),(309,106113610285100),(310,106113140523052),(316,1058473471150161964),(317,747687158945480748),(318,102815276777516),(321,9408911431616407543852),(322,864775246866546742),(324,8707705475438841454636),(334,3911115113777477517381),(337,16980484140),(340,1062975419631042693),(343,9297974253752610160668),(344,125357748953229),(346,1022434225549508770),(348,13423403111),(349,14362927207),(351,59930363666505),(355,1031438677367636101),(356,1031441426146336871),(358,972888033585070176),(359,4021867644610805334060),(366,76168304069934186304077908),(368,15906480172),(369,14227611673),(371,16980599013),(373,1474615),(374,15906725932),(375,139104127393836),(376,1491124),(377,114905475416096),(379,14027432032),(381,14027399264),(382,77379443782593027605930080),(384,14026940512),(385,941364485729419361),(386,869294245026005036),(387,563003285574426644),(391,1107989974220185766),(393,127555496640556),(395,67626139820100),(396,16980074540),(397,1044941228569853996),(398,968380035039117456),(399,8449599694788474732692),(403,990910679573217413),(409,69825498636370),(410,1004424227301081185),(414,125906229526664),(416,104465887002726),(417,15369535532),(419,119311441764448),(422,119311441666144),(423,119311441272928),(425,119311307448416),(426,119311307055200),(428,119310501748832),(429,131403116462125),(430,977398781111894113),(431,1135007169977425940),(432,977398780306587745),(435,20771662150584773265553337647236423708),(438,9297978736457221054489),(439,140754468774089),(440,1108009768114151602),(441,842269898281418796),(442,139102986444844),(443,1108009767845380251),(444,1153027620230799456),(445,8560320698775345209508),(448,981896881503559724),(453,77380587633865029775368294),(455,32040076413534074370097180),(456,121510733455456),(457,139103053766752),(458,68726255484973),(459,140750441676844),(462,121510330736736),(463,121510330343520),(464,1153027620230922284),(465,100617461858437),(466,139103053258848),(471,77378632022257240939659288),(472,9298154428527721807969),(473,9298154428528259072029),(476,1044961021390299300),(477,14295687349),(478,968391031362732128),(479,140202699612256),(480,122610244640864),(481,140202699579488),(482,12148162604),(483,140202699120736),(485,1153047412648312876),(486,140750441922604),(487,619040748924423076706096726061),(488,1126004372997955628),(489,110513871962265),(490,837769594772398143),(491,114905475432540),(492,15906586668),(494,16980418753),(495,122610378874976),(496,141302076940384),(497,141302076547168),(498,15368765484),(499,8560320691627646812204),(500,9445732885817342951520),(501,824248352610779180),(502,9445732885816805687392),(503,9445732883617782431840),(504,12282404908),(506,37783433336942139647148076),(507,15369789542),(510,1062946279619862572),(511,15235047526),(512,99517748903980),(513,1153052362329079852),(519,959369537115160723),(520,8560081973354974461996),(521,53332018438169),(522,66498963701480193887723564),(527,959369537114906668),(529,9408681751338040819756),(530,815241703380385924),(531,100617461481516),(533,1067482316853887130),(534,131404995551334),(535,9076870068534930620518),(536,9076870068534930358374),(537,1071984267951915110),(538,124258102992998),(539,486445391383273517),(540,8191327264457341788313),(543,16845996219),(546,15638241382),(547,1139548159443836972),(548,1031424930250555494),(549,15638012006),(550,1908838),(551,905313695994945638),(556,69827377807422),(558,1108016365787439206),(562,572025878998425659),(567,8389484589),(570,9445804950007443751057),(572,102816485113900),(573,633896635371543598595803840556),(574,382836208453320729),(575,8559901795280186941477),(582,12214263861),(587,824254399589310608),(588,16040943718),(591,17114718310),(592,16040452198),(595,1144045712696524903),(611,486444290798067732),(614,37782658537638054416580633),(626,17114783846),(629,16577650790),(630,16577388646),(638,8449626716386238865554),(651,9445723874768790487136),(664,102266795630628),(665,139101174456473),(670,1153061708313116862),(672,139105000063169),(674,563007134804508717),(675,941358437811839072),(676,17249067104),(678,141304358510688),(679,17249050720),(681,12282405012),(682,17248559200),(683,8523522113),(684,3252501),(685,1745077),(686,4362313753),(687,68725986992187),(688,15369461941),(689,140754468683980),(691,128657693253728),(692,69827377856604),(693,5704687641),(694,217710416576588),(695,139105065934913),(697,8560320691077555593380),(699,68726725288027),(700,68726725288021),(701,5838979127),(705,130857253134438),(718,110514207752337),(722,990910129816936596),(734,140750441898144),(742,139104999932122),(746,139102986657985),(747,9445872497404179644460),(748,1153051262348558529),(756,100617126215782),(758,100067035111527),(766,1031441426146426982),(774,1062975419899781222),(781,8523358263),(783,7382818917),(789,140203102093414),(793,1482905),(798,129757741351014),(802,125906229338259),(804,8191322758109136601190),(808,12148162713),(813,12148056210),(814,1482900),(818,8389492795),(820,1153027619291340945),(821,127555093987430),(822,1044935730877825126),(826,3691421716),(828,3959857188),(829,53330676531229),(830,1153051262348337297),(831,138546988720213),(832,100616253915238),(833,125906229543060),(834,53330676531225),(836,3959857172),(837,106115020120166),(840,977389983072723046),(841,12818243634),(842,55528894382125),(843,68725181423645),(844,11073396786),(845,563003286043729945),(846,15906611325),(847,1153027620230914201),(851,125907370434662),(852,90716957892709),(853,104465887019110),(854,9076798002144061595798),(855,12282388612),(856,131406605836410),(857,12148170884),(858,855784546460942438),(859,105563384447028),(864,53329870954521),(865,135803981701273),(866,1153052362061512897),(867,8449563648396920823910),(869,8560320692727695614048),(872,56631627382820),(874,69823350890528),(875,11878793260),(877,486444289992597549),(878,12147957907),(879,69219378967641615043338372),(880,65289853518031260761866388),(881,990912329042010260),(882,68726725287965),(884,1482915),(885,12953460894),(889,563017030879158357),(890,1490997),(891,9224389968582357172326),(892,106115691405456),(894,905324141422518374),(895,135252212474006),(896,1031448573777617060),(897,140750441808031),(899,135802438246554),(900,9076622340864584482952),(901,68725986992148),(902,8389361723),(903,68726255214637),(904,69827377799213),(906,9445732883614561083488),(912,9224241334399142150288),(914,139103993077862),(915,14295670932),(916,105014837387408),(917,12550824068),(919,14295670937),(923,127555161317512),(925,130855172620390),(926,17181941980),(927,16980598988),(929,11073413173),(930,6912925769),(932,1067421839351619669),(934,837739356189548609),(935,125907034874022),(938,139103590187110),(939,106114751668377),(941,1153051260469248096),(942,8006846303024618815652),(944,125909316288644),(945,8707908163813708046537),(946,1044940128723001480),(947,110513872101478),(948,8389361715),(950,563006585048571949),(951,100617461874790),(952,8707894644217054699668),(953,8523849836),(955,59380540940324),(958,8449581680390569140357),(959,1062978720045375689),(960,129208187396292),(961,1450142),(963,9445872505653202387046),(964,1044961022799683717),(968,110512731095193),(969,8560194570494498078865),(977,1062975420436652134),(978,129208187396277),(980,17181450430),(983,128655344099495),(984,563006585048506404),(985,1153051262549885121),(989,106114550341728),(990,9445633791779448987785),(991,17114341529),(992,454914145604149268),(993,3837377677628094578708),(994,3726679198787327729684),(995,3726679198787327926301),(996,1153027619761291408),(997,9445881521097921052768),(998,35738288889881),(1000,16980598910),(1001,15369412786),(1002,50583374045204),(1004,53330676416541),(1006,55529297059885),(1008,8117526774614707314738),(1009,50583239565341),(1010,3691421732),(1014,7969952814327443783833),(1015,117112149811348),(1017,990910129817329812),(1020,450613),(1022,68727664812061),(1023,68725986779165),(1029,8117540287063797440674),(1032,15906676954),(1034,8523309111),(1036,563003283292266521),(1038,8523849820),(1039,1062975421309100233),(1040,68725651185700),(1045,15772459172),(1046,46732801359901),(1047,436896998315434013),(1048,140750441676945),(1051,106115691372688),(1052,8560284664479895593158),(1055,140754468700347),(1056,14832099453),(1057,9076798002144061104275),(1059,46732935602205),(1069,14832083003),(1070,999917878961954963),(1075,46733204037657),(1078,1067470223769706644),(1082,1130524467246309524),(1083,70126147164364328548991108),(1086,46732801359897),(1088,6980165733),(1089,8560320698774204096645),(1096,140750441865376),(1101,122604070322238),(1102,1490994),(1104,6980165719),(1108,69827377668125),(1111,572024229194113079),(1112,1022435876964696212),(1114,1071986469256953937),(1117,69823350890549),(1120,7859258841836089974932),(1121,990910679572963476),(1125,140754468831445),(1126,17181941973),(1128,117110136389781),(1130,140754468692181),(1135,60480119693399),(1136,819742003801809045),(1137,6510092313),(1139,486445941139087396),(1142,1783494180103561313),(1143,8389402715),(1145,15905841277),(1148,1153052360450842800),(1153,69827377766485),(1156,999917328065290387),(1161,7969961801734012739720),(1162,7969817686545936883848),(1163,53332018634781),(1164,140754468831325),(1165,68726255165485),(1166,7859218299540953260168),(1168,55529028624429),(1170,563007134804385837),(1171,8389484645),(1173,125909249663177),(1174,1139541563179401409),(1175,572017632795746398),(1177,15369281682),(1178,69827377766429),(1179,954846687443263509),(1180,110512060006536),(1181,1026937276964839561),(1187,9076667379610173989008),(1189,563003285439946777),(1190,38388006891177951573155868),(1191,125907571703941),(1195,68916741670855885104251017),(1196,9298212976966775767068),(1197,954875284611965077),(1199,12148056217),(1200,6913040457),(1202,436896998315237396),(1204,1044961019846369413),(1205,135252481073327),(1208,8449581680390569533588),(1213,71335183677956398759051412),(1214,1062977070777917636),(1216,68726255525965),(1218,12148039828),(1220,139104127500492),(1224,102816351010948),(1225,17181450400),(1229,12953567392),(1231,122608365330557),(1233,1153052362061488304),(1234,15905824827),(1236,12550840468),(1237,140754468946125),(1240,140754468831419),(1242,139103590695093),(1243,12147957893),(1244,117112149655684),(1247,15369429173),(1249,8449581680390435315910),(1251,1031445275377049801),(1256,16980484314),(1258,1053968221517553861),(1259,1053963823134769180),(1265,968380035307593881),(1269,106114550341785),(1281,572013784035156041),(1285,108312969625746),(1287,837739356189368349),(1289,1753173),(1291,14362337377),(1293,110512596893854),(1294,1053962173867958469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189201dc1fb0309 0x18e2057c5ad005a 0x1b7a0c2c5b5005a 0x71420c897b002a) (w 0x260409f4015846e 0x4ac2de413f91da 0x1d7420e41fb8df2 0xcee1fe800685d3)) (q (w 0xb5c15d84830c19 0x270c0aa86cb0f02 0xd4c17d8451054a 0xff6151851c82ab) (w 0xa8c28e84db0789 0x8a62aa8228878b 0x77a242c59d0081 0x9f446841df85ee))) (q (q (w 0x8dc31e42f788f2 0x122616d838e88f3 0x4ba002c30b0009 0xe820fdc55503f6) (w 0x122e2aa83a18f76 0x10f4180849f0979 0x10f424f448f8876 0x87e10f86108923)) (q (w 0x161a091c1230b0d 0x8c24b44ad80c2 0x2f608a80c3017a 0xb5a1cfc39f0b0d) (w 0x60224bc5670dc6 0xc3446044b38382 0x12fe15284fd00de 0xcbc03dc07b0b0d)))) (q (q (q (w 0x167a264c37d0712 0x1f2c2d044d39236 0x36e17d80da89bb 0x17c03c87c50b0d) (w 0xb2c063893a89f7 0xd244b840c7858a 0xa7420642c58612 0x21e04385868597)) (q (w 0x137c0b4844d0861 0x165227ec4a109aa 0x7a444e410b8216 0x1cf2284c1f909ff) (w 0x17921d2c54f074a 0x12ea296c06300c2 0x18820f3c30103ce 0xe7c0b84185830a))) (q (q (w 0xe82297c05f00c2 0x7a418e43a18316 0x1ebc0d241e98bee 0x161a182c3050362) (w 0xe6c2c343998732 0x8ae17f822a8737 0xdc402e832310b9 0xc8e04f830906ee)) (q (w 0xa3c25081bf0865 0x3ac2c341bf83a6 0xd541c8832881d7 0x230c0ad41d38616) (w 0x13c25a415b8652 0xc2e0d881a4809f 0x79a099c1e30265 0xdf4249856908d6))))) (q (q (q (q (w 0x4d412683ed0a56 0x1554180812b06f2 0x1efc2d0413589e6 0xdc61e185a083cf) (w 0x165419c852f0b2d 0x249c1b3851486ef 0x8fc19b859686cf 0x17da11fc4090852)) (q (w 0x123c3fc86050846 0x1244141854901b6 0xb6c2068443087a 0x168411f8519071e) (w 0x130426184f309ee 0xb4104836709e2 0x249c48d80df099a 0x81e10380aa81b7))) (q (q (w 0x7640d184150675 0x17c235891b0b1e 0x144c10880610b0e 0x844030838f06c6) (w 0x144c1be8471040e 0xb426281ed0ed2 0x36c25641a3924e 0x36e47181a30416)) (q (w 0x164a0d1c1f90d69 0x22842cb420782aa 0x81e29782070882 0x8fe2cb87450b25) (w 0x253440e836506ed 0xb4103862b0b42 0x55429782b700c2 0x132c34c8478840f)))) (q (q (q (w 0x165c2c983370e8a 0x81e0aa852f040e 0x242141c5490b41 0x113402c4091831e) (w 0x20642f2405983b2 0x150c2d0418f8b5e 0x161400e889c866f 0xb428a84c50677)) (q (w 0xcea1bbc5950706 0xcee2ca81ed005a 0xc621bcc5570b41 0x50c07a85ff028a) (w 0x95a07ac5f3004a 0x3d4108805f01ca 0x15bc2c385f30a12 0x245c24680250b2a))) (q (q (w 0x3962c585950676 0x9429d826f0b1d 0x15bc1bc80e509d2 0x162c19d83b50b2a) (w 0x167a072c3770b3e 0xce400b40f586ee 0x3942ca802d0b0a 0x95e3f2858c81cb)) (q (w 0x3962c580e50de9 0x44e37581131225 0x8ca0f7c2d303dd 0x4360f8830f021a) (w 0x161a119c3a7088d 0x2a605488e3074a 0x238c187c2650b3d 0x168206dc59b01b6)))))) (q (q (q (q (q (w 0x81c0554319877e 0x238c016859501b6 0xb4054859e805b 0x2a60888586805b) (w 0x5c3538331056d 0x4460ee84be81b7 0x18820eec45504c5 0x2fc2ca420784ca)) (q (w 0x98e0f886aa817f 0xaa211dc4ef0475 0x2241d142a982b2 0x160f980048113) (w 0x175219dc4510771 0x3c00543778726 0xde60ec83ca8017 0x19aa130c04b04c1))) (q (q (w 0x114c3d2438f889a 0x3de0f180f68727 0x14205dc1570175 0xfdc0ae405188a6) (w 0xc2e0a7830a82bb 0x14aa048c50b0121 0x114c00143a389e6 0x73e1ac81ce8007)) (q (w 0x6ca1d2c7ef0dc1 0xb4c23d41b381b6 0xc8e0fe832285a7 0x1ab200cc1e50031) (w 0x13a42d041e58692 0xe9e27385a08693 0x16821dcc5050b41 0x13942d043bf8a0e)))) (q (q (q (w 0xf2e2a585a08787 0x1682137c26f0b41 0x126c2d04415893e 0x111e25185a08847) (w 0x168212fc25f0b41 0x9dc2d043c98792 0x9d613a85a084ef 0x1682133c2670b41)) (q (w 0x9cc2d0426984d2 0x9c613885a084e7 0x1682228c4a50b41 0xf1c2d044798a9a) (w 0x11ee29e85a0878f 0x1682246c5390b41 0x14dc2d0448f8a76 0x126e29284a68923))) (q (q (w 0x161a13fc52504fd 0x3342c340cb8196 0x3260648586819b 0x161a067c0cf0b0d) (w 0xea42c343ad875a 0xd601a85868753 0x161a03cc0790b0d 0x1cc2c3407180e2)) (q (w 0xeae1d5858680e7 0x161a08dc11b0b0d 0x47c2c341198232 0x20e0418586823f) (w 0x161a042c0850b0d 0xcc2c3407780ee 0x38e07185868067 0x161a017c02f0b0d))))) (q (q (q (q (w 0x3a42c3410f821e 0xde06f803681d3 0xec201cc0df0071 0x187c20a40df81be) (w 0x111c24643b18926 0x128e3c188f8893f 0xb5a252c3c70081 0x1c400344a78736)) (q (w 0xd40d740718106 0x7c03b80c28107 0x1de1d684a6803f 0x1b8a137c26f0919) (w 0xe4437144a78732 0x12b603d85a48723 0x8ba25ac02f01d5 0x5f404a89150096))) (q (q (w 0x58c1ab802904f6 0x25405883ea8097 0x5040c4823c812b 0x8bc11a824d09a2) (w 0x180c27c81ed012a 0x1fc357807503ae 0x18720a0c08f02c6 0x99402886210e22)) (q (w 0x62610e82851406 0xd2437f80b10e11 0x58c03f86af00ea 0x83c21a41d7811e) (w 0xaf415b81d70312 0x874142833100de 0x24e20c4c08f00fe 0x1d40c486150052)))) (q (q (q (w 0x81a0c4c08f02c6 0x1a041a48a030282 0x12c04a8615046a 0x178435781630312) (w 0x204142807f011e 0xd02025c075043a 0x112c23a407583c6 0x5061d68522812b)) (q (w 0x274416b89190fc6 0x58e2c585950aa2 0x19420c4c4130b09 0x6242a889ab09b6) (w 0x9942a884870282 0x11343d941418b2a 0x58c0a082d68313 0x3c413f41418e4a))) (q (q (w 0xa5c10a828f09fa 0x78c2a885531352 0x75e08d829682c7 0x178c0338065075d) (w 0x154402f81e302c6 0x19d42fb420f8c4a 0xe6c28f42159122 0x8be2808551043b)) (q (w 0x16b4022847f0419 0x83614089eb0082 0xf40e183031259 0x3c41178385041a) (w 0x9941688215051e 0x189410781e3089a 0x15440dc81410c52 0x17a41c7827e807b))))))) (q (q (q (q (q (q (w 0xa3c05c80f101c2 0x147405cc29702c6 0xf42f183c50a3e 0x504280855103c6) (w 0x3861cd8522807b 0x58e02f81630b15 0x147c28e81e30171 0x15440a08501078a)) (q (w 0x38423584c68173 0x6e405c85eb0f8a 0xf42a885950282 0x150205cc16304ca) (w 0x872070c1410a02 0x9942808551122e 0x58c36d863482c7 0x2e4070846b0546))) (q (q (w 0x15440dc8141007a 0x2e62a888cc807b 0x11141c58499009d 0x994173822d0902) (w 0xf605c803c809f 0x1e1c16b84870311 0x158a070c44b0aa2 0xf42a880e105ea)) (q (w 0x274159848481c3 0xd7432480a30002 0x12a4063876707a6 0x99421984a10956) (w 0x2e401e836f0896 0xda41b5851d05a2 0x3842a885010a3e 0x6407780408003)))) (q (q (q (w 0xbcc063409d83c6 0x1a7c149835d0202 0x147c1be836f04ca 0xa5a051c1e30aa2) (w 0x154428080a301e2 0x6402040a383c6 0x5a404e83450146 0x2e401e836f0896)) (q (w 0x140428f836906d6 0x600080e10aa2 0x10200cc3ff0275 0x27617f84b10e06) (w 0x31c1ae89eb1325 0x13ac28e81bf013a 0xdbc22582650002 0x140405c803d0aa2))) (q (q (w 0x10b450d400181c2 0xe3c04e40a38942 0x112c05184bd0586 0x78c14b828f01e2) (w 0x1474000803d0aa2 0x607085010aa2 0xb5401f819901a9 0x121c17c84ba807b)) (q (w 0x27439282d6813b 0x9a437582670082 0x10541e187d1091a 0x147a04ec5510002) (w 0x1f44248809d06d2 0x154400084150786 0xefc1dc82d6813b 0x31e40a86108147))))) (q (q (q (q (w 0x3561a48175091d 0x38605184dd05ad 0x115c17d85550d89 0x9a4133804081df) (w 0x1fbc0dd87ec81e3 0x8c07841018102 0x8e0e1849b0076 0x131a09dc7bb04d5)) (q (w 0x16d4325862d00c6 0x58e1a4826e8283 0x12420b4c69d061d 0x16120dcc371074e) (w 0xf8425c41bb85c6 0x256a0dfc169096e 0x21c4d4420d864a 0x21c1cf815a841f))) (q (q (w 0x8562ad80be82b7 0x262210ec67b04c9 0x140c11989b111aa 0xf5433d83aa845b) (w 0x8ce1ea867a845f 0x8cc03d87f30b2d 0x5a117c22f027a 0x8be05f822f0e9a)) (q (w 0xeac03d84a70b99 0x5c2c642338a06 0x8cc083813d0daa 0x8be05f822f06ae) (w 0x1614119c02d0b15 0x8be1328215045e 0x8f601282a31195 0xa6429886d10d21)))) (q (q (q (w 0x2fc26c8875065a 0x14c2137c02d0b0a 0x274421b80d30d22 0xadc137851b08d6) (w 0x16141d5807b0b4a 0x8f40a28025005a 0x8f61328a0f017e 0xd2c47384430c4d)) (q (w 0x9423589d101a6 0xb42c2813d1196 0x2fc012822d028a 0x34e2cd8265047a) (w 0x93412981a30bb9 0x8bc069858a8347 0x7e435540d3842a 0x34e069859e842b))) (q (q (w 0x7ac30880d10c01 0x32c390422d83da 0x1be41e880070402 0x25aa117c02f0066) (w 0x2ce0fc81670166 0xc7c38083f913ad 0x3c36085b4847b 0x62e0c5824484df)) (q (w 0x9ee20a83cb0919 0x9fe21781b9056d 0x87c308824f0c41 0x186401685e6843f) (w 0xa0620a848c849f 0x90416b839901d1 0x6bc0d2886d05da 0x214270815103b2)))))) (q (q (q (q (q (w 0x7c427f40e98066 0xdc424741518466 0x1e603c821a834b 0x9061a783c70871) (w 0xace26f88830d65 0x9ea161c1e30175 0xb461e180f10146 0xb8e094855507dd)) (q (w 0x6ac0d38011006d 0x178c22088de8023 0x244232858e806f 0x1dcc23584990e22) (w 0x2462c880d30b36 0x91a179c02f0081 0x9c40c542f58192 0x9cc17a418b8212))) (q (q (w 0xa2440542f58212 0x1454289837d08d6 0x9d41184005800a 0x123413483348463) (w 0x3c213ac45b0922 0x4ac418428983c2 0xbe608f80408257 0x43c08f81cd0f91)) (q (w 0xd2408641b5836a 0xc04168410d82ea 0x73620a84bd1346 0x32639080c90081) (w 0x11ec24683a701f1 0xa2414b40f98212 0xa261e5811b0522 0x123a17fc6eb0cd1)))) (q (q (q (w 0x97c246430384be 0x20e1778082864b 0xbbe0398085000d 0x78c22684790399) (w 0x78c2aa8296839b 0x78414643358246 0x7e44b580c9023e 0xa361e381ce83f3)) (q (w 0x1ea21a0c16907d1 0xb421a2c47902ea 0xf2c22580951346 0x424138849e812b) (w 0x70c139804086bb 0xdae141851684e7 0xbd40c582f301d5 0x58e084816281d7))) (q (q (w 0xa32179c2650b69 0x108c0dc403f807e 0x9dc020428d8772 0xf6418c83e884ef) (w 0x25c0ef438582d2 0xefc19f83d905ae 0xdc41d381b909b2 0xcba04bc28d069e)) (q (w 0xe4416b8a1d073a 0x105420141df86a6 0x13e41b38678851b 0x8c219fc60303da) (w 0x21c10d416782ce 0x6e4139848e8463 0x6e61b883a70212 0x1054139c03f0945))))) (q (q (q (q (w 0xd240b3436785f6 0xe2e0a7807882cf 0x62e17a818b0081 0xd6417d83850eb5) (w 0x284c2ca42f583b2 0xbec1a0875a870b 0x49e09387148683 0x105402082b90481)) (q (w 0xbd404b8127088e 0xe14141834f06e2 0x3fa020c5910376 0xaec20a4097882a) (w 0xbec01f80550946 0x164c17d8272807f 0xa6c2a24055882a 0xfc2c980ff8886))) (q (q (w 0xd9a01fc59b0506 0xfc2cf42418506 0x9ce3878604807f 0x9cc1a081d1039d) (w 0x3fc14181270372 0xfc1a783710b36 0x6ec02085950b3e 0x100201fc2650b22)) (q (w 0x24842cd4041810e 0x11443618490824f 0x4541f183df0772 0x255c19480c30ace) (w 0xfc1aa80810fde 0xb9417680e0822b 0x7640af828d012e 0x15204bc59b0506)))) (q (q (q (w 0x51449287b10886 0x1f742c740558506 0x15430083b102c6 0xbac2c580970506) (w 0x1562c2859b022a 0x25e1cf80870651 0x54401680410b15 0x12242a240e18aba)) (q (w 0x144c27b839508de 0x83c139411588e6 0x162c18a81150886 0x1644016859b01c2) (w 0x2a41b540e1807e 0x196c153800702c2 0x77c04b832f061a 0xe7c04380e106a6))) (q (q (w 0x1644016858b02a2 0x164402a855d007e 0x17bc107821e812f 0xfc02a8097005a) (w 0x164402a855d0b22 0x17bc1dd86008153 0x15401680a9012e 0xfe132803f0b22)) (q (w 0xa4a02ac1090605 0x111c07740978246 0x3c423c812a8153 0x4bc01f40e1807e) (w 0x1f74308403f81c2 0x4560d8809681c3 0x62a095c3a70349 0x2742075c0eb0232)))))))) (q (q (q (q (q (q (q (w 0x46628e851f0736 0x1caa0b0c3c30501 0x1ec074c0eb01d2 0xbc26f818a82c7) (w 0xbb421181ab08d2 0xea41cc82d70702 0x58e36b810902c6 0x13240c5c7371415)) (q (w 0xa422b8791123a 0x261421241a586ae 0x6e60d780330357 0x77e1ed846b1169) (w 0x3ae03d88c301d5 0x177a107c5790b29 0x1a210fc07b01d2 0xe1c2bb856d0ab2))) (q (q (w 0x249c28984c50416 0xc5428c837d043e 0x1614372838b0cca 0x1a42058210843f) (w 0x9ce09f85590582 0xa0610f83150b16 0xa6e3ec88ef0391 0x11c414d838b0501)) (q (w 0x8c210fc21f08da 0x87c2c24231829e 0x130427a82ca843f 0x1464289838706fe) (w 0x1f43024281862a 0x1a60348210854f 0x1bd42c984290df9 0x15640348143080e)))) (q (q (q (w 0xe2c2c58069827e 0x11b414d8281062a 0x161410f828108e2 0xd5c075413f81ea) (w 0x50c07482a681d7 0x144c1be84c50412 0x3a603d86650a32 0x3ae2fb80eb0be5)) (q (w 0xdf407581a50b25 0x1f9410486790ed2 0x110c0ec80e90812 0x1b92074c38b0b16) (w 0xe2420a81d903be 0x10f421d80e9020e 0x166c07a813f0b0a 0x3a62cf8591007e))) (q (q (w 0x164407488e3007d 0xcdc3e8811881d3 0xcdc0af828c81d7 0x3a62cd80e90546) (w 0x92c13884670331 0x42406584e3048e 0x1884239820e81eb 0xc341e180f4827f)) (q (w 0x8640a1865b0eee 0x199430181f3130a 0x178409f808708e6 0xfc2cd86211236) (w 0x134c2c540f581d2 0x4fc4af8078827f 0x169a03cc59b01d2 0x177209fc2331236))))) (q (q (q (q (w 0x88a0ccc5a9005a 0x6962398513098a 0x2be2ca80ff015d 0x15141be829902ed) (w 0x3fe0578443072a 0x1ec4003809f0edd 0xe940a1814906c2 0x17dc0a880890436)) (q (w 0x2bc04380ff0b5a 0x98c01382768113 0x6b40b3843d0306 0x67c1c1834903e2) (w 0x199409040278b2a 0x98c2c640af840a 0xc540578685049a 0xe1c14e8544815f))) (q (q (w 0x144c28c84f709ea 0xc54057843d08e6 0x69404482bd004e 0x1e42cf8473027e) (w 0x3a401f859b01ea 0x1d9401d402781d6 0x1e6239859e8077 0x1b92044c9610b25)) (q (w 0x93410e40af88e6 0xcdc3e8802702c2 0x167a075c59b02be 0x3ac03cc0790dca) (w 0xfc01380e90b36 0xbfc07840278b22 0x1d5c14840e984d2 0x9c2a880e9051e)))) (q (q (q (w 0xfc03c828881d3 0x3a6013859b01d2 0xa4c24780f305f1 0xf2c084825f06ba) (w 0x1f442a8811881d7 0x162c0c3858481e7 0x166c01380e901e6 0x3240c8835a81e7)) (q (w 0x1c1c08f824501f2 0x424075829309aa 0x3ae0f183cb04be 0x16d43ee8611030e) (w 0xd240fc40f58eda 0x177a07cc25f0212 0x17bc057870f01d6 0xfc2cd80f301ea))) (q (q (w 0x3c2057c0e9004e 0x1aa40be40e9823e 0x3c4133804502de 0x1ba40f18297051e) (w 0x1f4428e810d08d6 0x9c057859b0aa2 0xa3c0748296815f 0x3c4087829081d3)) (q (w 0x1e407481e10dd6 0x2bc013803f0796 0x3c2fc40798b36 0x10540f18094815f) (w 0x3ae0848324812b 0xbe2079c6650bbd 0x13414b40f5821e 0x78c4d184bd05a2)))))) (q (q (q (q (q (w 0x1e41e58415089a 0x6c40eb404d804e 0xf2c0d880e880f3 0xff2074c04d004e) (w 0x13401387d10aa2 0x118418240ff8b3e 0x98402180450616 0xf3414b825f01e2)) (q (w 0x9c1e5814f0362 0x1163ff858e8087 0x9c02683cb03b6 0x3a42c280ff007e) (w 0x43440c803e821b 0xa3a086c0ff01d2 0x4343ff85df04be 0x6c401f80e901fe))) (q (q (w 0x9e01383cb009a 0xfe1c582310b5d 0x9e0268043004d 0xe9c1df83c9091d) (w 0x9c06985908087 0x3a60af859a809b 0x48c0f586930485 0x43609b858c81ff)) (q (w 0x20fc301410f81fe 0x24401280770fba 0x9c069859b0c42 0x163406880e080ef) (w 0x166c09380770002 0x180203bc0e9004e 0x2e42d740d1826e 0x1dc388859a81c3)))) (q (q (q (w 0x9a03bc58b004e 0x47e23981198ee6 0x166a090c0b301e9 0x2e42fc411f823e) (w 0xccc2cb40b98c02 0x7ac2c780b913c6 0x51434a86790996 0x13401389170b36)) (q (w 0x61c07040b980ee 0x245c05c85910b3e 0x9c06980770b36 0x2e449a80268173) (w 0x81a05cc58b00ee 0x2e401380d30266 0x3862cd80270e22 0x2e417981870b35))) (q (q (w 0x9c38880e100ee 0x99403540778b36 0x9c2cd80b900ee 0x1ac319858480d7) (w 0x1c6374807080ef 0x4035868b055d 0x136013804d01d2 0x136026865d00d5)) (q (w 0x132035c0870e4d 0x414056404d823e 0x1360268077015b 0x1de04087ef12ad) (w 0x13608f804d061d 0xe5c09287290021 0x14cc1698079079a 0x24ba008c3750aa2))))) (q (q (q (q (w 0x5cc2f48493087a 0xa8c0128029076e 0x188430a85f5050a 0x2e6013859b009a) (w 0xf3401484570075 0x18042fb85510002 0x13401380b9001e 0x2e42b585848173)) (q (w 0x13401380bf0dae 0x1940bc40b98ff2 0x18842c282a3004a 0x16d2032c04d0b36) (w 0x16340da80250142 0x2e43e380c500ca 0x166c05f804d0ff2 0xa8c0084065804e))) (q (q (w 0x18b407385ee8023 0x1482050c6b70022 0xcc39f81ab01c6 0x53c0d784130106) (w 0x18842f085850546 0x162a019c04d0dae 0x20e0268551078a 0xc6c00486b30425)) (q (w 0x17bc22b865d029e 0x28401980830c5a 0x1972004c04d0dae 0x1adc00885ef09f6) (w 0x2041c04d0b36 0x9c2cd84431102 0x2404180330b3e 0x2fc032804d0dae)))) (q (q (q (w 0x6c40084001804e 0x600085948013 0x460008903004d 0xce11d899f1211) (w 0x1802032c0110b29 0x156c2f781370ff2 0x9c069820704ca 0x2863fc810c8107)) (q (w 0x93424583a10119 0x9c40a82250bbe 0x2362aa804d03b2 0x3f426a84cf0489) (w 0x177c09a86f90742 0x15540268347102a 0x149c2bd40b9804e 0x179c01bc0370672))) (q (q (w 0x9c04682b90172 0x4dc026814d0bba 0xd02046c0830142 0x2341a980ef0d62) (w 0x764013808309e6 0x2360998555009a 0x166c016819b067d 0x68c44d40a18b0a)) (q (w 0x34003809f10ba 0xb42c8400d9082 0x177c12885e08173 0x32050c0270142) (w 0x178423285df04fa 0x5ac01384f3009a 0x16140ec80b9068e 0x360268427089a))))))) (q (q (q (q (q (q (w 0x934050805b0471 0x135c26f84930746 0x3415b84350e76 0xc54074842702d6) (w 0x9c0468083009a 0x17d440a8602801b 0x2861ea87cc80b7 0x1fe42fa40b980b6)) (q (w 0x186c0cc40c58bc2 0x1a062c027018a 0x16c13e841f081e 0x16e026814f004e) (w 0xbdc0a880b90081 0x3407480c500b6 0x9c0468585009a 0x166c0af83bc801b))) (q (q (w 0x16e04685908083 0x13402d83f10465 0xb6c14e40b98b0a 0x11ac288840d06ca) (w 0xe8c24984950972 0x13cc0cc88af04a6 0x9c2cd843d07e6 0x1f3400283d4818b)) (q (w 0xc5402680c502b6 0x15ea002c02709e6 0x1614127819904a6 0xbdc050815a818b) (w 0x1042c88005018a 0xbec1a984570172 0x7642c2800d057a 0x20c013808d009a)))) (q (q (q (w 0x36044859a800b 0x19b411a80b1016d 0x17a40b5805902da 0xadc006844d09da) (w 0xcc4026835503b2 0xb32006c005002e 0xa403e891d0316 0x1340ec800d08ae)) (q (w 0x1632006c00506aa 0x5e013858b1176 0x5a40d485ed0899 0xca4158831302fa) (w 0x53c08080770fde 0x76402d80170102 0x340028355009a 0x2440478496801b))) (q (q (w 0x9c0ec80e90822 0xb3414f8457009a 0x3404683550052 0x10fc1174005800a) (w 0x144548594801b 0x9c05f8207004e 0x9942f74017800a 0x5c026826c8083)) (q (w 0xbcc09b836c80b3 0x10400b826500b2 0x10445480268083 0x16e1ba862c8083) (w 0xf34235826104d5 0x9940a185550282 0x166c02d84430f86 0xbcc0318017009a))))) (q (q (q (q (w 0xa5a02dc37d00b2 0x53c0d883cd04c2 0x4ec0e180ee80ef 0x13402d807d825e) (w 0x37403b405b802e 0x1f4316855106ee 0xbcc031805b0f82 0x5c020859b00b2)) (q (w 0x155403b4059809a 0x9c026856908d6 0x1641c68041002e 0x5c0028594802f) (w 0x1405f8591066a 0xd40064005804e 0x5e09a86f8801b 0x4618a80110009))) (q (q (w 0x1201ac073000d 0x1a4c0ea404180ca 0xc244ab80c280b3 0x1ec08d85e70696) (w 0x16c0f5805880b7 0x46c01f858d027a 0x9c0268011000a 0xdd201fc5850082)) (q (w 0x3c01f40598756 0x1c432e403f8b0a 0x1bd4118858a80b7 0x752020c041009a) (w 0x12d2031c2590242 0x2ac41b828b00be 0x19602681b500ea 0x18c032885b0b1d)))) (q (q (q (w 0xfc02080a7009a 0x201fc59f01d2 0x143c002804d00b2 0x21c0ce4001807e) (w 0x9c0698620807f 0x6e2032c11900b3 0x178436b8087029e 0x11ac0088595009a)) (q (w 0x942eb40718002 0x1ce28783ab01a6 0x1403888e30b09 0x1c4397858a80e3) (w 0x1642038c0110b2a 0x8542c740758002 0x9c2328459049a 0x1614139806880ef))) (q (q (w 0x166c0028011005a 0x1a421e807680d3 0x1042cd807100ea 0x4032800100b2) (w 0x1654026802700e6 0x2b4000c0110002 0x167a008c585000a 0x9c0028041926a)) (q (w 0x4402680090002 0x24d406940098b22 0x2400280270002 0x2002c4050003) (w 0x834405400987ca 0x85c17481650642 0x1acc2fe80470556 0x11143c48157083a)))))) (q (q (q (q (q (w 0x1a008c00107ee 0x11143c48645130a 0x44000808107ee 0x2640d940118b16) (w 0x10542c140278002 0x115400040478002 0x1661528000809b 0x2032c2a10001)) (q (w 0x1204000406982ae 0x1ce229800080e3 0x203ac2370001 0xfec000407787f2) (w 0x22621080008107 0x2046c41b0001 0xab4000408f8832 0x26620b80008123))) (q (q (w 0x2050c2ab0001 0x56400040a78906 0x2c60a580008157 0x205bc41d0001) (w 0x1e2400040b988ee 0x30e3e98000817f 0xb3a062c1c50001 0x24ac00040d3800a)) (q (w 0x3863b1800081bb 0x2071c9b50001 0x253c00040e792d2 0x3f6499800081d3) (w 0x2080c2c70001 0x2044000410592fa 0x4663bf8000821b 0x208fc74f0001)))) (q (q (q (w 0x27540004121938e 0x49e3be8000824b 0x2097c8770001 0xd0c000413b8ee2) (w 0x50633e8000827f 0x20a2c2790001 0xde4000401b8036 0x52e19e80008293)) (q (w 0x2002c00507e9 0x18f4000414d8552 0x55e0db8000829f 0x20acc5730001) (w 0x1a9c000415b87ee 0x5ae3aa800082bf 0x20b6c9bf0001 0xdbc0004173903e))) (q (q (w 0x5f63c0800082f3 0x20c1c2c90001 0x112400041878d8e 0x64618f80008317) (w 0x20ccc3930001 0x1c04000419b86f6 0x68e2c18000833b 0x2001c0030001)) (q (w 0x97400041a587ba 0x6ae17380008353 0x2076c0ed0001 0x4c400041ad8f46) (w 0x2ee05d80008263 0x206cc0d90001 0x51c000405180a2 0x5760ae8000828f))))) (q (q (q (q (w 0x20d9c2270001 0xf9c00041b583ba 0x54e0a98000836f 0x20c9c1930001) (w 0xba400041b9858a 0x5600a8000838b 0x2088c1110001 0x1a0c000405780ae)) (q (w 0x75e2b0800083ab 0x20ecc82b0001 0x36c00041db8bb2 0x5560aa800081b7) (w 0x20eec1ef0001 0x8f400041df8676 0x7c6159800083df 0x20f9c7610001))) (q (q (w 0xb0c000404f809e 0x1dcc235814e8003 0x53c0a18256829f 0x420fcc59f0022) (w 0x97c13d42078dea 0x83e1918124841b 0x216048808502ed 0xada0bbc0270c41)) (q (w 0x56c0d6808f041e 0x3f423188f309da 0x11340a7815f00ae 0x81c01681770346) (w 0x15a016c5850022 0xb6103802d0356 0xb60168047040d 0x11e016811101b5)))) (q (q (q (w 0x264437b405783f2 0x53e084820c811f 0x2fc22e808f056d 0x56c217802d0222) (w 0x4241e18415089a 0xb5c04c8468811f 0x210c19583c90336 0x640cb820300de)) (q (w 0xadc1a583090dee 0x77421784310146 0xb40ad8415089a 0x81404781110786) (w 0x2402b802d0022 0x940274009808e 0x177440a85de8023 0xb408880108033))) (q (q (w 0x4c0d740098012 0x1bd40bd4011818a 0x167c48185948027 0x7c4061402d8012) (w 0x13e04e802c808f 0x1c18882010261 0x180c0b580b10156 0x4f430c84eb102a)) (q (w 0x13c01680e50bea 0x56c071404f8012 0xb6016804f00af 0x3ac25b89a50c0d) (w 0x2420a83cb03c6 0x18e4016844d0786 0x53c2ef404f8012 0x23e1e185ef0abe))))))))) (q (q (q (q (q (q (q (w 0x268c051869302c1 0x113420a83cb03c6 0xb4027808f03d6 0x194044402d8b1a) (w 0xb604e802c809f 0x1ba40fb80e7000d 0x19622680c30cba 0xc5c379402d805a)) (q (w 0x23414c846b0706 0x3942c8408f816e 0x61204cc02d0012 0x242ca815b011e) (w 0x1c0ae8158813b 0x240c386dd02ca 0x1a404e844d00d2 0xb604c802d089a))) (q (q (w 0xb601680570131 0x7ea02bc8f301ed 0x9543084099805a 0x7ac07b846b0ee6) (w 0x1c058844e813b 0xd6401480c1003e 0x21f42d4401f8246 0x162c018809d0bf2)) (q (w 0x24016801f0132 0x2660858590803f 0x161200fc009003e 0x7c04a409d90fa) (w 0x67c0f5809c812b 0x9042c580090b2a 0x2404e8594816f 0x25405b40318062)))) (q (q (q (w 0x179a00fc02d003e 0x93437c857b026a 0x48c2ee85ef0486 0x151c0c44095805a) (w 0x1dcc23585550486 0x3fc300409d8246 0x2560168095013a 0x4cc04a80310031)) (q (w 0x660048099005a 0x56c20a828304fd 0x6a405140318786 0xc40ad84150506) (w 0x113400f80190063 0x24dc33a4019805a 0x2445485f90266 0x7e2c58019005a))) (q (q (w 0x7c2ca88470be9 0x242c5810b0032 0x1884116882c803f 0x42c00c801f0c72) (w 0x4200fc0090b16 0x242ca401180ea 0x1a5c2fc4095908e 0x61204ac0950012)) (q (w 0x240e680310482 0x640168095089a 0x994032801f0b16 0x63c31c4019805a) (w 0x16440138018803f 0x7a004c0090376 0xa40c54027922e 0x2600c800901b6))))) (q (q (q (q (w 0x64419680ab1371 0x4c42081208033 0x7ba018c3cb005b 0x17bc17786010e86) (w 0x62018c0d90062 0x3ca00cc0d900b2 0x464235845b01d6 0x641d4839905ae)) (q (w 0xb437a80d9007e 0x117c13a402d8062 0x6400989d70232 0xc401682ef0372) (w 0xe64086401381b2 0x134407082ef0032 0x4e06c804d0026 0x11ac079856901f1))) (q (q (w 0xea41cc82d70232 0x36401f801906fa 0x41401a832c805b 0x2074235837d029a) (w 0x36402680590ee6 0xc407c858e8063 0xb602c802d01da 0x275c1cc810d0231)) (q (w 0x4c01682ef0032 0x13a009c06b01b2 0x660a9804d05c2 0x1a009c0130b29) (w 0x6043c98021014a 0xdcc0e5843f02de 0x1340d881530032 0x36031800d0012)))) (q (q (q (w 0x7843c981390495 0x20c0c681ff0192 0x33c28682d5009a 0x5bc09c825a8033) (w 0x1c37580210302 0xb540268019007a 0x3f400480cf01ae 0x1dc047401981ae)) (q (w 0x640ef804d05ae 0xd6c11540218b3e 0x65421580c90496 0x1d240b9402d8a16) (w 0xb5c1e784d709e2 0x1c39580cb005a 0x2ac0588019009a 0x17bc23e86008033))) (q (q (w 0x840a180190b6a 0x266a006c00d0026 0x6612c80b301ea 0x32010c4d701b9) (w 0x219c308400d8032 0x4b2016c5b50bde 0x1612018c013001a 0xb400980311296)) (q (w 0x11a006c00d0026 0xea006c00d009a 0x134014899b03c6 0x5f40d940138012) (w 0x1641ab807b0276 0x4e08d8012805b 0x4a016c04d0059 0x90a006c00d001e)))))) (q (q (q (q (q (w 0xfb418c849b0386 0x3bc0b4810d0172 0x2417d855501ee 0x37a006c00d0246) (w 0x23840f24013837a 0x4c02183c904d2 0x78c49a83a70796 0x1340dc8121001a)) (q (w 0x4c013858a8027 0x20740ba4013801a 0x55c07480070476 0x341c4804d03c6) (w 0x1a40ce40138026 0x75c022800c804f 0x4e2cf80130063 0x14640a1846b0111))) (q (q (w 0x16a42d381eb0412 0xd602c8389015a 0x24d41a48167128d 0x1674074800703fa) (w 0x4c15d803503c6 0x36402c804d001a 0x1f542f340358012 0xee1c488190a5a)) (q (w 0x169c2d88937060d 0x4c01a801f0076 0x9a00fc59f001a 0x9e03480d9056a) (w 0x18e2018c031003d 0x85c013805f12ca 0x7c026806903e2 0x3401880130c82)))) (q (q (q (w 0x1f940f1809a8027 0x79c48185e5015e 0xa408980ba803f 0x44400f802786a2) (w 0x13400a401f8026 0x18e4033835e802b 0x3c2f7800d0222 0x7e009801f004e)) (q (w 0x79c0bd884702fd 0x9e0068013003e 0x17ec2fc8067060d 0x3400f80270bba) (w 0x4c00780130222 0x52013c0130002 0x4a00ac35700b2 0x18e2014c0090306))) (q (q (w 0x342f78029105e 0x4013801f0c82 0x4e0aa80018026 0x1d6a00fc00100ad) (w 0x8416b40278dd6 0x3c4021812b0772 0x11e41a6837105fa 0x2d425240218002)) (q (w 0x1eec053803907da 0x3405480f70202 0x417d807d08f2 0x3bc0e0849a8053) (w 0xc60048199023e 0x9e08b8169004d 0x407b81690051 0x24010c0210576))))) (q (q (q (q (w 0x1554013401f803e 0x41ac822905f6 0xb8c1b483b2804f 0x8a417d804d1072) (w 0xaec0008359001a 0x19d40684027804e 0x3400085b500c2 0xc2006c01f0bde)) (q (w 0x24010800d0002 0x60098009004e 0x6000855102f1 0xbc2f6802b0301) (w 0x54c0d78091034e 0x78c0008075027e 0x1cc008400d8012 0x4600081b102a6))) (q (q (w 0x6c05f84df0639 0x280c2f38033000e 0x415c85ef0bc6 0x2403981e302ae) (w 0xb5c066805c8027 0x2843578007013e 0x6e18480850fc2 0x6c1be870d12b1)) (q (w 0x82402f814303b2 0x165c2c781ed0d12 0x164c50181570032 0x3c009807303c6) (w 0x10400482f10002 0x69433f81a50b2a 0x3600680108027 0x1a6c2ef83b500a9)))) (q (q (q (w 0x17bc2d383cb0ffe 0x16d411086008023 0xa5400580f48033 0xf2c000807303c6) (w 0x2e178801302ea 0x3540ed83b507ad 0x1ff428c84f108d6 0x4413783cb0712)) (q (w 0x4c17883490016 0x12421180228017 0x403981e3052a 0x27aa008c0090796) (w 0x78c0088049088e 0x241e5800100e6 0x2c007800b0026 0x20dc006400b834a))) (q (q (w 0xc040398079022a 0x8a006c5550292 0x2c40cd401183b2 0x177c00b80968027) (w 0x9942f78555102a 0x5c44885dc802f 0x5e2aa812303c6 0x14c08186b10491)) (q (w 0x1dcc193808b08d6 0x17941a3830902e2 0x4cc28a837d071a 0x9942f784f3002e) (w 0x2400082b900e6 0x3200bc00b0bce 0xc040f4400d8016 0x1840a486750416))))))) (q (q (q (q (q (w 0x6e2aa80010b5a 0x155409f806d0291 0x2c00d801f8882 0x189a006c009001a) (w 0x2c000800d003e 0xa52006c009002e 0x54c00784b70022 0x6c4006812900e6)) (q (w 0x24005855500ea 0x14a41b2811c801b 0xb7c23584b70926 0x13cc28a877308de) (w 0x2c0878016801f 0x2c2aa800e8023 0x4dc00582650032 0x44005807303c6))) (q (q (w 0x2c099800d002e 0xac259849a801b 0x3e004809103b2 0x2400080370bb9) (w 0x3400581370dea 0x2c1a282f0801b 0x24d402d800b801a 0x64c0fa81c4801b)) (q (w 0x7cc09780070102 0x1a400080730006 0xe004800b0dba 0x1652008c00d0669) (w 0x50425b8089001e 0x144c28a846b071a 0x2c03484f30002 0x342aa807303c6)))) (q (q (q (w 0x31a001c0030022 0xc00581a503ae 0x340d28600801b 0x1ef432e40038006) (w 0x2c0a5800b0002 0x5b400183cb03c6 0xa6416040018016 0x9407d4003827e)) (q (w 0x42c8400b8356 0x3e2c28233001b 0xe00484410005 0x340a881d5001d) (w 0x342ae800f010e 0x3e00681bb0b0a 0x20741be84ad142d 0x12008c00f126a))) (q (q (w 0xd8c0b1860309f2 0x1cc0a281b705ae 0x3c000800902a6 0x13d415f80d2800b) (w 0x141c487fd0a32 0x6dc0a282d706c6 0x1854220807302a6 0x3c00080090306)) (q (w 0x3c00a8592800b 0xb640e440038006 0xa1c1ed84f50dca 0xe2408388ef0ffa) (w 0x7cc0098006802b 0xd2c0938093094e 0xb415c83a70612 0x1cc11f8009001e))))) (q (q (q (q (w 0x440078009005a 0x8240d086e4800f 0x263fe87d9098a 0x3400180070b16) (w 0x1600a80048007 0x19d4004804b0be9 0x17c00880050b16 0x4007800300f6)) (q (w 0x51a001c00f0e5e 0xc2cf40058756 0x1882002c005000f 0x600080030016) (w 0x41c03981c7050d 0x1c40a3802506fa 0x60028001000e 0x7640cd81251161))) (q (q (w 0x3c00081d306aa 0x12740df400380e6 0x208430080bd03a2 0xcac1be81250fca) (w 0x2ac2c589b90652 0x1cc00181430162 0x3c00081d306aa 0x232001c00104ca)) (q (w 0x144c108846b0286 0x7cc02f820b098a 0x1cc001806f00fe 0x1441af4005801e) (w 0x17c18a800505ba 0x162c007800300de 0x3c397800104ca 0x3a001c5950003)))) (q (q (w 0x161788003003a 0x4ba001c70b0005 0x1b7400740018002 0x264db800e800f) (w 0x3a005c0bb001d 0x1e0c16b83c1039e 0x6d4257800303a2 0x4046859f0016)) (w 0x19740f9805f01c6 0x1a403981d90012 0x5000e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h120 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),(R u121 Z2532 121),Z4048⟩,⟨Z482,Z1606,(R u120 Z2790 120),Z482⟩,⟨Z758,(R u120 Z2057 120),(R u121 Z3137 121),Z758⟩,⟨(R u84 Z1019 84),Z2335,Z3866,(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2593 u122 122),Z4077⟩,⟨Z538,Z1750,(R u120 Z2839 120),Z538⟩,⟨Z799,Z2152,(R (R Z3209 u94 94) u122 122),Z799⟩,⟨Z1089,Z2369,(R u3 Z3937 3),Z1089⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1490,(R u60 Z2655 60),Z4145⟩,⟨(R Z597 u92 92),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u57 Z2923 57),(R Z597 u92 92)⟩,⟨Z859,Z2220,Z3263,Z859⟩,⟨(R u71 Z1174 71),Z2412,Z3965,(R u71 Z1174 71)⟩⟩,⟨⟨Z452,Z1584,(R u101 Z2736 101),Z452⟩,⟨Z685,(R u101 Z1932 101),(R u121 Z2944 121),Z685⟩,⟨(R u84 Z944 84),(R Z2274 u124 124),Z3551,(R u84 Z944 84)⟩,⟨(R u84 Z1225 84),Z2475,Z4019,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2554,Z4057⟩,⟨Z486,Z1641,(R u120 Z2794 120),Z486⟩,⟨Z777,(R u121 Z2093 121),(R u121 Z3144 121),Z777⟩,⟨Z1023,Z2345,(R u3 Z3901 3),Z1023⟩⟩,⟨⟨(R u84 Z187 84),Z1381,(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),Z4108⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1754,(R u120 Z2888 120),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨Z803,(R Z2166 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z803⟩,⟨Z1125,Z2373,Z3943,Z1125⟩⟩,⟨⟨(R u71 Z367 71),(R Z1497 u94 94),(R u84 Z2677 84),Z4153⟩,⟨Z628,Z1868,(R u57 Z2927 57),Z628⟩,⟨(R u84 Z892 84),Z2251,(R u120 Z3298 120),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z2420,Z3973,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1589,Z2748,(R (R Z462 u2 2) u9 9)⟩,⟨(R Z703 u94 94),(R u101 Z1937 101),(R u121 Z3038 121),(R Z703 u94 94)⟩,⟨(R u84 Z950 84),(R u101 Z2304 101),Z3661,(R u84 Z950 84)⟩,⟨Z1235,Z2482,Z4027,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z4063⟩,⟨Z522,(R (R Z1655 u92 92) u94 94),Z2799,Z522⟩,⟨Z788,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190),Z788⟩,⟨Z1060,Z2356,(R u3 Z3909 3),Z1060⟩⟩,⟨⟨Z288,(R Z1389 u92 92),Z2642,Z4132⟩,⟨Z574,(R Z1761 u97 97),(R u120 Z2901 120),Z574⟩,⟨(R u65 Z840 65),Z2170,Z3251,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),Z2379,Z3952,(R u71 Z1158 71)⟩⟩,⟨⟨Z386,Z1557,(R u120 Z2685 120),Z386⟩,⟨Z637,(R u101 Z1891 101),(R u121 Z2936 121),Z637⟩,⟨(R u84 Z902 84),Z2258,(R u120 Z3305 120),(R u84 Z902 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z2434 u103 103),Z3979,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z472,Z1594,Z2770,Z472⟩,⟨(R u71 Z739 71),Z1957,Z3105,(R u71 Z739 71)⟩,⟨(R u84 Z997 84),(R u101 Z2313 101),Z3670,(R u84 Z997 84)⟩,⟨(R u121 Z1265 121),Z2487,Z4033,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1339 u94 94) u122 122),(R Z2588 u122 122),Z4071⟩,⟨Z529,Z1712,(R u120 Z2833 120),Z529⟩,⟨Z795,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z795⟩,⟨(R Z1072 u69 69),Z2362,(R u3 Z3925 3),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z298 u69 69),Z1393,Z2646,Z4138⟩,⟨Z583,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2908 120),Z583⟩,⟨(R u65 Z849 65),(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z3259,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R (R Z2404 u15 15) u39 39),Z3961,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z422 65),Z1580,(R u37 Z2703 37),(R u65 Z422 65)⟩,⟨(R Z647 u69 69),(R u37 Z1908 37),(R u121 Z2940 121),(R Z647 u69 69)⟩,⟨(R u84 Z906 84),Z2267,Z3415,(R u84 Z906 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4005,(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨Z478,Z1600,(R u120 Z2781 120),Z478⟩,⟨(R u71 Z746 71),(R u120 Z2053 120),(R u57 Z3112 57),(R u71 Z746 71)⟩,⟨(R u84 Z1008 84),(R u101 Z2322 101),Z3810,(R u84 Z1008 84)⟩,⟨(R u121 Z1274 121),(R u121 Z2519 121),Z4041,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1282,(R Z2537 u97 97),Z4050⟩,⟨Z483,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2791 120),Z483⟩,⟨Z770,(R Z2059 u103 103),(R u121 Z3138 121),Z770⟩,⟨(R (R u84 Z1020 84) u92 92),Z2341,Z3868,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),Z2594,Z4078⟩,⟨(R Z540 u67 67),Z1751,(R u120 Z2841 120),(R Z540 u67 67)⟩,⟨Z800,Z2158,(R (R Z3210 u94 94) u122 122),Z800⟩,⟨Z1121,Z2370,Z3939,Z1121⟩⟩,⟨⟨(R u71 Z362 71),(R Z1494 u94 94),(R u60 Z2661 60),Z4146⟩,⟨(R Z598 u92 92),Z1851,(R u57 Z2924 57),(R Z598 u92 92)⟩,⟨Z864,Z2221,(R u120 Z3292 120),Z864⟩,⟨(R u71 Z1175 71),Z2414,Z3968,(R u71 Z1175 71)⟩⟩,⟨⟨Z453,Z1585,(R u101 Z2740 101),Z453⟩,⟨Z696,(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122),Z696⟩,⟨(R u84 Z945 84),Z2276,Z3610,(R u84 Z945 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2477,Z4022,(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2560,Z4058⟩,⟨Z487,Z1642,(R u120 Z2795 120),Z487⟩,⟨(R (R Z780 u8 8) u15 15),(R u121 Z2096 121),(R u121 Z3149 121),(R (R Z780 u8 8) u15 15)⟩,⟨Z1051,Z2346,(R u3 Z3903 3),Z1051⟩⟩,⟨⟨(R Z189 u67 67),Z1384,(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),Z4109⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1755,(R u120 Z2889 120),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z804,(R Z2167 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),Z804⟩,⟨(R Z1126 u94 94),Z2374,Z3944,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1498 u94 94),(R u120 Z2679 120),Z4156⟩,⟨Z631,Z1869,(R u57 Z2928 57),Z631⟩,⟨(R u84 Z894 84),Z2253,(R u120 Z3299 120),(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2427,Z3974,(R u84 Z1209 84)⟩⟩,⟨⟨Z467,Z1590,Z2753,Z467⟩,⟨(R Z704 u94 94),(R u101 Z1938 101),(R u121 Z3039 121),(R Z704 u94 94)⟩,⟨(R u84 Z952 84),(R u101 Z2307 101),Z3663,(R u84 Z952 84)⟩,⟨(R u57 Z1239 57),Z2484,Z4028,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2567 u58 58) u178 178),Z4064⟩,⟨Z523,(R Z1656 u94 94),Z2806,Z523⟩,⟨Z790,(R Z2112 u97 97),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z790⟩,⟨Z1062,Z2358,(R u3 Z3915 3),Z1062⟩⟩,⟨⟨Z290,(R Z1390 u92 92),Z2643,Z4133⟩,⟨Z577,(R Z1763 u97 97),(R u120 Z2902 120),Z577⟩,⟨(R u65 Z843 65),(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z3252,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),Z2380,Z3954,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1560,(R u120 (R u84 Z2686 84) 120),(R u65 Z415 65)⟩,⟨Z638,(R u101 Z1892 101),(R u121 Z2937 121),Z638⟩,⟨(R u84 Z903 84),Z2260,Z3306,(R u84 Z903 84)⟩,⟨(R u120 Z1217 120),Z2435,Z4000,(R u120 Z1217 120)⟩⟩,⟨⟨Z473,Z1595,Z2771,Z473⟩,⟨(R u71 Z740 71),Z2011,(R u57 Z3106 57),(R u71 Z740 71)⟩,⟨(R u84 Z999 84),(R u101 Z2316 101),Z3746,(R u84 Z999 84)⟩,⟨(R u121 Z1268 121),(R u57 Z2490 57),Z4034,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2589 u122 122),Z4072⟩,⟨Z531,Z1726,(R u120 Z2834 120),Z531⟩,⟨Z796,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3205 u122 122),Z796⟩,⟨(R Z1073 u69 69),Z2365,(R u3 Z3927 3),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),Z1447,Z2647,Z4139⟩,⟨(R Z593 u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2909 120),(R Z593 u92 92)⟩,⟨(R u65 Z851 65),Z2217,Z3260,(R u65 Z851 65)⟩,⟨(R u71 Z1169 71),(R (R Z2406 u15 15) u39 39),Z3962,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1581,(R u101 Z2729 101),(R u65 Z424 65)⟩,⟨(R Z649 u69 69),(R u37 Z1910 37),(R u121 Z2941 121),(R Z649 u69 69)⟩,⟨Z907,(R Z2270 u124 124),Z3470,Z907⟩,⟨Z1222,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4016,Z1222⟩⟩,⟨⟨Z479,Z1603,(R u120 Z2783 120),Z479⟩,⟨(R u71 Z748 71),(R u120 Z2054 120),(R u57 Z3118 57),(R u71 Z748 71)⟩,⟨(R u84 Z1009 84),Z2325,Z3820,(R u84 Z1009 84)⟩,⟨(R u121 Z1276 121),(R u121 Z2523 121),Z4042,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1288,Z2541,Z4053⟩,⟨Z484,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2792 120),Z484⟩,⟨Z771,Z2064,(R u121 Z3142 121),Z771⟩,⟨(R (R u84 Z1021 84) u92 92),Z2342,(R u3 Z3895 3),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨Z185,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R Z2615 u35 35) u59 59) u179 179),Z4105⟩,⟨(R Z541 u67 67),Z1752,Z2847,(R Z541 u67 67)⟩,⟨Z801,Z2161,Z3211,Z801⟩,⟨(R Z1123 u94 94),Z2371,Z3941,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1495 u94 94),(R u120 Z2674 120),Z4151⟩,⟨Z599,Z1865,(R u57 Z2925 57),Z599⟩,⟨Z882,Z2222,Z3293,Z882⟩,⟨Z1177,Z2415,Z3971,Z1177⟩⟩,⟨⟨Z456,Z1586,(R u101 Z2742 101),Z456⟩,⟨(R Z701 u94 94),(R u101 Z1934 101),(R u121 Z3036 121),(R Z701 u94 94)⟩,⟨(R u84 Z947 84),(R u37 Z2278 37),Z3613,(R u84 Z947 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2478,Z4025,(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z4059⟩,⟨Z488,(R (R Z1653 u92 92) u94 94),Z2796,Z488⟩,⟨Z785,(R u121 Z2100 121),(R u121 Z3150 121),Z785⟩,⟨Z1054,Z2348,(R u3 Z3905 3),Z1054⟩⟩,⟨⟨Z286,Z1385,Z2639,Z4112⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1758,(R u120 Z2890 120),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z805,(R Z2168 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),Z805⟩,⟨(R Z1127 u94 94),Z2375,Z3948,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z369 71),Z1553,(R u120 (R u84 Z2680 84) 120),Z4157⟩,⟨Z632,Z1870,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z632⟩,⟨Z895,Z2254,Z3300,Z895⟩,⟨Z1210,(R Z2430 u103 103),Z3975,Z1210⟩⟩,⟨⟨Z469,Z1591,Z2758,Z469⟩,⟨(R u71 Z733 71),(R u101 Z1939 101),(R u121 Z3040 121),(R u71 Z733 71)⟩,⟨Z958,(R u101 Z2310 101),Z3665,Z958⟩,⟨(R u57 Z1242 57),Z2485,Z4029,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2577,Z4067⟩,⟨Z525,(R Z1657 u92 92),Z2817,Z525⟩,⟨Z791,Z2117,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z791⟩,⟨Z1064,Z2359,(R u3 Z3921 3),Z1064⟩⟩,⟨⟨Z293,(R Z1391 u92 92),Z2644,Z4134⟩,⟨Z579,Z1799,(R u120 Z2906 120),Z579⟩,⟨(R u65 Z845 65),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3253,(R u65 Z845 65)⟩,⟨(R u71 Z1163 71),Z2382,Z3958,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1566,(R u84 Z2689 84),(R u65 Z418 65)⟩,⟨Z641,(R u101 Z1901 101),(R u121 Z2938 121),Z641⟩,⟨(R u84 Z904 84),Z2262,(R u120 Z3310 120),(R u84 Z904 84)⟩,⟨(R u84 Z1219 84),Z2439,Z4001,(R u84 Z1219 84)⟩⟩,⟨⟨Z476,Z1597,(R Z2776 u56 56),Z476⟩,⟨(R u71 Z742 71),(R u120 Z2049 120),(R u57 Z3110 57),(R u71 Z742 71)⟩,⟨(R u84 Z1000 84),(R u101 Z2317 101),Z3752,(R u84 Z1000 84)⟩,⟨(R u121 Z1270 121),(R u57 Z2499 57),Z4035,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z1341,(R Z2591 u122 122),Z4073⟩,⟨Z532,(R (R Z1734 u2 2) u33 33),(R u120 Z2836 120),Z532⟩,⟨Z797,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3206 u94 94) u122 122),Z797⟩,⟨(R Z1075 u69 69),Z2366,(R u3 Z3929 3),(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1469 u30 30) u157 157),(R u60 Z2649 60),Z4140⟩,⟨(R Z595 u92 92),Z1818,(R u120 Z2910 120),(R Z595 u92 92)⟩,⟨(R u65 Z853 65),Z2218,Z3261,(R u65 Z853 65)⟩,⟨(R u71 Z1171 71),Z2409,Z3963,(R u71 Z1171 71)⟩⟩,⟨⟨Z436,Z1582,(R u101 Z2732 101),Z436⟩,⟨(R Z651 u69 69),(R u37 Z1911 37),(R u121 Z2942 121),(R Z651 u69 69)⟩,⟨Z910,(R Z2272 u124 124),Z3472,Z910⟩,⟨(R u120 Z1223 120),Z2463,Z4017,(R u120 Z1223 120)⟩⟩,⟨⟨Z480,Z1604,Z2786,Z480⟩,⟨(R u71 Z749 71),Z2055,(R u121 Z3132 121),(R u71 Z749 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2329,Z3823,(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z1277 121),(R u121 Z2525 121),Z4043,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1296,Z2548,Z4056⟩,⟨Z485,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2793 120),Z485⟩,⟨Z774,(R u57 Z2067 57),(R u121 Z3143 121),Z774⟩,⟨(R (R u84 Z1022 84) u92 92),Z2343,(R u3 Z3897 3),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u84 Z186 84),Z1378,(R (R (R Z2616 u19 19) u59 59) u179 179),Z4106⟩,⟨Z546,Z1753,(R Z2858 u103 103),Z546⟩,⟨Z802,(R Z2164 u122 122),Z3231,Z802⟩,⟨(R Z1124 u94 94),Z2372,Z3942,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1496 u94 94),Z2676,Z4152⟩,⟨Z626,Z1867,(R u57 Z2926 57),Z626⟩,⟨(R u84 Z891 84),Z2250,Z3294,(R u84 Z891 84)⟩,⟨Z1182,Z2418,Z3972,Z1182⟩⟩,⟨⟨Z459,Z1588,(R u101 Z2745 101),Z459⟩,⟨(R Z702 u94 94),(R u101 Z1936 101),(R u121 Z3037 121),(R Z702 u94 94)⟩,⟨(R u84 Z948 84),(R u37 Z2281 37),Z3635,(R u84 Z948 84)⟩,⟨(R u120 Z1228 120),Z2479,Z4026,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z4060⟩,⟨Z491,(R (R Z1654 u92 92) u94 94),Z2798,Z491⟩,⟨Z787,(R u121 Z2102 121),Z3158,Z787⟩,⟨Z1058,Z2351,(R u3 Z3907 3),Z1058⟩⟩,⟨⟨Z287,(R Z1388 u92 92),Z2641,Z4113⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),(R Z1760 u97 97),(R u120 Z2900 120),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨Z808,(R Z2169 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),Z808⟩,⟨(R Z1128 u94 94),Z2377,Z3951,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z370 71),Z1554,(R u84 Z2683 84),Z4167⟩,⟨Z635,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2935 121),Z635⟩,⟨(R u84 Z901 84),Z2256,(R u120 Z3304 120),(R u84 Z901 84)⟩,⟨(R u84 Z1213 84),(R Z2432 u103 103),Z3978,(R u84 Z1213 84)⟩⟩,⟨⟨Z470,Z1592,Z2762,Z470⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),(R u121 Z3041 121),(R u71 Z736 71)⟩,⟨(R Z969 u67 67),(R u101 Z2311 101),Z3666,(R Z969 u67 67)⟩,⟨(R u57 Z1248 57),Z2486,Z4032,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1338 u92 92) u122 122),Z2586,Z4070⟩,⟨Z526,(R (R Z1658 u92 92) u94 94),(R (R (R Z2829 u23 23) u39 39) u56 56),Z526⟩,⟨Z794,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190),Z794⟩,⟨(R Z1070 u69 69),Z2361,(R u3 Z3923 3),(R Z1070 u69 69)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1392 u92 92),Z2645,Z4135⟩,⟨Z581,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2907 120),Z581⟩,⟨(R u65 Z847 65),(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z3258,(R u65 Z847 65)⟩,⟨(R u71 Z1165 71),Z2388,Z3959,(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z1579 u15 15) u23 23),(R u120 (R u84 Z2692 84) 120),(R u65 Z421 65)⟩,⟨Z644,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2939 121),Z644⟩,⟨(R u84 Z905 84),Z2264,Z3324,(R u84 Z905 84)⟩,⟨(R u84 Z1220 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4002,(R u84 Z1220 84)⟩⟩,⟨⟨Z477,Z1598,(R u120 Z2780 120),Z477⟩,⟨(R u71 Z745 71),(R u120 Z2051 120),(R u57 Z3111 57),(R u71 Z745 71)⟩,⟨(R u84 Z1002 84),(R u101 Z2320 101),Z3754,(R u84 Z1002 84)⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),Z4038,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R Z2592 u122 122),Z4074⟩,⟨Z535,Z1749,(R u120 Z2837 120),Z535⟩,⟨Z798,Z2145,(R (R Z3207 u94 94) u122 122),Z798⟩,⟨Z1076,Z2368,(R u3 Z3935 3),Z1076⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1470 u30 30) u157 157),Z2650,Z4141⟩,⟨(R Z596 u92 92),(R (R (R Z1839 u35 35) u44 44) u164 164),(R u120 Z2911 120),(R Z596 u92 92)⟩,⟨(R u65 Z856 65),Z2219,Z3262,(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),Z2411,Z3964,(R u71 Z1172 71)⟩⟩,⟨⟨Z440,Z1583,(R u101 Z2734 101),Z440⟩,⟨Z652,(R u37 Z1913 37),(R u121 Z2943 121),Z652⟩,⟨Z915,(R Z2273 u124 124),Z3548,Z915⟩,⟨(R u120 Z1224 120),Z2465,Z4018,(R u120 Z1224 120)⟩⟩,⟨⟨Z481,Z1605,Z2788,Z481⟩,⟨(R u71 Z751 71),(R u120 Z2056 120),(R u121 Z3136 121),(R u71 Z751 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2332,Z3854,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z1279 121),(R u121 Z2529 121),Z4044,(R u121 Z1279 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
